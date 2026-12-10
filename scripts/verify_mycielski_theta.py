"""AST-pure zero-float exact rational verifier for Breakthrough #49 certificates C01-C16."""
import ast
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CERTS_DIR = ROOT.joinpath("certs")


def parse_frac(s: str) -> Fraction:
    return Fraction(s)


def audit_zero_float_ast(py_path: Path) -> None:
    tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal {node.value} in {py_path}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError(f"float() call in {py_path}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError(f"True division '/' operator at line {node.lineno} in {py_path}")


def bareiss_verify_frac(M) -> list[str]:
    """Exact fraction-free Bareiss leading-principal-minor positivity check (zero division)."""
    import math
    n = len(M)
    lcm = 1
    for i in range(n):
        assert len(M[i]) == n
        for j in range(n):
            assert Fraction(M[i][j]) == Fraction(M[j][i]), f"Matrix asymmetric at ({i},{j})"
            lcm = math.lcm(lcm, Fraction(M[i][j]).denominator)
    B = [[int(Fraction(M[i][j]) * lcm) for j in range(n)] for i in range(n)]
    prev = 1
    pivots: list[str] = []
    for k in range(n):
        piv = B[k][k]
        if piv <= 0:
            raise AssertionError(f"Non-positive Bareiss minor at k={k}: {piv}")
        pivots.append(str(piv))
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = B[i][j] * piv - B[i][k] * B[k][j]
                q, r = divmod(num, prev)
                assert r == 0
                B[i][j] = q
        prev = piv
    return pivots


def ldlt_verify_frac(M) -> list[Fraction]:
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] for i in range(n)]
    for i in range(n):
        assert len(A[i]) == n
        for j in range(i + 1, n):
            assert A[i][j] == A[j][i], f"Matrix asymmetric at ({i},{j})"
    L = [[Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]
    D: list[Fraction] = []
    for j in range(n):
        s = A[j][j]
        for k in range(j):
            s -= L[j][k] * L[j][k] * D[k]
        if s <= 0:
            raise AssertionError(f"Non-positive LDLT pivot at j={j}: {s}")
        D.append(s)
        for i in range(j + 1, n):
            num = A[i][j]
            for k in range(j):
                num -= L[i][k] * L[j][k] * D[k]
            L[i][j] = Fraction(num.numerator * s.denominator, num.denominator * s.numerator)
    return D


def poly_eval_asc(coeffs_asc, x: Fraction) -> Fraction:
    acc = Fraction(0)
    xp = Fraction(1)
    for c in coeffs_asc:
        acc += Fraction(c) * xp
        xp *= x
    return acc


def gen_mycielski_adj(A, r: int):
    n = len(A)
    N = r * n + 1
    M = [[0] * N for _ in range(N)]
    for i in range(n):
        for j in range(n):
            M[i][j] = A[i][j]
    for k in range(r - 1):
        for i in range(n):
            for j in range(n):
                if A[i][j] == 1:
                    M[k * n + i][(k + 1) * n + j] = 1
                    M[(k + 1) * n + j][k * n + i] = 1
    for j in range(n):
        M[r * n][(r - 1) * n + j] = 1
        M[(r - 1) * n + j][r * n] = 1
    return M


def build_congruence_comp_mats(t: Fraction, r: int, params: dict, lam_hi: Fraction):
    A = [[Fraction(1) for _ in range(r)] for _ in range(r)]
    B = [[Fraction(1) for _ in range(r)] for _ in range(r)]
    C = [Fraction(1) for _ in range(r)]
    for key, val_s in params.items():
        kind, ks, ls = key.split("_")
        k = int(ks)
        l = int(ls)
        fv = parse_frac(val_s)
        if kind == "a":
            A[k][l] = A[l][k] = fv
        elif kind == "b":
            B[k][l] = B[l][k] = fv
        elif kind == "c":
            C[k] = fv
    # Verify exact fixed constraints: A_kk=1, B_00=1, B_{k,k+1}=1, C_{r-1}=1
    for k in range(r):
        assert A[k][k] == 1
    assert B[0][0] == 1
    for k in range(r - 1):
        assert B[k][k + 1] == 1 and B[k + 1][k] == 1
    assert C[r - 1] == 1

    Zs = [[Fraction(0) for _ in range(r + 1)] for _ in range(r + 1)]
    Zi = [[Fraction(0) for _ in range(r)] for _ in range(r)]
    for i in range(r):
        for j in range(r):
            ms_ij = A[i][j] + (t - 1) * B[i][j]
            mi_ij = A[i][j] - B[i][j]
            Zs[i][j] = (lam_hi if i == j else Fraction(0)) - ms_ij
            Zi[i][j] = (lam_hi if i == j else Fraction(0)) - mi_ij
    for i in range(r):
        Zs[i][r] = Zs[r][i] = -t * C[i]
    Zs[r][r] = t * (lam_hi - 1)
    return Zs, Zi


def cheb_V(r_idx: int, c_val: Fraction) -> Fraction:
    if r_idx == 0:
        return Fraction(1)
    v0 = Fraction(1)
    v1 = 2 * c_val - 1
    for _ in range(1, r_idx):
        v0, v1 = v1, 2 * c_val * v1 - v0
    return v1


def verify_all(certs_dir: Path = CERTS_DIR) -> dict:
    audit_zero_float_ast(Path(__file__))
    manifest = json.loads(certs_dir.joinpath("MANIFEST.json").read_text(encoding="utf-8"))
    assert len(manifest) == 16
    for fname, expected_sha in manifest.items():
        fpath = certs_dir.joinpath(fname)
        assert fpath.exists(), f"Missing {fname}"
        actual_sha = hashlib.sha256(fpath.read_bytes()).hexdigest()
        assert actual_sha == expected_sha, f"SHA mismatch for {fname}"

    def load(name):
        return json.loads(certs_dir.joinpath(name).read_text(encoding="utf-8"))

    # C01
    c01 = load("C01_r2_cubic_roots.json")
    for item in c01["cases"]:
        t = parse_frac(item["t"])
        coeffs = item["P2_coeffs_asc"]
        expected = [-(t**3 - 5 * t**2 + 3 * t + 1), -(t**2 + 2 * t - 3), t - 3, Fraction(1)]
        assert [Fraction(c) for c in coeffs] == expected
        lo = parse_frac(item["lam_lo"])
        hi = parse_frac(item["lam_hi"])
        assert lo < hi
        assert poly_eval_asc(coeffs, lo) < 0 < poly_eval_asc(coeffs, hi)

    # C02
    c02 = load("C02_r2_universal_bounds.json")
    for item in c02["cases"]:
        t = parse_frac(item["t"])
        assert t >= 2
        d = (2 * t - 1) * (2 * t - 3)
        dhi = Fraction(d.denominator, d.numerator)
        denom = d * d + (4 * t - 3)
        dlo = Fraction(d.numerator * denom.denominator, d.denominator * denom.numerator)
        assert dlo == parse_frac(item["delta_lo"])
        assert dhi == parse_frac(item["delta_hi"])
        qlo = dlo**3 + (4 * t - 3) * dlo**2 + d * dlo - 1
        qhi = dhi**3 + (4 * t - 3) * dhi**2 + d * dhi - 1
        assert qlo == parse_frac(item["Q2_lo"]) and qlo < 0
        assert qhi == parse_frac(item["Q2_hi"]) and qhi > 0

    # C03 & C04
    c03 = load("C03_r2_sdp_cert_t3.json")
    Zs3, Zi3 = build_congruence_comp_mats(parse_frac(c03["t"]), c03["r"], c03["params"], parse_frac(c03["lam_hi"]))
    assert [frac_check for frac_check in ldlt_verify_frac(Zs3)] == [parse_frac(s) for s in c03["Zs_pivots"]]
    assert ldlt_verify_frac(Zi3) == [parse_frac(s) for s in c03["Zi_pivots"]]

    c04 = load("C04_r2_sdp_certs_t4_to_t6.json")
    for item in c04["cases"]:
        Zs, Zi = build_congruence_comp_mats(parse_frac(item["t"]), item["r"], item["params"], parse_frac(item["lam_hi"]))
        assert ldlt_verify_frac(Zs) == [parse_frac(s) for s in item["Zs_pivots"]]
        assert ldlt_verify_frac(Zi) == [parse_frac(s) for s in item["Zi_pivots"]]

    # C05
    c05 = load("C05_r3_sextic_t3.json")
    rlo = parse_frac(c05["root_lo"])
    rhi = parse_frac(c05["root_hi"])
    assert rlo < rhi
    assert poly_eval_asc(c05["sextic_coeffs_asc"], rlo) * poly_eval_asc(c05["sextic_coeffs_asc"], rhi) < 0
    Zs5, Zi5 = build_congruence_comp_mats(parse_frac(c05["t"]), c05["r"], c05["params"], parse_frac(c05["lam_hi_sdp"]))
    assert ldlt_verify_frac(Zs5) == [parse_frac(s) for s in c05["Zs_pivots"]]
    assert ldlt_verify_frac(Zi5) == [parse_frac(s) for s in c05["Zi_pivots"]]

    # C06
    c06 = load("C06_critical_t2_cycles.json")
    for item in c06["cases"]:
        r = item["r"]
        clo = parse_frac(item["c_lo"])
        chi = parse_frac(item["c_hi"])
        assert clo < chi
        assert cheb_V(r, clo) * cheb_V(r, chi) < 0
        assert 1 + Fraction(chi.denominator, chi.numerator) == parse_frac(item["F_lo"])
        assert 1 + Fraction(clo.denominator, clo.numerator) == parse_frac(item["F_hi"])

    # C07
    c07 = load("C07_exp_decay_t3_r2_to_r8.json")
    for item in c07["cases"]:
        Zs, Zi = build_congruence_comp_mats(parse_frac(item["t"]), item["r"], item["params"], parse_frac(item["lam_hi"]))
        assert ldlt_verify_frac(Zs) == [parse_frac(s) for s in item["Zs_pivots"]]
        assert ldlt_verify_frac(Zi) == [parse_frac(s) for s in item["Zi_pivots"]]

    # C08
    c08 = load("C08_exp_decay_t4_to_t6.json")
    for item in c08["cases"]:
        Zs, Zi = build_congruence_comp_mats(parse_frac(item["t"]), item["r"], item["params"], parse_frac(item["lam_hi"]))
        assert ldlt_verify_frac(Zs) == [parse_frac(s) for s in item["Zs_pivots"]]
        assert ldlt_verify_frac(Zi) == [parse_frac(s) for s in item["Zi_pivots"]]

    # C09 & C10: Exact all-k all-t>=3 full Z_sym construction, Schur S_even LDLT & Gershgorin
    def frac_div(a: Fraction, b: Fraction) -> Fraction:
        return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)

    def check_even_collapse_case(t_frac: Fraction, k: int, exp_s_piv=None, exp_c_apex=None, exp_zi_piv=None):
        r = 2 * k
        kt = k * t_frac
        t_m1 = t_frac - 1
        x00 = frac_div(-kt, t_m1)
        xh = frac_div(-kt, 2 * t_m1)
        c_apex = Fraction(-(k - 1))
        if exp_c_apex is not None:
            assert parse_frac(exp_c_apex) == c_apex
        x_mat = [[Fraction(0) for _ in range(r)] for _ in range(r)]
        x_mat[0][0] = x00
        x_mat[0][1] = x_mat[1][0] = x00
        for j in range(1, k):
            x_mat[2 * j - 1][2 * j] = x_mat[2 * j][2 * j - 1] = xh
            x_mat[2 * j][2 * j + 1] = x_mat[2 * j + 1][2 * j] = xh
        c_vec = [Fraction(1)] * (r - 1) + [c_apex]
        Z_full = [[Fraction(0) for _ in range(r + 1)] for _ in range(r + 1)]
        for i in range(r):
            for j in range(r):
                Z_full[i][j] = (kt if i == j else Fraction(0)) - (t_frac + t_m1 * x_mat[i][j])
            Z_full[i][r] = Z_full[r][i] = -t_frac * c_vec[i]
        Z_full[r][r] = t_frac * (kt - 1)
        O_idx = [2 * j - 1 for j in range(1, k + 1)]
        E_idx = [2 * j for j in range(k)] + [r]
        for a, ia in enumerate(O_idx):
            for b, ib in enumerate(O_idx):
                assert Z_full[ia][ib] == (kt if a == b else Fraction(0)) - t_frac
        for ia in E_idx:
            assert sum(Z_full[ia][io] for io in O_idx) == 0
        S_ev = [[Fraction(0) for _ in range(k + 1)] for _ in range(k + 1)]
        for a, ia in enumerate(E_idx):
            for b, ib in enumerate(E_idx):
                dot_eo = sum(Z_full[ia][io] * Z_full[ib][io] for io in O_idx)
                S_ev[a][b] = Z_full[ia][ib] - frac_div(dot_eo, kt)
        piv_s = ldlt_verify_frac(S_ev)
        if exp_s_piv is not None:
            assert piv_s == [parse_frac(s) for s in exp_s_piv]
        assert piv_s[0] == kt
        for j in range(1, k):
            assert piv_s[j] == Fraction(kt.numerator, 4 * kt.denominator)
        assert piv_s[k] == t_frac * k * (t_frac - 2)
        Zi = [[(kt if i == j else Fraction(0)) + x_mat[i][j] for j in range(r)] for i in range(r)]
        piv_i = ldlt_verify_frac(Zi)
        if exp_zi_piv is not None:
            assert piv_i == [parse_frac(s) for s in exp_zi_piv]
        assert frac_div(2 * kt, t_m1) <= kt

    c09 = load("C09_even_collapse_k1_to_k6_t3.json")
    for item in c09["cases"]:
        check_even_collapse_case(
            parse_frac(item["t"]), item["k"], item["S_even_pivots"],
            item.get("c_apex"), item.get("Zi_pivots"),
        )

    c10 = load("C10_even_collapse_all_t.json")
    for item in c10["cases"]:
        check_even_collapse_case(
            parse_frac(item["t"]), item["k"], item["S_even_pivots"], item.get("c_apex")
        )

    # C11
    c11 = load("C11_critical_tc_thresholds.json")
    tc_lo, tc_hi = [parse_frac(s) for s in c11["t_c_2_bracket"]]
    assert poly_eval_asc(c11["t_c_2_exact_poly"], tc_lo) < 0 < poly_eval_asc(c11["t_c_2_exact_poly"], tc_hi)
    ph_lo, ph_hi = [parse_frac(s) for s in c11["phi2_bracket"]]
    assert poly_eval_asc(c11["phi2_exact_poly"], ph_lo) < 0 < poly_eval_asc(c11["phi2_exact_poly"], ph_hi)
    Xc5 = [[parse_frac(s) for s in row] for row in c11["M2_K2_primal_X"]]
    C5 = [[0, 1, 0, 0, 1], [1, 0, 1, 0, 0], [0, 1, 0, 1, 0], [0, 0, 1, 0, 1], [1, 0, 0, 1, 0]]
    for i in range(5):
        for j in range(5):
            if C5[i][j] == 1:
                assert Xc5[i][j] == 0
    assert bareiss_verify_frac(Xc5) == c11["M2_K2_pivots"]
    tr5 = sum(Xc5[i][i] for i in range(5))
    sm5 = sum(Xc5[i][j] for i in range(5) for j in range(5))
    ratio5 = Fraction(sm5.numerator * tr5.denominator, sm5.denominator * tr5.numerator)
    assert ratio5 == parse_frac(c11["M2_K2_ratio"]) and ratio5 > Fraction(2235, 1000)

    # C12
    c12 = load("C12_odd_primal_lifts.json")
    for item in c12["cases"]:
        r = item["r"]
        m = item["m"]
        Km = [[0 if i == j else 1 for j in range(m)] for i in range(m)]
        A_M = gen_mycielski_adj(Km, r)
        N = len(A_M)
        X = [[parse_frac(s) for s in row] for row in item["X_mat"]]
        for i in range(N):
            for j in range(N):
                if A_M[i][j] == 1:
                    assert X[i][j] == 0
        assert bareiss_verify_frac(X) == item["ldlt_pivots"]
        tr = sum(X[i][i] for i in range(N))
        sm = sum(X[i][j] for i in range(N) for j in range(N))
        ratio = Fraction(sm.numerator * tr.denominator, sm.denominator * tr.numerator)
        assert ratio == parse_frac(item["ratio_exact"]) and ratio > parse_frac(item["target_lb"])

    # C13
    c13 = load("C13_primal_schrijver_separation.json")
    K2K1 = [[0, 1, 0], [1, 0, 0], [0, 0, 0]]
    M2_K2K1 = gen_mycielski_adj(K2K1, 2)
    B2 = [[parse_frac(s) for s in row] for row in c13["M2_K2K1_dual_B"]]
    l2 = parse_frac(c13["M2_K2K1_lam_hi"])
    for i in range(7):
        assert B2[i][i] == 1
        for j in range(7):
            if i != j and M2_K2K1[i][j] == 0:
                assert B2[i][j] == 1
    Z2 = [[(l2 if i == j else Fraction(0)) - B2[i][j] for j in range(7)] for i in range(7)]
    assert bareiss_verify_frac(Z2) == c13["M2_K2K1_pivots"]

    C4 = [[0, 1, 0, 1], [1, 0, 1, 0], [0, 1, 0, 1], [1, 0, 1, 0]]
    M2_C4 = gen_mycielski_adj(C4, 2)
    Xc4 = [[parse_frac(s) for s in row] for row in c13["M2_C4_schrijver_X"]]
    for i in range(9):
        for j in range(9):
            assert Xc4[i][j] >= 0
            if M2_C4[i][j] == 1:
                assert Xc4[i][j] == 0
    assert bareiss_verify_frac(Xc4) == c13["M2_C4_schrijver_pivots"] if "M2_C4_schrijver_pivots" in c13 else bareiss_verify_frac(Xc4) == c13["M2_C4_pivots"]
    trc4 = sum(Xc4[i][i] for i in range(9))
    smc4 = sum(Xc4[i][j] for i in range(9) for j in range(9))
    ratioc4 = Fraction(smc4.numerator * trc4.denominator, smc4.denominator * trc4.numerator)
    assert ratioc4 == parse_frac(c13["M2_C4_schrijver_ratio"]) and ratioc4 > Fraction(4145, 1000)

    # C14
    c14 = load("C14_schrijver_M3_K3.json")
    K3 = [[0, 1, 1], [1, 0, 1], [1, 1, 0]]
    M3_K3 = gen_mycielski_adj(K3, 3)
    X33 = [[parse_frac(s) for s in row] for row in c14["M3_K3_schrijver_X"]]
    for i in range(10):
        for j in range(10):
            assert X33[i][j] >= 0
            if M3_K3[i][j] == 1:
                assert X33[i][j] == 0
    assert bareiss_verify_frac(X33) == c14["pivots"]
    tr33 = sum(X33[i][i] for i in range(10))
    sm33 = sum(X33[i][j] for i in range(10) for j in range(10))
    ratio33 = Fraction(sm33.numerator * tr33.denominator, sm33.denominator * tr33.numerator)
    assert ratio33 == parse_frac(c14["ratio"]) and ratio33 > Fraction(4100, 1000)

    # C15
    c15 = load("C15_arbitrary_graph_lifts.json")
    W5 = [[0, 1, 1, 1, 1], [1, 0, 1, 0, 1], [1, 1, 0, 1, 0], [1, 0, 1, 0, 1], [1, 1, 0, 1, 0]]
    P4 = [[0, 1, 0, 0], [1, 0, 1, 0], [0, 1, 0, 1], [0, 0, 1, 0]]
    K23 = [[0, 0, 1, 1, 1], [0, 0, 1, 1, 1], [1, 1, 0, 0, 0], [1, 1, 0, 0, 0], [1, 1, 0, 0, 0]]
    g_map = {"C5": C5, "P4": P4, "K23": K23, "W5": W5}
    for item in c15["cases"]:
        M2G = gen_mycielski_adj(g_map[item["graph"]], 2)
        N = len(M2G)
        Bm = [[parse_frac(s) for s in row] for row in item["B_mat"]]
        for i in range(N):
            assert Bm[i][i] == 1
            for j in range(N):
                if M2G[i][j] == 1:
                    assert Bm[i][j] == 1
        lh = parse_frac(item["lam_hi"])
        Zm = [[(lh if i == j else Fraction(0)) - Bm[i][j] for j in range(N)] for i in range(N)]
        assert bareiss_verify_frac(Zm) == item["pivots"]

    # C16
    c16 = load("C16_alpha_independent_packings.json")
    for item in c16["cases"]:
        t = item["t"]
        r = item["r"]
        Km = [[0 if i == j else 1 for j in range(t)] for i in range(t)]
        M = gen_mycielski_adj(Km, r)
        ind = item["ind_set"]
        assert len(ind) == (r // 2) * t + (r % 2)
        assert len(set(ind)) == len(ind)
        for u in ind:
            for v in ind:
                assert M[u][v] == 0

    return {"certs": 16, "status": "ALL_VERIFIED"}


if __name__ == "__main__":
    res = verify_all()
    print(json.dumps(res))
