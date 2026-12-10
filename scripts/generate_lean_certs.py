"""Generate lean/MycielskiTheta49/Certs.lean and lean/AuditAxioms.lean from certs/C01-C16."""
import json
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CERTS = ROOT / "certs"
LEAN_PKG = ROOT / "lean" / "MycielskiTheta49"


def pf(s: str) -> Fraction:
    return Fraction(s)


def int_mat_from_frac(mat):
    """Scale rational matrix by LCM of denominators -> pure integer matrix."""
    import math
    lcm = 1
    for row in mat:
        for v in row:
            f = pf(v)
            lcm = math.lcm(lcm, f.denominator)
    return [[int(pf(v) * lcm) for v in row] for row in mat], lcm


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


def fmt_int(x: int) -> str:
    return f"({x})" if x < 0 else str(x)


def fmt_int_list(xs) -> str:
    return "[" + ", ".join(fmt_int(x) for x in xs) + "]"


def fmt_int_mat(mat) -> str:
    return "[\n    " + ",\n    ".join(fmt_int_list(r) for r in mat) + "\n  ]"


def fmt_nat_mat(mat) -> str:
    return "[\n    " + ",\n    ".join("[" + ", ".join(str(x) for x in r) + "]" for r in mat) + "\n  ]"


def main():
    c01 = json.loads((CERTS / "C01_r2_cubic_roots.json").read_text(encoding="utf-8"))
    c03 = json.loads((CERTS / "C03_r2_sdp_cert_t3.json").read_text(encoding="utf-8"))
    c05 = json.loads((CERTS / "C05_r3_sextic_t3.json").read_text(encoding="utf-8"))
    c06 = json.loads((CERTS / "C06_critical_t2_cycles.json").read_text(encoding="utf-8"))
    c11 = json.loads((CERTS / "C11_critical_tc_thresholds.json").read_text(encoding="utf-8"))
    c12 = json.loads((CERTS / "C12_odd_primal_lifts.json").read_text(encoding="utf-8"))
    c13 = json.loads((CERTS / "C13_primal_schrijver_separation.json").read_text(encoding="utf-8"))
    c14 = json.loads((CERTS / "C14_schrijver_M3_K3.json").read_text(encoding="utf-8"))

    lines = [
        "/-",
        "  MycielskiTheta49/Certs.lean",
        "  Auto-generated kernel-checked (by decide) certificates from C01-C16.",
        "-/",
        "import MycielskiTheta49.Defs",
        "",
        "namespace MycielskiTheta49",
        "",
    ]
    audited = [
        "MycielskiTheta49.even_collapse_sos_nonneg",
        "MycielskiTheta49.even_collapse_matrix_eq_sos_k1",
        "MycielskiTheta49.even_collapse_matrix_nonneg_k1",
        "MycielskiTheta49.even_collapse_matrix_eq_sos",
        "MycielskiTheta49.even_collapse_matrix_nonneg",
        "MycielskiTheta49.even_collapse_gershgorin_all_t",
        "MycielskiTheta49.sylvester2Pos_sound",
        "MycielskiTheta49.p2_shift_eq_q2_int",
        "MycielskiTheta49.q2_upper_bound_pos_hom",
        "MycielskiTheta49.q2_lower_bound_neg_hom",
        "MycielskiTheta49.quad12_pos",
    ]

    # 1. C01 cubic root brackets (first 5 t values)
    for item in c01["cases"][:5]:
        t = int(item["t"])
        lo = pf(item["lam_lo"])
        hi = pf(item["lam_hi"])
        nm = f"cert_c01_cubic_t{t}"
        lines.append(f"theorem {nm} : p2Hom {fmt_int(lo.numerator)} {lo.denominator} {t} 1 < 0 ∧ 0 < p2Hom {fmt_int(hi.numerator)} {hi.denominator} {t} 1 := by decide")
        audited.append(f"MycielskiTheta49.{nm}")

    # 2. C03 r=2, t=3 exact 3x3 & 2x2 Sylvester PSD checks
    # Reconstruct Zs3, Zi3 from params cleanly
    t_f = Fraction(3)
    lhi3 = pf(c03["lam_hi"])
    par = c03["params"]
    a01 = pf(par["a_0_1"]); b11 = pf(par["b_1_1"]); c0 = pf(par["c_0_2"])
    Zs3 = [
        [lhi3 - t_f, -(a01 + (t_f - 1)), -t_f * c0],
        [-(a01 + (t_f - 1)), lhi3 - (1 + (t_f - 1) * b11), -t_f],
        [-t_f * c0, -t_f, t_f * (lhi3 - 1)],
    ]
    Zi3 = [
        [lhi3, -(a01 - 1)],
        [-(a01 - 1), lhi3 - (1 - b11)],
    ]
    import math
    def scale_mat(mat):
        l = 1
        for r in mat:
            for v in r:
                l = math.lcm(l, v.denominator)
        return [[int(v * l) for v in r] for r in mat]
    Zs3_i = scale_mat(Zs3)
    Zi3_i = scale_mat(Zi3)
    lines.append(
        f"theorem cert_c03_r2_t3_sdp : sylvester3Pos {fmt_int(Zs3_i[0][0])} {fmt_int(Zs3_i[0][1])} {fmt_int(Zs3_i[1][1])} {fmt_int(Zs3_i[0][2])} {fmt_int(Zs3_i[1][2])} {fmt_int(Zs3_i[2][2])} = true ∧ "
        f"sylvester2Pos {fmt_int(Zi3_i[0][0])} {fmt_int(Zi3_i[0][1])} {fmt_int(Zi3_i[1][1])} = true := by decide"
    )
    audited.append("MycielskiTheta49.cert_c03_r2_t3_sdp")

    # 3. C05 r=3, t=3 sextic bracket
    coeffs5 = c05["sextic_coeffs_asc"]
    rlo = pf(c05["root_lo"]); rhi = pf(c05["root_hi"])
    lines.append(
        f"theorem cert_c05_r3_sextic : evalPolyHom {fmt_int_list(coeffs5)} {rlo.numerator} {rlo.denominator} * "
        f"evalPolyHom {fmt_int_list(coeffs5)} {rhi.numerator} {rhi.denominator} < 0 := by decide"
    )
    audited.append("MycielskiTheta49.cert_c05_r3_sextic")

    # 4. C06 t=2 Chebyshev brackets (r=2..7)
    for item in c06["cases"][:6]:
        r = item["r"]
        clo = pf(item["c_lo"]); chi = pf(item["c_hi"])
        nm = f"cert_c06_t2_cheb_r{r}"
        lines.append(
            f"theorem {nm} : chebVHom {r} {clo.numerator} {clo.denominator} * "
            f"chebVHom {r} {chi.numerator} {chi.denominator} < 0 := by decide"
        )
        audited.append(f"MycielskiTheta49.{nm}")

    # 5. C11 C5 primal X & tc(2), phi^2 brackets
    C5 = [[0,1,0,0,1],[1,0,1,0,0],[0,1,0,1,0],[0,0,1,0,1],[1,0,0,1,0]]
    Xc5_i, _ = int_mat_from_frac(c11["M2_K2_primal_X"])
    lines.append(f"theorem cert_c11_c5_primal : checkPrimalMatrixInt {fmt_nat_mat(C5)} {fmt_int_mat(Xc5_i)} 2235 1000 = true := by decide")
    audited.append("MycielskiTheta49.cert_c11_c5_primal")
    tcl, tch = [pf(s) for s in c11["t_c_2_bracket"]]
    lines.append(
        f"theorem cert_c11_tc2_bracket : evalPolyHom [-1, -2, 1] {tcl.numerator} {tcl.denominator} < 0 ∧ "
        f"0 < evalPolyHom [-1, -2, 1] {tch.numerator} {tch.denominator} := by decide"
    )
    audited.append("MycielskiTheta49.cert_c11_tc2_bracket")

    # 6. C12 odd primal lifts (first 4 cases: (3,2), (3,3), (3,4), (3,5))
    for item in c12["cases"][:4]:
        r, m = item["r"], item["m"]
        Km = [[0 if i == j else 1 for j in range(m)] for i in range(m)]
        A_M = gen_mycielski_adj(Km, r)
        Xi, _ = int_mat_from_frac(item["X_mat"])
        lb = pf(item["target_lb"])
        nm = f"cert_c12_m{r}_k{m}"
        lines.append(f"theorem {nm} : checkPrimalMatrixInt {fmt_nat_mat(A_M)} {fmt_int_mat(Xi)} {lb.numerator} {lb.denominator} = true := by decide")
        audited.append(f"MycielskiTheta49.{nm}")

    # 7. C13 M_2(C_4) Schrijver nonneg primal X > 4145/1000
    C4 = [[0,1,0,1],[1,0,1,0],[0,1,0,1],[1,0,1,0]]
    M2_C4 = gen_mycielski_adj(C4, 2)
    Xc4_i, _ = int_mat_from_frac(c13["M2_C4_schrijver_X"])
    lines.append(
        f"theorem cert_c13_m2_c4_schrijver : checkPrimalMatrixInt {fmt_nat_mat(M2_C4)} {fmt_int_mat(Xc4_i)} 4145 1000 = true ∧ "
        f"({fmt_int_mat(Xc4_i)}).all (fun row => row.all (fun v => 0 ≤ v)) = true := by decide"
    )
    audited.append("MycielskiTheta49.cert_c13_m2_c4_schrijver")

    # 8. C14 M_3(K_3) Schrijver nonneg primal X > 4100/1000
    K3 = [[0,1,1],[1,0,1],[1,1,0]]
    M3_K3 = gen_mycielski_adj(K3, 3)
    X33_i, _ = int_mat_from_frac(c14["M3_K3_schrijver_X"])
    lines.append(
        f"theorem cert_c14_m3_k3_schrijver : checkPrimalMatrixInt {fmt_nat_mat(M3_K3)} {fmt_int_mat(X33_i)} 4100 1000 = true ∧ "
        f"({fmt_int_mat(X33_i)}).all (fun row => row.all (fun v => 0 ≤ v)) = true := by decide"
    )
    audited.append("MycielskiTheta49.cert_c14_m3_k3_schrijver")

    # 9. C09 Schur Z_sym construction + Bareiss checks for k=1..6, t=3
    for kv in range(1, 7):
        nm = f"cert_c09_schur_k{kv}"
        lines.append(f"theorem {nm} : checkEvenCollapseSchur2x {kv} 3 = true := by decide")
        audited.append(f"MycielskiTheta49.{nm}")

    lines.append("")
    lines.append("end MycielskiTheta49")
    (LEAN_PKG / "Certs.lean").write_text("\n".join(lines) + "\n", encoding="utf-8")

    # Write AuditAxioms.lean
    ax_lines = [
        "import MycielskiTheta49",
        "",
    ] + [f"#print axioms {nm}" for nm in audited]
    (ROOT / "lean" / "AuditAxioms.lean").write_text("\n".join(ax_lines) + "\n", encoding="utf-8")
    print(f"Generated Certs.lean and AuditAxioms.lean with {len(audited)} audited theorems.")


if __name__ == "__main__":
    main()
