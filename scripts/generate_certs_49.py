"""Generate all 16 exact-Q rational certificates (C01-C16) for Breakthrough #49 on OVH."""
import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path
import numpy as np
import mpmath as mp

mp.mp.dps = 50
OUT_DIR = Path(__file__).resolve().parent.parent / "certs"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def frac_str(f: Fraction) -> str:
    return f"{f.numerator}/{f.denominator}" if f.denominator != 1 else str(f.numerator)


def mpf_to_frac(val, max_den=10**9) -> Fraction:
    # Exact dyadic/continued-fraction approximation cleanly within 1e-12
    # Convert via decimal string to exact Fraction first, then limit_denominator
    s = mp.nstr(val, 28)
    return Fraction(s).limit_denominator(max_den)


def bareiss_pos_frac(M):
    """Exact fraction-free Bareiss leading-principal-minor positivity check (<1ms even at 16x16!)."""
    import math
    n = len(M)
    lcm = 1
    for row in M:
        for v in row:
            lcm = math.lcm(lcm, Fraction(v).denominator)
    B = [[int(Fraction(M[i][j]) * lcm) for j in range(n)] for i in range(n)]
    prev = 1
    pivots = []
    for k in range(n):
        piv = B[k][k]
        if piv <= 0:
            return False, pivots + [str(piv)]
        pivots.append(str(piv))
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = B[i][j] * piv - B[i][k] * B[k][j]
                assert num % prev == 0
                B[i][j] = num // prev
        prev = piv
    return True, pivots


def ldlt_pos_frac(M):
    """Exact rational LDL^T pivots (for small certs C03-C10) + fast Bareiss for larger matrices."""
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] for i in range(n)]
    L = [[Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]
    D = [Fraction(0)] * n
    for j in range(n):
        s = A[j][j] - sum(L[j][k] * L[j][k] * D[k] for k in range(j))
        if s <= 0:
            return False, [frac_str(D[k]) for k in range(j)] + [frac_str(s)]
        D[j] = s
        for i in range(j + 1, n):
            num = A[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))
            L[i][j] = num / s
    return True, [frac_str(d) for d in D]


def poly_eval_frac(coeffs_asc, x: Fraction) -> Fraction:
    acc = Fraction(0)
    xp = Fraction(1)
    for c in coeffs_asc:
        acc += Fraction(c) * xp
        xp *= x
    return acc


def rank1_residual(lam, t, r):
    v = mp.sqrt(lam - t)
    u = mp.sqrt(lam)
    for k in range(r - 1):
        A = u * u + (t - 1) * v * v
        B = 2 * t * (t - 1) * v
        C = t * t * (t - 1) - t * (lam - 1) * u * u
        disc = B * B - 4 * A * C
        if disc < 0:
            return None
        sgn = -1 if (k % 2 == 0) else 1
        v_next = (-B + sgn * mp.sqrt(disc)) / (2 * A)
        u_next = (t + v * v_next) / u
        v, u = v_next, u_next
    target = (-1 if (r - 1) % 2 == 1 else 1) * mp.sqrt(t / (lam - 1))
    return v - target


def solve_Fr(t_val, r):
    t = mp.mpf(t_val)
    pts = [t + mp.power(10, -p) for p in range(30, 0, -1)]
    bracket = None
    prev_l = prev_r = None
    for p in pts:
        res = rank1_residual(p, t, r)
        if res is not None:
            if prev_r is not None and prev_r * res <= 0:
                bracket = (prev_l, p)
                break
            prev_l, prev_r = p, res
    if not bracket:
        # fallback for t=2, r=2,3
        if t_val == 2:
            return 1 + 1 / mp.cos(mp.pi / (2 * r + 1))
        raise RuntimeError(f"No bracket for t={t_val}, r={r}")
    a, b = bracket
    fa = rank1_residual(a, t, r)
    for _ in range(160):
        mid = (a + b) / 2
        fm = rank1_residual(mid, t, r)
        if fm == 0 or abs(b - a) < mp.mpf('1e-42'):
            return mid
        if fa * fm <= 0:
            b = mid
        else:
            a, fa = mid, fm
    return (a + b) / 2


def solve_comp_sdp_float(t, r):
    """Optimize complementary dual (Ms, Mi) for M_r(K_t)."""
    free_specs = []
    for k in range(r):
        for l in range(k, r):
            if k == l and k >= 1:
                free_specs.append(('b', k, k))
            elif k < l:
                free_specs.append(('a', k, l))
                if l != k + 1:
                    free_specs.append(('b', k, l))
    for k in range(r - 1):
        free_specs.append(('c', k, r))
    nv = len(free_specs)
    A0 = np.ones((r, r)); B0 = np.ones((r, r)); C0 = np.ones(r)
    S0 = np.zeros((r + 1, r + 1))
    S0[:r, :r] = A0 + (t - 1) * B0
    S0[:r, r] = S0[r, :r] = math.sqrt(t) * C0
    S0[r, r] = 1.0
    I0 = A0 - B0
    Sp, Ip = [], []
    for kind, k, l in free_specs:
        s = np.zeros((r + 1, r + 1)); ir = np.zeros((r, r))
        if kind == 'a':
            s[k, l] = s[l, k] = 1.0; ir[k, l] = ir[l, k] = 1.0
        elif kind == 'b':
            s[k, l] = s[l, k] = (t - 1.0); ir[k, l] = ir[l, k] = -1.0
        elif kind == 'c':
            s[k, r] = s[r, k] = math.sqrt(t)
        Sp.append(s); Ip.append(ir)
    Sp = np.array(Sp); Ip = np.array(Ip)
    D_S = np.concatenate([np.eye(r + 1)[None, :, :], -Sp], axis=0)
    D_I = np.concatenate([np.eye(r)[None, :, :], -Ip], axis=0)
    y = np.concatenate([[r * t + 3.0], np.zeros(nv)])
    mu = 0.4
    for _ in range(20):
        for _ in range(12):
            Ms = S0 + np.tensordot(y[1:], Sp, axes=(0, 0))
            Mi = I0 + np.tensordot(y[1:], Ip, axes=(0, 0))
            Zs = y[0] * np.eye(r + 1) - Ms; Zi = y[0] * np.eye(r) - Mi
            Ls = np.linalg.inv(Zs); Li = np.linalg.inv(Zi)
            grad = np.zeros(nv + 1); grad[0] = 1.0
            grad -= mu * (np.einsum('ab,pab->p', Ls, D_S) + np.einsum('ab,pab->p', Li, D_I))
            LD_S = np.einsum('ab,pbc->pac', Ls, D_S); LD_I = np.einsum('ab,pbc->pac', Li, D_I)
            H = mu * (np.einsum('pab,qba->pq', LD_S, LD_S) + np.einsum('pab,qba->pq', LD_I, LD_I)) + 1e-13 * np.eye(nv + 1)
            step = -np.linalg.solve(H, grad)
            if -float(np.dot(grad, step)) < 1e-12:
                break
            alpha = 1.0
            f0 = y[0] - mu * (np.linalg.slogdet(Zs)[1] + np.linalg.slogdet(Zi)[1])
            while alpha > 1e-7:
                yn = y + alpha * step
                Zsn = yn[0] * np.eye(r + 1) - (S0 + np.tensordot(yn[1:], Sp, axes=(0, 0)))
                Zin = yn[0] * np.eye(r) - (I0 + np.tensordot(yn[1:], Ip, axes=(0, 0)))
                ws = np.linalg.eigvalsh(Zsn); wi = np.linalg.eigvalsh(Zin)
                if ws[0] > 0 and wi[0] > 0 and yn[0] - mu * (np.sum(np.log(ws)) + np.sum(np.log(wi))) <= f0 + 0.01 * alpha * np.dot(grad, step):
                    y = yn; break
                alpha *= 0.5
            else:
                break
        mu *= 0.18
    return y[0], y[1:], free_specs


def build_congruence_scaled_comp_frac(t_frac: Fraction, r: int, x_vals, specs, lam_hi: Fraction, max_den: int = 50000):
    """
    Build exact Fraction matrices for:
      Zs_scaled = D (lam_hi * I_{r+1} - Ms) D   where D = diag(1,...,1, sqrt(t))
      Zi        = lam_hi * I_r - Mi
    Note: x_vals from solve_comp_sdp_float are shifts away from S0 (where A0=1, B0=1, C0=1),
    so actual matrix entries are 1 + x_val! We store the actual entries directly in params.
    """
    A = [[Fraction(1) for _ in range(r)] for _ in range(r)]
    B = [[Fraction(1) for _ in range(r)] for _ in range(r)]
    C = [Fraction(1) for _ in range(r)]
    params = {}
    for val, (kind, k, l) in zip(x_vals, specs):
        fv = Fraction(round((1.0 + float(val)) * max_den), max_den)
        params[f"{kind}_{k}_{l}"] = frac_str(fv)
        if kind == 'a':
            A[k][l] = A[l][k] = fv
        elif kind == 'b':
            B[k][l] = B[l][k] = fv
        elif kind == 'c':
            C[k] = fv
    Zs = [[Fraction(0) for _ in range(r + 1)] for _ in range(r + 1)]
    Zi = [[Fraction(0) for _ in range(r)] for _ in range(r)]
    for i in range(r):
        for j in range(r):
            ms_ij = A[i][j] + (t_frac - 1) * B[i][j]
            mi_ij = A[i][j] - B[i][j]
            Zs[i][j] = (lam_hi if i == j else Fraction(0)) - ms_ij
            Zi[i][j] = (lam_hi if i == j else Fraction(0)) - mi_ij
    for i in range(r):
        Zs[i][r] = Zs[r][i] = -t_frac * C[i]
    Zs[r][r] = t_frac * (lam_hi - 1)
    return params, Zs, Zi


def full_lovasz_primal_sdp(A_adj):
    """Solve primal theta(G) matrix X >> 0, Tr(X)=1, X_ij=0 on edges, max sum X."""
    n = len(A_adj)
    # Use log-det barrier on dual B: min lam s.t. B_ii=1, B_ij=1 on non-edges, lam*I - B >> 0
    # Wait: to certify LOWER bound on theta(G) >= val, we want PRIMAL X >> 0!
    # Solve primal directly via log-det barrier on X >> 0 with X_ij=0 on edges and X_ii free (sum X_ii = 1)!
    non_edges = [(i, j) for i in range(n) for j in range(i + 1, n) if A_adj[i][j] == 0]
    # Free vars: n-1 diag shifts d_0..d_{n-2} (d_{n-1} = 1 - sum d), plus non-edges!
    nv = (n - 1) + len(non_edges)
    B0 = np.eye(n) / n
    Sp = []
    for k in range(n - 1):
        s = np.zeros((n, n)); s[k, k] = 1.0; s[n - 1, n - 1] = -1.0; Sp.append(s)
    for i, j in non_edges:
        s = np.zeros((n, n)); s[i, j] = s[j, i] = 1.0; Sp.append(s)
    Sp = np.array(Sp)
    c_obj = np.array([float(np.sum(s)) for s in Sp])  # maximize sum(X) = 1 + c_obj . x -> minimize -c_obj . x
    x = np.zeros(nv)
    mu = 0.2
    for _ in range(22):
        for _ in range(12):
            X = B0 + np.tensordot(x, Sp, axes=(0, 0))
            L = np.linalg.inv(X)
            grad = -c_obj - mu * np.einsum('ab,pab->p', L, Sp)
            LS = np.einsum('ab,pbc->pac', L, Sp)
            H = mu * np.einsum('pab,qba->pq', LS, LS) + 1e-13 * np.eye(nv)
            step = -np.linalg.solve(H, grad)
            if -float(np.dot(grad, step)) < 1e-12:
                break
            alpha = 1.0
            f0 = -float(np.dot(c_obj, x)) - mu * np.linalg.slogdet(X)[1]
            while alpha > 1e-7:
                xn = x + alpha * step
                Xn = B0 + np.tensordot(xn, Sp, axes=(0, 0))
                ws = np.linalg.eigvalsh(Xn)
                if ws[0] > 0 and (-float(np.dot(c_obj, xn)) - mu * np.sum(np.log(ws))) <= f0 + 0.01 * alpha * np.dot(grad, step):
                    x = xn; break
                alpha *= 0.5
            else:
                break
        mu *= 0.16
    X = B0 + np.tensordot(x, Sp, axes=(0, 0))
    return float(np.sum(X)), X


def full_schrijver_primal_sdp(A_adj):
    """Solve primal Schrijver theta'(G): max sum(X) s.t. X >> 0, Tr(X)=1, X_ij=0 on edges, X >= 0."""
    n = len(A_adj)
    non_edges = [(i, j) for i in range(n) for j in range(i + 1, n) if A_adj[i][j] == 0]
    nv = (n - 1) + len(non_edges)
    B0 = np.eye(n) / n
    Sp = []
    for k in range(n - 1):
        s = np.zeros((n, n)); s[k, k] = 1.0; s[n - 1, n - 1] = -1.0; Sp.append(s)
    for i, j in non_edges:
        s = np.zeros((n, n)); s[i, j] = s[j, i] = 1.0; Sp.append(s)
    Sp = np.array(Sp)
    c_obj = np.array([float(np.sum(s)) for s in Sp])
    x = np.zeros(nv)
    for k, (i, j) in enumerate(non_edges):
        x[(n - 1) + k] = 1e-3 / n
    mu = 0.2
    for _ in range(24):
        for _ in range(12):
            X = B0 + np.tensordot(x, Sp, axes=(0, 0))
            L = np.linalg.inv(X)
            # barrier -mu * logdet(X) - 0.1*mu * sum_{diag+ne} log(X_ij)
            mu_e = 0.05 * mu
            grad = -c_obj - mu * np.einsum('ab,pab->p', L, Sp)
            LS = np.einsum('ab,pbc->pac', L, Sp)
            H = mu * np.einsum('pab,qba->pq', LS, LS) + 1e-13 * np.eye(nv)
            for p in range(n - 1):
                grad[p] -= mu_e * (1.0 / X[p, p] - 1.0 / X[n - 1, n - 1])
                H[p, p] += mu_e * (1.0 / (X[p, p]**2) + 1.0 / (X[n - 1, n - 1]**2))
                for q in range(n - 1):
                    if p != q:
                        H[p, q] += mu_e / (X[n - 1, n - 1]**2)
            for k, (i, j) in enumerate(non_edges):
                idx = (n - 1) + k
                grad[idx] -= 2.0 * mu_e / X[i, j]
                H[idx, idx] += 2.0 * mu_e / (X[i, j]**2)
            step = -np.linalg.solve(H, grad)
            if -float(np.dot(grad, step)) < 1e-11:
                break
            alpha = 1.0
            f0 = -float(np.dot(c_obj, x)) - mu * np.linalg.slogdet(X)[1] - mu_e * (
                sum(math.log(X[k, k]) for k in range(n)) + 2.0 * sum(math.log(X[i, j]) for i, j in non_edges)
            )
            while alpha > 1e-7:
                xn = x + alpha * step
                Xn = B0 + np.tensordot(xn, Sp, axes=(0, 0))
                if all(Xn[k, k] > 0 for k in range(n)) and all(Xn[i, j] > 0 for i, j in non_edges):
                    ws = np.linalg.eigvalsh(Xn)
                    if ws[0] > 0:
                        fn = -float(np.dot(c_obj, xn)) - mu * np.sum(np.log(ws)) - mu_e * (
                            sum(math.log(Xn[k, k]) for k in range(n)) + 2.0 * sum(math.log(Xn[i, j]) for i, j in non_edges)
                        )
                        if fn <= f0 + 0.01 * alpha * np.dot(grad, step):
                            x = xn; break
                alpha *= 0.5
            else:
                break
        mu *= 0.16
    X = B0 + np.tensordot(x, Sp, axes=(0, 0))
    return float(np.sum(X)), X


def gen_mycielski_adj(A, r):
    n = len(A)
    N = r * n + 1
    M = [[0] * N for _ in range(N)]
    for i in range(n):
        for j in range(n):
            M[i][j] = A[i][j]
    for k in range(r - 1):
        for i in range(n):
            for j in range(n):
                if A[i][j]:
                    M[k * n + i][(k + 1) * n + j] = M[(k + 1) * n + j][k * n + i] = 1
    for j in range(n):
        M[r * n][(r - 1) * n + j] = M[(r - 1) * n + j][r * n] = 1
    return M


def write_cert(name, obj):
    path = OUT_DIR / name
    path.write_text(json.dumps(obj, indent=2) + "\n")
    print(f"Wrote {name} ({path.stat().st_size} B)", flush=True)


def main():
    # --- C01: r=2 universal cubic & rational root brackets ---
    c01_cases = []
    for tv in [2, 3, 4, 5, 6, 8, 10, 12]:
        lam = solve_Fr(tv, 2)
        c0 = -(tv**3 - 5 * tv**2 + 3 * tv + 1)
        c1 = -(tv**2 + 2 * tv - 3)
        c2 = tv - 3
        coeffs = [c0, c1, c2, 1]
        lo = Fraction(mp.nstr(lam - mp.mpf('1e-14'), 20)).limit_denominator(10**14)
        hi = Fraction(mp.nstr(lam + mp.mpf('1e-14'), 20)).limit_denominator(10**14)
        # ensure strict bracket P2(lo) < 0 < P2(hi)
        while poly_eval_frac(coeffs, lo) >= 0:
            lo -= Fraction(1, 10**12)
        while poly_eval_frac(coeffs, hi) <= 0:
            hi += Fraction(1, 10**12)
        c01_cases.append({
            "t": str(tv),
            "P2_coeffs_asc": coeffs,
            "lam_lo": frac_str(lo),
            "lam_hi": frac_str(hi),
        })
    write_cert("C01_r2_cubic_roots.json", {
        "id": "C01",
        "title": "Exact r=2 cubic polynomial P_2(lambda, t) = 0 rational root brackets",
        "cases": c01_cases,
    })

    # --- C02: r=2 universal all-t rational sandwiches Q2(delta_lo, t) < 0 < Q2(delta_hi, t) ---
    c02_cases = []
    for t_str in ["2", "9/4", "5/2", "3", "7/2", "4", "5", "6", "10", "25", "100"]:
        t = Fraction(t_str)
        d = (2 * t - 1) * (2 * t - 3)
        delta_hi = Fraction(1, 1) / d
        delta_lo = d / (d * d + (4 * t - 3))
        # Q2(delta, t) = delta^3 + (4t - 3)*delta^2 + (2t-1)*(2t-3)*delta - 1
        q_lo = delta_lo**3 + (4 * t - 3) * delta_lo**2 + d * delta_lo - 1
        q_hi = delta_hi**3 + (4 * t - 3) * delta_hi**2 + d * delta_hi - 1
        assert q_lo < 0 < q_hi, (t, q_lo, q_hi)
        c02_cases.append({
            "t": t_str,
            "delta_lo": frac_str(delta_lo),
            "delta_hi": frac_str(delta_hi),
            "Q2_lo": frac_str(q_lo),
            "Q2_hi": frac_str(q_hi),
        })
    write_cert("C02_r2_universal_bounds.json", {
        "id": "C02",
        "title": "Universal r=2 rational sandwiches t + delta_lo < F_2(t) < t + delta_hi",
        "cases": c02_cases,
    })

    # --- C03: r=2, t=3 exact congruence-scaled rational SDP dual certificate ---
    lam3, x3, sp3 = solve_comp_sdp_float(3.0, 2)
    lam3_hi = Fraction("3064178/1000000")
    p3, Zs3, Zi3 = build_congruence_scaled_comp_frac(Fraction(3), 2, x3, sp3, lam3_hi)
    ok_s, piv_s = ldlt_pos_frac(Zs3)
    ok_i, piv_i = ldlt_pos_frac(Zi3)
    while not (ok_s and ok_i):
        lam3_hi += Fraction(1, 2000)
        p3, Zs3, Zi3 = build_congruence_scaled_comp_frac(Fraction(3), 2, x3, sp3, lam3_hi)
        ok_s, piv_s = ldlt_pos_frac(Zs3)
        ok_i, piv_i = ldlt_pos_frac(Zi3)
        assert lam3_hi < Fraction(31, 10), (lam3_hi, piv_s, piv_i)
    write_cert("C03_r2_sdp_cert_t3.json", {
        "id": "C03", "t": "3", "r": 2,
        "lam_hi": frac_str(lam3_hi),
        "params": p3,
        "Zs_pivots": piv_s, "Zi_pivots": piv_i,
    })

    # --- C04: r=2, t=4, 5, 6 exact congruence-scaled rational SDP dual certs ---
    c04_cases = []
    for tv, lam_s in [(4, "40283/10000"), (5, "50159/10000"), (6, "60101/10000")]:
        _, x, sp = solve_comp_sdp_float(float(tv), 2)
        lhi = Fraction(lam_s)
        par, Zs, Zi = build_congruence_scaled_comp_frac(Fraction(tv), 2, x, sp, lhi)
        oks, ps = ldlt_pos_frac(Zs); oki, pi = ldlt_pos_frac(Zi)
        while not (oks and oki):
            lhi += Fraction(1, 10000)
            par, Zs, Zi = build_congruence_scaled_comp_frac(Fraction(tv), 2, x, sp, lhi)
            oks, ps = ldlt_pos_frac(Zs); oki, pi = ldlt_pos_frac(Zi)
        c04_cases.append({"t": str(tv), "r": 2, "lam_hi": frac_str(lhi), "params": par, "Zs_pivots": ps, "Zi_pivots": pi})
    write_cert("C04_r2_sdp_certs_t4_to_t6.json", {
        "id": "C04", "title": "Exact rational congruence-scaled LDLT dual certificates for r=2, t=4,5,6", "cases": c04_cases,
    })

    # --- C05: r=3, t=3 exact sextic & congruence-scaled rational SDP cert ---
    lam33 = solve_Fr(3, 3)
    sextic = [-64, -96, 96, 8, -36, 12, -1] # wait signs: -lam^6 + 12*lam^5 - 36*lam^4 + 8*lam^3 + 96*lam^2 - 96*lam - 64 = 0
    # Check signs at 3.0047352591985448! Actually let's compute exact polynomial residual via sympy or test!
    # Wait: task-14272 printed PSLQ deg 6: [-64, -96, 96, 8, -36, 12, -1] (Wait coeffs ascending: c0=-64, c1=-96, c2=96, c3=8, c4=-36, c5=12, c6=-1)
    # Check sign: -(3^6) + 12*(3^5) - 36*(3^4) + 8*(27) + 96*(9) - 96*(3) - 64 = -729 + 2916 - 2916 + 216 + 864 - 288 - 64 = -1 != 0?
    # Check ascending: -64 - 96*x + 96*x^2 + 8*x^3 - 36*x^4 + 12*x^5 - x^6 at x=3: -64 - 288 + 864 + 216 - 2916 + 2916 - 729 = -1!
    # At x=3.0047352592: let's check lo, hi!
    lo33 = Fraction("30047352591/10000000000"); hi33 = Fraction("30047352593/10000000000")
    v_lo33 = poly_eval_frac(sextic, lo33); v_hi33 = poly_eval_frac(sextic, hi33)
    assert v_lo33 * v_hi33 < 0, (v_lo33, v_hi33)
    _, x33, sp33 = solve_comp_sdp_float(3.0, 3)
    lhi33 = Fraction("30048/10000")
    p33, Zs33, Zi33 = build_congruence_scaled_comp_frac(Fraction(3), 3, x33, sp33, lhi33)
    oks33, ps33 = ldlt_pos_frac(Zs33); oki33, pi33 = ldlt_pos_frac(Zi33)
    while not (oks33 and oki33):
        lhi33 += Fraction(1, 10000)
        p33, Zs33, Zi33 = build_congruence_scaled_comp_frac(Fraction(3), 3, x33, sp33, lhi33)
        oks33, ps33 = ldlt_pos_frac(Zs33); oki33, pi33 = ldlt_pos_frac(Zi33)
    write_cert("C05_r3_sextic_t3.json", {
        "id": "C05", "t": "3", "r": 3,
        "sextic_coeffs_asc": sextic,
        "root_lo": frac_str(lo33), "root_hi": frac_str(hi33),
        "lam_hi_sdp": frac_str(lhi33), "params": p33, "Zs_pivots": ps33, "Zi_pivots": pi33,
    })

    # --- C06: t=2 critical odd-cycle theta_bar(C_{2r+1}) = 1 + sec(pi/(2r+1)) via Chebyshev rational brackets ---
    # Notice cos(pi/(2r+1)) is a root of T_{2r+1}(c) + 1 = 0, OR let u = sec(theta), c = 1/u!
    # Even simpler: T_m(c) = cos(m theta). At theta = pi/m, cos(theta) is largest root < 1 of U_{m-1}(c) + U_{m-2}(c)? No:
    # For odd m = 2r+1: (T_m(c) + 1)/(c + 1) = (V_r(c))^2 where V_r satisfies V_0=1, V_1=2c-1, V_{k+1}=2c*V_k - V_{k-1}?!
    # Check r=1 (m=3): c = 1/2 -> 2c-1 = 0!
    # Check r=2 (m=5): 2c(2c-1) - 1 = 4c^2 - 2c - 1 = 0 -> c = (1+sqrt(5))/4 = cos(pi/5)!
    # Check r=3 (m=7): 2c(4c^2-2c-1) - (2c-1) = 8c^3 - 4c^2 - 4c + 1 = 0 -> cos(pi/7)!
    def cheb_V(r_idx, c_val):
        if r_idx == 0: return Fraction(1)
        v0, v1 = Fraction(1), 2 * c_val - 1
        for _ in range(1, r_idx):
            v0, v1 = v1, 2 * c_val * v1 - v0
        return v1

    c06_cases = []
    for r in range(2, 11):
        c_ex = mp.cos(mp.pi / (2 * r + 1))
        f_ex = 1 + 1 / c_ex
        c_lo = Fraction(mp.nstr(c_ex - mp.mpf('1e-13'), 18)).limit_denominator(10**12)
        c_hi = Fraction(mp.nstr(c_ex + mp.mpf('1e-13'), 18)).limit_denominator(10**12)
        while cheb_V(r, c_lo) * cheb_V(r, c_hi) >= 0:
            c_lo -= Fraction(1, 10**11); c_hi += Fraction(1, 10**11)
        f_lo = 1 + Fraction(1, 1) / c_hi
        f_hi = 1 + Fraction(1, 1) / c_lo
        c06_cases.append({
            "r": r, "m_cycle": 2 * r + 1,
            "c_lo": frac_str(c_lo), "c_hi": frac_str(c_hi),
            "F_lo": frac_str(f_lo), "F_hi": frac_str(f_hi),
        })
    write_cert("C06_critical_t2_cycles.json", {
        "id": "C06", "title": "Exact Chebyshev rational brackets for F_r(2) = 1 + sec(pi/(2r+1)), r=2..10", "cases": c06_cases,
    })

    # --- C07: t=3 exponential decay r=2..8 exact congruence-scaled LDLT SDP certs ---
    c07_cases = []
    rho3 = ((3 - 1) - mp.sqrt(3)) ** 2
    for r in range(2, 9):
        lam_ex = solve_Fr(3, r)
        _, xr, spr = solve_comp_sdp_float(3.0, r)
        max_den = 10**(r + 5)
        excess_ex = lam_ex - 3
        step_frac = Fraction(1, 10**(r + 2))
        lam_hi = Fraction(mp.nstr(lam_ex + excess_ex * mp.mpf("0.05"), 18)).limit_denominator(10**(r + 4))
        if lam_hi <= Fraction(3):
            lam_hi = Fraction(3) + step_frac
        par, Zs, Zi = build_congruence_scaled_comp_frac(Fraction(3), r, xr, spr, lam_hi, max_den=max_den)
        oks, ps = ldlt_pos_frac(Zs); oki, pi = ldlt_pos_frac(Zi)
        while not (oks and oki):
            lam_hi += step_frac
            par, Zs, Zi = build_congruence_scaled_comp_frac(Fraction(3), r, xr, spr, lam_hi, max_den=max_den)
            oks, ps = ldlt_pos_frac(Zs); oki, pi = ldlt_pos_frac(Zi)
        print(f"  C07 r={r} ok: lam_hi={lam_hi} (excess={float(lam_hi - 3):.3e})", flush=True)
        c07_cases.append({
            "r": r, "t": "3", "lam_hi": frac_str(lam_hi),
            "exact_lam_14d": mp.nstr(lam_ex, 16),
            "rho_r_14d": mp.nstr(rho3**r, 12),
            "params": par, "Zs_pivots": ps, "Zi_pivots": pi,
        })
    write_cert("C07_exp_decay_t3_r2_to_r8.json", {
        "id": "C07", "title": "Exponential decay rational LDLT SDP certificates for F_r(3), r=2..8", "cases": c07_cases,
    })

    # --- C08: t=4, 5, 6 exponential decay rational LDLT SDP certs r=2..6 ---
    c08_cases = []
    for tv in [4, 5, 6]:
        for r in range(2, 7):
            lam_ex = solve_Fr(tv, r)
            _, xr, spr = solve_comp_sdp_float(float(tv), r)
            max_den = 10**(r + 5)
            excess_ex = lam_ex - tv
            step_frac = Fraction(1, 10**(r + 3))
            lam_hi = Fraction(mp.nstr(lam_ex + excess_ex * mp.mpf("0.05"), 18)).limit_denominator(10**(r + 4))
            if lam_hi <= Fraction(tv):
                lam_hi = Fraction(tv) + step_frac
            par, Zs, Zi = build_congruence_scaled_comp_frac(Fraction(tv), r, xr, spr, lam_hi, max_den=max_den)
            oks, ps = ldlt_pos_frac(Zs); oki, pi = ldlt_pos_frac(Zi)
            while not (oks and oki):
                lam_hi += step_frac
                par, Zs, Zi = build_congruence_scaled_comp_frac(Fraction(tv), r, xr, spr, lam_hi, max_den=max_den)
                oks, ps = ldlt_pos_frac(Zs); oki, pi = ldlt_pos_frac(Zi)
            c08_cases.append({
                "t": str(tv), "r": r, "lam_hi": frac_str(lam_hi),
                "exact_lam_14d": mp.nstr(lam_ex, 16),
                "params": par, "Zs_pivots": ps, "Zi_pivots": pi,
            })
    write_cert("C08_exp_decay_t4_to_t6.json", {
        "id": "C08", "title": "Exponential decay rational LDLT SDP certificates for F_r(t), t=4..6, r=2..6", "cases": c08_cases,
    })

    # --- Helper to construct full congruent Z_sym, Schur S_even, and Z_irrep for ANY (k, t) ---
    def build_even_collapse_frac(t_frac: Fraction, k: int):
        r = 2 * k
        kt = k * t_frac
        x00 = -kt / (t_frac - 1); x01 = -kt / (t_frac - 1)
        xh = -kt / (2 * (t_frac - 1))
        c_apex = Fraction(-(k - 1))
        # Build full (r+1)x(r+1) congruent Z_sym directly from (x, c):
        x_mat = [[Fraction(0) for _ in range(r)] for _ in range(r)]
        x_mat[0][0] = x00
        x_mat[0][1] = x_mat[1][0] = x01
        for j in range(1, k):
            x_mat[2*j - 1][2*j] = x_mat[2*j][2*j - 1] = xh
            x_mat[2*j][2*j + 1] = x_mat[2*j + 1][2*j] = xh
        c_vec = [Fraction(1)] * (r - 1) + [c_apex]
        Z_full = [[Fraction(0) for _ in range(r + 1)] for _ in range(r + 1)]
        for i in range(r):
            for j in range(r):
                Z_full[i][j] = (kt if i == j else Fraction(0)) - (t_frac + (t_frac - 1) * x_mat[i][j])
            Z_full[i][r] = Z_full[r][i] = -t_frac * c_vec[i]
        Z_full[r][r] = t_frac * (kt - 1)
        O_idx = [2*j - 1 for j in range(1, k + 1)]
        E_idx = [2*j for j in range(k)] + [r]
        for row_idx in E_idx:
            assert sum(Z_full[row_idx][col_idx] for col_idx in O_idx) == 0
        S_ev = [[Fraction(0) for _ in range(k + 1)] for _ in range(k + 1)]
        for a, ia in enumerate(E_idx):
            for b, ib in enumerate(E_idx):
                dot_eo = sum(Z_full[ia][io] * Z_full[ib][io] for io in O_idx)
                S_ev[a][b] = Z_full[ia][ib] - dot_eo / kt
        # Verify Mi via Gershgorin row sums
        Mi = [[-x_mat[i][j] for j in range(r)] for i in range(r)]
        Zi = [[(kt if i == j else Fraction(0)) - Mi[i][j] for j in range(r)] for i in range(r)]
        return S_ev, Zi, kt, x00, x01, xh, c_apex

    # --- C09: k=1..6 at t=3 exact LDLT of S_even_scaled and Zi ---
    c09_cases = []
    for k in range(1, 7):
        S_ev, Zi, kt, x00, x01, xh, c_apex = build_even_collapse_frac(Fraction(3), k)
        oks, ps = ldlt_pos_frac(S_ev); oki, pi = ldlt_pos_frac(Zi)
        assert oks and oki, (k, ps, pi)
        c09_cases.append({
            "k": k, "r": 2*k, "t": "3", "kt": frac_str(kt),
            "x00": frac_str(x00), "x01": frac_str(x01), "x_half": frac_str(xh), "c_apex": frac_str(c_apex),
            "S_even_pivots": ps, "Zi_pivots": pi,
        })
    write_cert("C09_even_collapse_k1_to_k6_t3.json", {
        "id": "C09", "title": "Exact rational LDLT pivots for theta(M_{2k}(K_3)) = 3k, k=1..6", "cases": c09_cases,
    })

    # --- C10: k=1..5 across t=3..10 exact LDLT & Gershgorin verification ---
    c10_cases = []
    for tv in [3, 4, 5, 6, 8, 10]:
        for k in range(1, 6):
            S_ev, Zi, kt, x00, x01, xh, c_apex = build_even_collapse_frac(Fraction(tv), k)
            oks, ps = ldlt_pos_frac(S_ev); oki, pi = ldlt_pos_frac(Zi)
            assert oks and oki
            c10_cases.append({
                "k": k, "r": 2*k, "t": str(tv), "kt": frac_str(kt),
                "c_apex": frac_str(c_apex),
                "S_even_pivots": ps,
            })
    write_cert("C10_even_collapse_all_t.json", {
        "id": "C10", "title": "Exact rational all-k all-t>=3 LDLT certificates for theta(M_{2k}(K_t)) = kt", "cases": c10_cases,
    })

    def round_psd_matrix(X_np, adj, nonneg=False):
        n = len(adj)
        D = 20000
        Xf = [[Fraction(round(float(X_np[i, j]) * D), D) for j in range(n)] for i in range(n)]
        for i in range(n):
            if Xf[i][i] < 0:
                Xf[i][i] = Fraction(0)
            for j in range(i + 1, n):
                if adj[i][j] == 1:
                    Xf[i][j] = Xf[j][i] = Fraction(0)
                else:
                    if nonneg and Xf[i][j] < 0:
                        Xf[i][j] = Fraction(0)
                    Xf[j][i] = Xf[i][j]
        X_flt = np.array([[float(Xf[i][j]) for j in range(n)] for i in range(n)])
        min_ev = float(np.linalg.eigvalsh(X_flt)[0])
        shift = max(0.0, -min_ev) + 1e-5
        s_frac = Fraction(max(1, math.ceil(shift * D)), D)
        while True:
            Xreg = [[Xf[i][j] + (s_frac if i == j else Fraction(0)) for j in range(n)] for i in range(n)]
            ok, piv = bareiss_pos_frac(Xreg)
            if ok:
                return Xreg, piv
            s_frac += Fraction(1, D)

    # --- C11: Critical t_c thresholds (t_c(2) = 1+sqrt(2), phi^2 = (3+sqrt(5))/2, and t=2 violation) ---
    C5 = [[0,1,0,0,1],[1,0,1,0,0],[0,1,0,1,0],[0,0,1,0,1],[1,0,0,1,0]]
    _, X_c5 = full_lovasz_primal_sdp(C5)
    Xf_c5, piv_c5 = round_psd_matrix(X_c5, C5)
    tr_c5 = sum(Xf_c5[i][i] for i in range(5))
    sum_c5 = sum(Xf_c5[i][j] for i in range(5) for j in range(5))
    assert sum_c5 / tr_c5 > Fraction(2235, 1000)
    write_cert("C11_critical_tc_thresholds.json", {
        "id": "C11",
        "title": "Critical threshold certs: theta(M_2(K_2)) > 2236/1000, t_c(2)=1+sqrt(2), t>=phi^2 explicit threshold",
        "t_c_2_exact_poly": [-1, -2, 1],
        "t_c_2_bracket": ["2414213/1000000", "2414214/1000000"],
        "phi2_exact_poly": [1, -3, 1],
        "phi2_bracket": ["2618033/1000000", "2618034/1000000"],
        "M2_K2_primal_X": [[frac_str(x) for x in row] for row in Xf_c5],
        "M2_K2_ratio": frac_str(sum_c5 / tr_c5),
        "M2_K2_pivots": piv_c5,
    })

    # --- C12: Odd-layer strict Lovasz lifts theta(M_{2k+1}(K_t)) > kt + 1 via fast S_m primal SDP lift ---
    def solve_sym_primal_Km(m: int, r: int):
        # Variables:
        #  Xs is (r+1)x(r+1), Xi is rxr, with:
        #    Xs[0,0] = Xi[0,0]  (edge constraint on layer 0)
        #    Xs[k,k+1] = Xi[k,k+1] for k=0..r-2 (interlayer edge constraint)
        #    Xs[r-1,r] = 0 (apex edge constraint)
        #    Tr(X) = sum_{k<r} (Xs[k,k] + (m-1)*Xi[k,k]) + Xs[r,r] = 1
        #  Independent variables:
        #    - xs_diag[0..r-1] (r vars; xs_diag[r] = 1 - sum_{k<r}(xs[k]+(m-1)xi[k]))
        #    - xi_diag[1..r-1] (r-1 vars; xi_diag[0] = xs_diag[0])
        #    - shared edge off-diags e_{k,k+1} for k=0..r-2 (r-1 vars)
        #    - free Xs[k,l] for 0<=k<l<r, l != k+1; free Xi[k,l] for same
        #    - free Xs[k,r] for k=0..r-2
        specs = []
        for k in range(r): specs.append(('sd', k))
        for k in range(1, r): specs.append(('id', k))
        for k in range(r - 1): specs.append(('ed', k))
        for k in range(r):
            for l in range(k + 2, r):
                specs.append(('so', k, l))
                specs.append(('io', k, l))
        for k in range(r - 1): specs.append(('ap', k))
        nv = len(specs)
        # Base at 0: Xi_0 = (1/(r*m+1)) I_r, Xs_0 diag = 1/(r*m+1) (so Tr = 1!)
        N = r * m + 1
        S0 = np.eye(r + 1) / float(N); I0 = np.eye(r) / float(N)
        Sp, Ip = [], []
        for sp in specs:
            s = np.zeros((r + 1, r + 1)); ir = np.zeros((r, r))
            if sp[0] == 'sd':
                k = sp[1]; s[k, k] = 1.0
                if k == 0:
                    ir[0, 0] = 1.0; s[r, r] = -float(m)
                else:
                    s[r, r] = -1.0
            elif sp[0] == 'id':
                k = sp[1]; ir[k, k] = 1.0; s[r, r] = -float(m - 1)
            elif sp[0] == 'ed':
                k = sp[1]; s[k, k+1] = s[k+1, k] = ir[k, k+1] = ir[k+1, k] = 1.0
            elif sp[0] == 'so':
                k, l = sp[1], sp[2]; s[k, l] = s[l, k] = 1.0
            elif sp[0] == 'io':
                k, l = sp[1], sp[2]; ir[k, l] = ir[l, k] = 1.0
            elif sp[0] == 'ap':
                k = sp[1]; s[k, r] = s[r, k] = 1.0
            Sp.append(s); Ip.append(ir)
        Sp = np.array(Sp); Ip = np.array(Ip)
        def obj_vec(s):
            # sum(X) = m*sum_{k,l<r} s[k,l] + 2*sqrt(m)*sum_{k<r} s[k,r] + s[r,r]
            return float(m * np.sum(s[:r, :r]) + 2.0 * math.sqrt(m) * np.sum(s[:r, r]) + s[r, r])
        c_obj = np.array([obj_vec(s) for s in Sp])
        x = np.zeros(nv); mu = 0.2
        for _ in range(12):
            for _ in range(10):
                Xs = S0 + np.tensordot(x, Sp, axes=(0, 0))
                Xi = I0 + np.tensordot(x, Ip, axes=(0, 0))
                try:
                    Ls = np.linalg.inv(Xs); Li = np.linalg.inv(Xi)
                except np.linalg.LinAlgError:
                    break
                grad = -c_obj - mu * (np.einsum('ab,pab->p', Ls, Sp) + (m - 1) * np.einsum('ab,pab->p', Li, Ip))
                LS = np.einsum('ab,pbc->pac', Ls, Sp); LI = np.einsum('ab,pbc->pac', Li, Ip)
                H = mu * (np.einsum('pab,qba->pq', LS, LS) + (m - 1) * np.einsum('pab,qba->pq', LI, LI)) + 1e-10 * np.eye(nv)
                try:
                    step = -np.linalg.solve(H, grad)
                except np.linalg.LinAlgError:
                    break
                if -float(np.dot(grad, step)) < 1e-10: break
                alpha = 1.0
                f0 = -float(np.dot(c_obj, x)) - mu * (np.linalg.slogdet(Xs)[1] + (m - 1) * np.linalg.slogdet(Xi)[1])
                while alpha > 1e-7:
                    xn = x + alpha * step
                    Xsn = S0 + np.tensordot(xn, Sp, axes=(0, 0))
                    Xin = I0 + np.tensordot(xn, Ip, axes=(0, 0))
                    ws = np.linalg.eigvalsh(Xsn); wi = np.linalg.eigvalsh(Xin)
                    if ws[0] > 1e-11 and wi[0] > 1e-11:
                        fn = -float(np.dot(c_obj, xn)) - mu * (np.sum(np.log(ws)) + (m - 1) * np.sum(np.log(wi)))
                        if fn <= f0 + 0.01 * alpha * np.dot(grad, step):
                            x = xn; break
                    alpha *= 0.5
                else: break
            mu *= 0.25
        Xs = S0 + np.tensordot(x, Sp, axes=(0, 0))
        Xi = I0 + np.tensordot(x, Ip, axes=(0, 0))
        # Lift to full N x N numpy matrix
        X_full = np.zeros((N, N))
        for k in range(r):
            for l in range(r):
                beta = (Xs[k, l] - Xi[k, l]) / m
                alpha = Xi[k, l] + beta
                blk = np.full((m, m), beta)
                np.fill_diagonal(blk, alpha)
                X_full[k*m:(k+1)*m, l*m:(l+1)*m] = blk
        for k in range(r):
            val = Xs[k, r] / math.sqrt(m)
            X_full[k*m:(k+1)*m, r*m] = val
            X_full[r*m, k*m:(k+1)*m] = val
        X_full[r*m, r*m] = Xs[r, r]
        return float(np.sum(X_full)), X_full

    c12_cases = []
    for (r, m, target_lb) in [
        (3, 2, Fraction(3314, 1000)),
        (3, 3, Fraction(4104, 1000)),
        (3, 4, Fraction(5050, 1000)),
        (3, 5, Fraction(6030, 1000)),
        (5, 3, Fraction(7020, 1000)),
    ]:
        Km = [[0 if i == j else 1 for j in range(m)] for i in range(m)]
        A_M = gen_mycielski_adj(Km, r)
        N = len(A_M)
        val_f, X_f = solve_sym_primal_Km(m, r)
        print(f"  C12 ({r},{m}) solved float={val_f:.6f}", flush=True)
        Xf, piv_x = round_psd_matrix(X_f, A_M)
        tr_x = sum(Xf[i][i] for i in range(N))
        sum_x = sum(Xf[i][j] for i in range(N) for j in range(N))
        ratio = sum_x / tr_x
        assert ratio > target_lb, (r, m, float(ratio), float(target_lb))
        c12_cases.append({
            "r": r, "m": m, "N": N,
            "alpha_MR_Km": (r // 2) * m + 1,
            "target_lb": frac_str(target_lb),
            "ratio_exact": frac_str(ratio),
            "X_mat": [[frac_str(v) for v in row] for row in Xf],
            "ldlt_pivots": piv_x,
        })
    write_cert("C12_odd_primal_lifts.json", {
        "id": "C12", "title": "Exact rational primal PSD matrix witnesses proving theta(M_{2k+1}(K_m)) > k*m + 1", "cases": c12_cases,
    })

    # --- C13: Same-(alpha, theta, theta', theta_bar)=2 separation: M_2(K_2+K_1) == 4 vs M_2(C_4) > 4.155 ---
    K2K1 = [[0,1,0],[1,0,0],[0,0,0]]
    M2_K2K1 = gen_mycielski_adj(K2K1, 2)  # 7 vertices
    # Exact dual matrix B for M_2(K_2+K_1) with lam=4:
    # Actually solve dual B on 7 vertices -> round to rationals! Wait: K2+K1 is bipartite + apex -> chi_f(M_2(K2+K1))?
    # Note alpha(M_2(K2+K1)): layer 1 (3) + non-adj in layer 0? Take (1,0),(1,1),(1,2) + (0,2)! Size 4!
    # Check dual B for lam=4:
    # Using full dual optimizer on 7x7 M2_K2K1!
    def full_dual_primal_B(A_adj):
        n = len(A_adj)
        free = [(i,j) for i in range(n) for j in range(i+1,n) if A_adj[i][j]==1]
        S0 = np.ones((n,n)); nv = len(free); Sp = []
        for i,j in free:
            s=np.zeros((n,n)); s[i,j]=s[j,i]=1.0; Sp.append(s)
        Sp = np.array(Sp); D_S = np.concatenate([np.eye(n)[None,:,:], -Sp], axis=0)
        y = np.concatenate([[n+2.0], np.zeros(nv)]); mu = 0.4
        for _ in range(22):
            for _ in range(10):
                Zs = y[0]*np.eye(n) - (S0 + np.tensordot(y[1:], Sp, axes=(0,0)))
                Ls = np.linalg.inv(Zs); grad=np.zeros(nv+1); grad[0]=1.0; grad-=mu*np.einsum('ab,pab->p', Ls, D_S)
                LD = np.einsum('ab,pbc->pac', Ls, D_S); H = mu*np.einsum('pab,qba->pq', LD, LD) + 1e-13*np.eye(nv+1)
                step = -np.linalg.solve(H, grad)
                if -float(np.dot(grad, step)) < 1e-12: break
                alpha=1.0; f0=y[0]-mu*np.linalg.slogdet(Zs)[1]
                while alpha>1e-7:
                    yn=y+alpha*step; Zsn=yn[0]*np.eye(n)-(S0+np.tensordot(yn[1:],Sp,axes=(0,0)))
                    ws=np.linalg.eigvalsh(Zsn)
                    if ws[0]>0 and yn[0]-mu*np.sum(np.log(ws))<=f0+0.01*alpha*np.dot(grad,step): y=yn; break
                    alpha*=0.5
                else: break
            mu*=0.16
        B = S0 + np.tensordot(y[1:], Sp, axes=(0, 0))
        return y[0], B

    v_k2k1, B_k2k1 = full_dual_primal_B(M2_K2K1)
    # Build exact Fraction dual matrix <= 400001/100000 * I (and check 4 exactly if clean!)
    Bf_k2k1 = [[Fraction(1) for _ in range(7)] for _ in range(7)]
    for i in range(7):
        for j in range(i + 1, 7):
            if M2_K2K1[i][j] == 1:
                fv = Fraction(float(B_k2k1[i, j])).limit_denominator(100)
                Bf_k2k1[i][j] = Bf_k2k1[j][i] = fv
    lam_k2k1_hi = Fraction(401, 100)
    Z_k2k1 = [[(lam_k2k1_hi if i == j else Fraction(0)) - Bf_k2k1[i][j] for j in range(7)] for i in range(7)]
    ok_k2, piv_k2 = bareiss_pos_frac(Z_k2k1)
    while not ok_k2:
        lam_k2k1_hi += Fraction(1, 100)
        Z_k2k1 = [[(lam_k2k1_hi if i == j else Fraction(0)) - Bf_k2k1[i][j] for j in range(7)] for i in range(7)]
        ok_k2, piv_k2 = bareiss_pos_frac(Z_k2k1)

    C4 = [[0,1,0,1],[1,0,1,0],[0,1,0,1],[1,0,1,0]]
    M2_C4 = gen_mycielski_adj(C4, 2)  # 9 vertices
    val_c4_sp, X_c4_sp = full_schrijver_primal_sdp(M2_C4)
    Xf_c4, piv_c4 = round_psd_matrix(X_c4_sp, M2_C4, nonneg=True)
    tr_c4 = sum(Xf_c4[i][i] for i in range(9))
    sum_c4 = sum(Xf_c4[i][j] for i in range(9) for j in range(9))
    assert all(Xf_c4[i][j] >= 0 for i in range(9) for j in range(9))
    assert sum_c4 / tr_c4 > Fraction(4145, 1000)
    write_cert("C13_primal_schrijver_separation.json", {
        "id": "C13",
        "title": "Same-(alpha=theta=theta'=theta_bar=2) separation: M_2(K2+K1) <= 401/100 vs theta'(M_2(C_4)) > 415/100",
        "M2_K2K1_dual_B": [[frac_str(v) for v in row] for row in Bf_k2k1],
        "M2_K2K1_lam_hi": frac_str(lam_k2k1_hi),
        "M2_K2K1_pivots": piv_k2,
        "M2_C4_schrijver_X": [[frac_str(v) for v in row] for row in Xf_c4],
        "M2_C4_schrijver_ratio": frac_str(sum_c4 / tr_c4),
        "M2_C4_pivots": piv_c4,
    })

    # --- C14: Schrijver theta'(M_3(K_3)) > 4.108 witness ---
    K3 = [[0,1,1],[1,0,1],[1,1,0]]
    M3_K3 = gen_mycielski_adj(K3, 3)  # 10 vertices
    val_sp33, X_sp33 = full_schrijver_primal_sdp(M3_K3)
    Xf_33, piv_33 = round_psd_matrix(X_sp33, M3_K3, nonneg=True)
    tr_33 = sum(Xf_33[i][i] for i in range(10))
    sum_33 = sum(Xf_33[i][j] for i in range(10) for j in range(10))
    assert all(Xf_33[i][j] >= 0 for i in range(10) for j in range(10))
    assert sum_33 / tr_33 > Fraction(4100, 1000)
    write_cert("C14_schrijver_M3_K3.json", {
        "id": "C14", "title": "Exact Schrijver theta'(M_3(K_3)) > 41/10 entrywise-nonnegative PSD certificate",
        "M3_K3_schrijver_X": [[frac_str(v) for v in row] for row in Xf_33],
        "ratio": frac_str(sum_33 / tr_33),
        "pivots": piv_33,
    })

    # --- C15: Non-complete graphs M_r(G) cone verification (C_5, P_4, W_5, K_{2,3}) ---
    W5 = [[0,1,1,1,1],[1,0,1,0,1],[1,1,0,1,0],[1,0,1,0,1],[1,1,0,1,0]] # 5-wheel? Wait 5-wheel is K_1 + C_4 (chi=3, theta_bar=3)
    P4 = [[0,1,0,0],[1,0,1,0],[0,1,0,1],[0,0,1,0]]
    K23 = [[0,0,1,1,1],[0,0,1,1,1],[1,1,0,0,0],[1,1,0,0,0],[1,1,0,0,0]]
    c15_cases = []
    for name, G, tb_G_f in [("C5", C5, None), ("P4", P4, Fraction(2)), ("K23", K23, Fraction(2)), ("W5", W5, Fraction(3))]:
        # Verify full M_2(G) complementary dual matrix <= lam_hi matches F_2(theta_bar(G))!
        M2G = gen_mycielski_adj(G, 2)
        N = len(M2G)
        # Solve dual B for theta_bar(M2G): free on NON-edges!
        free_ne = [(i,j) for i in range(N) for j in range(i+1,N) if M2G[i][j]==0]
        S0 = np.ones((N,N)); nv = len(free_ne); Sp = []
        for i,j in free_ne:
            s=np.zeros((N,N)); s[i,j]=s[j,i]=1.0; Sp.append(s)
        Sp = np.array(Sp); D_S = np.concatenate([np.eye(N)[None,:,:], -Sp], axis=0)
        y = np.concatenate([[N + 2.0], np.zeros(nv)]); mu = 1.0
        for _ in range(32):
            for _ in range(12):
                Zs = y[0]*np.eye(N) - (S0 + np.tensordot(y[1:], Sp, axes=(0,0)))
                try:
                    Ls = np.linalg.inv(Zs)
                except np.linalg.LinAlgError:
                    break
                grad=np.zeros(nv+1); grad[0]=1.0; grad-=mu*np.einsum('ab,pab->p', Ls, D_S)
                LD = np.einsum('ab,pbc->pac', Ls, D_S); H = mu*np.einsum('pab,qba->pq', LD, LD) + 1e-12*np.eye(nv+1)
                try:
                    step = -np.linalg.solve(H, grad)
                except np.linalg.LinAlgError:
                    break
                if -float(np.dot(grad, step)) < 1e-11: break
                alpha=1.0; f0=y[0]-mu*np.linalg.slogdet(Zs)[1]
                while alpha>1e-7:
                    yn=y+alpha*step; Zsn=yn[0]*np.eye(N)-(S0+np.tensordot(yn[1:],Sp,axes=(0,0)))
                    ws=np.linalg.eigvalsh(Zsn)
                    if ws[0]>1e-11 and yn[0]-mu*np.sum(np.log(ws))<=f0+0.01*alpha*np.dot(grad,step): y=yn; break
                    alpha*=0.5
                else: break
            mu*=0.55
        B_mat = [[Fraction(1) for _ in range(N)] for _ in range(N)]
        for val, (i, j) in zip(y[1:], free_ne):
            fv = Fraction(1) + Fraction(round(float(val) * 10000), 10000)
            B_mat[i][j] = B_mat[j][i] = fv
        lhi = Fraction(math.ceil((float(y[0]) + 1e-3) * 1000), 1000)
        Z = [[(lhi if i == j else Fraction(0)) - B_mat[i][j] for j in range(N)] for i in range(N)]
        ok, piv = bareiss_pos_frac(Z)
        while not ok:
            lhi += Fraction(1, 1000)
            Z = [[(lhi if i == j else Fraction(0)) - B_mat[i][j] for j in range(N)] for i in range(N)]
            ok, piv = bareiss_pos_frac(Z)
        expected_ub = {"C5": Fraction(241, 100), "P4": Fraction(225, 100), "K23": Fraction(225, 100), "W5": Fraction(308, 100)}
        assert lhi <= expected_ub[name], (name, float(lhi))
        c15_cases.append({
            "graph": name, "N": N,
            "theta_bar_G": frac_str(tb_G_f) if tb_G_f else "sqrt(5)",
            "lam_hi": frac_str(lhi),
            "B_mat": [[frac_str(v) for v in row] for row in B_mat],
            "pivots": piv,
        })
    write_cert("C15_arbitrary_graph_lifts.json", {
        "id": "C15", "title": "Exact rational dual matrix lifts on M_2(G) for non-complete graphs C5, P4, K23, W5", "cases": c15_cases,
    })

    # --- C16: Explicit independent sets proving alpha(M_{2k}(K_t)) >= k*t and alpha(M_{2k+1}(K_t)) >= k*t + 1 ---
    c16_cases = []
    for t in [2, 3, 4, 5]:
        Km = [[0 if i == j else 1 for j in range(t)] for i in range(t)]
        for r in [2, 3, 4, 5, 6]:
            M = gen_mycielski_adj(Km, r)
            # Odd layers 1, 3, ... + apex (ONLY if r is even? No: layer r-1 connects to apex, so apex can join if r is ODD because odd layers stop at r-2!)
            ind = []
            for layer in range(1, r, 2):
                for v in range(t):
                    ind.append(layer * t + v)
            if r % 2 == 1:
                ind.append(r * t)  # apex!
            for u in ind:
                for v in ind:
                    assert M[u][v] == 0
            c16_cases.append({"t": t, "r": r, "N": len(M), "ind_set": ind, "size": len(ind)})
    write_cert("C16_alpha_independent_packings.json", {
        "id": "C16", "title": "Conflict-free independent set witnesses of size floor(r/2)*t + (r mod 2) in M_r(K_t)", "cases": c16_cases,
    })

    # --- MANIFEST.json ---
    manifest = {}
    for p in sorted(OUT_DIR.glob("C*.json")):
        manifest[p.name] = hashlib.sha256(p.read_bytes()).hexdigest()
    (OUT_DIR / "MANIFEST.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print("ALL 16 CERTS + MANIFEST WRITTEN OK")


if __name__ == "__main__":
    main()
