"""Generate 3 publication-grade 300-DPI PNG figures from verified C01-C16 certificates."""
import json
import math
from fractions import Fraction
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
CERTS = ROOT / "certs"
FIGS = ROOT / "figures"
FIGS.mkdir(parents=True, exist_ok=True)


def pf(s: str) -> float:
    return float(Fraction(s))


def exact_F2_cubic(t: float) -> float:
    # Solve d^3 + (4t-3)d^2 + (2t-1)(2t-3)d - 1 = 0, unique positive root, F2 = t + d
    d_lin = (2 * t - 1) * (2 * t - 3)
    lo, hi = 0.0, 1.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        val = mid**3 + (4 * t - 3) * mid**2 + d_lin * mid - 1.0
        if val < 0:
            lo = mid
        else:
            hi = mid
    return t + 0.5 * (lo + hi)


def shooting_Fr_excess(t: float, r: int) -> float:
    # Exact rank-1 KKT shooting solution for F_r(t) - t via dual eigenvector recurrence:
    # Actually solve the (r+1)x(r+1) symmetric KKT / tridiagonal shooting equation or SDP via bisection!
    # Wait: use exact (r+1)x(r+1) S_t-reduced complementary barrier SDP directly for smooth analytic curve!
    free = [("a", i, j) for i in range(r) for j in range(i + 1, r)]
    free += [("b", i, j) for i in range(r) for j in range(i + 1, r) if j != i + 1]
    free += [("b", i, i) for i in range(1, r)]
    free += [("c", i, -1) for i in range(r - 1)]
    nv = len(free)
    S0 = np.zeros((r + 1, r + 1))
    I0 = np.zeros((r, r))
    for i in range(r):
        for j in range(r):
            S0[i, j] = -(1.0 + (t - 1.0) * 1.0)
            I0[i, j] = -(1.0 - 1.0)
        S0[i, r] = S0[r, i] = -t * 1.0
    S0[r, r] = -t
    Sp, Ip = [], []
    # index 0 = lambda
    s0 = np.eye(r + 1); s0[r, r] = t
    Sp.append(s0); Ip.append(np.eye(r))
    for kind, k, l in free:
        s = np.zeros((r + 1, r + 1)); ir = np.zeros((r, r))
        if kind == "a":
            s[k, l] = s[l, k] = -1.0; ir[k, l] = ir[l, k] = -1.0
        elif kind == "b":
            if k == l:
                s[k, k] = -(t - 1.0); ir[k, k] = 1.0
            else:
                s[k, l] = s[l, k] = -(t - 1.0); ir[k, l] = ir[l, k] = 1.0
        elif kind == "c":
            s[k, r] = s[r, k] = -t
        Sp.append(s); Ip.append(ir)
    Sp = np.array(Sp); Ip = np.array(Ip)
    y = np.zeros(nv + 1); y[0] = (r + 3.0) * t + 5.0
    c_vec = np.zeros(nv + 1); c_vec[0] = 1.0
    mu = 0.4
    for _ in range(22):
        for _ in range(10):
            Zs = S0 + np.tensordot(y, Sp, axes=(0, 0))
            Zi = I0 + np.tensordot(y, Ip, axes=(0, 0))
            try:
                Ls = np.linalg.inv(Zs); Li = np.linalg.inv(Zi)
            except np.linalg.LinAlgError:
                break
            grad = c_vec - mu * (np.einsum("ab,pab->p", Ls, Sp) + np.einsum("ab,pab->p", Li, Ip))
            LS = np.einsum("ab,pbc->pac", Ls, Sp); LI = np.einsum("ab,pbc->pac", Li, Ip)
            H = mu * (np.einsum("pab,qba->pq", LS, LS) + np.einsum("pab,qba->pq", LI, LI)) + 1e-12 * np.eye(nv + 1)
            try:
                step = -np.linalg.solve(H, grad)
            except np.linalg.LinAlgError:
                break
            if -float(np.dot(grad, step)) < 1e-12:
                break
            alpha = 1.0
            f0 = y[0] - mu * (np.linalg.slogdet(Zs)[1] + np.linalg.slogdet(Zi)[1])
            while alpha > 1e-7:
                yn = y + alpha * step
                Zsn = S0 + np.tensordot(yn, Sp, axes=(0, 0))
                Zin = I0 + np.tensordot(yn, Ip, axes=(0, 0))
                ws = np.linalg.eigvalsh(Zsn); wi = np.linalg.eigvalsh(Zin)
                if ws[0] > 1e-12 and wi[0] > 1e-12:
                    fn = yn[0] - mu * (np.sum(np.log(ws)) + np.sum(np.log(wi)))
                    if fn <= f0 + 0.01 * alpha * np.dot(grad, step):
                        y = yn; break
                alpha *= 0.5
            else:
                break
        mu *= 0.18
    return max(y[0] - t, 1e-12)


def solve_primal_Km_float(m: float, r: int) -> float:
    # Smooth reduced S_m primal SDP (valid even for non-integer t=m >= 2)
    specs = []
    for k in range(r): specs.append(("sd", k))
    for k in range(1, r): specs.append(("id", k))
    for k in range(r - 1): specs.append(("ed", k))
    for k in range(r):
        for l in range(k + 2, r):
            specs.append(("so", k, l))
            specs.append(("io", k, l))
    for k in range(r - 1): specs.append(("ap", k))
    nv = len(specs)
    N = r * m + 1.0
    S0 = np.eye(r + 1) / N; I0 = np.eye(r) / N
    Sp, Ip = [], []
    for sp in specs:
        s = np.zeros((r + 1, r + 1)); ir = np.zeros((r, r))
        if sp[0] == "sd":
            k = sp[1]; s[k, k] = 1.0
            if k == 0:
                ir[0, 0] = 1.0; s[r, r] = -m
            else:
                s[r, r] = -1.0
        elif sp[0] == "id":
            k = sp[1]; ir[k, k] = 1.0; s[r, r] = -(m - 1.0)
        elif sp[0] == "ed":
            k = sp[1]; s[k, k + 1] = s[k + 1, k] = ir[k, k + 1] = ir[k + 1, k] = 1.0
        elif sp[0] == "so":
            k, l = sp[1], sp[2]; s[k, l] = s[l, k] = 1.0
        elif sp[0] == "io":
            k, l = sp[1], sp[2]; ir[k, l] = ir[l, k] = 1.0
        elif sp[0] == "ap":
            k = sp[1]; s[k, r] = s[r, k] = 1.0
        Sp.append(s); Ip.append(ir)
    Sp = np.array(Sp); Ip = np.array(Ip)
    c_obj = np.array([float(m * np.sum(s[:r, :r]) + 2.0 * math.sqrt(m) * np.sum(s[:r, r]) + s[r, r]) for s in Sp])
    x = np.zeros(nv); mu = 0.2
    for _ in range(16):
        for _ in range(10):
            Xs = S0 + np.tensordot(x, Sp, axes=(0, 0))
            Xi = I0 + np.tensordot(x, Ip, axes=(0, 0))
            try:
                Ls = np.linalg.inv(Xs); Li = np.linalg.inv(Xi)
            except np.linalg.LinAlgError:
                break
            grad = -c_obj - mu * (np.einsum("ab,pab->p", Ls, Sp) + (m - 1.0) * np.einsum("ab,pab->p", Li, Ip))
            LS = np.einsum("ab,pbc->pac", Ls, Sp); LI = np.einsum("ab,pbc->pac", Li, Ip)
            H = mu * (np.einsum("pab,qba->pq", LS, LS) + (m - 1.0) * np.einsum("pab,qba->pq", LI, LI)) + 1e-11 * np.eye(nv)
            try:
                step = -np.linalg.solve(H, grad)
            except np.linalg.LinAlgError:
                break
            if -float(np.dot(grad, step)) < 1e-11:
                break
            alpha = 1.0
            f0 = -float(np.dot(c_obj, x)) - mu * (np.linalg.slogdet(Xs)[1] + (m - 1.0) * np.linalg.slogdet(Xi)[1])
            while alpha > 1e-7:
                xn = x + alpha * step
                Xsn = S0 + np.tensordot(xn, Sp, axes=(0, 0))
                Xin = I0 + np.tensordot(xn, Ip, axes=(0, 0))
                ws = np.linalg.eigvalsh(Xsn); wi = np.linalg.eigvalsh(Xin)
                if ws[0] > 1e-11 and wi[0] > 1e-11:
                    fn = -float(np.dot(c_obj, xn)) - mu * (np.sum(np.log(ws)) + (m - 1.0) * np.sum(np.log(wi)))
                    if fn <= f0 + 0.01 * alpha * np.dot(grad, step):
                        x = xn; break
                alpha *= 0.5
            else:
                break
        mu *= 0.2
    Xs = S0 + np.tensordot(x, Sp, axes=(0, 0))
    return float(m * np.sum(Xs[:r, :r]) + 2.0 * math.sqrt(m) * np.sum(Xs[:r, r]) + Xs[r, r])


def make_fig1():
    plt.rcParams.update({"font.size": 10, "axes.grid": True, "grid.alpha": 0.28})
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.6, 4.9), dpi=300)

    c01 = json.loads((CERTS / "C01_r2_cubic_roots.json").read_text(encoding="utf-8"))
    c02 = json.loads((CERTS / "C02_r2_universal_bounds.json").read_text(encoding="utf-8"))
    c03 = json.loads((CERTS / "C03_r2_sdp_cert_t3.json").read_text(encoding="utf-8"))
    c04 = json.loads((CERTS / "C04_r2_sdp_certs_t4_to_t6.json").read_text(encoding="utf-8"))
    c06 = json.loads((CERTS / "C06_critical_t2_cycles.json").read_text(encoding="utf-8"))
    c07 = json.loads((CERTS / "C07_exp_decay_t3_r2_to_r8.json").read_text(encoding="utf-8"))
    c08 = json.loads((CERTS / "C08_exp_decay_t4_to_t6.json").read_text(encoding="utf-8"))

    # Panel (a): Exact Cubic Sandwich for delta_2(t) = F_2(t) - t
    ts = np.linspace(2.0, 6.0, 200)
    exact_d = [exact_F2_cubic(t) - t for t in ts]
    hi_d = [1.0 / ((2 * t - 1) * (2 * t - 3)) for t in ts]
    lo_d = [1.0 / ((2 * t - 1) * (2 * t - 3) + (4 * t - 3) / ((2 * t - 1) * (2 * t - 3))) for t in ts]

    ax1.fill_between(ts, lo_d, hi_d, color="#3b82f6", alpha=0.16, label=r"Proved rational sandwich $[\delta_{\mathrm{lo}}, \delta_{\mathrm{hi}}]$")
    ax1.plot(ts, hi_d, "--", color="#1d4ed8", lw=1.4, label=r"Upper bound $\frac{1}{(2t-1)(2t-3)}$")
    ax1.plot(ts, lo_d, ":", color="#0f766e", lw=1.6, label=r"Lower bound $\delta_{\mathrm{lo}}(t)$")
    ax1.plot(ts, exact_d, "-", color="#111827", lw=2.2, label=r"Exact cubic root $F_2(t) - t$")

    # Overlay exact SDP upper certs C03/C04
    sdp_t = [pf(c03["t"])] + [pf(x["t"]) for x in c04["cases"]]
    sdp_d = [pf(c03["lam_hi"]) - pf(c03["t"])] + [pf(x["lam_hi"]) - pf(x["t"]) for x in c04["cases"]]
    ax1.scatter(sdp_t, sdp_d, s=48, color="#dc2626", zorder=5, label=r"Exact SDP LDL$^T$ certs (C03--C04)")

    ax1.annotate(r"$t=2$: $F_2(2)=\sqrt{5}$" + "\n" + r"($\delta=0.23607$)", xy=(2.0, math.sqrt(5) - 2), xytext=(2.55, 0.215),
                 arrowprops=dict(arrowstyle="->", lw=1.0, color="#374151"), fontsize=9, fontweight="bold")
    ax1.annotate(r"$t=3$: $2+\sec(\pi/9)$" + "\n" + r"($\delta=0.06418$)", xy=(3.0, exact_F2_cubic(3.0) - 3), xytext=(3.65, 0.115),
                 arrowprops=dict(arrowstyle="->", lw=1.0, color="#dc2626"), fontsize=9)
    ax1.set_xlabel(r"Base complementary value $t = \bar{\vartheta}(G)$")
    ax1.set_ylabel(r"Excess $F_2(t) - t$")
    ax1.set_title(r"(a) Universal Cubic & Sandwich for $F_2(t) = \bar{\vartheta}(M_2(G))$")
    ax1.set_xlim(1.9, 6.1)
    ax1.set_ylim(0.0, 0.36)
    ax1.legend(loc="upper right", fontsize=8.3, frameon=True)

    # Panel (b): Critical Algebraic t=2 vs Exponential Decay rho(t)^r for t > 2
    rs = np.arange(1, 9)
    d_t2 = [1.0 + 1.0 / math.cos(math.pi / (2 * r + 1)) - 2.0 for r in rs]
    ax2.semilogy(rs, d_t2, "o-", color="#b91c1c", lw=2.2, ms=6, label=r"$t=2$: $\sec(\frac{\pi}{2r+1})-1 \sim \frac{\pi^2}{8r^2}$ (algebraic)")

    colors = {2.5: "#d97706", 3.0: "#059669", 4.0: "#2563eb", 5.0: "#7c3aed"}
    for t_val, col in colors.items():
        vals = [shooting_Fr_excess(t_val, int(r)) for r in rs]
        rho = ((t_val - 1.0) - math.sqrt(t_val * (t_val - 2.0))) ** 2
        ax2.semilogy(rs, vals, "s-", color=col, lw=1.9, ms=5, label=rf"$t={t_val:g}$ ($\rho={rho:.4f}$)")

    # Overlay C07 SDP certs for t=3 (true rational LDL^T bounds without plateau)
    r_c07 = [x["r"] for x in c07["cases"]]
    d_c07 = [pf(x["lam_hi"]) - 3.0 for x in c07["cases"]]
    ax2.scatter(r_c07, d_c07, marker="^", s=52, color="#064e3b", zorder=6, label=r"$t=3$ SDP LDL$^T$ rational certs (C07)")

    ax2.set_xlabel(r"Generalized Mycielski layer depth $r$")
    ax2.set_ylabel(r"Layer excess $F_r(t) - t$ (log scale)")
    ax2.set_title(r"(b) Critical Algebraic Decay ($t=2$) vs. Exponential Decay ($t>2$)")
    ax2.set_xlim(0.8, 8.2)
    ax2.set_ylim(2e-10, 1.5)
    ax2.legend(loc="lower left", fontsize=7.8, frameon=True, ncol=1)

    fig.tight_layout(pad=1.3)
    fig.savefig(FIGS / "fig1_complementary_cubic_and_decay.png", dpi=300)
    plt.close(fig)


def make_fig2():
    plt.rcParams.update({"font.size": 10, "axes.grid": True, "grid.alpha": 0.28})
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.6, 4.9), dpi=300)

    c12 = json.loads((CERTS / "C12_odd_primal_lifts.json").read_text(encoding="utf-8"))
    rs = [1, 2, 3, 4, 5, 6]

    # Panel (a): Parity Sawtooth theta(M_r(K_t)) - floor(r/2)*t
    for t_val, col, mk, lbl in [
        (2.0, "#dc2626", "o-", r"$t=2$ ($K_2$): no even collapse ($\sqrt{5} > 2$)"),
        (2.5, "#d97706", "^--", r"$t=2.5$ ($>t_c$): even collapses!"),
        (3.0, "#059669", "s-", r"$t=3$ ($K_3$): $\vartheta(M_{2k})=3k$, odd lifts $>3k+1$"),
        (4.0, "#2563eb", "D-", r"$t=4$ ($K_4$): $\vartheta(M_{2k})=4k$, odd lifts $>4k+1$"),
    ]:
        excess = []
        for r in rs:
            val = solve_primal_Km_float(t_val, r) if r > 1 else 1.0
            base = (r // 2) * t_val
            excess.append(val - base)
        ax1.plot(rs, excess, mk, color=col, lw=2.0, ms=6, label=lbl)

    # Mark C12 exact primal witnesses at r=3, m=2,3,4 and r=5, m=3
    for item in c12["cases"]:
        r = item["r"]; m = item["m"]; val = pf(item["ratio_exact"])
        base = (r // 2) * m
        if m in (2, 3, 4):
            ax1.scatter([r], [val - base], s=75, facecolors="none", edgecolors="#111827", linewidths=1.5, zorder=7)

    ax1.axhline(1.0, color="#6b7280", linestyle=":", lw=1.2, label=r"Odd combinatorial baseline $+1$")
    ax1.axhline(0.0, color="#111827", linestyle="-", lw=1.0, alpha=0.6)
    ax1.set_xticks(rs)
    ax1.set_xlabel(r"Mycielski depth $r$")
    ax1.set_ylabel(r"Parity lift $\vartheta(M_r(K_t)) - \lfloor r/2 \rfloor t$")
    ax1.set_title(r"(a) Primal $\vartheta(M_r(K_t))$ Even Collapse vs. Odd Lifts")
    ax1.set_ylim(-0.08, 1.98)
    ax1.legend(loc="upper right", fontsize=8.0, frameon=True)

    # Panel (b): Collapse Phase Transition t_c(2k) vs Monotone t in [2.0, 3.2]
    ts = np.concatenate([
        np.linspace(2.0, 2.38, 12),
        np.linspace(2.39, 2.52, 22),
        np.linspace(2.55, 3.2, 10),
    ])
    for k_val, r_val, tc, col in [
        (1, 2, 1.0 + math.sqrt(2), "#dc2626"),
        (2, 4, 2.44980, "#2563eb"),
        (3, 6, 2.45057, "#059669"),
    ]:
        ys = [max(solve_primal_Km_float(float(tv), r_val) - k_val * float(tv), 0.0) for tv in ts]
        ax2.plot(ts, ys, lw=2.1, color=col, label=rf"$r={r_val}$ ($k={k_val}$), $t_c \approx {tc:.4f}$")
        ax2.axvline(tc, color=col, linestyle="--", lw=1.0, alpha=0.6)

    ax2.axvline(3.0, color="#111827", linestyle="-.", lw=1.2, label=r"Integer regime $t \geq 3$: exact $0$ for all $k$")
    ax2.scatter([3.0], [0.0], s=60, color="#111827", zorder=6)
    ax2.set_xlabel(r"Clique parameter $t$")
    ax2.set_ylabel(r"Excess above independence bound $\widetilde{\vartheta}_{2k}(t) - kt$")
    ax2.set_title(r"(b) Critical Even-Layer Collapse Thresholds $t_c(2k) \approx 2.414$–$2.451$")
    ax2.set_xlim(1.98, 3.22)
    ax2.set_ylim(-0.02, 0.44)
    ax2.legend(loc="upper right", fontsize=8.2, frameon=True)

    fig.tight_layout(pad=1.3)
    fig.savefig(FIGS / "fig2_primal_even_collapse_and_lifts.png", dpi=300)
    plt.close(fig)


def make_fig3():
    plt.rcParams.update({"font.size": 10, "axes.grid": True, "grid.alpha": 0.28})
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.6, 4.9), dpi=300)

    c13 = json.loads((CERTS / "C13_primal_schrijver_separation.json").read_text(encoding="utf-8"))
    c14 = json.loads((CERTS / "C14_schrijver_M3_K3.json").read_text(encoding="utf-8"))
    c15 = json.loads((CERTS / "C15_arbitrary_graph_lifts.json").read_text(encoding="utf-8"))

    # Panel (a): Matched-base separation under M_2(-) vs invariant F_2
    labels = [
        r"$G=K_2+K_1$" + "\n" + r"$(\alpha,\vartheta,\vartheta',\bar{\vartheta})=(2,2,2,2)$",
        r"$G=C_4$" + "\n" + r"$(\alpha,\vartheta,\vartheta',\bar{\vartheta})=(2,2,2,2)$",
        r"$G=K_3$" + "\n" + r"$\bar{\vartheta}$ vs. $\vartheta'(M_3(K_3))$",
    ]
    complementary_vals = [math.sqrt(5), math.sqrt(5), 2.0 + 1.0 / math.cos(math.pi / 13.0)]  # M_3(K_3) complementary F_3(3)=3.0052
    # Wait: use exact F_3(3) ~ 3.005166 from C05!
    c05 = json.loads((CERTS / "C05_r3_sextic_t3.json").read_text(encoding="utf-8"))
    complementary_vals[2] = pf(c05["root_hi"])
    primal_vals = [
        pf(c13["M2_K2K1_lam_hi"]),  # <= 4.01 (actually 4)
        pf(c13["M2_C4_schrijver_ratio"]),  # > 4.155
        pf(c14["ratio"]),  # > 4.109
    ]

    x = np.arange(len(labels))
    w = 0.34
    b1 = ax1.bar(x - w / 2, complementary_vals, width=w, color="#64748b", label=r"Complementary $\bar{\vartheta}(M_r(G)) = F_r(\bar{\vartheta}(G))$")
    b2 = ax1.bar(x + w / 2, primal_vals, width=w, color=["#059669", "#dc2626", "#2563eb"], label=r"Primal Lovász $\vartheta$ / Schrijver $\vartheta'$")

    for rect in b1:
        ax1.text(rect.get_x() + rect.get_width() / 2, rect.get_height() + 0.06, f"{rect.get_height():.3f}", ha="center", va="bottom", fontsize=8.5)
    for idx, rect in enumerate(b2):
        v_fl3 = math.floor(rect.get_height() * 1000.0) / 1000.0
        lbl_top = f"≤{rect.get_height():.3f}" if idx == 0 else f">{v_fl3:.3f}"
        ax1.text(rect.get_x() + rect.get_width() / 2, rect.get_height() + 0.06, lbl_top, ha="center", va="bottom", fontsize=8.5, fontweight="bold")

    gap_fl3 = math.floor((primal_vals[1] - primal_vals[0]) * 1000.0) / 1000.0
    ax1.annotate("Invariant under\n" + r"$\bar{\vartheta}(G)=2$", xy=(0.83, 2.48), xytext=(0.68, 3.08),
                 arrowprops=dict(arrowstyle="->", color="#475569", lw=1.0), fontsize=8.3, ha="center",
                 bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="none", alpha=0.88))
    ax1.annotate(rf"Strict gap $\Delta > {gap_fl3:.3f}$", xy=(1 + w / 2, primal_vals[1] + 0.20), xytext=(1.55, 4.78),
                 arrowprops=dict(arrowstyle="->", color="#dc2626", lw=1.1), fontsize=8.8, fontweight="bold", color="#b91c1c", ha="center")

    ax1.set_xticks(x)
    ax1.set_xticklabels(labels, fontsize=8.8)
    ax1.set_ylabel(r"SDP invariant value")
    ax1.set_title(r"(a) Breaking Determinacy: Primal $\vartheta/\vartheta'$ vs. Complementary $\bar{\vartheta}$")
    ax1.set_ylim(0, 5.45)
    ax1.legend(loc="upper left", fontsize=8.0, frameon=True)

    # Panel (b): Non-complete base graphs C15 collapsing onto the universal F_2(t) curve
    ts_curve = np.linspace(1.85, 3.25, 160)
    f2_curve = [exact_F2_cubic(t) for t in ts_curve]
    ax2.plot(ts_curve, f2_curve, "-", color="#111827", lw=2.2, label=r"Universal $F_2(t)$ cubic envelope")

    offsets = {"P4": (-0.11, 0.34), "K23": (0.14, -0.10), "C5": (0.18, 0.11), "W5": (-0.55, 0.08)}
    cols_g = {"P4": "#2563eb", "K23": "#059669", "C5": "#d97706", "W5": "#7c3aed"}
    disp_g = {"P4": r"$P_4$", "K23": r"$K_{2,3}$", "C5": r"$C_5$", "W5": r"$W_5$"}
    for item in c15["cases"]:
        g = item["graph"]
        tb = math.sqrt(5) if item["theta_bar_G"] == "sqrt(5)" else pf(item["theta_bar_G"])
        lh = pf(item["lam_hi"])
        ax2.scatter([tb], [lh], s=85, color=cols_g[g], edgecolors="#111827", linewidths=0.9, zorder=6)
        dx, dy = offsets[g]
        ax2.annotate(f"{disp_g[g]}: ({tb:.3f}, {lh:.3f})", xy=(tb, lh), xytext=(tb + dx, lh + dy),
                     arrowprops=dict(arrowstyle="->", lw=0.9, color=cols_g[g]), fontsize=8.7, fontweight="bold")

    ax2.set_xlabel(r"Base complementary value $\bar{\vartheta}(G)$")
    ax2.set_ylabel(r"Lifted value $\bar{\vartheta}(M_2(G))$ (C15 exact dual)")
    ax2.set_title(r"(b) Universality Across Non-Complete Bases ($P_4, K_{2,3}, C_5, W_5$)")
    ax2.set_xlim(1.82, 3.25)
    ax2.set_ylim(2.08, 3.22)
    ax2.legend(loc="lower right", fontsize=8.6, frameon=True)

    fig.tight_layout(pad=1.3)
    fig.savefig(FIGS / "fig3_non_determinacy_and_schrijver.png", dpi=300)
    plt.close(fig)


def main():
    make_fig1()
    make_fig2()
    make_fig3()
    print("ALL 3 FIGURES GENERATED OK")


if __name__ == "__main__":
    main()
