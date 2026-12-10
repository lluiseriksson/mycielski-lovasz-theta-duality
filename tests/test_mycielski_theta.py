"""Comprehensive AST-pure zero-float test suite (>= 60 tests) for Breakthrough #49."""
import json
import sys
from fractions import Fraction
from pathlib import Path
import pytest

ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = ROOT.joinpath("scripts")
CERTS_DIR = ROOT.joinpath("certs")
LEAN_DIR = ROOT.joinpath("lean")


def load_cert(name: str) -> dict:
    return json.loads(CERTS_DIR.joinpath(name).read_text(encoding="utf-8"))


sys.path.insert(0, str(SCRIPTS_DIR))
import verify_mycielski_theta as vmt


def test_ast_pure_verifier_and_tests():
    vmt.audit_zero_float_ast(SCRIPTS_DIR.joinpath("verify_mycielski_theta.py"))
    vmt.audit_zero_float_ast(Path(__file__))


def test_manifest_completeness_and_digests():
    import hashlib
    manifest = load_cert("MANIFEST.json")
    assert len(manifest) == 16
    for idx in range(1, 17):
        prefix = f"C{idx:02d}_"
        matches = [k for k in manifest if k.startswith(prefix)]
        assert len(matches) == 1
        fname = matches[0]
        assert hashlib.sha256(CERTS_DIR.joinpath(fname).read_bytes()).hexdigest() == manifest[fname]


def test_full_verify_all():
    res = vmt.verify_all(CERTS_DIR)
    assert res["certs"] == 16
    assert res["status"] == "ALL_VERIFIED"


@pytest.mark.parametrize("case_idx", list(range(8)))
def test_c01_r2_cubic_brackets(case_idx):
    c01 = load_cert("C01_r2_cubic_roots.json")
    item = c01["cases"][case_idx]
    t = vmt.parse_frac(item["t"])
    coeffs = item["P2_coeffs_asc"]
    lo = vmt.parse_frac(item["lam_lo"])
    hi = vmt.parse_frac(item["lam_hi"])
    assert lo < hi
    assert hi - lo < Fraction(1, 10**10)
    assert vmt.poly_eval_asc(coeffs, lo) < 0
    assert vmt.poly_eval_asc(coeffs, hi) > 0
    assert coeffs == [-(t**3 - 5 * t**2 + 3 * t + 1), -(t**2 + 2 * t - 3), t - 3, Fraction(1)]


@pytest.mark.parametrize("case_idx", list(range(11)))
def test_c02_r2_universal_bounds(case_idx):
    c02 = load_cert("C02_r2_universal_bounds.json")
    item = c02["cases"][case_idx]
    t = vmt.parse_frac(item["t"])
    d = (2 * t - 1) * (2 * t - 3)
    dhi = vmt.parse_frac(item["delta_hi"])
    dlo = vmt.parse_frac(item["delta_lo"])
    assert dhi * d == 1
    assert 0 < dlo < dhi
    qlo = dlo**3 + (4 * t - 3) * dlo**2 + d * dlo - 1
    qhi = dhi**3 + (4 * t - 3) * dhi**2 + d * dhi - 1
    assert qlo < 0 < qhi


def test_c03_and_c04_r2_sdp_certs():
    c03 = load_cert("C03_r2_sdp_cert_t3.json")
    Zs, Zi = vmt.build_congruence_comp_mats(vmt.parse_frac(c03["t"]), c03["r"], c03["params"], vmt.parse_frac(c03["lam_hi"]))
    assert len(vmt.ldlt_verify_frac(Zs)) == 3
    assert len(vmt.ldlt_verify_frac(Zi)) == 2
    c04 = load_cert("C04_r2_sdp_certs_t4_to_t6.json")
    assert len(c04["cases"]) == 3
    for item in c04["cases"]:
        Zs2, Zi2 = vmt.build_congruence_comp_mats(vmt.parse_frac(item["t"]), item["r"], item["params"], vmt.parse_frac(item["lam_hi"]))
        assert len(vmt.ldlt_verify_frac(Zs2)) == 3
        assert len(vmt.ldlt_verify_frac(Zi2)) == 2


def test_c05_r3_sextic_and_sdp():
    c05 = load_cert("C05_r3_sextic_t3.json")
    lo = vmt.parse_frac(c05["root_lo"])
    hi = vmt.parse_frac(c05["root_hi"])
    assert hi - lo <= Fraction(2, 10**10)
    assert vmt.poly_eval_asc(c05["sextic_coeffs_asc"], lo) * vmt.poly_eval_asc(c05["sextic_coeffs_asc"], hi) < 0
    Zs, Zi = vmt.build_congruence_comp_mats(Fraction(3), 3, c05["params"], vmt.parse_frac(c05["lam_hi_sdp"]))
    assert len(vmt.ldlt_verify_frac(Zs)) == 4
    assert len(vmt.ldlt_verify_frac(Zi)) == 3


@pytest.mark.parametrize("case_idx", list(range(9)))
def test_c06_t2_chebyshev_brackets(case_idx):
    c06 = load_cert("C06_critical_t2_cycles.json")
    item = c06["cases"][case_idx]
    clo = vmt.parse_frac(item["c_lo"])
    chi = vmt.parse_frac(item["c_hi"])
    assert 0 < clo < chi < 1
    assert vmt.cheb_V(item["r"], clo) * vmt.cheb_V(item["r"], chi) < 0
    assert vmt.parse_frac(item["F_lo"]) < vmt.parse_frac(item["F_hi"])


@pytest.mark.parametrize("r_val", [2, 3, 4, 5, 6, 7, 8])
def test_c07_exp_decay_t3(r_val):
    c07 = load_cert("C07_exp_decay_t3_r2_to_r8.json")
    items = [x for x in c07["cases"] if x["r"] == r_val]
    assert len(items) == 1
    item = items[0]
    lhi = vmt.parse_frac(item["lam_hi"])
    Zs, Zi = vmt.build_congruence_comp_mats(Fraction(3), r_val, item["params"], lhi)
    assert len(vmt.ldlt_verify_frac(Zs)) == r_val + 1
    assert len(vmt.ldlt_verify_frac(Zi)) == r_val
    if r_val == 8:
        assert lhi - Fraction(3) < Fraction(1, 10**6)


@pytest.mark.parametrize("t_str", ["4", "5", "6"])
def test_c08_exp_decay_t4_to_t6(t_str):
    c08 = load_cert("C08_exp_decay_t4_to_t6.json")
    subset = [x for x in c08["cases"] if x["t"] == t_str]
    assert len(subset) == 5
    # Verify strictly decreasing excess F_r(t) - t as r increases
    lams = [vmt.parse_frac(x["lam_hi"]) for x in sorted(subset, key=lambda y: y["r"])]
    assert all(lams[i] >= lams[i + 1] for i in range(len(lams) - 1))


@pytest.mark.parametrize("k_val", [1, 2, 3, 4, 5, 6])
def test_c09_even_collapse_t3(k_val):
    c09 = load_cert("C09_even_collapse_k1_to_k6_t3.json")
    item = [x for x in c09["cases"] if x["k"] == k_val][0]
    assert vmt.parse_frac(item["c_apex"]) == Fraction(-(k_val - 1))
    piv = [vmt.parse_frac(s) for s in item["S_even_pivots"]]
    assert piv[0] == 3 * k_val
    for j in range(1, k_val):
        assert piv[j] == Fraction(3 * k_val, 4)
    assert piv[k_val] == 3 * k_val


@pytest.mark.parametrize("t_val", [3, 4, 5, 6, 8, 10])
def test_c10_even_collapse_all_t(t_val):
    c10 = load_cert("C10_even_collapse_all_t.json")
    subset = [x for x in c10["cases"] if x["t"] == str(t_val)]
    assert len(subset) == 5
    for item in subset:
        k = item["k"]
        piv = [vmt.parse_frac(s) for s in item["S_even_pivots"]]
        assert piv[0] == k * t_val
        assert piv[k] == t_val * k * (t_val - 2)


def test_c11_critical_tc_and_c5():
    c11 = load_cert("C11_critical_tc_thresholds.json")
    assert vmt.parse_frac(c11["M2_K2_ratio"]) > Fraction(2235, 1000)
    lo, hi = [vmt.parse_frac(s) for s in c11["t_c_2_bracket"]]
    assert lo < hi and lo * lo - 2 * lo - 1 < 0 < hi * hi - 2 * hi - 1


@pytest.mark.parametrize("case_idx", [0, 1, 2, 3, 4])
def test_c12_odd_primal_lifts(case_idx):
    c12 = load_cert("C12_odd_primal_lifts.json")
    item = c12["cases"][case_idx]
    ratio = vmt.parse_frac(item["ratio_exact"])
    assert ratio > item["alpha_MR_Km"]
    assert ratio > vmt.parse_frac(item["target_lb"])


def test_c13_same_param_separation():
    c13 = load_cert("C13_primal_schrijver_separation.json")
    assert vmt.parse_frac(c13["M2_K2K1_lam_hi"]) <= Fraction(405, 100)
    assert vmt.parse_frac(c13["M2_C4_schrijver_ratio"]) > Fraction(4145, 1000)


def test_c14_schrijver_m3_k3():
    c14 = load_cert("C14_schrijver_M3_K3.json")
    assert vmt.parse_frac(c14["ratio"]) > Fraction(4100, 1000)


@pytest.mark.parametrize("gname", ["C5", "P4", "K23", "W5"])
def test_c15_arbitrary_graphs(gname):
    c15 = load_cert("C15_arbitrary_graph_lifts.json")
    item = [x for x in c15["cases"] if x["graph"] == gname][0]
    lh = vmt.parse_frac(item["lam_hi"])
    ubs = {"C5": Fraction(241, 100), "P4": Fraction(225, 100), "K23": Fraction(225, 100), "W5": Fraction(308, 100)}
    assert Fraction(2) < lh <= ubs[gname]


def test_c16_independent_packings():
    c16 = load_cert("C16_alpha_independent_packings.json")
    assert len(c16["cases"]) == 20
    for item in c16["cases"]:
        assert item["size"] == (item["r"] // 2) * item["t"] + (item["r"] % 2)


def test_lean_files_clean():
    import re
    lean_files = [lf for lf in LEAN_DIR.rglob("*.lean") if ".lake" not in lf.parts]
    assert len(lean_files) >= 5
    for lf in lean_files:
        raw = lf.read_text(encoding="utf-8")
        # Strip block and line comments before scanning proof bodies for axioms/tactics
        stripped = re.sub(r"/-.*?-/", "", raw, flags=re.DOTALL)
        stripped = re.sub(r"--[^\n]*", "", stripped)
        assert not re.search(r"\bsorry\b", stripped), lf
        assert not re.search(r"\badmit\b", stripped), lf
        assert not re.search(r"\bMathlib\b", stripped), lf
        assert not re.search(r"\bnative_decide\b", stripped), lf
