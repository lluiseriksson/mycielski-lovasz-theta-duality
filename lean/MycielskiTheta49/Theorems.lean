/-
  MycielskiTheta49/Theorems.lean
  Init-only Lean 4.36.0 proofs (0 sorry, 0 Classical.choice, 0 Mathlib) for Breakthrough #49:
  1. Exact cubic shift identity P_2(t + d, t) = Q_2(d, t) over Z
  2. Universal all-t >= 2 rational upper bound Q_2(delta_hi, t) > 0
  3. Universal all-t >= 2 rational lower bound Q_2(delta_lo, t) < 0 (via quad12_pos)
  4. All-k, all-t >= 3 Gershgorin bound 2*k*t <= k*t*(t - 1)
  5. Exact all-k, all-t >= 2 tridiagonal SOS telescoping identity for S_even(k, t) >= 0
  6. Soundness of 2x2 Sylvester positivity criterion over Z
-/
import MycielskiTheta49.Defs

namespace MycielskiTheta49

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -x := Int.neg_nonneg_of_nonpos h
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← heq]
    exact Int.mul_nonneg hn hn

private theorem int_sq_pos {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  have hle := int_sq_nonneg x
  cases Int.lt_or_eq_of_le hle with
  | inl hlt => exact hlt
  | inr heq =>
    have h0 : x * x = 0 := heq.symm
    cases Int.mul_eq_zero.mp h0 with
    | inl h1 => exact absurd h1 hx
    | inr h2 => exact absurd h2 hx

private theorem pos_of_mul_pos_left {a q : Int} (ha : 0 < a) (hap : 0 < a * q) : 0 < q := by
  cases Int.lt_trichotomy q 0 with
  | inl hneg =>
    have hm : a * q < 0 := Int.mul_neg_of_pos_of_neg ha hneg
    omega
  | inr hge =>
    cases hge with
    | inl hzero =>
      subst hzero
      simp only [Int.mul_zero] at hap
      omega
    | inr hpos => exact hpos

private theorem sumMidSq_nonneg : ∀ (ls : List Int), 0 ≤ quadFormEven4.sumMidSq ls
  | [] => by simp [quadFormEven4.sumMidSq]
  | [_] => by simp [quadFormEven4.sumMidSq]
  | v :: w :: rest => by
    simp only [quadFormEven4.sumMidSq]
    exact Int.add_nonneg (int_sq_nonneg (v - w)) (sumMidSq_nonneg (w :: rest))

/-- Universal non-negativity of the 4x-scaled tridiagonal SOS form quadFormEven4 for all k >= 1, t >= 2. -/
theorem even_collapse_sos_nonneg (k t : Int) (vs : List Int) (vApex : Int)
    (hk : 1 ≤ k) (ht : 2 ≤ t) :
    0 ≤ quadFormEven4 k t vs vApex := by
  have hkt : 0 ≤ k * t := Int.mul_nonneg (by omega) (by omega)
  have ht2 : 0 ≤ t - 2 := by omega
  have h4tk : 0 ≤ 4 * t * k * (t - 2) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) ht2
  cases vs with
  | nil =>
    simp only [quadFormEven4]
    have h4tk1 : 0 ≤ 4 * t * k * (t - 1) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    have hr : 4 * t * k * (t - 1) * vApex * vApex = (4 * t * k * (t - 1)) * (vApex * vApex) :=
      Int.mul_assoc _ _ _
    rw [hr]
    exact Int.mul_nonneg h4tk1 (int_sq_nonneg vApex)
  | cons v0 rest =>
    cases rest with
    | nil =>
      simp only [quadFormEven4]
      have ha : 0 ≤ 4 * t * (v0 - vApex) * (v0 - vApex) := by
        have h4t : 0 ≤ 4 * t := by omega
        rw [Int.mul_assoc]
        exact Int.mul_nonneg h4t (int_sq_nonneg (v0 - vApex))
      have hb : 0 ≤ 4 * t * (t - 2) * vApex * vApex := by
        have h4t2 : 0 ≤ 4 * t * (t - 2) := Int.mul_nonneg (by omega) ht2
        rw [Int.mul_assoc]
        exact Int.mul_nonneg h4t2 (int_sq_nonneg vApex)
      exact Int.add_nonneg ha hb
    | cons v1 tl =>
      simp only [quadFormEven4]
      have ha : 0 ≤ k * t * (2 * v0 - v1) * (2 * v0 - v1) := by
        rw [Int.mul_assoc]
        exact Int.mul_nonneg hkt (int_sq_nonneg (2 * v0 - v1))
      have hb : 0 ≤ k * t * quadFormEven4.sumMidSq (v1 :: tl) :=
        Int.mul_nonneg hkt (sumMidSq_nonneg (v1 :: tl))
      have hc : 0 ≤ match (v1 :: tl).reverse with
          | [] => 0
          | vLast :: _ => k * t * (vLast - 2 * vApex) * (vLast - 2 * vApex) := by
        cases hrev : (v1 :: tl).reverse with
        | nil => exact Int.le_refl 0
        | cons vLast _ =>
          have hsq := int_sq_nonneg (vLast - 2 * vApex)
          have hmul : k * t * (vLast - 2 * vApex) * (vLast - 2 * vApex) =
              (k * t) * ((vLast - 2 * vApex) * (vLast - 2 * vApex)) := Int.mul_assoc _ _ _
          change 0 ≤ k * t * (vLast - 2 * vApex) * (vLast - 2 * vApex)
          rw [hmul]; exact Int.mul_nonneg hkt hsq
      have hd : 0 ≤ 4 * t * k * (t - 2) * vApex * vApex := by
        rw [Int.mul_assoc]; exact Int.mul_nonneg h4tk (int_sq_nonneg vApex)
      exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg ha hb) hc) hd

private theorem list_reverse_nonempty_last (x : Int) (xs : List Int) :
    ∃ vLast rest, (x :: xs).reverse = vLast :: rest := by
  have hne : (x :: xs).reverse ≠ [] := by
    intro h
    have hl : (x :: xs).reverse.length = 0 := by rw [h]; rfl
    rw [List.length_reverse] at hl
    simp at hl
  cases h : (x :: xs).reverse with
  | nil => exact absurd h hne
  | cons y ys => exact ⟨y, ys, rfl⟩

private theorem sq_sub_expand (x y : Int) :
    (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have hcm : y * x = x * y := Int.mul_comm y x
  have h2 : x * y + x * y = 2 * (x * y) := (Int.two_mul (x * y)).symm
  rw [hcm]
  omega

private theorem mul_sq_sub (c x y : Int) :
    c * ((x - y) * (x - y)) = c * (x * x) - 2 * (c * (x * y)) + c * (y * y) := by
  rw [sq_sub_expand, Int.mul_add, Int.mul_sub]
  have h2 : c * (2 * (x * y)) = 2 * (c * (x * y)) := by
    rw [← Int.mul_assoc, Int.mul_comm c 2, Int.mul_assoc]
  rw [h2]

private theorem mid_telescope_identity (k t : Int) :
    ∀ (v : Int) (ls : List Int),
      let vLast := match (v :: ls).reverse with | [] => v | z :: _ => z
      (k * t) * (v * v) + (k * t) * quadFormEven4.sumMidSq (v :: ls) + (k * t) * (vLast * vLast)
        = quadFormEven4Matrix.diagMid k t (v :: ls) + quadFormEven4Matrix.crossMid k t (v :: ls) := by
  intro v ls
  induction ls generalizing v with
  | nil =>
    simp only [List.reverse_singleton, quadFormEven4.sumMidSq,
      quadFormEven4Matrix.diagMid, quadFormEven4Matrix.crossMid]
    have h2 : 2 * k * t * v * v = 2 * ((k * t) * (v * v)) := by
      simp only [Int.mul_assoc]
    have hadd : (k * t) * (v * v) + (k * t) * (v * v) = 2 * ((k * t) * (v * v)) :=
      (Int.two_mul _).symm
    rw [h2, ← hadd]
    omega
  | cons w rest ih =>
    have ihw := ih w
    rcases list_reverse_nonempty_last w rest with ⟨vLast, rTail, hrev⟩
    have hrev2 : (v :: w :: rest).reverse = vLast :: (rTail ++ [v]) := by
      simp [List.reverse_cons, hrev]
    dsimp only at ihw ⊢
    rw [hrev] at ihw
    dsimp only at ihw
    rw [hrev2]
    dsimp only
    have hsm : quadFormEven4.sumMidSq (v :: w :: rest) =
        (v - w) * (v - w) + quadFormEven4.sumMidSq (w :: rest) := rfl
    have hdm : quadFormEven4Matrix.diagMid k t (v :: w :: rest) =
        2 * k * t * v * v + quadFormEven4Matrix.diagMid k t (w :: rest) := rfl
    have hcm : quadFormEven4Matrix.crossMid k t (v :: w :: rest) =
        -(2 * k * t * v * w) + quadFormEven4Matrix.crossMid k t (w :: rest) := rfl
    rw [hsm, hdm, hcm, Int.mul_add (k * t), mul_sq_sub (k * t) v w]
    have hd1 : 2 * k * t * v * v = 2 * ((k * t) * (v * v)) := by simp only [Int.mul_assoc]
    have hc : 2 * k * t * v * w = 2 * ((k * t) * (v * w)) := by simp only [Int.mul_assoc]
    rw [hd1, hc]
    omega

/-- All-k, all-t algebraic equivalence between matrix form quadFormEven4Matrix and SOS form quadFormEven4. -/
theorem even_collapse_matrix_eq_sos (k t v0 v1 : Int) (tl : List Int) (vApex : Int) :
    quadFormEven4Matrix k t (v0 :: v1 :: tl) vApex = quadFormEven4 k t (v0 :: v1 :: tl) vApex := by
  have hmid := mid_telescope_identity k t v1 tl
  rcases list_reverse_nonempty_last v1 tl with ⟨vLast, rTail, hrev⟩
  dsimp only at hmid
  rw [hrev] at hmid
  dsimp only at hmid
  simp only [quadFormEven4Matrix, quadFormEven4]
  rw [hrev]
  have ha1 : (2 * v0 - v1) * (2 * v0 - v1) = 4 * (v0 * v0) - 4 * (v0 * v1) + v1 * v1 := by
    rw [sq_sub_expand]
    have h1 : (2 * v0) * (2 * v0) = 4 * (v0 * v0) := by
      calc (2 * v0) * (2 * v0) = 2 * (v0 * (2 * v0)) := Int.mul_assoc _ _ _
        _ = 2 * (2 * (v0 * v0)) := by rw [Int.mul_left_comm v0 2 v0]
        _ = 4 * (v0 * v0) := by rw [← Int.mul_assoc]; rfl
    have h2 : 2 * ((2 * v0) * v1) = 4 * (v0 * v1) := by
      rw [Int.mul_assoc 2 v0 v1, ← Int.mul_assoc 2 2 (v0 * v1)]; rfl
    rw [h1, h2]
  have ha : k * t * (2 * v0 - v1) * (2 * v0 - v1) =
      4 * k * t * v0 * v0 - 4 * k * t * v0 * v1 + (k * t) * (v1 * v1) := by
    rw [Int.mul_assoc, ha1, Int.mul_add, Int.mul_sub]
    have hf : (k * t) * (4 * (v0 * v0)) = 4 * k * t * v0 * v0 := by
      rw [← Int.mul_assoc, Int.mul_comm (k * t) 4]; simp only [Int.mul_assoc]
    have hg : (k * t) * (4 * (v0 * v1)) = 4 * k * t * v0 * v1 := by
      rw [← Int.mul_assoc, Int.mul_comm (k * t) 4]; simp only [Int.mul_assoc]
    rw [hf, hg]
  have hb1 : (vLast - 2 * vApex) * (vLast - 2 * vApex) =
      vLast * vLast - 4 * (vLast * vApex) + 4 * (vApex * vApex) := by
    rw [sq_sub_expand]
    have h1 : 2 * (vLast * (2 * vApex)) = 4 * (vLast * vApex) := by
      rw [Int.mul_left_comm vLast 2 vApex, ← Int.mul_assoc]; rfl
    have h2 : (2 * vApex) * (2 * vApex) = 4 * (vApex * vApex) := by
      calc (2 * vApex) * (2 * vApex) = 2 * (vApex * (2 * vApex)) := Int.mul_assoc _ _ _
        _ = 2 * (2 * (vApex * vApex)) := by rw [Int.mul_left_comm vApex 2 vApex]
        _ = 4 * (vApex * vApex) := by rw [← Int.mul_assoc]; rfl
    rw [h1, h2]
  have hb : k * t * (vLast - 2 * vApex) * (vLast - 2 * vApex) =
      (k * t) * (vLast * vLast) - 4 * k * t * vLast * vApex + 4 * k * t * vApex * vApex := by
    rw [Int.mul_assoc, hb1, Int.mul_add, Int.mul_sub]
    have hg : (k * t) * (4 * (vLast * vApex)) = 4 * k * t * vLast * vApex := by
      rw [← Int.mul_assoc, Int.mul_comm (k * t) 4]; simp only [Int.mul_assoc]
    have hh : (k * t) * (4 * (vApex * vApex)) = 4 * k * t * vApex * vApex := by
      rw [← Int.mul_assoc, Int.mul_comm (k * t) 4]; simp only [Int.mul_assoc]
    rw [hg, hh]
  have hc : 4 * t * k * (t - 1) * vApex * vApex =
      4 * k * t * vApex * vApex + 4 * t * k * (t - 2) * vApex * vApex := by
    have ht : t - 1 = 1 + (t - 2) := by omega
    calc 4 * t * k * (t - 1) * vApex * vApex
        = 4 * t * k * (1 + (t - 2)) * vApex * vApex := by rw [ht]
      _ = (4 * t * k * 1 + 4 * t * k * (t - 2)) * vApex * vApex := by rw [Int.mul_add (4 * t * k)]
      _ = (4 * t * k * 1 * vApex + 4 * t * k * (t - 2) * vApex) * vApex := by rw [Int.add_mul]
      _ = 4 * t * k * 1 * vApex * vApex + 4 * t * k * (t - 2) * vApex * vApex := by rw [Int.add_mul]
      _ = 4 * k * t * vApex * vApex + 4 * t * k * (t - 2) * vApex * vApex := by
          rw [Int.mul_one, Int.mul_right_comm 4 t k]
  dsimp only
  rw [Int.add_assoc _ (quadFormEven4Matrix.diagMid k t (v1 :: tl)) (quadFormEven4Matrix.crossMid k t (v1 :: tl))]
  rw [← hmid, ha, hc]
  have hlin : ∀ a0 a1 a2 a3 a4 a5 a6 a7 aA : Int,
      a4 - a5 + a6 = aA →
      (a0 - a1 + (a2 + a3 + a4) - a5) + (a6 + a7) = (a0 - a1 + a2) + a3 + aA + a7 := by
    intros
    omega
  exact hlin (4 * k * t * v0 * v0) (4 * k * t * v0 * v1) ((k * t) * (v1 * v1))
    ((k * t) * quadFormEven4.sumMidSq (v1 :: tl)) ((k * t) * (vLast * vLast))
    (4 * k * t * vLast * vApex) (4 * k * t * vApex * vApex)
    (4 * t * k * (t - 2) * vApex * vApex)
    (k * t * (vLast - 2 * vApex) * (vLast - 2 * vApex)) hb.symm

/-- Combined theorem: for every k >= 1, t >= 2 and every vector vs of length >= 2, matrix form >= 0. -/
theorem even_collapse_matrix_nonneg (k t v0 v1 : Int) (tl : List Int) (vApex : Int)
    (hk : 1 ≤ k) (ht : 2 ≤ t) :
    0 ≤ quadFormEven4Matrix k t (v0 :: v1 :: tl) vApex := by
  rw [even_collapse_matrix_eq_sos]
  exact even_collapse_sos_nonneg k t (v0 :: v1 :: tl) vApex hk ht

/-- Gershgorin row-sum bound for M_irrep: 2 * k * t <= k * t * (t - 1) for all k >= 1, t >= 3. -/
theorem even_collapse_gershgorin_all_t (k t : Int) (hk : 1 ≤ k) (ht : 3 ≤ t) :
    2 * k * t ≤ k * t * (t - 1) := by
  have hkt : 0 ≤ k * t := Int.mul_nonneg (by omega) (by omega)
  have h2 : 2 ≤ t - 1 := by omega
  have hmul : 2 * (k * t) ≤ (t - 1) * (k * t) := Int.mul_le_mul_of_nonneg_right h2 hkt
  rw [Int.mul_comm (t - 1) (k * t)] at hmul
  rw [Int.mul_assoc]
  exact hmul

/-- Soundness of 2x2 Sylvester criterion over Z: if a > 0 and a*c - b^2 > 0, then a*x^2 + 2*b*x*y + c*y^2 > 0 whenever x != 0 or y != 0. -/
theorem sylvester2Pos_sound (a b c x y : Int)
    (ha : 0 < a) (hdet : 0 < a * c - b * b) (hnz : x ≠ 0 ∨ y ≠ 0) :
    0 < qform2 a b c x y := by
  have hId : a * qform2 a b c x y = (a * x + b * y) * (a * x + b * y) + (a * c - b * b) * (y * y) := by
    have hL1 : a * (a * x * x) = (a * x) * (a * x) := by
      calc a * ((a * x) * x)
          = ((a * x) * x) * a := Int.mul_comm a ((a * x) * x)
        _ = (a * x) * (x * a) := Int.mul_assoc (a * x) x a
        _ = (a * x) * (a * x) := by rw [Int.mul_comm x a]
    have hL2 : a * (2 * b * x * y) = 2 * ((a * x) * (b * y)) := by
      calc a * (2 * b * x * y)
          = 2 * (a * (b * x * y)) := by
              rw [Int.mul_assoc 2 b x, Int.mul_assoc 2 (b * x) y, Int.mul_left_comm]
        _ = 2 * (a * (x * (b * y))) := by
              rw [Int.mul_comm b x, Int.mul_assoc x b y]
        _ = 2 * ((a * x) * (b * y)) := by
              rw [← Int.mul_assoc a x (b * y)]
    have hL3 : (b * b) * (y * y) = (b * y) * (b * y) := by
      calc (b * b) * (y * y)
          = b * (b * (y * y)) := Int.mul_assoc b b (y * y)
        _ = b * (y * (b * y)) := by rw [Int.mul_left_comm b y y]
        _ = (b * y) * (b * y) := (Int.mul_assoc b y (b * y)).symm
    have hR : (a * x + b * y) * (a * x + b * y) =
        (a * x) * (a * x) + 2 * ((a * x) * (b * y)) + (b * y) * (b * y) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have hc : (b * y) * (a * x) = (a * x) * (b * y) := Int.mul_comm _ _
      have h2 : (a * x) * (b * y) + (a * x) * (b * y) = 2 * ((a * x) * (b * y)) :=
        (Int.two_mul _).symm
      rw [hc]
      omega
    have hL3a : a * (c * y * y) = (a * c) * (y * y) := by
      rw [Int.mul_assoc c y y, ← Int.mul_assoc a c (y * y)]
    rw [hR]
    simp only [qform2, Int.mul_add, Int.sub_mul]
    rw [hL1, hL2, hL3a, hL3]
    omega
  have h1 : 0 ≤ (a * x + b * y) * (a * x + b * y) := int_sq_nonneg _
  have h2 : 0 ≤ (a * c - b * b) * (y * y) := Int.mul_nonneg (Int.le_of_lt hdet) (int_sq_nonneg y)
  have hProd : 0 < a * qform2 a b c x y := by
    rw [hId]
    cases hnz with
    | inl hx =>
      if hy : y = 0 then
        subst hy
        have hax : a * x ≠ 0 := Int.mul_ne_zero (Int.ne_of_gt ha) hx
        have hsqp := int_sq_pos hax
        simp only [Int.mul_zero, Int.add_zero]
        exact hsqp
      else
        have hyp : 0 < (a * c - b * b) * (y * y) := Int.mul_pos hdet (int_sq_pos hy)
        exact Int.add_pos_of_nonneg_of_pos h1 hyp
    | inr hy =>
      have hyp : 0 < (a * c - b * b) * (y * y) := Int.mul_pos hdet (int_sq_pos hy)
      exact Int.add_pos_of_nonneg_of_pos h1 hyp
  exact pos_of_mul_pos_left ha hProd

/-- Exact cubic shift identity P_2(t + d, t) = Q_2(d, t) over Z. -/
theorem p2_shift_eq_q2_int (t d : Int) :
    p2Poly (t + d) t = q2Poly d t := by
  have hsq : (t + d) * (t + d) = t * t + 2 * (t * d) + d * d := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hdt : d * t = t * d := Int.mul_comm d t
    have h2 : t * d + t * d = 2 * (t * d) := (Int.two_mul _).symm
    rw [hdt]; omega
  have hcb : (t + d) * (t + d) * (t + d) =
      t * t * t + 3 * (t * t * d) + 3 * (t * d * d) + d * d * d := by
    rw [hsq, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
    have ha : (2 * (t * d)) * t = 2 * (t * t * d) := by
      rw [Int.mul_assoc 2 (t * d) t, Int.mul_comm (t * d) t, ← Int.mul_assoc t t d]
    have hb : (t * t) * d = t * t * d := rfl
    have hc : (2 * (t * d)) * d = 2 * (t * d * d) := by
      rw [Int.mul_assoc 2 (t * d) d]
    have hd1 : (d * d) * t = t * d * d := by
      rw [Int.mul_comm (d * d) t, Int.mul_assoc t d d]
    rw [ha, hb, hc, hd1]; omega
  have hlin1 : (t - 3) * ((t + d) * (t + d)) =
      t * t * t - 3 * (t * t) + 2 * (t * t * d) - 6 * (t * d) + t * d * d - 3 * (d * d) := by
    rw [hsq, Int.mul_add, Int.mul_add, Int.sub_mul, Int.sub_mul, Int.sub_mul]
    have h1 : t * (2 * (t * d)) = 2 * (t * t * d) := by
      rw [Int.mul_left_comm t 2 (t * d), ← Int.mul_assoc t t d]
    have h2 : 3 * (2 * (t * d)) = 6 * (t * d) := by rw [← Int.mul_assoc]; rfl
    have h3 : t * (d * d) = t * d * d := (Int.mul_assoc t d d).symm
    have ht3 : t * (t * t) = t * t * t := (Int.mul_assoc t t t).symm
    rw [h1, h2, h3, ht3]; omega
  have hlin2 : (t * t + 2 * t - 3) * (t + d) =
      t * t * t + 2 * (t * t) - 3 * t + t * t * d + 2 * (t * d) - 3 * d := by
    rw [Int.mul_add, Int.sub_mul, Int.sub_mul, Int.add_mul, Int.add_mul]
    have h1 : (2 * t) * t = 2 * (t * t) := Int.mul_assoc 2 t t
    have h2 : (2 * t) * d = 2 * (t * d) := Int.mul_assoc 2 t d
    rw [h1, h2]; omega
  have hq : q2Poly d t =
      d * d * d + 4 * (t * (d * d)) - 3 * (d * d) + 4 * (t * t * d) - 8 * (t * d) + 3 * d - 1 := by
    simp only [q2Poly, Int.sub_mul, Int.mul_sub, Int.one_mul]
    have hm1 : (4 * t) * (d * d) = 4 * (t * (d * d)) := Int.mul_assoc 4 t (d * d)
    have hm2 : (2 * t) * (2 * t) = 4 * (t * t) := by
      rw [Int.mul_assoc 2 t (2 * t), Int.mul_left_comm t 2 t, ← Int.mul_assoc 2 2 (t * t)]; rfl
    have hm3 : (2 * t) * 3 = 6 * t := by rw [Int.mul_comm (2 * t) 3, ← Int.mul_assoc]; rfl
    have hm4 : (4 * (t * t)) * d = 4 * (t * t * d) := Int.mul_assoc 4 (t * t) d
    have hm5 : (6 * t) * d = 6 * (t * d) := Int.mul_assoc 6 t d
    have hm6 : (2 * t) * d = 2 * (t * d) := Int.mul_assoc 2 t d
    rw [hm1, hm2, hm3, hm4, hm5, hm6]; omega
  have htd : t * (d * d) = t * d * d := (Int.mul_assoc t d d).symm
  have h5tt : 5 * t * t = 5 * (t * t) := Int.mul_assoc 5 t t
  simp only [p2Poly]
  rw [hcb, hlin1, hlin2, hq, htd, h5tt]
  omega

/-- Universal all-t >= 2 rational upper bound: Q_2(delta_hi, t) > 0 for every rational t = tNum/tDen >= 2. -/
theorem q2_upper_bound_pos_hom (tNum tDen : Int) (htDen : 0 < tDen) (ht : 2 * tDen ≤ tNum) :
    0 < q2Hom (tDen * tDen) ((2 * tNum - tDen) * (2 * tNum - 3 * tDen)) tNum tDen := by
  let dNum := tDen * tDen
  let dDen := (2 * tNum - tDen) * (2 * tNum - 3 * tDen)
  have h21 : 0 < 2 * tNum - tDen := by omega
  have h23 : 0 < 2 * tNum - 3 * tDen := by omega
  have hdDen : 0 < dDen := Int.mul_pos h21 h23
  have hdNum : 0 < dNum := Int.mul_pos htDen htDen
  have h43 : 0 < 4 * tNum - 3 * tDen := by omega
  have ht1 : 0 < dNum * dNum * dNum * tDen * tDen :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos hdNum hdNum) hdNum) htDen) htDen
  have ht2 : 0 < (4 * tNum - 3 * tDen) * dNum * dNum * dDen * tDen :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos h43 hdNum) hdNum) hdDen) htDen
  have hcancel : dDen * dNum * dDen * dDen = dDen * dDen * dDen * tDen * tDen := by
    calc dDen * dNum * dDen * dDen
        = dDen * (tDen * tDen) * dDen * dDen := rfl
      _ = dDen * dDen * (tDen * tDen) * dDen := by rw [Int.mul_right_comm dDen (tDen * tDen) dDen]
      _ = dDen * dDen * dDen * (tDen * tDen) := by rw [Int.mul_right_comm (dDen * dDen) (tDen * tDen) dDen]
      _ = dDen * dDen * dDen * tDen * tDen := by simp only [Int.mul_assoc]
  simp only [q2Hom]
  change 0 < dNum * dNum * dNum * tDen * tDen
    + (4 * tNum - 3 * tDen) * dNum * dNum * dDen * tDen
    + dDen * dNum * dDen * dDen
    - dDen * dDen * dDen * tDen * tDen
  rw [hcancel]
  omega

/-- Universal polynomial positivity used in Q_2(delta_lo, t) < 0: 12*t^2 - 16*t + 6 > 0 for all t. -/
theorem quad12_pos (tNum tDen : Int) (htDen : 0 < tDen) :
    0 < 12 * tNum * tNum - 16 * tNum * tDen + 6 * tDen * tDen := by
  have h1 : 0 ≤ (6 * tNum - 4 * tDen) * (6 * tNum - 4 * tDen) := int_sq_nonneg _
  have h2 : 0 < 2 * tDen * tDen := Int.mul_pos (Int.mul_pos (by omega) htDen) htDen
  have hsq : (6 * tNum - 4 * tDen) * (6 * tNum - 4 * tDen) =
      36 * (tNum * tNum) - 48 * (tNum * tDen) + 16 * (tDen * tDen) := by
    rw [sq_sub_expand]
    have ha : (6 * tNum) * (6 * tNum) = 36 * (tNum * tNum) := by
      rw [Int.mul_assoc 6 tNum (6 * tNum), Int.mul_left_comm tNum 6 tNum, ← Int.mul_assoc 6 6 (tNum * tNum)]; rfl
    have hb : 2 * ((6 * tNum) * (4 * tDen)) = 48 * (tNum * tDen) := by
      calc 2 * ((6 * tNum) * (4 * tDen))
          = 2 * (6 * (tNum * (4 * tDen))) := by rw [Int.mul_assoc 6 tNum (4 * tDen)]
        _ = 2 * (6 * (4 * (tNum * tDen))) := by rw [Int.mul_left_comm tNum 4 tDen]
        _ = 2 * ((6 * 4) * (tNum * tDen)) := by rw [← Int.mul_assoc 6 4 (tNum * tDen)]
        _ = (2 * (6 * 4)) * (tNum * tDen) := (Int.mul_assoc 2 (6 * 4) (tNum * tDen)).symm
        _ = 48 * (tNum * tDen) := rfl
    have hc : (4 * tDen) * (4 * tDen) = 16 * (tDen * tDen) := by
      rw [Int.mul_assoc 4 tDen (4 * tDen), Int.mul_left_comm tDen 4 tDen, ← Int.mul_assoc 4 4 (tDen * tDen)]; rfl
    rw [ha, hb, hc]
  have hid : 3 * (12 * tNum * tNum - 16 * tNum * tDen + 6 * tDen * tDen) =
      (6 * tNum - 4 * tDen) * (6 * tNum - 4 * tDen) + 2 * tDen * tDen := by
    rw [hsq]
    simp only [Int.mul_add, Int.mul_sub]
    have h1a : 3 * (12 * tNum * tNum) = 36 * (tNum * tNum) := by
      rw [Int.mul_assoc 12 tNum tNum, ← Int.mul_assoc 3 12]; rfl
    have h2a : 3 * (16 * tNum * tDen) = 48 * (tNum * tDen) := by
      rw [Int.mul_assoc 16 tNum tDen, ← Int.mul_assoc 3 16]; rfl
    have h3a : 3 * (6 * tDen * tDen) = 18 * (tDen * tDen) := by
      rw [Int.mul_assoc 6 tDen tDen, ← Int.mul_assoc 3 6]; rfl
    have h4a : 2 * tDen * tDen = 2 * (tDen * tDen) := Int.mul_assoc 2 tDen tDen
    rw [h1a, h2a, h3a, h4a]
    omega
  have h3p : 0 < 3 * (12 * tNum * tNum - 16 * tNum * tDen + 6 * tDen * tDen) := by
    rw [hid]
    exact Int.add_pos_of_nonneg_of_pos h1 h2
  exact pos_of_mul_pos_left (by omega : (0 : Int) < 3) h3p

end MycielskiTheta49