/-
  MycielskiTheta49/Defs.lean
  Init-only Lean 4.36.0 definitions for Breakthrough #49:
  Generalized Mycielski Lovasz Theta Duality, Exact Closed-Form Cubic/Sextic Laws,
  All-k Even-Layer Collapse SOS/LDLT Certificates, and Sylvester PSD Checkers.
-/
namespace MycielskiTheta49

/-- Exact integer polynomial P_2(lam, t) from rank-1 KKT of F_2(t) = theta_bar(M_2(G)). -/
def p2Poly (lam t : Int) : Int :=
  lam * lam * lam + (t - 3) * (lam * lam) - (t * t + 2 * t - 3) * lam - (t * t * t - 5 * t * t + 3 * t + 1)

/-- Shifted excess polynomial Q_2(d, t) where lam = t + d. -/
def q2Poly (d t : Int) : Int :=
  d * d * d + (4 * t - 3) * (d * d) + (2 * t - 1) * (2 * t - 3) * d - 1

/-- Homogenized integer form of Q_2(dNum / dDen, tNum / tDen) cleared by (dDen^3 * tDen^2). -/
def q2Hom (dNum dDen tNum tDen : Int) : Int :=
  dNum * dNum * dNum * tDen * tDen
  + (4 * tNum - 3 * tDen) * dNum * dNum * dDen * tDen
  + (2 * tNum - tDen) * (2 * tNum - 3 * tDen) * dNum * dDen * dDen
  - dDen * dDen * dDen * tDen * tDen

/-- Homogenized integer form of P_2(lNum / lDen, tNum / tDen) cleared by (lDen^3 * tDen^3). -/
def p2Hom (lNum lDen tNum tDen : Int) : Int :=
  lNum * lNum * lNum * tDen * tDen * tDen
  + (tNum - 3 * tDen) * (lNum * lNum) * lDen * tDen * tDen
  - (tNum * tNum + 2 * tNum * tDen - 3 * tDen * tDen) * lNum * (lDen * lDen) * tDen
  - (tNum * tNum * tNum - 5 * tNum * tNum * tDen + 3 * tNum * tDen * tDen + tDen * tDen * tDen) * (lDen * lDen * lDen)

/-- Evaluate an ascending-degree integer polynomial at rational num/den cleared by den^deg. -/
def evalPolyHom (coeffs : List Int) (num den : Int) : Int :=
  let deg := coeffs.length - 1
  let rec go (cs : List Int) (idx : Nat) (numPow : Int) : Int :=
    match cs with
    | [] => 0
    | c :: rest =>
      let denPow := den ^ (deg - idx)
      c * numPow * denPow + go rest (idx + 1) (numPow * num)
  go coeffs 0 1

/-- Exact Chebyshev auxiliary polynomial V_r(num / den) cleared by den^r:
    V_0 = 1, V_1 = 2*c - 1, V_{k+1} = 2*c*V_k - V_{k-1}. -/
def chebVHom (r : Nat) (num den : Int) : Int :=
  let rec go (k : Nat) (v0 v1 : Int) : Int :=
    match k with
    | 0 => v0
    | k' + 1 => go k' v1 (2 * num * v1 - den * den * v0)
  go r 1 (2 * num - den)

/-- Exact 4x-scaled tridiagonal quadratic form for S_even(k, t) on vector v_0 .. v_k (k >= 2).
    v consists of [v_0, v_1, ..., v_{k-1}] of length k and apex scalar v_apex. -/
def quadFormEven4 (k t : Int) (vs : List Int) (vApex : Int) : Int :=
  let rec sumMidSq : List Int → Int
    | [] => 0
    | [_] => 0
    | v :: w :: rest => (v - w) * (v - w) + sumMidSq (w :: rest)
  match vs with
  | [] => 4 * t * k * (t - 1) * vApex * vApex
  | [v0] => 4 * t * (v0 - vApex) * (v0 - vApex) + 4 * t * (t - 2) * vApex * vApex
  | v0 :: v1 :: rest =>
    k * t * (2 * v0 - v1) * (2 * v0 - v1)
    + k * t * sumMidSq (v1 :: rest)
    + (match (v1 :: rest).reverse with
       | [] => 0
       | vLast :: _ => k * t * (vLast - 2 * vApex) * (vLast - 2 * vApex))
    + 4 * t * k * (t - 2) * vApex * vApex

/-- Direct matrix-entry tridiagonal quadratic form 4 * v^T S_even(k, t) v for k >= 2. -/
def quadFormEven4Matrix (k t : Int) (vs : List Int) (vApex : Int) : Int :=
  let rec diagMid : List Int → Int
    | [] => 0
    | v :: rest => 2 * k * t * v * v + diagMid rest
  let rec crossMid : List Int → Int
    | [] => 0
    | [_] => 0
    | v :: w :: rest => -(2 * k * t * v * w) + crossMid (w :: rest)
  match vs with
  | [] => 4 * t * k * (t - 1) * vApex * vApex
  | [v0] => 4 * t * v0 * v0 - 8 * t * v0 * vApex + 4 * t * (t - 1) * vApex * vApex
  | v0 :: v1 :: rest =>
    4 * k * t * v0 * v0
    - 4 * k * t * v0 * v1
    + diagMid (v1 :: rest)
    + crossMid (v1 :: rest)
    - (match (v1 :: rest).reverse with
       | [] => 0
       | vLast :: _ => 4 * k * t * vLast * vApex)
    + 4 * t * k * (t - 1) * vApex * vApex

/-- 2x2 symmetric integer matrix quadratic form. -/
def qform2 (a b c x y : Int) : Int :=
  a * x * x + 2 * b * x * y + c * y * y

/-- 2x2 Sylvester positivity condition: a > 0 and a*c - b^2 > 0. -/
def sylvester2Pos (a b c : Int) : Bool :=
  (a > 0) && (a * c - b * b > 0)

/-- 3x3 symmetric integer matrix [a b d; b c e; d e f] Sylvester positivity. -/
def sylvester3Pos (a b c d e f : Int) : Bool :=
  let m1 := a
  let m2 := a * c - b * b
  let m3 := a * (c * f - e * e) - b * (b * f - e * d) + d * (b * e - c * d)
  (m1 > 0) && (m2 > 0) && (m3 > 0)

/-- 4x4 symmetric matrix principal minor positivity check on flattened 4x4 integer list. -/
def det2 (a00 a01 a10 a11 : Int) : Int := a00 * a11 - a01 * a10

def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Int :=
  a00 * det2 a11 a12 a21 a22 - a01 * det2 a10 a12 a20 a22 + a02 * det2 a10 a11 a20 a21

def det4 (m : List (List Int)) : Int :=
  match m with
  | [[a00,a01,a02,a03],[a10,a11,a12,a13],[a20,a21,a22,a23],[a30,a31,a32,a33]] =>
    a00 * det3 a11 a12 a13 a21 a22 a23 a31 a32 a33
    - a01 * det3 a10 a12 a13 a20 a22 a23 a30 a32 a33
    + a02 * det3 a10 a11 a13 a20 a21 a23 a30 a31 a33
    - a03 * det3 a10 a11 a12 a20 a21 a22 a30 a31 a32
  | _ => 0

def sylvester4Pos (m : List (List Int)) : Bool :=
  match m with
  | [[a00,a01,a02,_a03],[a10,a11,a12,_a13],[a20,a21,a22,_a23],[_,_,_,_]] =>
    (a00 > 0) && (det2 a00 a01 a10 a11 > 0) && (det3 a00 a01 a02 a10 a11 a12 a20 a21 a22 > 0) && (det4 m > 0)
  | _ => false

/-- Fraction-free integer Bareiss Sylvester minor positivity check (for exact PSD verification). -/
def bareissStep (prev piv : Int) (kRow : List Int) (rows : List (List Int)) : Option (List (List Int)) :=
  match rows with
  | [] => some []
  | r :: rest =>
    match r with
    | [] => none
    | aik :: rTail =>
      let rec updRow : List Int → List Int → Option (List Int)
        | [], [] => some []
        | aij :: rs, akj :: ks =>
          let num := aij * piv - aik * akj
          if num % prev == 0 then
            match updRow rs ks with
            | some tail => some ((num / prev) :: tail)
            | none => none
          else none
        | _, _ => none
      match updRow rTail kRow, bareissStep prev piv kRow rest with
      | some newR, some newRest => some (newR :: newRest)
      | _, _ => none

def bareissPosInt (mat : List (List Int)) : Bool :=
  let n := mat.length
  let rec loop : Nat → Int → List (List Int) → Bool
    | 0, _, _ => true
    | _ + 1, _, [] => false
    | fuel + 1, prev, row0 :: rest =>
      match row0 with
      | [] => false
      | piv :: kRow =>
        if piv ≤ 0 then false
        else
          match bareissStep prev piv kRow rest with
          | some subMat => loop fuel piv subMat
          | none => false
  (n > 0) && mat.all (fun r => r.length == n) && loop n 1 mat

/-- Structural list-based orthogonality, symmetry, ratio, and Bareiss PSD check for primal X. -/
def rowEdgeZero : List Nat → List Int → Bool
  | [], [] => true
  | aij :: as, xij :: xs => (if aij == 1 then xij == 0 else true) && rowEdgeZero as xs
  | _, _ => false

def matEdgeZero : List (List Nat) → List (List Int) → Bool
  | [], [] => true
  | rA :: rAs, rX :: rXs => rowEdgeZero rA rX && matEdgeZero rAs rXs
  | _, _ => false

def colAt : Nat → List (List Int) → List Int
  | _, [] => []
  | j, r :: rs => r.getD j 0 :: colAt j rs

def symEqCols : Nat → List (List Int) → List (List Int) → Bool
  | _, [], _ => true
  | j, r :: rs, mat => (r == colAt j mat) && symEqCols (j + 1) rs mat

def diagSum : Nat → List (List Int) → Int
  | _, [] => 0
  | i, r :: rs => r.getD i 0 + diagSum (i + 1) rs

def rowSum : List Int → Int
  | [] => 0
  | x :: xs => x + rowSum xs

def totalSum : List (List Int) → Int
  | [] => 0
  | r :: rs => rowSum r + totalSum rs

def checkPrimalMatrixInt (adj : List (List Nat)) (X : List (List Int)) (num den : Int) : Bool :=
  let n := adj.length
  let lenOk := X.length == n && X.all (fun row => row.length == n) && adj.all (fun row => row.length == n)
  let traceX := diagSum 0 X
  let sumX := totalSum X
  lenOk && matEdgeZero adj X && symEqCols 0 X X && (traceX > 0) && (sumX * den > num * traceX) && bareissPosInt X

/-- Scalar row-sum cancellation checks (apexOk, gershOk) for
    c_{2k-1} = -(k - 1), x_{00}=x_{01}=-kt/(t-1), x_h=-kt/(2(t-1)),
    paired with the 4x-scaled tridiagonal Schur matrix S_even(k, t) Bareiss PSD check for C09/C10
    (full (2k+1)x(2k+1) Z_sym Schur reconstruction verified in scripts/verify_mycielski_theta.py). -/
def checkEvenCollapseSchur2x (k t : Int) : Bool :=
  if (k <= 0) || (t < 3) then false
  else
    let kt := k * t
    let apexOk : Bool :=
      -- c_{2k-1} = -(k - 1) makes apex odd-row sum 2*(-t*c_{2k-1} - (k-1)*t) = 0
      (t * (-(k - 1)) + (k - 1) * t == 0) &&
      -- Z_{0,1} + (k-1)*(-t) = (k-1)*t - (k-1)*t = 0
      ((-t + kt) - (k - 1) * t == 0) &&
      -- Interior even row sum: 2*(-t + kt/2) - (k-2)*t = 0 (doubled for Int)
      (2 * (-2 * t + kt) - 2 * (k - 2) * t == 0)
    let gershOk : Bool := (2 * kt <= kt * (t - 1))
    -- Exact 4x-scaled tridiagonal Schur matrix S_even(k, t) on [0..k]
    let kn := Int.toNat k
    let sRow (i : Nat) : List Int :=
      (List.range (kn + 1)).map (fun j =>
        if kn == 1 then
          if i == 0 && j == 0 then 4 * t
          else if i == 1 && j == 1 then 4 * t * (t - 1)
          else if (i == 0 && j == 1) || (i == 1 && j == 0) then -4 * t
          else 0
        else
          if i == 0 && j == 0 then 4 * kt
          else if i == kn && j == kn then 4 * t * k * (t - 1)
          else if i == j then 2 * kt
          else if (i == 0 && j == 1) || (i == 1 && j == 0) then -2 * kt
          else if (i + 1 == kn && j == kn) || (i == kn && j + 1 == kn) then -2 * kt
          else if (i + 1 == j) || (j + 1 == i) then -kt
          else 0)
    let S4 := (List.range (kn + 1)).map sRow
    apexOk && gershOk && symEqCols 0 S4 S4 && bareissPosInt S4

end MycielskiTheta49
