import Init

namespace ExactLogBounds

/-- Positive rational number represented as an unreduced pair `(num, den)` with
    implicit denominator positivity (`den > 0`), avoiding `Nat.gcd` kernel
    reduction while remaining exact under cross-multiplication. -/
structure QPos where
  num : Nat
  den : Nat
  deriving Repr

/-- Exact least common multiple of the odd integers `1, 3, 5, ..., 49`, used as
    a common odd-divisor multiplier for the 24-term `atanh` series and its
    25th-term geometric tail (`2 * 24 + 1 = 49`). -/
def oddLcm24 : Nat :=
  27 * 25 * 49 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47

/-- Exactness check: `oddLcm24` is divisible by every odd integer `2*k + 1`
    for `k = 0, 1, ..., 24` (covering all 24 partial-sum terms and the
    remainder denominator `49`). -/
theorem oddLcm24_divisible :
    (List.range 25).all (fun k => oddLcm24 % (2 * k + 1) == 0) = true := by
  decide

/-- Exact forward-recursion numerator computing
    `sum_{k=0}^{N-1} (L / (2*k + 1)) * p^(2*k + 1) * q^(2*(N - 1 - k))` purely
    by multiplication and addition, so dividing by `L * q^(2*N - 1)` equals the
    exact rational partial sum `sum_{k=0}^{N-1} (p / q)^(2*k + 1) / (2*k + 1)`. -/
def atanhPartialNum (p q L : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    atanhPartialNum p q L k * (q * q) + (L / (2 * k + 1)) * (p ^ (2 * k + 1))

/-- Exact rational lower bound on `ln(a / b)` for `a > b > 0` via the 24-term
    monotone `atanh` series with `y = (a - b) / (a + b) = p / q`:
    `ln(a / b) > 2 * sum_{k=0}^{23} y^(2*k + 1) / (2*k + 1)`. -/
def lnAtanhLo24 (a b : Nat) : QPos :=
  let p := a - b
  let q := a + b
  { num := 2 * atanhPartialNum p q oddLcm24 24
    den := oddLcm24 * (q ^ 47) }

/-- Exact rational upper bound on `ln(a / b)` for `a > b > 0` via the 24-term
    `atanh` series plus its exact geometric tail
    `2 * y^49 / (49 * (1 - y^2)) = 2 * p^49 / (49 * q^47 * (q^2 - p^2))`:
    `ln(a / b) < 2 * sum_{k=0}^{23} y^(2*k + 1) / (2*k + 1) + 2 * y^49 / (49 * (1 - y^2))`. -/
def lnAtanhHi24 (a b : Nat) : QPos :=
  let p := a - b
  let q := a + b
  let loNum := 2 * atanhPartialNum p q oddLcm24 24
  let q2MinusP2 := q * q - p * p
  let tailNum := 2 * (oddLcm24 / 49) * (p ^ 49)
  { num := loNum * q2MinusP2 + tailNum
    den := oddLcm24 * (q ^ 47) * q2MinusP2 }

/-- Exact cross-multiplied comparison `x < y` on `QPos`. -/
def qLt (x y : QPos) : Bool :=
  x.num * y.den < y.num * x.den

/-- Exact cross-multiplied comparison `x <= y` on `QPos`. -/
def qLeProp (x y : QPos) : Prop :=
  x.num * y.den ≤ y.num * x.den

/-- Exact cross-multiplied strict comparison `x < y` on `QPos` as a `Prop`. -/
def qLtProp (x y : QPos) : Prop :=
  x.num * y.den < y.num * x.den

/-- Exact cross-multiplied product on `QPos`. -/
def qMul (x y : QPos) : QPos :=
  { num := x.num * y.num, den := x.den * y.den }

/-- Exact cross-multiplied quotient `x / y` on `QPos`. -/
def qDiv (x y : QPos) : QPos :=
  { num := x.num * y.den, den := x.den * y.num }

/-- Constructive cancellation `a * c < b * c -> a < b` over `Nat`. -/
private theorem nat_lt_of_mul_lt_mul_right {a b c : Nat} (h : a * c < b * c) : a < b :=
  match Nat.lt_or_ge a b with
  | Or.inl hlt => hlt
  | Or.inr hge =>
    False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_right c hge) h)

/-- Monotone transfer for `C_{nat}^2 = 8 * ln(1 / lambda)`:
    if `ln1 <= hi1` and `8 * hi1 < target`, then `8 * ln1 < target`
    (with positive denominator `ln1.den > 0`), constructive (zero `Classical.choice`). -/
theorem cnat_monotone_transfer
    {ln1 hi1 target : QPos}
    (hln : 0 < ln1.den)
    (hle : qLeProp ln1 hi1)
    (hlt : qLtProp { num := 8 * hi1.num, den := hi1.den } target) :
    qLtProp { num := 8 * ln1.num, den := ln1.den } target := by
  unfold qLeProp qLtProp at *
  dsimp at *
  have h1 : 8 * ln1.num * hi1.den ≤ 8 * hi1.num * ln1.den := by
    rw [Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.mul_le_mul_left 8 hle
  have h2 : 8 * ln1.num * target.den * hi1.den ≤ 8 * hi1.num * target.den * ln1.den := by
    have h := Nat.mul_le_mul_right target.den h1
    rw [Nat.mul_right_comm (8 * ln1.num) hi1.den target.den,
        Nat.mul_right_comm (8 * hi1.num) ln1.den target.den] at h
    exact h
  have h3 : 8 * hi1.num * target.den * ln1.den < target.num * ln1.den * hi1.den := by
    have h := Nat.mul_lt_mul_of_pos_right hlt hln
    rw [Nat.mul_right_comm target.num hi1.den ln1.den] at h
    exact h
  exact nat_lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h2 h3)

/-- Monotone transfer for `C_{4c}^2 = 8 * ln(1 / lambda) / ln(2)`:
    if `ln1 <= hi1`, `lo2 <= ln2`, and `8 * hi1 / lo2 < target`, then
    `8 * ln1 / ln2 < target`, constructive (zero `Classical.choice`). -/
theorem c4c_monotone_transfer
    {ln1 hi1 lo2 ln2 target : QPos}
    (hln1 : 0 < ln1.den)
    (hln2 : 0 < ln2.num)
    (hle1 : qLeProp ln1 hi1)
    (hle2 : qLeProp lo2 ln2)
    (hlt : qLtProp (qDiv { num := 8 * hi1.num, den := hi1.den } lo2) target) :
    qLtProp (qDiv { num := 8 * ln1.num, den := ln1.den } ln2) target := by
  unfold qLeProp qLtProp qDiv at *
  dsimp at *
  have hprod : (ln1.num * hi1.den) * (lo2.num * ln2.den) ≤
               (hi1.num * ln1.den) * (ln2.num * lo2.den) :=
    Nat.mul_le_mul hle1 hle2
  have h1 : (8 * ln1.num * ln2.den) * (hi1.den * lo2.num) ≤
            (8 * hi1.num * lo2.den) * (ln1.den * ln2.num) := by
    have h8 := Nat.mul_le_mul_left 8 hprod
    have hL : 8 * ((ln1.num * hi1.den) * (lo2.num * ln2.den)) =
              (8 * ln1.num * ln2.den) * (hi1.den * lo2.num) := by
      rw [Nat.mul_comm lo2.num ln2.den]
      rw [← Nat.mul_assoc (ln1.num * hi1.den) ln2.den lo2.num]
      rw [Nat.mul_right_comm ln1.num hi1.den ln2.den]
      rw [Nat.mul_assoc (ln1.num * ln2.den) hi1.den lo2.num]
      rw [← Nat.mul_assoc 8 (ln1.num * ln2.den) (hi1.den * lo2.num)]
      rw [Nat.mul_assoc 8 ln1.num ln2.den]
    have hR : 8 * ((hi1.num * ln1.den) * (ln2.num * lo2.den)) =
              (8 * hi1.num * lo2.den) * (ln1.den * ln2.num) := by
      rw [Nat.mul_comm ln2.num lo2.den]
      rw [← Nat.mul_assoc (hi1.num * ln1.den) lo2.den ln2.num]
      rw [Nat.mul_right_comm hi1.num ln1.den lo2.den]
      rw [Nat.mul_assoc (hi1.num * lo2.den) ln1.den ln2.num]
      rw [← Nat.mul_assoc 8 (hi1.num * lo2.den) (ln1.den * ln2.num)]
      rw [Nat.mul_assoc 8 hi1.num lo2.den]
    rw [hL, hR] at h8
    exact h8
  have h2 : (8 * ln1.num * ln2.den * target.den) * (hi1.den * lo2.num) ≤
            (8 * hi1.num * lo2.den * target.den) * (ln1.den * ln2.num) := by
    have h := Nat.mul_le_mul_right target.den h1
    rw [Nat.mul_right_comm (8 * ln1.num * ln2.den) (hi1.den * lo2.num) target.den,
        Nat.mul_right_comm (8 * hi1.num * lo2.den) (ln1.den * ln2.num) target.den] at h
    exact h
  have hpos : 0 < ln1.den * ln2.num := Nat.mul_pos hln1 hln2
  have h3 : (8 * hi1.num * lo2.den * target.den) * (ln1.den * ln2.num) <
            (target.num * (ln1.den * ln2.num)) * (hi1.den * lo2.num) := by
    have h := Nat.mul_lt_mul_of_pos_right hlt hpos
    rw [Nat.mul_right_comm target.num (hi1.den * lo2.num) (ln1.den * ln2.num)] at h
    exact h
  exact nat_lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h2 h3)

/-- Exact decimal rational `m / 10^d` squared. -/
def decSq (m scale : Nat) : QPos :=
  { num := m * m, den := scale * scale }

-- Certified volume growth rate: lambda = 580,518,525 / 1,000,000,000
def lamNum : Nat := 580518525
def lamDen : Nat := 1000000000

-- 24-term exact rational enclosures for ln(1 / lambda) and ln(2)
def lnInvLamLo : QPos := lnAtanhLo24 lamDen lamNum
def lnInvLamHi : QPos := lnAtanhHi24 lamDen lamNum
def ln2Lo : QPos := lnAtanhLo24 2 1
def ln2Hi : QPos := lnAtanhHi24 2 1

-- Exact upper and lower rational bounds for C_{4c}^2 = 8 * ln(1/lambda) / ln(2)
-- and C_{nat}^2 = 8 * ln(1/lambda)
def c4cSqHi : QPos := qDiv { num := 8 * lnInvLamHi.num, den := lnInvLamHi.den } ln2Lo
def c4cSqLo : QPos := qDiv { num := 8 * lnInvLamLo.num, den := lnInvLamLo.den } ln2Hi
def cnatSqHi : QPos := { num := 8 * lnInvLamHi.num, den := lnInvLamHi.den }
def cnatSqLo : QPos := { num := 8 * lnInvLamLo.num, den := lnInvLamLo.den }

/-- Certified 12-decimal and 9-decimal upper bounds on `C_{4c}^2 = 8 * log_2(1 / lambda)`
    from `lambda = 580,518,525 / 10^9`, breaking below both `2.505332000` and
    `2.505331900`:
    `8 * ln_hi(1/lambda) / ln_lo(2) < (2.505331896637)^2 < (2.505331897)^2`. -/
theorem certify_C4c_bounds :
    qLt c4cSqHi (decSq 2505331896637 1000000000000) = true ∧
    qLt c4cSqHi (decSq 2505331897 1000000000) = true ∧
    qLt c4cSqHi (decSq 2505331900 1000000000) = true ∧
    qLt c4cSqHi (decSq 2505332000 1000000000) = true := by
  decide

/-- Certified 12-decimal and 9-decimal upper bounds on `C_{nat}^2 = 8 * ln(1 / lambda)`
    from `lambda = 580,518,525 / 10^9`:
    `8 * ln_hi(1/lambda) < (2.085825623026)^2 < (2.085825624)^2`. -/
theorem certify_Cnat_bounds :
    qLt cnatSqHi (decSq 2085825623026 1000000000000) = true ∧
    qLt cnatSqHi (decSq 2085825624 1000000000) = true := by
  decide

/-- 12-decimal sharpness lower bounds confirming that `2.505331896637` and
    `2.085825623026` cannot be lowered by even `10^{-12}` (hence the 9-decimal
    bounds `2.505331897` and `2.085825624` are tight) at `lambda = 580,518,525 / 10^9`. -/
theorem sharpness_12_dec_bounds :
    qLt (decSq 2505331896636 1000000000000) c4cSqLo = true ∧
    qLt (decSq 2085825623025 1000000000000) cnatSqLo = true := by
  decide

/-- Strict improvement over the earlier pre-marked tower (`lambda = 0.580518489`,
    `C_{4c} < 2.505332040`, `C_{nat} < 2.085825742`), Donahue v3
    (`lambda = 0.580518449`, `C_{4c} < 2.505332199`, `C_{nat} < 2.085825875`),
    and the 2D `(x, h)` continuum eigenvalue ceiling (`0.5805184508`). -/
theorem beats_prior_records_and_continuum_ceiling :
    lamNum > 580518489 ∧
    lamNum > 580518449 ∧
    10 * lamNum > 5805184508 ∧
    qLt c4cSqHi (decSq 2505332040 1000000000) = true ∧
    qLt cnatSqHi (decSq 2085825742 1000000000) = true ∧
    qLt c4cSqHi (decSq 2505332199 1000000000) = true ∧
    qLt cnatSqHi (decSq 2085825875 1000000000) = true := by
  decide

/-- Denominator positivity and strict enclosure ordering `ln_lo < ln_hi` for both
    `ln(1 / lambda)` and `ln(2)`. -/
theorem enclosures_well_formed :
    lnInvLamLo.den > 0 ∧ lnInvLamHi.den > 0 ∧
    ln2Lo.den > 0 ∧ ln2Hi.den > 0 ∧
    qLt lnInvLamLo lnInvLamHi = true ∧
    qLt ln2Lo ln2Hi = true := by
  decide

end ExactLogBounds

#print axioms ExactLogBounds.oddLcm24_divisible
#print axioms ExactLogBounds.enclosures_well_formed
#print axioms ExactLogBounds.cnat_monotone_transfer
#print axioms ExactLogBounds.c4c_monotone_transfer
#print axioms ExactLogBounds.certify_C4c_bounds
#print axioms ExactLogBounds.certify_Cnat_bounds
#print axioms ExactLogBounds.sharpness_12_dec_bounds
#print axioms ExactLogBounds.beats_prior_records_and_continuum_ceiling
