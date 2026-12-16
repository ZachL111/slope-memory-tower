import Init
open Std Lean.Grind

namespace SlopeMemoryGeometry

section Algebra
variable {R : Type} [CommRing R]

/-- Generalized pre-marked slope surplus identity (Lemma 3.1, Case 1/2).
    For a pre-marked state of tier `k` (`t = 0`, `z = x`, `q_shift = 0`,
    `b_k = B - 2 * m_k * d_k`, `2 * a = B - g`, and
    `2 * u_sigma = (b_k - g) * x - 2 * sigma * d_k`), we have identically
    `2 * a * x - (2 * q_shift + 2 * u_sigma) = 2 * d_k * (sigma + m_k * x)`. -/
theorem premarked_surplus_identity
    {B g m_k d_k sigma x : R} :
    let twoA := B - g
    let b_k := B - 2 * m_k * d_k
    let twoQShift : R := 0
    let twoUSigma := (b_k - g) * x - 2 * sigma * d_k
    twoA * x - (twoQShift + twoUSigma) = 2 * d_k * (sigma + m_k * x) := by
  dsimp
  grind

/-- Marked-state slope surplus identity (Lemma 3.1, Case 1/2, `t > 0`).
    With `z = x + sigma * t`, `2 * q_shift = -g * sigma * t`,
    `b(t) = B * (1 - 3 * t) - 6 * delta`, `2 * a = B - g`, and
    `2 * u_sigma = (b(t) - g) * x - 2 * sigma * delta`, we have identically
    `2 * a * z - (2 * q_shift + 2 * u_sigma) = (B * t + 2 * delta) * (sigma + 3 * x)`. -/
theorem marked_surplus_identity
    {B g t delta sigma x : R} :
    let twoA := B - g
    let b_t := B * (1 - 3 * t) - 6 * delta
    let z := x + sigma * t
    let twoQShift := -g * sigma * t
    let twoUSigma := (b_t - g) * x - 2 * sigma * delta
    twoA * z - (twoQShift + twoUSigma) = (B * t + 2 * delta) * (sigma + 3 * x) := by
  dsimp
  grind

/-- Generalized linear-x lower-floor memory surplus identity (Section 1 and Lemma 3.1):
    defining `c_eff := c_base + gamma` and `alpha := 2 * m * gamma`, the linear-x
    child memory `h'(x', sigma') = 2 * sigma' * c_eff + alpha * x'` satisfies
    `h'(x', sigma') - 2 * sigma' * c_base = 2 * gamma * (sigma' + m * x')`
    (with `m = 3` on marked states and `m = m_k` on pre-marked tier `k`). -/
theorem linear_slope_memory_surplus_identity
    {c_base gamma m sigma' x' : R} :
    let c_eff := c_base + gamma
    let alpha := 2 * m * gamma
    let h' := 2 * sigma' * c_eff + alpha * x'
    h' - 2 * sigma' * c_base = 2 * gamma * (sigma' + m * x') := by
  dsimp
  grind

/-- Exact Case-1 cancellation for three pre-marked children sharing tier `k`
    (same `m_k, d_k`) with `sigma1 + sigma2 + sigma3 = 0` and
    `x1 + x2 + x3 = 0` (Lemma 3.2 and Lemma 3.1, Case 1). -/
theorem premarked_case1_cancellation
    {B g m_k d_k sigma1 sigma2 sigma3 x1 x2 x3 : R}
    (hsig : sigma1 + sigma2 + sigma3 = 0)
    (hx : x1 + x2 + x3 = 0) :
    let b_k := B - 2 * m_k * d_k
    let u1 := (b_k - g) * x1 - 2 * sigma1 * d_k
    let u2 := (b_k - g) * x2 - 2 * sigma2 * d_k
    let u3 := (b_k - g) * x3 - 2 * sigma3 * d_k
    u1 + u2 + u3 = 0 := by
  dsimp
  grind

/-- Exact Case-1 cancellation for three marked children sharing `(t, delta)`
    with `sigma1 + sigma2 + sigma3 = 0` and `x1 + x2 + x3 = 0`. -/
theorem marked_case1_cancellation
    {B g t delta sigma1 sigma2 sigma3 x1 x2 x3 : R}
    (hsig : sigma1 + sigma2 + sigma3 = 0)
    (hx : x1 + x2 + x3 = 0) :
    let b_t := B * (1 - 3 * t) - 6 * delta
    let s1 := -g * sigma1 * t + ((b_t - g) * x1 - 2 * sigma1 * delta)
    let s2 := -g * sigma2 * t + ((b_t - g) * x2 - 2 * sigma2 * delta)
    let s3 := -g * sigma3 * t + ((b_t - g) * x3 - 2 * sigma3 * delta)
    s1 + s2 + s3 = 0 := by
  dsimp
  grind

/-- Exact Carry `-1` conservation of `z'` in Lemma 3.2 (scaled by `3` to avoid
    division): on two direct branches (`3 * z'_i = 3 * g * z + 6 * w_i - 1`)
    and one reflected branch (`3 * z'_2 = -6 * g * z + 8 - 12 * w_2`),
    `w_1 + w_3 - 2 * w_2 = -1` implies `3 * (z'_1 + z'_3 + z'_2) = 0`. -/
theorem carry_minus_one_z_sum
    {g z w1 w2 w3 : R}
    (hcarry : w1 + w3 - 2 * w2 = -1) :
    let tz1 := 3 * g * z + 6 * w1 - 1
    let tz3 := 3 * g * z + 6 * w3 - 1
    let tz2 := -6 * g * z + 8 - 12 * w2
    tz1 + tz3 + tz2 = 0 := by
  dsimp
  grind

/-- Exact Case-1 cancellation of linear-x child memory in Lemma 3.2 and Lemma 3.1:
    whenever all three children share a common parent and therefore a common
    `(t', f_common, alpha)` (covering marked `f_common = 2 * c_eff(t'), alpha = alpha(t')`,
    pre-marked `f_common = 2 * c_{eff,k'}, alpha = alpha_{k'}`, and unmarked
    `f_common = -kappa * x, alpha = 0`) with `h'_i = sigma'_i * f_common + alpha * x'_i`,
    `sum sigma'_i = 0`, and `sum x'_i = 0`, both `sum h'_i = 0` and
    `sum (2 * q_shift'_i + h'_i) = 0` hold identically. -/
theorem linear_slope_case1_cancellation
    {g t' f_common alpha sigma1 sigma2 sigma3 x1 x2 x3 : R}
    (hsig : sigma1 + sigma2 + sigma3 = 0)
    (hx : x1 + x2 + x3 = 0) :
    let h1 := sigma1 * f_common + alpha * x1
    let h2 := sigma2 * f_common + alpha * x2
    let h3 := sigma3 * f_common + alpha * x3
    let q1 := -g * sigma1 * t'
    let q2 := -g * sigma2 * t'
    let q3 := -g * sigma3 * t'
    h1 + h2 + h3 = 0 ∧ (q1 + h1) + (q2 + h2) + (q3 + h3) = 0 := by
  dsimp
  grind

/-- Lemma 3.3 exact square-defect identity (scaled by `2`):
    with `m = w1 + w3 - 2 * w2`, we have
    `2 * (w1^2 + w3^2 - 2 * w2^2) = (w1 - w3)^2 + 4 * m * w2 + m^2`. -/
theorem square_defect_identity {w1 w2 w3 : R} :
    let m := w1 + w3 - 2 * w2
    2 * (w1 * w1 + w3 * w3 - 2 * w2 * w2) =
      (w1 - w3) * (w1 - w3) + 4 * m * w2 + m * m := by
  dsimp
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Lemma 3.1 Case 2 nonnegativity of the pre-marked slope surplus for both
    Phase I (`d_k = 0`) and Phase II (`d_k > 0`) when `sigma = 1` and
    `1 + m_k * x > 0` (`x > -1 / m_k`), and strict positivity on Phase II. -/
theorem premarked_case2_surplus_bounds
    {B g m_k d_k x : R}
    (hd : 0 ≤ d_k)
    (hx : 0 < 1 + m_k * x) :
    let twoA := B - g
    let b_k := B - 2 * m_k * d_k
    let twoUPlus := (b_k - g) * x - 2 * d_k
    0 ≤ twoA * x - twoUPlus ∧ (0 < d_k → 0 < twoA * x - twoUPlus) := by
  have hx0 : 0 ≤ 1 + m_k * x := le_of_lt hx
  have hnonneg : 0 ≤ d_k * (1 + m_k * x) := OrderedRing.mul_nonneg hd hx0
  dsimp
  constructor
  · grind
  · intro hdpos
    have hpos : 0 < d_k * (1 + m_k * x) := OrderedRing.mul_pos hdpos hx
    grind

/-- Lemma 3.1 Case 2 strict positivity of the marked slope surplus when
    `sigma = 1`, `B * t + 2 * delta > 0`, and `1 + 3 * x > 0` (`x > -1/3`). -/
theorem marked_case2_strict_positivity
    {B g t delta x : R}
    (hcoef : 0 < B * t + 2 * delta)
    (hx : 0 < 1 + 3 * x) :
    let twoA := B - g
    let b_t := B * (1 - 3 * t) - 6 * delta
    let z := x + t
    let twoQShift := -g * t
    let twoUPlus := (b_t - g) * x - 2 * delta
    0 < twoA * z - (twoQShift + twoUPlus) := by
  have h1 : 0 < (B * t + 2 * delta) * (1 + 3 * x) := OrderedRing.mul_pos hcoef hx
  dsimp
  grind

/-- Lemma 3.1 Case 2 strict positivity of the linear-x lower-floor memory
    surplus on direct children (`sigma' = 1`): whenever `gamma > 0` and
    `1 + m * x' > 0`, `h'(x', +1) = 2 * c_eff + alpha * x' > 2 * c_base`. -/
theorem linear_slope_case2_strict_positivity
    {c_base gamma m x' : R}
    (hgam : 0 < gamma)
    (hx : 0 < 1 + m * x') :
    let c_eff := c_base + gamma
    let alpha := 2 * m * gamma
    2 * c_base < 2 * c_eff + alpha * x' := by
  have h1 : 0 < gamma * (1 + m * x') := OrderedRing.mul_pos hgam hx
  dsimp
  grind

/-- Heterogeneous Lemma 3.1 (H3) assembly across arbitrary mixtures of unmarked,
    Phase-I pre-marked, Phase-II pre-marked, and marked children: if
    `z1 + z2 + z3 = 0` and every child has nonnegative surplus
    `2 * a * z_i - s_i >= 0`, then `s1 + s2 + s3 <= 0`. -/
theorem heterogeneous_case2_H3
    {twoA z1 z2 z3 s1 s2 s3 : R}
    (hz : z1 + z2 + z3 = 0)
    (h1 : 0 ≤ twoA * z1 - s1)
    (h2 : 0 ≤ twoA * z2 - s2)
    (h3 : 0 ≤ twoA * z3 - s3) :
    s1 + s2 + s3 ≤ 0 := by
  have hmul : twoA * z1 + twoA * z2 + twoA * z3 = 0 := by
    have : twoA * (z1 + z2 + z3) = twoA * 0 := congrArg (twoA * ·) hz
    grind
  grind

/-- Unified Lemma 3.1 (H2) memory safety on direct children (`sigma'_i = 1`)
    retaining the exact `-g * t'_i` marked budget inside `2 * q_shift'_i + h'_i`:
    from `kappa >= 0`, `x1 + x2 + x3 <= 0`, and termwise
    `-kappa * x_i <= q'_i + h'_i` (where `q'_i = 2 * q_shift'_i`), we obtain
    `sum (q'_i + h'_i) >= 0`. -/
theorem memory_safety_case2_H2
    {kappa x1 x2 x3 q1' q2' q3' h1' h2' h3' : R}
    (hkap : 0 ≤ kappa)
    (hx : x1 + x2 + x3 ≤ 0)
    (hh1 : -kappa * x1 ≤ q1' + h1')
    (hh2 : -kappa * x2 ≤ q2' + h2')
    (hh3 : -kappa * x3 ≤ q3' + h3') :
    0 ≤ (q1' + h1') + (q2' + h2') + (q3' + h3') := by
  have hneg : 0 ≤ -(x1 + x2 + x3) := by grind
  have hm : 0 ≤ kappa * (-(x1 + x2 + x3)) := OrderedRing.mul_nonneg hkap hneg
  grind

/-- Exact `b(0)`-tightened parent lower bound monotonicity (Section 2):
    when `z_thr - 4 * d0 > 0`, `0 < b_t <= b0`, and `d_t <= d0`, cross-multiplication
    yields `(z_thr - 4 * d0) * b_t <= (z_thr - 4 * d_t) * b0`, so
    `F_{z_thr}(t) = (z_thr - 4 * delta(t)) / b(t)` attains its minimum at `t = 0`. -/
theorem b0_tightened_parent_monotonicity
    {z_thr d0 d_t b0 b_t : R}
    (hz : 0 < z_thr - 4 * d0)
    (hbt_pos : 0 < b_t)
    (hb_dec : b_t ≤ b0)
    (hd_dec : d_t ≤ d0) :
    (z_thr - 4 * d0) * b_t ≤ (z_thr - 4 * d_t) * b0 := by
  have hb0_pos : 0 ≤ b0 := le_of_lt (lt_of_lt_of_le hbt_pos hb_dec)
  have h1 : 0 ≤ (z_thr - 4 * d0) * (b0 - b_t) :=
    OrderedRing.mul_nonneg (le_of_lt hz) (by grind)
  have h2 : 0 ≤ (d0 - d_t) * b0 :=
    OrderedRing.mul_nonneg (by grind) hb0_pos
  grind

/-- Exact affine-vs-convex endpoint theorem for the marked memory budget
    `-g * t + 2 * c_base(t) >= -kappa * x_min(1/2 + t)` across all `t in [0, T]`
    (Lemma 3.1, Item 2): for any parent class `(bp, dp)` (`bp > 0`), the affine
    LHS `bp * (-g * t + 2 * c_base(t))` dominates the affine RHS
    `-kappa * (half + t - 4 * dp)` at every `t in [0, T]` as soon as it
    dominates at both endpoints `t = 0` and `t = T` (proved over any ordered
    commutative ring with no division required). -/
theorem marked_memory_affine_endpoint_theorem
    {T t g kappa half bp dp cb0 cbT cb_t : R}
    (hT : 0 < T)
    (ht0 : 0 ≤ t)
    (htT : t ≤ T)
    (hcb : T * cb_t = (T - t) * cb0 + t * cbT)
    (hend0 : -kappa * (half - 4 * dp) ≤ bp * (2 * cb0))
    (hendT : -kappa * (half + T - 4 * dp) ≤ bp * (-g * T + 2 * cbT)) :
    -kappa * (half + t - 4 * dp) ≤ bp * (-g * t + 2 * cb_t) := by
  have hdiff0 : 0 ≤ bp * (2 * cb0) - (-kappa * (half - 4 * dp)) := by grind
  have hdiffT : 0 ≤ bp * (-g * T + 2 * cbT) - (-kappa * (half + T - 4 * dp)) := by grind
  have hTmt : 0 ≤ T - t := by grind
  have hw0 : 0 ≤ (T - t) * (bp * (2 * cb0) - (-kappa * (half - 4 * dp))) :=
    OrderedRing.mul_nonneg hTmt hdiff0
  have hwT : 0 ≤ t * (bp * (-g * T + 2 * cbT) - (-kappa * (half + T - 4 * dp))) :=
    OrderedRing.mul_nonneg ht0 hdiffT
  have hscaled :
      T * (-kappa * (half + t - 4 * dp)) ≤ T * (bp * (-g * t + 2 * cb_t)) := by
    have hmul_bp : bp * (T * cb_t) = bp * ((T - t) * cb0 + t * cbT) :=
      congrArg (bp * ·) hcb
    grind
  match Classical.em (-kappa * (half + t - 4 * dp) ≤ bp * (-g * t + 2 * cb_t)) with
  | Or.inl hok => exact hok
  | Or.inr hlt =>
    have hstrict : bp * (-g * t + 2 * cb_t) < -kappa * (half + t - 4 * dp) := by
      grind
    have hpos : 0 < (-kappa * (half + t - 4 * dp)) - bp * (-g * t + 2 * cb_t) := by
      grind
    have hcontra : 0 < T * ((-kappa * (half + t - 4 * dp)) - bp * (-g * t + 2 * cb_t)) :=
      OrderedRing.mul_pos hT hpos
    grind

end Algebra

section ExactTierCertificate

/-- Exact natural-number representation of all 31 dual-phase pre-marked tiers
    (`15` Phase I + `16` Phase II) and global geometry parameters at `n = 73,728`.
    Every negative constant is stored by its exact positive magnitude
    (`g = -gAbs`, `c_eff_k = -ceAbs_k`, `c_eff_0 = -ce0Abs`), so every rational
    inequality is verified by exact cross-multiplication in Lean 4's GMP-backed
    `Nat` kernel with zero axioms and zero floating-point operations. -/
private def nVal : Nat := 73728
private def j0Val : Nat := 27162
private def j1Val : Nat := 31052
private def qVal : Nat := 666
private def jPreStart : Nat := 30432
private def preWidth : Nat := 20
private def KPre : Nat := 31

-- B = n / (2 * j1) = 9216 / 7763
private def BNum : Nat := 9216
private def BDen : Nat := 7763
-- a = n / (4 * j0) = 1024 / 1509
private def aNum : Nat := 1024
private def aDen : Nat := 1509
-- g = B - 2*a < 0; positive magnitude gAbs = 2*a - B = 1991680 / 11714367
private def gAbsNum : Nat := 2 * aNum * BDen - BNum * aDen
private def gDen : Nat := BDen * aDen
-- T = q * B / n = 333 / 31052
private def TNum : Nat := 333
private def TDen : Nat := 31052
-- kappa = 74 / 10000
private def kapNum : Nat := 74
private def kapDen : Nat := 10000
-- d0 = 195 / 100000 = 1950 / 10^6
private def d0Ppm : Nat := 1950
-- Marked linear-x slopes: a0 = 85 / 10000 = 8500 / 10^6, aT = 9 / 10000 = 900 / 10^6
private def a0Ppm : Nat := 8500
private def aTPpm : Nat := 900
-- Marked c_eff(0) = -132 / 10^6, c_eff(T) = 0
private def ce0AbsPpm : Nat := 132
private def ppm : Nat := 1000000

-- All 31 dual-phase pre-marked tiers: (js, je, d_k_ppm, c_eff_k_abs_ppm, alpha_k_ppm)
private def preTiersData : List (Nat × Nat × Nat × Nat × Nat) := [
  (30432, 30452,    0, 1110, 2371),
  (30452, 30472,    0, 1071, 2610),
  (30472, 30492,    0, 1032, 2847),
  (30492, 30512,    0,  993, 3081),
  (30512, 30532,    0,  955, 3312),
  (30532, 30552,    0,  917, 3541),
  (30552, 30572,    0,  880, 3768),
  (30572, 30592,    0,  844, 3991),
  (30592, 30612,    0,  808, 4212),
  (30612, 30632,    0,  772, 4431),
  (30632, 30652,    0,  737, 4647),
  (30652, 30672,    0,  703, 4860),
  (30672, 30692,    0,  669, 5071),
  (30692, 30712,    0,  635, 5279),
  (30712, 30732,    0,  602, 5485),
  (30732, 30752,   61,  570, 5688),
  (30752, 30772,  183,  538, 5888),
  (30772, 30792,  305,  507, 6086),
  (30792, 30812,  427,  476, 6281),
  (30812, 30832,  548,  445, 6473),
  (30832, 30852,  670,  415, 6663),
  (30852, 30872,  792,  386, 6850),
  (30872, 30892,  914,  357, 7035),
  (30892, 30912, 1036,  329, 7217),
  (30912, 30932, 1158,  301, 7397),
  (30932, 30952, 1280,  273, 7574),
  (30952, 30972, 1402,  246, 7748),
  (30972, 30992, 1523,  220, 7920),
  (30992, 31012, 1645,  194, 8089),
  (31012, 31032, 1767,  168, 8255),
  (31032, 31052, 1889,  143, 8419)
]

-- Reduced positive rational pair helper (gcd-reduced for fast kernel decide)
private def mkQ (n d : Nat) : Nat × Nat :=
  let g := Nat.gcd n d
  (n / g, d / g)

-- Exact b(0) = B - 6 * d0
private def b0Q : Nat × Nat :=
  mkQ (BNum * ppm - 6 * d0Ppm * BDen) (BDen * ppm)

-- Exact b_j = B - 2 * m_j * d_j for a tier (js, je, dkPpm, _, _)
-- Since z_j = js / (2*j1), 5/6 - z_j = (5*j1 - 3*js) / (6*j1), so m_j = (6*j1) / (5*j1 - 3*js).
private def tierBkQ (js dkPpm : Nat) : Nat × Nat :=
  let mkNum := 6 * j1Val
  let mkDen := 5 * j1Val - 3 * js
  mkQ (BNum * mkDen * ppm - 2 * mkNum * dkPpm * BDen) (BDen * mkDen * ppm)

-- All 33 reachable parent classes (bpNum, bpDen, dpPpm):
--   unmarked (B, 0), marked at t = 0 (b(0), d0), and all 31 pre-marked tiers (b_j, d_j).
private def all33Parents : List (Nat × Nat × Nat) :=
  let (b0N, b0D) := b0Q
  (BNum, BDen, 0) :: (b0N, b0D, d0Ppm) ::
    preTiersData.map (fun (js, _, dkPpm, _, _) =>
      let (bkN, bkD) := tierBkQ js dkPpm
      (bkN, bkD, dkPpm))

-- Exact check of a single pre-marked tier (0-indexed position idx, tuple (js, je, dkPpm, cekAbsPpm, alkPpm))
private def checkOneTier (idx : Nat) (t : Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (js, je, dkPpm, cekAbsPpm, alkPpm) := t
  let twoJ1 := 2 * j1Val
  let fiveJ1 := 5 * j1Val
  let sixJ1 := 6 * j1Val
  -- Contiguous partition & dual-phase structure (Phase I: idx < 15, d_k = 0; Phase II: idx >= 15, d_k > 0)
  let okPart : Bool :=
    js == jPreStart + preWidth * idx &&
    je == js + preWidth &&
    3 * js < fiveJ1 && 3 * je < fiveJ1 &&
    (if idx < 15 then dkPpm == 0 else dkPpm > 0)
  let mkNum := sixJ1
  let mkDen := fiveJ1 - 3 * js
  let mk1Num := sixJ1
  let mk1Den := fiveJ1 - 3 * je
  -- b_k = B - 2 * m_k * d_k
  let bkPosLhs := BNum * mkDen * ppm
  let bkPosRhs := 2 * mkNum * dkPpm * BDen
  let (bkNum, bkDen) := tierBkQ js dkPpm
  -- Parameter ranges: 28/10 < m_k < 3, 0 <= d_k <= d_0 < 1/32, 0 < alpha_k <= a0 < 1/20,
  -- g + alpha_k < -3/20, c_eff_k <= 0, 113/100 < b_k <= B
  let okRanges : Bool :=
    bkPosRhs < bkPosLhs &&
    28 * mkDen < 10 * mkNum && mkNum < 3 * mkDen &&
    dkPpm <= d0Ppm && 32 * dkPpm < ppm &&
    0 < alkPpm && alkPpm <= a0Ppm && 20 * alkPpm < ppm &&
    alkPpm * gDen < gAbsNum * ppm &&
    20 * (gAbsNum * ppm - alkPpm * gDen) > 3 * gDen * ppm &&
    cekAbsPpm <= 1110 &&
    113 * bkDen < 100 * bkNum && bkNum * BDen <= BNum * bkDen
  -- c_base_k = c_eff_k - alpha_k / (2 * m_k) = -cbkAbs
  let (cbkAbsNum, cbkAbsDen) :=
    mkQ (2 * cekAbsPpm * mkNum + alkPpm * mkDen) (2 * ppm * mkNum)
  -- Exact b(0)-tightened memory legality across ALL 33 parent classes:
  -- For every parent class (bp, dp), x_par_lb = (z_k - 4*dp)/bp > 2/5 and
  -- 2 * c_base_k >= -kappa * x_par_lb  <=>  2 * cbkAbs <= kappa * (z_k - 4*dp)/bp
  let okMemAll33 : Bool :=
    all33Parents.all (fun (bpNum, bpDen, dpPpm) =>
      let z4Lhs := js * ppm
      let z4Rhs := 4 * dpPpm * twoJ1
      let numX := (z4Lhs - z4Rhs) * bpDen
      let denX := twoJ1 * ppm * bpNum
      z4Rhs < z4Lhs &&
      5 * numX > 2 * denX &&
      2 * cbkAbsNum * kapDen * denX <= kapNum * numX * cbkAbsDen)
  -- Lemma 3.3 height gap for both sig = +1 and sig = -2:
  -- sig * c_eff_k + alpha_k * (-1/2) / 2 > -1/10
  let okGap : Bool :=
    10 * (4 * cekAbsPpm + alkPpm) < 4 * ppm &&
    10 * alkPpm < 4 * ppm + 80 * cekAbsPpm
  -- Plateau reachability x_top(k, sig) < u_top_min(k, sig) for sig in {+1, -2}:
  -- 1/2 + T + 2*sig*d_k
  let topBase := TDen * ppm + 2 * TNum * ppm
  let topDen := 2 * TDen * ppm
  let topPosNum := topBase + 4 * dkPpm * TDen
  let topNegRhs := 8 * dkPpm * TDen
  let topNegNum := topBase - topNegRhs
  let okTopPos : Bool :=
    mkDen < mkNum && topPosNum * bkDen * mkNum < (mkNum - mkDen) * topDen * bkNum
  let okTopNeg : Bool :=
    topNegRhs < topBase && topNegNum * bkDen * mk1Num < 2 * mk1Den * topDen * bkNum
  -- x_pre1(k, sig) = (z_1 + 2*sig*d_k) / b_k <= 1/2  =>  unmarked child has |h'| <= kappa
  let pre1Base := jPreStart * ppm
  let pre1Den := twoJ1 * ppm
  let pre1PosNum := pre1Base + 2 * dkPpm * twoJ1
  let pre1NegRhs := 4 * dkPpm * twoJ1
  let pre1NegNum := pre1Base - pre1NegRhs
  let okPre1 : Bool :=
    2 * pre1PosNum * bkDen <= pre1Den * bkNum &&
    pre1NegRhs < pre1Base &&
    2 * pre1NegNum * bkDen <= pre1Den * bkNum
  -- Exact child upper-domain bounds A(u_lo) + 1 < 5/6 and A(-1/3) + 1 < 5/6 for sig in {+1, -2}
  -- With gkAbs = gAbs - alpha_k > 0:
  --   sig = +1: gkAbs / m_k < 1/6 + 2*cekAbs  and  gkAbs / 3 < 1/6 + 2*cekAbs
  --   sig = -2: gkAbs * (1 - 2/m_{k+1}) + 4*cekAbs < 1/6  and  gkAbs / 3 + 4*cekAbs < 1/6
  let (gkAbsNum, gkAbsDen) := mkQ (gAbsNum * ppm - alkPpm * gDen) (gDen * ppm)
  let okDom : Bool :=
    2 * mk1Den < mk1Num &&
    6 * gkAbsNum * mkDen * ppm < (ppm + 12 * cekAbsPpm) * gkAbsDen * mkNum &&
    2 * gkAbsNum * ppm < (ppm + 12 * cekAbsPpm) * gkAbsDen &&
    6 * (gkAbsNum * (mk1Num - 2 * mk1Den) * ppm + 4 * cekAbsPpm * gkAbsDen * mk1Num)
      < gkAbsDen * mk1Num * ppm &&
    2 * gkAbsNum * ppm + 24 * cekAbsPpm * gkAbsDen < gkAbsDen * ppm
  okPart && okRanges && okMemAll33 && okGap && okTopPos && okTopNeg && okPre1 && okDom

private def checkAll31Tiers : Bool :=
  preTiersData.length == KPre &&
  all33Parents.length == KPre + 2 &&
  (preTiersData.zip (List.range KPre)).all (fun (t, idx) => checkOneTier idx t)

/-- Exact kernel-checked verification of all 31 dual-phase pre-marked tiers
    (`15` Phase I with `d_k = 0`, `16` Phase II with `d_k > 0`, `alpha_k > 0`
    throughout): contiguous partition of `[30432, 31052]`, parameter ranges,
    exact `b(0)`-tightened memory legality `2 * c_{base,k} >= -kappa * x_min(z_k)`
    across all 33 parent classes, Lemma 3.3 height gap, plateau reachability,
    `x_pre1 <= 1/2`, and child upper-domain bounds `A(u_lo) + 1 < 5/6`. -/
theorem all_31_tiers_memory_and_geometry : checkAll31Tiers = true := by
  decide

-- Exact check of marked memory legality -g*t + 2*c_base(t) >= -kappa * x_min(1/2 + t)
-- at BOTH endpoints t = 0 and t = T across ALL 33 reachable parent classes!
private def checkMarkedMemoryAll33 : Bool :=
  -- At t = 0: z_m = 1/2, 2*c_base(0) = -2*(ce0Abs + a0/6) = -(2*ce0Abs + a0/3)
  let (cb0TwoAbsNum, cb0TwoAbsDen) := mkQ (6 * ce0AbsPpm + a0Ppm) (3 * ppm)
  -- At t = T: z_m = 1/2 + T, -g*T + 2*c_base(T) = gAbs*T - aT/3
  -- First verify gAbs*T > aT/3 (strictly positive LHS at t = T!)
  let okPosT : Bool := aTPpm * gDen * TDen < 3 * gAbsNum * TNum * ppm
  let okEnd0 : Bool :=
    all33Parents.all (fun (bpNum, bpDen, dpPpm) =>
      let z4Lhs := ppm
      let z4Rhs := 8 * dpPpm
      let numX := (z4Lhs - z4Rhs) * bpDen
      let denX := 2 * ppm * bpNum
      z4Rhs < z4Lhs &&
      5 * numX > 2 * denX &&
      cb0TwoAbsNum * kapDen * denX <= kapNum * numX * cb0TwoAbsDen)
  let okEndT : Bool :=
    all33Parents.all (fun (bpNum, bpDen, dpPpm) =>
      -- 1/2 + T - 4*dp = ((TDen + 2*TNum)*ppm - 8*dpPpm*TDen) / (2*TDen*ppm)
      let z4Lhs := (TDen + 2 * TNum) * ppm
      let z4Rhs := 8 * dpPpm * TDen
      let numX := (z4Lhs - z4Rhs) * bpDen
      let denX := 2 * TDen * ppm * bpNum
      z4Rhs < z4Lhs &&
      5 * numX > 2 * denX)
  okPosT && okEnd0 && okEndT

/-- Exact kernel-checked verification of marked-state memory legality
    `-g * t + 2 * c_base(t) >= -kappa * x_min(1/2 + t)` at both endpoints
    `t = 0` and `t = T` across all 33 parent classes (which by
    `marked_memory_affine_endpoint_theorem` certifies every real `t in [0, T]`). -/
theorem marked_memory_all_33_parents : checkMarkedMemoryAll33 = true := by
  decide

-- Exact check of selector p-independence on z_eff >= z_1 across ALL 33 parent classes:
-- With x_par_lb(z_1) = (z_1 - 4*dp)/bp, verify:
--   z_1 + gAbs * x_par_lb > 1/2 + kappa
--   z_1 + (gAbs - alpha_max) * x_par_lb > 1/2 + 4 * max_abs_ce
-- where alpha_max = a0Ppm / 10^6 = 8500 / 10^6 and max_abs_ce = 1110 / 10^6.
private def checkSelectorAll33 : Bool :=
  let twoJ1 := 2 * j1Val
  let maxAbsCePpm := 1110
  let (gEffMinNum, gEffMinDen) := mkQ (gAbsNum * ppm - a0Ppm * gDen) (gDen * ppm)
  a0Ppm * gDen < gAbsNum * ppm &&
  all33Parents.all (fun (bpNum, bpDen, dpPpm) =>
    let z4Lhs := jPreStart * ppm
    let z4Rhs := 4 * dpPpm * twoJ1
    let (x1N, x1D) := mkQ ((z4Lhs - z4Rhs) * bpDen) (twoJ1 * ppm * bpNum)
    -- Unmarked: jPreStart/twoJ1 + gAbs * x1 > 1/2 + kappa
    let okUnm :=
      2 * jPreStart * gDen * x1D * kapDen + 2 * gAbsNum * x1N * twoJ1 * kapDen >
        twoJ1 * gDen * x1D * (kapDen + 2 * kapNum)
    -- Pre-marked / Marked: jPreStart/twoJ1 + (gAbs - alpha_max) * x1 > 1/2 + 4 * max_abs_ce
    let okPM :=
      2 * jPreStart * gEffMinDen * x1D * ppm + 2 * gEffMinNum * x1N * twoJ1 * ppm >
        twoJ1 * gEffMinDen * x1D * (ppm + 8 * maxAbsCePpm)
    z4Rhs < z4Lhs && 5 * x1N > 2 * x1D && okUnm && okPM)

/-- Exact kernel-checked verification of global parameter identities,
    strictly decreasing `b(t)` (`b'(t) < 0`), selector `p`-independence on
    `z_eff >= z_1` across all 33 parent classes, Lemma 3.3 no-wraparound
    `w in (-1/10, 9/10)` across both branches of `p` and both `sigma in {+1, -2}`,
    and all four two-region chord inequalities at `n = 73,728` and
    `Lambda - lambda = 2.0e-10` with curvature bounds `6/5` (`x <= 0`) and
    `7/2` (`x >= 0`). -/
theorem selector_nowrap_and_chord_geometry :
    -- Exact definitions of B, a, T, sign of g = B - 2*a < 0, and b'(t) < 0
    BNum * (2 * j1Val) = nVal * BDen ∧
    aNum * (4 * j0Val) = nVal * aDen ∧
    TNum * (2 * j1Val) = qVal * TDen ∧
    BNum * aDen < 2 * aNum * BDen ∧
    -- b'(t) = -(3*B - 6*d0/T) < 0 and b(T) > 113/100
    6 * d0Ppm * BDen * TDen < 3 * BNum * ppm * TNum ∧
    6 * d0Ppm * BDen < BNum * ppm ∧
    3 * TNum < TDen ∧
    113 * BDen * TDen < 100 * BNum * (TDen - 3 * TNum) ∧
    -- Marked slope bounds: 0 < aT <= a0 < 1/20 and g + a0 < -3/20
    0 < aTPpm ∧ aTPpm ≤ a0Ppm ∧ 20 * a0Ppm < ppm ∧
    20 * (gAbsNum * ppm - a0Ppm * gDen) > 3 * gDen * ppm ∧
    -- Selector p-independence across all 33 parent classes
    checkSelectorAll33 = true ∧
    -- Lemma 3.3 no-wraparound upper bound w < 9/10 on BOTH branches of p:
    --   Branch 1 (min-branch): 3/4 + (T + (5/6)*gAbs)/2 + gAbs*T < 9/10
    --             <=> 20 * (6*T + 5*gAbs + 12*gAbs*T) < 36
    20 * (6 * TNum * gDen + 5 * gAbsNum * TDen + 12 * gAbsNum * TNum) < 36 * TDen * gDen ∧
    --   Branch 2 (p_min-branch): both kappa/2 and (2*max_abs_ce + (5/12)*alpha_max)
    --             satisfy 3/4 + p_min_ub + gAbs*T < 9/10
    20 * (kapNum * gDen * TDen + 2 * kapDen * gAbsNum * TNum) < 6 * kapDen * gDen * TDen ∧
    20 * ((24 * 1110 + 5 * a0Ppm) * gDen * TDen + 12 * ppm * gAbsNum * TNum)
      < 36 * ppm * gDen * TDen ∧
    -- Lemma 3.3 lower bound w > -1/10 on unmarked and marked states (t in {0, T}, sig in {+1, -2}):
    10 * kapNum < 2 * kapDen ∧
    10 * (6 * ce0AbsPpm + a0Ppm) < 6 * ppm ∧
    10 * aTPpm < 6 * ppm ∧
    10 * (6 * gAbsNum * TNum * ppm + aTPpm * gDen * TDen) < 6 * ppm * gDen * TDen ∧
    -- Jump-cell derivative jump cap: B * (1/2000000) / 2 < 1/1000000 <=> B < 4
    BNum < 4 * BDen ∧
    -- Four exact two-region chord-allowance inequalities at n = 73,728,
    -- Lambda - lambda = 20 / 10^11, Lip_neg < 6/5, Lip_pos < 7/2, jump <= 10^{-6}:
    let gapNum : Nat := 20
    let gapDen : Nat := 100000000000
    -- 1. Smooth x <= 0: (6/5)/(8*n^2) <= (3/20) * gap
    6 * 20 * gapDen ≤ 5 * 8 * nVal * nVal * 3 * gapNum ∧
    -- 2. Smooth x >= 0: (7/2)/(8*n^2) <= (3/5) * gap
    7 * 5 * gapDen ≤ 2 * 8 * nVal * nVal * 3 * gapNum ∧
    -- 3. Jump cells x_{U,k}: (6/5)/(8*n^2) + 1/(4*10^6*n) <= (2/5) * gap
    (6 * 1000000 + 10 * nVal) * 5 * gapDen ≤ 40 * nVal * nVal * 1000000 * 2 * gapNum ∧
    -- 4. Jump cells x_{E,k}, x_dagger: (7/2)/(8*n^2) + 1/(4*10^6*n) <= (3/4) * gap
    (7 * 1000000 + 4 * nVal) * 4 * gapDen ≤ 16 * nVal * nVal * 1000000 * 3 * gapNum := by
  decide

end ExactTierCertificate

end SlopeMemoryGeometry

#print axioms SlopeMemoryGeometry.premarked_surplus_identity
#print axioms SlopeMemoryGeometry.marked_surplus_identity
#print axioms SlopeMemoryGeometry.linear_slope_memory_surplus_identity
#print axioms SlopeMemoryGeometry.premarked_case1_cancellation
#print axioms SlopeMemoryGeometry.marked_case1_cancellation
#print axioms SlopeMemoryGeometry.carry_minus_one_z_sum
#print axioms SlopeMemoryGeometry.linear_slope_case1_cancellation
#print axioms SlopeMemoryGeometry.square_defect_identity
#print axioms SlopeMemoryGeometry.premarked_case2_surplus_bounds
#print axioms SlopeMemoryGeometry.marked_case2_strict_positivity
#print axioms SlopeMemoryGeometry.linear_slope_case2_strict_positivity
#print axioms SlopeMemoryGeometry.heterogeneous_case2_H3
#print axioms SlopeMemoryGeometry.memory_safety_case2_H2
#print axioms SlopeMemoryGeometry.b0_tightened_parent_monotonicity
#print axioms SlopeMemoryGeometry.marked_memory_affine_endpoint_theorem
#print axioms SlopeMemoryGeometry.all_31_tiers_memory_and_geometry
#print axioms SlopeMemoryGeometry.marked_memory_all_33_parents
#print axioms SlopeMemoryGeometry.selector_nowrap_and_chord_geometry
