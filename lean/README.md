# Selected Lean 4 checks

These two standalone Lean 4.33.1 files verify selected algebraic deductions, all 31 dual-phase pre-marked tier geometry and memory-floor inequalities, marked memory legality across all 33 parent classes, and the exact 24-term `atanh` logarithm conversion without Mathlib.

## Running the checks

From this directory, with Lean 4.33.1 on `PATH` (or via `LEAN=/path/to/lean`):

```sh
sh check.sh
```

The script rejects `sorry`, `admit`, `axiom`, `sorryAx`, `unsafe`, and `native_decide`, verifies that every `#print axioms` declaration uses only standard foundational axioms (at most `[propext, Classical.choice, Quot.sound]`, or zero axioms for kernel `decide` theorems), and rejects any compiler warning. Recorded output is in [check-output.txt](check-output.txt).

## Mapping to the manuscript

| File | Declarations | What is verified |
|---|---|---|
| `SlopeMemoryGeometry.lean` | `premarked_surplus_identity`, `marked_surplus_identity`, `linear_slope_memory_surplus_identity`, `premarked_case1_cancellation`, `marked_case1_cancellation`, `carry_minus_one_z_sum`, `linear_slope_case1_cancellation`, `square_defect_identity`, `premarked_case2_surplus_bounds`, `marked_case2_strict_positivity`, `linear_slope_case2_strict_positivity`, `heterogeneous_case2_H3`, `memory_safety_case2_H2`, `b0_tightened_parent_monotonicity`, `marked_memory_affine_endpoint_theorem`, `all_31_tiers_memory_and_geometry`, `marked_memory_all_33_parents`, `selector_nowrap_and_chord_geometry` | Generalized pre-marked and marked slope surplus identities, linear-x lower-floor memory surplus identity `2 * gamma * (sigma' + m * x')`, exact Lemma 3.1 Case 1 / Lemma 3.2 cancellation (including the `alpha * x'` term), Carry `-1` conservation of `z'`, Lemma 3.3 square-defect identity, Case 2 surplus bounds (Phase I and Phase II) and strict positivity, heterogeneous `(H3)` assembly, unified `(H2)` memory safety with exact `-g * t'` marked budget, `b(0)`-tightened parent lower-bound monotonicity, exact affine-vs-convex endpoint transfer for `-g * t + 2 * c_base(t) >= -kappa * x_min(1/2 + t)` on `[0, T]`, and zero-axiom exact integer verification of all 31 dual-phase pre-marked tiers across all 33 parent classes, marked memory legality across all 33 parent classes, selector `p`-independence, no-wraparound `w in (-1/10, 9/10)`, and all four two-region chord inequalities at `n = 73,728` |
| `ExactLogBounds.lean` | `oddLcm24_divisible`, `enclosures_well_formed`, `cnat_monotone_transfer`, `c4c_monotone_transfer`, `certify_C4c_bounds`, `certify_Cnat_bounds`, `sharpness_12_dec_bounds`, `beats_prior_records_and_continuum_ceiling` | Exact 24-term `atanh` rational enclosures for `ln(1/lambda)` and `ln(2)` at `lambda = 580,518,525 / 10^9` with zero `Classical.choice` across the entire file (six declarations use zero axioms; the two monotone transfer lemmas use only `propext`), certifying `C_{4c} < 2.505331896637 < 2.505331897` (breaking below both `2.505332000` and `2.505331900`), `C_{nat} < 2.085825623026 < 2.085825624`, 12-decimal sharpness lower bounds, and strict improvement over the earlier pre-marked tower (`0.580518489`), Donahue v3 (`0.580518449`), and the 2D continuum ceiling (`0.5805184508`) |

## Scope

These files check the stated algebraic deductions, finite tier and global rational inequalities across all 31 tiers and 33 parent classes, and exact logarithm conversion bounds from their explicit hypotheses. The 67,297-node fixed-point operator inequality, all 19 marked and 93 pre-marked knot integrals, the LP-optimal quadratic concave slope envelope, the continuum `S`-proxy residual, the unified signed cubic memory bounds, the signed linear-density chi bounds, and marked concavity with linear-x slope `alpha(t)` are verified in exact rational arithmetic by [verify.py](../verify.py). The continuous Fubini and Lebesgue operator reduction, compact trimming, and random affine transfer to integer progressions are proved in the manuscript [main.tex](../main.tex) and are not formalized in Lean 4 here.
