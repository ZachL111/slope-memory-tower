#!/usr/bin/env python3
"""Zero-float pure-stdlib exact rational certifier for Entry 4c (Behrend constant):
    lambda = 580,518,525 / 1,000,000,000 = 0.580518525
    C_4c   <= sqrt(8 * log_2(10^9 / 580,518,525)) < 2.505331897  (12-dec: 2.505331896637)
    C_nat  <= sqrt(8 * ln(10^9 / 580,518,525))    < 2.085825624  (12-dec: 2.085825623026)

Structural breakthroughs beyond the pre-marked tower (lambda = 0.580518489, C_4c < 2.505332040) and
Donahue v3 (lambda = 0.580518449, C_4c < 2.505332199, 2D continuum ceiling ~ 0.5805184508):
  1. Marked & Pre-Marked Linear-x Lower-Floor Slope:
     Child memory h'(x', sigma') = 2*sigma'*c_base + 2*gamma*(sigma' + m*x')
     = 2*sigma'*c_eff + alpha*x' (with gamma >= 0, alpha = 2*m*gamma >= 0, c_eff = c_base + gamma)
     exploits the exact direct-child lower-floor surplus (1 + m*x' > 0) while cancelling
     identically on same-parent triples (sum sigma'_i = sum x'_i = 0), preserving exact 1D
     profile collapse and introducing nonzero terminal slope alpha(T) > 0 at t = T.
  2. Exact b(0)-Tightened Parent Lower Bound x_min(z_thr) & Exact -g*t Marked Budget:
     Because F_z(t) = (z - 4*delta(t)) / b(t) is strictly increasing on [0, T], every parent
     with z_eff >= z_thr satisfies x >= x_min(z_thr) := min(z/B, (z-4*d0)/(B-6*d0), min_j (z-4*d_j)/b_j),
     eliminating 63% of the 4*d0 memory tax, while marked children gain +|g|*t from 2*q'_shift.
  3. Decoupled Dual-Phase Pre-Marked Ladder (K = 31 tiers on [30432/73728, 31052/73728]):
     Phase I (15 tiers, d_k = 0, pure alpha_k > 0) transitions smoothly into Phase II
     (16 tiers, d_k > 0 and alpha_k > 0), keeping all 32 discontinuities <= 1.63e-7 (certified cap 5e-7).
  4. LP-Optimal Quadratic Concave Slope Envelope & Exact Unified Cubic h^3*M'(A_s)/(12*lam) Term:
     Retaining the exact signed cubic integral term -(h^3 / (12*lam))*M'(A_s) unifies Q_+(s) and
     Q_-(s) into a single Q(s), captures the positive cubic bonus on x > 0, and pairs with an
     LP-optimized concave quadratic slope envelope M(s) = b0 + b1*s + b2*s^2.

Usage:
    python3 -I -B verify.py
    python3 -I -B verify.py --controls
    python3 -I -B verify.py --controls --sanity
"""
from __future__ import annotations

import argparse
from fractions import Fraction as Q
import hashlib
import json
from math import lcm
from pathlib import Path
import random
import time

# ── Exact rational parameters (zero floating-point arithmetic in certification path) ──
n = 73728
j0 = 27162
j1 = 31052
pieces = 18
step = 37
q = pieces * step  # 666
L = Q(-1, 2)
R = Q(5, 6)
lo = Q(-1, 3)
hi = Q(2, 3)

a = Q(n, 4 * j0)            # 1024 / 1509
B = Q(n, 2 * j1)            # 9216 / 7763
g = B - 2 * a
r = Q(j0, n)                # 1 / (2*(B - g))
beta = B - g                # = 2*a = 1/(2*r)
T = q * B / n
last = n * 4 // 3           # 98,304 (exact: 73,728 * 4 / 3 = 98,304)
knots = [k * T / pieces for k in range(pieces + 1)]

kappa = Q(74, 10000)        # 0.0074
d0 = Q(195, 100000)         # 0.00195
a0 = Q(85, 10000)           # 0.0085 (marked linear-x slope at t = 0)
aT = Q(9, 10000)            # 0.0009 (marked linear-x slope at t = T)
ce0_m = Q(-132, 10**6)      # -0.000132 (marked c_eff(0); c_base(0) = ce0 - a0/6)
ceT_m = Q(0)                # 0 (marked c_eff(T); c_base(T) = -aT/6)

# ── Decoupled dual-phase pre-marked ladder (K = 31 tiers on [30432, 31052]) ──
# Phase I:  15 tiers on [30432, 30732] with d_k = 0 and alpha_k > 0
# Phase II: 16 tiers on [30732, 31052] with d_k > 0 and alpha_k > 0
j_pre_start = 30432
j_d_start = 30732
K_pre = 31
pre_width = 20              # 31 * 20 = 620 = 31052 - 30432
pre_pieces = 2
pre_step = 10               # 2 * 10 = 20; divides unit = 37 * 10^15
first_ord = n // 2 + j_pre_start  # 67,296 (67,297 ordinary nodes 0..67,296)
first_mark = n // 2 + j1          # 67,916

# Each tuple is (js, je, d_k, c_eff_k, alpha_k)
PRE_TIERS_DEFAULT: tuple[tuple[int, int, Q, Q, Q], ...] = (
    (30432, 30452, Q(0, 10**6), Q(-1110, 10**6), Q(2371, 10**6)),
    (30452, 30472, Q(0, 10**6), Q(-1071, 10**6), Q(2610, 10**6)),
    (30472, 30492, Q(0, 10**6), Q(-1032, 10**6), Q(2847, 10**6)),
    (30492, 30512, Q(0, 10**6), Q(-993, 10**6), Q(3081, 10**6)),
    (30512, 30532, Q(0, 10**6), Q(-955, 10**6), Q(3312, 10**6)),
    (30532, 30552, Q(0, 10**6), Q(-917, 10**6), Q(3541, 10**6)),
    (30552, 30572, Q(0, 10**6), Q(-880, 10**6), Q(3768, 10**6)),
    (30572, 30592, Q(0, 10**6), Q(-844, 10**6), Q(3991, 10**6)),
    (30592, 30612, Q(0, 10**6), Q(-808, 10**6), Q(4212, 10**6)),
    (30612, 30632, Q(0, 10**6), Q(-772, 10**6), Q(4431, 10**6)),
    (30632, 30652, Q(0, 10**6), Q(-737, 10**6), Q(4647, 10**6)),
    (30652, 30672, Q(0, 10**6), Q(-703, 10**6), Q(4860, 10**6)),
    (30672, 30692, Q(0, 10**6), Q(-669, 10**6), Q(5071, 10**6)),
    (30692, 30712, Q(0, 10**6), Q(-635, 10**6), Q(5279, 10**6)),
    (30712, 30732, Q(0, 10**6), Q(-602, 10**6), Q(5485, 10**6)),
    (30732, 30752, Q(61, 10**6), Q(-570, 10**6), Q(5688, 10**6)),
    (30752, 30772, Q(183, 10**6), Q(-538, 10**6), Q(5888, 10**6)),
    (30772, 30792, Q(305, 10**6), Q(-507, 10**6), Q(6086, 10**6)),
    (30792, 30812, Q(427, 10**6), Q(-476, 10**6), Q(6281, 10**6)),
    (30812, 30832, Q(548, 10**6), Q(-445, 10**6), Q(6473, 10**6)),
    (30832, 30852, Q(670, 10**6), Q(-415, 10**6), Q(6663, 10**6)),
    (30852, 30872, Q(792, 10**6), Q(-386, 10**6), Q(6850, 10**6)),
    (30872, 30892, Q(914, 10**6), Q(-357, 10**6), Q(7035, 10**6)),
    (30892, 30912, Q(1036, 10**6), Q(-329, 10**6), Q(7217, 10**6)),
    (30912, 30932, Q(1158, 10**6), Q(-301, 10**6), Q(7397, 10**6)),
    (30932, 30952, Q(1280, 10**6), Q(-273, 10**6), Q(7574, 10**6)),
    (30952, 30972, Q(1402, 10**6), Q(-246, 10**6), Q(7748, 10**6)),
    (30972, 30992, Q(1523, 10**6), Q(-220, 10**6), Q(7920, 10**6)),
    (30992, 31012, Q(1645, 10**6), Q(-194, 10**6), Q(8089, 10**6)),
    (31012, 31032, Q(1767, 10**6), Q(-168, 10**6), Q(8255, 10**6)),
    (31032, 31052, Q(1889, 10**6), Q(-143, 10**6), Q(8419, 10**6)),
)

lam = Q(580518525, 10**9)         # CERTIFIED lambda = 0.580518525
aux = Q(58051852520, 10**11)      # Lambda = 0.58051852520 (Lambda - lam = 2.0e-10)
unit = step * 10**15              # 37 * 10^15 (divisible by step=37 and pre_step=10)
TURNS = 100

# LP-optimized quadratic concave slope envelope 0 <= W'(s) <= b0_sl + b1_sl*s + b2_sl*s^2 on [A_lo, A_hi]
b0_sl = Q(109761, 100000)
b1_sl = Q(-3600, 10000)
b2_sl = Q(-18658, 10000)

# Exact continuum minimax linear S-proxy: |S(s) - (alpha0 + alpha1*s)| <= rho_S on [A_lo, A_hi]
alpha0 = Q(267518, 10**6)
alpha1 = Q(-152245, 10**6)
p1 = alpha0 - alpha1 / 3
p2 = alpha1 * g
eps_pos = Q(26, 10**6)
eps_neg = Q(29, 10**6)

# Signed linear-density localized chi-triangle parameters
c_chi0_p = Q(216380, 10**6)
c_chi1_p = Q(4116, 10**4)
c_chi0_m = Q(216370, 10**6)
c_chi1_m = Q(4044, 10**4)

# Uniform bound on ALL 32 jump discontinuities |Delta_k| <= 5e-7 (actual max ~ 1.626e-7)
delta_jump_max = Q(1, 2000000)

# Strict certified decimal targets
TARGET_C4C_9 = Q(2505331897, 10**9)
TARGET_C4C_12 = Q(2505331896637, 10**12)
TARGET_CNAT_9 = Q(2085825624, 10**9)
TARGET_CNAT_12 = Q(2085825623026, 10**12)

# Prior record targets (all strictly beaten)
PREMARKED_LAM = Q(580518489, 10**9)
PREMARKED_C4C = Q(2505332040, 10**9)
PREMARKED_CNAT = Q(2085825742, 10**9)
DONAHUE_V3_LAM = Q(580518449, 10**9)
DONAHUE_V3_CEIL = Q(5805184508, 10**10)
DONAHUE_V3_C4C = Q(2505332199, 10**9)
DONAHUE_V3_CNAT = Q(2085825875, 10**9)


def need(ok: bool, msg: str) -> None:
    if not ok:
        raise AssertionError(msg)


def delta_of(t: Q, d0_v: Q = d0) -> Q:
    return d0_v * (1 - t / T)


def ce_of(t: Q, ce0_v: Q = ce0_m, ceT_v: Q = ceT_m) -> Q:
    return ce0_v * (1 - t / T) + ceT_v * (t / T)


def alpha_of(t: Q, a0_v: Q = a0, aT_v: Q = aT) -> Q:
    return a0_v * (1 - t / T) + aT_v * (t / T)


def c_base_of(t: Q, ce0_v: Q = ce0_m, ceT_v: Q = ceT_m, a0_v: Q = a0, aT_v: Q = aT) -> Q:
    return ce_of(t, ce0_v, ceT_v) - alpha_of(t, a0_v, aT_v) / 6


def b_of(t: Q, d0_v: Q = d0) -> Q:
    return B * (1 - 3 * t) - 6 * delta_of(t, d0_v)


def tier_derived(
    pre_tiers: tuple[tuple[int, int, Q, Q, Q], ...],
) -> list[tuple[int, int, Q, Q, Q, Q, Q, Q, Q, Q]]:
    """Return list of (js, je, zk, zk1, mk, dk, cek, alk, cbk, bk) for each pre-marked tier."""
    out = []
    for js, je, dk, cek, alk in pre_tiers:
        zk = Q(js, 2 * j1)
        zk1 = Q(je, 2 * j1)
        mk = 1 / (Q(5, 6) - zk)
        cbk = cek - alk / (2 * mk)
        bk = B - 2 * mk * dk
        out.append((js, je, zk, zk1, mk, dk, cek, alk, cbk, bk))
    return out


def quad_Q_constants(
    lam_v: Q = lam,
    b0_v: Q = b0_sl,
    b1_v: Q = b1_sl,
    b2_v: Q = b2_sl,
) -> tuple[Q, Q, Q, Q, Q, Q, Q, Q, Q, Q]:
    """Compute unified quadratic Q(s), cubic m3(s) = M'(g*s - 1/3)/(12*lam), Q_max, Q_min_A, Mp_max, c_cub."""
    q0 = (b0_v - b1_v / 3 + b2_v / 9) / (4 * lam_v)
    q1_pos = (b1_v * g - 2 * b2_v * g / 3) / (4 * lam_v)
    q2 = (b2_v * g * g) / (4 * lam_v)
    q1_neg = q1_pos + kappa * alpha1 / (4 * lam_v)

    # Exact linear cubic-term coefficient m3(s) = M'(g*s - 1/3) / (12*lam_v) = m3_0 + m3_1 * s
    m3_0 = (b1_v - Q(2, 3) * b2_v) / (12 * lam_v)
    m3_1 = (b2_v * g) / (6 * lam_v)

    A_lo = g * r + lo - kappa
    A_hi = g * L + lo + kappa
    # On [A_lo, A_hi] subset (-1/2, 0), Q(u) = q0 + q1_neg*u + q2*u^2 (strictly concave since q2 < 0)
    vals_A = [
        q0 + q1_neg * A_lo + q2 * A_lo * A_lo,
        q0 + q1_neg * A_hi + q2 * A_hi * A_hi,
    ]
    Q_min_A = min(vals_A)
    Q_max = max(vals_A)
    if q2 != 0:
        s_vtx = -q1_neg / (2 * q2)
        if A_lo <= s_vtx <= A_hi:
            Q_max = max(Q_max, q0 + q1_neg * s_vtx + q2 * s_vtx * s_vtx)
    Mp_max = b1_v + 2 * b2_v * A_lo  # b2_v < 0 => M'(u) maximized at left endpoint A_lo
    # Exact Sub-case 2b cubic constant: c_cub = (Q_max + kappa * Mp_max / (24*lam)) / (2*lam)
    c_cub = (Q_max + kappa * Mp_max / (24 * lam_v)) / (2 * lam_v)
    return q0, q1_neg, q1_pos, q2, m3_0, m3_1, Q_max, Q_min_A, Mp_max, c_cub


def geometry(
    lam_v: Q = lam,
    aux_v: Q = aux,
    b0_v: Q = b0_sl,
    d0_v: Q = d0,
    ce0_v: Q = ce0_m,
    ceT_v: Q = ceT_m,
    a0_v: Q = a0,
    aT_v: Q = aT,
    eps_p_v: Q = eps_pos,
    eps_n_v: Q = eps_neg,
    c_chi0_p_v: Q = c_chi0_p,
    c_chi1_p_v: Q = c_chi1_p,
    c_chi0_m_v: Q = c_chi0_m,
    c_chi1_m_v: Q = c_chi1_m,
    pre_tiers: tuple[tuple[int, int, Q, Q, Q], ...] = PRE_TIERS_DEFAULT,
) -> None:
    need(n % 3 == 0 and last * 3 == 4 * n, "grid divisibility by 3")
    need(unit % step == 0 and unit % pre_step == 0, "unit divisibility by step and pre_step")
    need(Q(2, 3) < a < Q(7, 10), "a range")
    need(-Q(18, 100) < g < -Q(4, 25), "g range")
    need(0 < T < Q(11, 1000), "T range")
    need(0 <= d0_v < Q(1, 32), "d0 range")
    need(0 <= aT_v <= a0_v < Q(1, 20), "marked linear-x slope alpha(t) >= 0 range")
    need(g + a0_v < Q(-3, 20), "effective marked slope g + alpha(t) < -0.15 < 0")
    need(ce0_v <= 0 and ceT_v == 0, "marked c_eff signs (ce0 <= 0, ceT = 0)")
    need(aux_v > lam_v, "aux > lam")
    b_t0 = b_of(Q(0), d0_v)
    b_tT = b_of(T, d0_v)
    need(Q(113, 100) < b_tT < b_t0 < B < Q(6, 5), "b(t) range")
    need(0 < 3 * B - 6 * d0_v / T, "b'(t) < 0")

    # Pre-marked dual-phase ladder structure & parameter ranges
    tiers = tier_derived(pre_tiers)
    need(len(tiers) == K_pre, "tier count")
    need(tiers[0][0] == j_pre_start and tiers[-1][1] == j1, "tier partition endpoints")
    for idx in range(K_pre):
        js, je, zk, zk1, mk, dk, cek, alk, cbk, bk = tiers[idx]
        need(je - js == pre_width and pre_width == pre_pieces * pre_step, "tier width")
        if idx > 0:
            need(js == tiers[idx - 1][1], "contiguous pre-marked tiers")
        need(Q(28, 10) < mk < 3, f"m_{idx+1} range")
        need(0 <= dk < Q(1, 32), f"d_{idx+1} range")
        need(0 <= alk < Q(1, 20), f"alpha_{idx+1} >= 0 range")
        need(g + alk < Q(-3, 20), f"g + alpha_{idx+1} < -0.15 < 0")
        need(cek <= 0, f"c_eff_{idx+1} nonpositive")
        need(Q(113, 100) < bk <= B, f"b_{idx+1} range")

    z1 = tiers[0][2]
    d_max = max([d0_v] + [t[5] for t in tiers])
    alpha_max = max([a0_v, aT_v] + [t[7] for t in tiers])
    max_abs_ce = max([abs(ce0_v), abs(ceT_v)] + [abs(t[6]) for t in tiers])
    need(4 * d_max < z1, "z_1 - 4*d_max > 0 so F_{z_thr}(t) numerator is positive")

    # Exact b(0)-tightened parent lower bound x_min(z_thr):
    # Across all parent classes (unmarked (B, 0), marked t in [0, T] (min at t=0 since (z-4*delta)/b increases in t!),
    # and every pre-marked tier j (b_j, d_j)), any parent with z_eff >= z_thr has x >= min_{(b_p, d_p)} (z_thr - 4*d_p)/b_p!
    parent_classes = [(B, Q(0)), (b_t0, d0_v)] + [(t[9], t[5]) for t in tiers]

    def exact_x_min(z_thr: Q) -> Q:
        return min((z_thr - 4 * dp) / bp for bp, dp in parent_classes)

    # Unified memory legality (Lemma 1 Case 2 & Lemma 2):
    # (1) Marked states t in [0, T]: -g*t + 2*c_base(t) >= -kappa * x_min(1/2 + t)
    #     Since LHS is affine in t and each parent class's RHS -kappa*(1/2 + t - 4*dp)/bp is affine in t,
    #     verifying LHS >= RHS at BOTH endpoints t = 0 and t = T for EVERY parent class certifies ALL t in [0, T]!
    for t_end in (Q(0), T):
        z_m = Q(1, 2) + t_end
        cb_end = c_base_of(t_end, ce0_v, ceT_v, a0_v, aT_v)
        lhs_m = -g * t_end + 2 * cb_end
        for bp, dp in parent_classes:
            x_par_lb = (z_m - 4 * dp) / bp
            need(x_par_lb > Q(2, 5), f"marked x_par_lb > 2/5 at t={t_end}")
            need(lhs_m >= -kappa * x_par_lb, f"marked memory -g*t + 2*c_base(t) >= -kappa*x_min failed at t={t_end}")

    # (2) Pre-marked tiers k = 1..K_pre: 2*c_base_k >= -kappa * x_min(z_k)
    for idx, (js, je, zk, zk1, mk, dk, cek, alk, cbk, bk) in enumerate(tiers):
        x_min_k = exact_x_min(zk)
        need(x_min_k > Q(2, 5), f"x_min_{idx+1} > 2/5")
        need(2 * cbk >= -kappa * x_min_k, f"pre-marked memory 2*c_base_{idx+1} >= -kappa*x_min failed")

    # Selector p-independence on z_eff in [z_1, 1/2]: shift = z_eff - (g + alpha)*x - 2*sigma*c_eff > 1/2
    x_min_1 = exact_x_min(z1)
    need(x_min_1 > Q(2, 5), "x_min(z_1) > 2/5")
    need(z1 - g * x_min_1 - kappa > Q(1, 2), "unmarked shift > 1/2 on z_eff >= z_1")
    need(z1 - (g + alpha_max) * x_min_1 - 4 * max_abs_ce > Q(1, 2), "pre/marked shift > 1/2 on z_eff >= z_1")

    # Global Lemma 3 no-wraparound bounds (-1/10 < w_Y < 9/10) across unmarked and BOTH branches of p
    # Note p_min = sigma*c_eff + (alpha/2)*x <= 2*max_abs_ce + (alpha_max/2)*R on reachable x in (-1/2, 5/6)
    p_min_ub = max(kappa / 2, 2 * max_abs_ce + alpha_max * R / 2)
    need(-kappa / 2 > Q(-1, 10), "Lemma 3 unmarked w_Y > -1/10 > -1/4")
    need(Q(3, 4) + (T - g * R) / 2 + abs(g) * T < Q(9, 10), "Lemma 3 w_max(min-branch) < 9/10")
    need(Q(3, 4) + p_min_ub + abs(g) * T < Q(9, 10), "Lemma 3 w_max(p_min-branch) < 9/10")

    # Plateau boundary & [A_lo, A_hi] interval (strict containment inside (L, x_pre_1))
    plateau_lo = (Q(1, 2) + T) / B
    A_lo = g * r + lo - kappa
    A_hi = g * L + lo + kappa
    need(L < A_lo < A_hi < Q(j_pre_start, n), "[A_lo, A_hi] strictly inside (L, x_pre_1)")
    need(L < g * A_hi + lo and g * A_lo + lo < Q(j_pre_start, n), "S-proxy & chi inner args inside (L, x_pre_1)")

    # Marked-state domain preservation, plateau alignment, & Lemma 3 height gap
    # First check affine/linear-fractional endpoint bounds at t in {0, T}
    for t_end in (Q(0), T):
        dv = delta_of(t_end, d0_v)
        cev = ce_of(t_end, ce0_v, ceT_v)
        alv = alpha_of(t_end, a0_v, aT_v)
        bv = b_of(t_end, d0_v)
        gv = g + alv
        need(gv < 0, "marked g(t) < 0")
        need((Q(1, 2) + T + 2 * dv) / bv < hi, "marked x_top(sigma=+1) < 2/3")
        need((Q(1, 2) + 2 * dv) / bv <= Q(1, 2), "marked x_sp(sigma=+1) <= 1/2")
        need((z1 + 2 * dv) / bv <= Q(1, 2), "marked x_pre1(sigma=+1) <= 1/2 => |h'| <= kappa")
        need(4 * dv < z1, "z_eff >= z_1 => x > 0 for sigma = -2")
        for sig in (1, -2):
            p_lo_min = sig * cev + alv * lo / 2  # min over x in [-1/3, 2/3] since alv >= 0
            need(-g * sig * t_end / 2 + p_lo_min > Q(-1, 10), "Lemma 3 marked w_Y > -1/10 > -1/4")

    # Exact all-t rational interval certification for A_kink(t) and A_0(t) over ALL t in [0, T]:
    # Since g(t), 2*sig*c_eff(t), b(t) - g(t) > 0 are affine in t, x_0(t) and x_kink(t) are
    # linear-fractional with positive denominator (hence monotonic, extrema at {0, T}).
    g_min_m = g + min(a0_v, aT_v)
    g_max_m = g + max(a0_v, aT_v)
    need(g_min_m <= g_max_m < 0 and b_tT - g_max_m > 0, "marked g(t) < 0 and b(t) - g(t) > 0 on [0, T]")
    for sig in (1, -2):
        xk_ends = [
            (Q(1, 2) + 2 * sig * (delta_of(te, d0_v) + ce_of(te, ce0_v, ceT_v)))
            / (b_of(te, d0_v) - (g + alpha_of(te, a0_v, aT_v)))
            for te in (Q(0), T)
        ]
        x0_ends = [
            2 * sig * (delta_of(te, d0_v) + ce_of(te, ce0_v, ceT_v))
            / (b_of(te, d0_v) - (g + alpha_of(te, a0_v, aT_v)))
            for te in (Q(0), T)
        ]
        ce2_ends = [2 * sig * ce_of(te, ce0_v, ceT_v) for te in (Q(0), T)]
        Alo_ends = [(g + alpha_of(te, a0_v, aT_v)) * lo + 2 * sig * ce_of(te, ce0_v, ceT_v) + lo for te in (Q(0), T)]
        xk_min, xk_max = min(xk_ends), max(xk_ends)
        x0_min, x0_max = min(x0_ends), max(x0_ends)
        ce2_min, ce2_max = min(ce2_ends), max(ce2_ends)
        Alo_min, Alo_max = min(Alo_ends), max(Alo_ends)
        need(0 < xk_min and xk_max < Q(2, 5), f"all-t marked x_kink(sig={sig}) in (0, 2/5)")
        # g(t) in [g_min_m, g_max_m] < 0 and x_kink(t) in [xk_min, xk_max] > 0:
        Ak_lb = g_min_m * xk_max + ce2_min + lo
        Ak_ub = g_max_m * xk_min + ce2_max + lo
        gx0_cands = (g_min_m * x0_min, g_min_m * x0_max, g_max_m * x0_min, g_max_m * x0_max)
        A0_lb = min(gx0_cands) + ce2_min + lo
        A0_ub = max(gx0_cands) + ce2_max + lo
        need(A_lo < Ak_lb and Ak_ub < Alo_min and Alo_max < A_hi, f"all-t marked A(u; sig={sig}) inside (A_lo, A_hi)")
        need(Ak_lb > L and -2 * Ak_lb < R, f"all-t marked child x'(sig={sig}) in (-1/2, 5/6)")
        need(Ak_lb + 1 >= plateau_lo and -2 * A0_ub >= plateau_lo, f"all-t marked U, D on flat 1 plateau (sig={sig})")
        need(A0_ub + 1 < R and -2 * Ak_lb < R, f"all-t marked U, D < 5/6 (sig={sig})")
        need(A0_lb > L, f"all-t marked A_0(sig={sig}) > L")

    # Unified Q(s), exact cubic m3(s), and global [L, r] bounds
    q_consts = quad_Q_constants(lam_v, b0_v)
    q0, q1_neg, q1_pos, q2, m3_0, m3_1, Q_max, Q_min_A, Mp_max, c_cub = q_consts

    def max_piecewise_quad(q0_i: Q, q1n_i: Q, q1p_i: Q, q2_i: Q) -> tuple[Q, Q]:
        cands = [
            q0_i + q1n_i * L + q2_i * L * L,
            q0_i,
            q0_i + q1p_i * r + q2_i * r * r,
        ]
        if q2_i != 0:
            v_neg = -q1n_i / (2 * q2_i)
            if L <= v_neg <= 0:
                cands.append(q0_i + q1n_i * v_neg + q2_i * v_neg * v_neg)
            v_pos = -q1p_i / (2 * q2_i)
            if 0 <= v_pos <= r:
                cands.append(q0_i + q1p_i * v_pos + q2_i * v_pos * v_pos)
        slope_max = max(
            abs(q1n_i + 2 * q2_i * L),
            abs(q1n_i),
            abs(q1p_i),
            abs(q1p_i + 2 * q2_i * r),
        )
        return max(cands), slope_max

    Q_max_full, Q_sl_full = max_piecewise_quad(q0, q1_neg, q1_pos, q2)
    m3_L = m3_0 + m3_1 * L
    m3_r = m3_0 + m3_1 * r
    need(m3_L > 0 and m3_r > 0, "m3(s) = M'(g*s - 1/3)/(12*lam) > 0 on [L, r]")
    m3_max = max(m3_L, m3_r)
    m3_sl = abs(m3_1)
    # Exact Sub-case 1a & chi_+-strip positivity: Q(u) > (kappa * (r + kappa/beta) / (12*lam)) * M'(A_u) on [A_lo, A_hi]
    need(
        Q_min_A > kappa * (r + kappa / beta) * Mp_max / (12 * lam_v),
        "Sub-case 1a & chi_+-strip Q(u) > (kappa*(r+kappa/beta)/(12*lam))*M'(A_u)",
    )

    S_max_crude = (Q(42, 100) + kappa * Q(1, 2) * (abs(p1) + abs(p2) / 2)) / (2 * lam_v)
    S_min_crude = (Q(3, 20) - kappa * Q(1, 2) * (abs(p1) + abs(p2) / 2)) / (2 * lam_v)
    S_sl_crude = (abs(g) * Q(108, 100) + kappa * (abs(p1) + abs(p2))) / (2 * lam_v)
    need(0 < S_min_crude and S_max_crude < Q(1, 2), "crude S bounds on [-1/2, r]")

    # Pre-marked domain preservation, plateau reachability, Lemma 3 height gap, AND strict concavity G_k''(A) < 0!
    for idx, (js, je, zk, zk1, mk, dk, cek, alk, cbk, bk) in enumerate(tiers):
        mk1 = 1 / (Q(5, 6) - zk1)  # = 3 for last tier
        A_left = zk - Q(5, 6)      # = -1/mk
        A_right = zk1 - Q(5, 6)    # = -1/mk1
        gk = g + alk
        for sig in (1, -2):
            x_top_k = (Q(1, 2) + T + 2 * sig * dk) / bk
            x_pre1_k = (z1 + 2 * sig * dk) / bk
            u_lo = A_left if sig == 1 else -2 * A_right - 1
            u_hi = A_right if sig == 1 else -2 * A_left - 1
            u_top_min = A_left + 1 if sig == 1 else -2 * A_right
            need(x_top_k < u_top_min, f"tier {idx+1} sig={sig}: upper endpoint on flat 1 plateau")
            need(x_pre1_k <= Q(1, 2), f"tier {idx+1} sig={sig}: x_pre1 <= 1/2 => |h'| <= kappa")
            A_min_k = (gk * (Q(1, 2) + 2 * sig * dk) + 2 * sig * bk * cek) / (bk - gk) + lo
            need(A_min_k > L and -2 * A_min_k < R, f"tier {idx+1} sig={sig}: x' in (-1/2, 5/6)")
            need(gk * u_lo + 2 * sig * cek + hi < R, f"tier {idx+1} sig={sig}: A(u_lo) + 1 < 5/6 (bounds U(x_0) < 5/6)")
            need(gk * lo + 2 * sig * cek + hi < R, f"tier {idx+1} sig={sig}: A(-1/3) + 1 < 5/6")
            need(sig * cek + alk * L / 2 > Q(-1, 10), f"tier {idx+1} sig={sig}: Lemma 3 w_Y > -1/10 > -1/4")

            # Strict concavity proof for G_k(A): verify V'(u; k, sig) > 0 on [u_lo, u_hi]
            need(u_hi < 0, f"tier {idx+1} sig={sig}: u_hi < 0")
            shift_hi = (bk - gk) * u_hi - 2 * sig * (dk + cek)
            need(shift_hi < 0, f"tier {idx+1} sig={sig}: high branch empty on [u_lo, u_hi]")
            A_at_lo = gk * u_lo + 2 * sig * cek + lo
            U_at_lo = bk * u_lo - 2 * sig * dk + hi
            U_at_hi = bk * u_hi - 2 * sig * dk + hi
            need(L < A_at_lo < 0 and Q(1, 4) < U_at_lo < U_at_hi < r, f"tier {idx+1} sig={sig}: A in (L,0), U in (1/4,r), chi=0")
            u_abs = -u_lo
            v_prime_lb = (
                bk * (Q(4, 5) - kappa * u_abs * S_max_crude - kappa**2 * u_abs**2 * Q_max_full - kappa**3 * u_abs**3 * m3_max - eps_p_v * kappa**2 * r * u_abs)
                + (-gk) * (Q(3, 20) - kappa * u_abs * S_max_crude - kappa**2 * u_abs**2 * Q_max_full - kappa**3 * u_abs**3 * m3_max - eps_p_v * kappa**2 * Q(1, 2) * u_abs)
            )
            need(v_prime_lb > 0, f"tier {idx+1} sig={sig}: strict concavity V'(u) > 0 failed")

    need(Q(9, 25) < r == 1 / (2 * (B - g)) < Q(37, 100), "r identity & range")
    need(kappa < -g / (2 * B), "p >= h/2 on bx > 1/2")
    need(-g / (2 * B) + kappa < Q(1, 12), "A_h > -5/12 => D_h < 5/6")
    need(r + kappa / beta < Q(j_pre_start, n), "chi support strictly below x_pre_1")

    # Plateau cancellation bounds (all 5 checks)
    A_min_0r = g * r + lo
    A_max_0r = lo
    need(plateau_lo <= A_min_0r + 1 - kappa, "A_0 + 1 - kappa >= plateau_lo")
    need(A_max_0r + 1 + kappa <= R, "A_0 + 1 + kappa <= 5/6")
    need(plateau_lo <= -2 * A_max_0r - 2 * kappa, "-2*A_0 - 2*kappa >= plateau_lo")
    need(-2 * A_min_0r + 2 * kappa <= R, "-2*A_0 + 2*kappa <= 5/6")
    need(-2 * (g * (-kappa / (B - g)) + lo - kappa) <= R, "neg-s high-branch inside plateau")

    # Distinct jump cells across x_*, x_dagger, and ALL 2*(K_pre + 1) crossings x_{U,k}, x_{E,k}!
    x_star = (r - hi) / B
    x_dag = (hi - r) / (2 * B)
    x_breaks = [Q(t[0], n) for t in tiers] + [Q(j1, n)]
    x_U_jumps = [(xb - hi) / B for xb in x_breaks]
    x_E_jumps = [(hi - xb) / (2 * B) for xb in x_breaks]
    special_cells = (
        [int((x_star - L) * n), int((x_dag - L) * n)]
        + [int((xu - L) * n) for xu in x_U_jumps]
        + [int((xe - L) * n) for xe in x_E_jumps]
    )
    need(len(set(special_cells)) == 2 + 2 * (K_pre + 1), f"all {2 + 2 * (K_pre + 1)} special jump cells must be distinct")
    need(all(xu < 0 for xu in x_U_jumps) and all(xe > 0 for xe in x_E_jumps), "jump cell signs")
    need(0 < j0 < j_pre_start < j1 and first_mark + q < last, "grid ordering")

    # Quadratic slope envelope & signed chi positivity checks
    i_hi = int(-(-(A_hi - L) * n // 1))
    s_hi_cell = L + Q(i_hi, n)
    need(b2_sl < 0 and b1_sl + 2 * b2_sl * s_hi_cell > 0, "M(s) strictly concave & increasing on checked cells")
    need(alpha1 < 0 and eps_p_v > 0 and eps_n_v > 0, "S-proxy and eps signs")
    need(c_chi0_p_v > 0 and c_chi1_p_v > 0 and c_chi0_m_v > 0 and c_chi1_m_v > 0, "chi signs")
    need(c_chi0_m_v - c_chi1_m_v * (1 + (B + g) / beta) * kappa > 0, "Psi_{chi,-} > 0 on support")

    need(q2 < 0, "Q concave in s")
    for sv in (L, Q(0), r):
        qv = q0 + (q1_neg if sv < 0 else q1_pos) * sv + q2 * sv * sv
        need(qv > 0, f"Q(s) > 0 at s={sv}")

    # Two-region smooth + jump-cell chord allowance at Lambda - lam = 2.0e-10 (n = 73,728):
    # Explicit closed-form O(kappa) + O(kappa^2) + O(kappa^3) curvature remainders (zero unproved placeholders!)
    need(n % 2 == 0, "x = 0 is an exact grid node")
    L_W = Q(108, 100)
    eps_max_g = max(eps_p_v, eps_n_v)
    bg_diff = abs(B + g - beta)
    # Explicit remainder on x <= 0 (high branch empty, h = -kappa*x <= kappa/2):
    rem_neg_lin = kappa * (B + abs(g)) * S_max_crude + kappa * (B * B + g * g) * S_sl_crude / 4
    rem_neg_quad = kappa**2 * ((r - L + B + abs(g)) * Q_max_full + (B * B + g * g) * Q_sl_full / 8)
    rem_neg_m3 = (kappa**3 / 2) * (3 * (r - L) * m3_max + Q(3, 2) * (B + abs(g)) * m3_max + (B * B + g * g) * m3_sl / 8)
    rem_neg_mix = eps_p_v * kappa**2 * ((B + abs(g)) / 2 + (B * B + g * g) / 4)
    rem_neg_chi_strip = (
        B * B * c_chi1_p_v * (bg_diff + 2 * (B + g)) * kappa / 4
        + B * kappa * (c_chi0_p_v + c_chi1_p_v * (2 + bg_diff / beta) * kappa / 2)
        + kappa**3 * c_chi1_p_v / (2 * beta)
    )
    rem_neg_chi_full = kappa**2 * (c_chi0_p_v / beta + c_chi1_p_v * (3 * beta + B + g) * kappa / (2 * beta * beta)) / 2
    rem_neg = rem_neg_lin + rem_neg_quad + rem_neg_m3 + rem_neg_mix + max(rem_neg_chi_strip, rem_neg_chi_full)

    # Explicit remainder on x >= 0 (U, D on flat 1 plateau; |A'| <= B, |E'| <= 2B, h_hi = 2*kappa*x <= kappa):
    rem_pos_lin = 3 * kappa * B * S_max_crude + Q(5, 4) * kappa * B * B * S_sl_crude
    rem_pos_quad = kappa**2 * ((3 * (r - L) + 5 * B) * Q_max_full + Q(9, 8) * B * B * Q_sl_full)
    rem_pos_m3 = (
        (kappa**3 / 2) * (3 * (r - L) * m3_max + Q(3, 2) * B * m3_max + B * B * m3_sl / 8)
        + 2 * kappa**3 * (3 * (r - L) * m3_max + 3 * B * m3_max + B * B * m3_sl / 2)
    )
    rem_pos_mix = eps_max_g * kappa**2 * (Q(3, 2) * B + Q(5, 4) * B * B)
    rem_pos_cub = c_cub * kappa**3 * (B / 4 + B * B / 4)
    rem_pos_chi_low = kappa**2 * (c_chi0_m_v / beta + c_chi1_m_v * (3 * beta + B + g) * kappa / (2 * beta * beta)) / 2
    rem_pos_chi_hi_full = kappa**2 * (c_chi0_p_v / beta + c_chi1_p_v * (3 * beta + B + g) * kappa / (beta * beta))
    rem_pos_chi_hi_strip = (
        B * B * c_chi1_p_v * (bg_diff + 2 * (B + g)) * kappa
        + 2 * B * kappa * (c_chi0_p_v + c_chi1_p_v * (2 + bg_diff / beta) * kappa)
        + 2 * kappa**3 * c_chi1_p_v / beta
        + rem_pos_chi_hi_full
    )
    rem_pos = rem_pos_lin + rem_pos_quad + rem_pos_m3 + rem_pos_mix + rem_pos_cub + rem_pos_chi_low + rem_pos_chi_hi_strip

    lip_neg_ub = Q(1, 2) * (B * B + g * g) * L_W + Q(1, 2) * beta * B * B * c_chi0_p_v + rem_neg
    lip_pos_ub = Q(3, 2) * B * B * L_W + beta * B * B * c_chi0_p_v + rem_pos
    # Tight certified upper bounds: actual lip_neg_ub ~ 0.9922 < 6/5, lip_pos_ub ~ 2.7231 < 7/2
    need(lip_neg_ub < Q(6, 5), "Lip_neg < 6/5")
    need(lip_pos_ub < Q(7, 2), "Lip_pos < 7/2")
    need(B * delta_jump_max / 2 < Q(1, 1000000), "every jump cell derivative jump < 1e-6")
    # 1. Smooth x <= 0 cells (W >= 3/20, Lip < 6/5, ZERO upward jump):
    need(Q(6, 5) / (8 * n * n) <= Q(3, 20) * (aux_v - lam_v), "smooth x<=0 chord allowance")
    # 2. Smooth x >= 0 cells (W >= 3/5, Lip < 7/2, ZERO upward jump):
    need(Q(7, 2) / (8 * n * n) <= Q(3, 5) * (aux_v - lam_v), "smooth x>=0 chord allowance")
    # 3. Jump cells x_{U,k} on x < 0 (W >= 2/5, Lip < 6/5, upward jump < 1e-6):
    need(Q(6, 5) / (8 * n * n) + Q(1, 1000000 * 4 * n) <= Q(2, 5) * (aux_v - lam_v), "x_{U,k} chord allowance")
    # 4. Jump cells x_{E,k} and x_dagger on x > 0 (W >= 3/4, Lip < 7/2, upward jump <= 1e-6):
    need(Q(7, 2) / (8 * n * n) + Q(1, 1000000 * 4 * n) <= Q(3, 4) * (aux_v - lam_v), "x_{E,k}/x_dagger chord allowance")

    # Marked sigma-asymmetric concavity Phi''(t) < 0 with linear-x slope alpha(t):
    # Includes exact monotonicity bound int_{-1/3}^{x_kink} W(A(u)) u du <= 0.42 * 11/450,
    # exact alpha'(t) acceleration & lower-boundary terms, exact +6*|c_eff| shift term,
    # AND explicit closed-form O(kappa) + O(kappa^2) + O(kappa^3) memory-curvature bound!
    b_min = b_tT
    need(hi - b_t0 / 3 - 2 * d0_v > Q(1, 4), "z_lo + 2/3 > 1/4 => W >= 4/5")
    need(hi - b_tT / 3 + 4 * d0_v < r, "z_lo + 2/3 < r => chi = 0 at z_lo")
    need(d0_v + ce0_v >= 0 and ceT_v >= 0, "delta(t) + c_eff(t) >= 0 on [0, T] => x_{kink,-} <= x_{kink,+}")
    b_prime_abs = 3 * B - 6 * d0_v / T
    beta_p = B
    beta_m = B - 6 * d0_v / T
    beta_w = Q(2, 3) * abs(beta_p) + Q(1, 3) * abs(beta_m)
    beta_max = max(abs(beta_p), abs(beta_m))
    weighted_beta2 = Q(2, 3) * beta_p * beta_p + Q(1, 3) * beta_m * beta_m
    # Note |g(t)| = |g + alpha(t)| <= |g| since g < g + alpha(t) < 0
    coeff_boundary = Q(2, 5) - (-g) * Q(42, 100) / (2 * b_min)
    need(coeff_boundary > Q(1, 3), "boundary coeff > 1/3")
    neg_curv_lb = Q(3, 4) * coeff_boundary * weighted_beta2 / lam_v
    x_kink_max = (Q(1, 2) + 2 * (d0_v + abs(ce0_v))) / (b_min - g - a0_v)
    need(x_kink_max < Q(2, 5), "x_kink_max < 2/5")
    delta_prime_abs = d0_v / T
    alpha_prime_abs = abs(a0_v - aT_v) / T
    c_prime_abs = abs(ceT_v - ce0_v) / T
    # Exact upper bound on int_{-1/3}^{x_{kink,-}} (W(A_-) - W(A_+)) du (x_{kink,-} + 1/3 < 11/15):
    c_shift_int_ub = Q(11, 15) * L_W * 6 * max(abs(ce0_v), abs(ceT_v))
    # Monotonicity tightening: A'(u) = g(t) < 0 and W' >= 0 => W(A(u)) non-increasing,
    # so int_{-1/3}^{x_kink} W(A(u)) u du <= 0.42 * ((2/5)^2 - (1/3)^2) / 2 = 0.42 * 11/450!
    term_v_ub = (
        Q(3, 4)
        * (((-g) * b_prime_abs / b_min) + alpha_prime_abs)
        * (Q(42, 100) * b_prime_abs * Q(11, 450) + Q(4, 3) * delta_prime_abs * c_shift_int_ub)
        / lam_v
    )
    # Exact lower-boundary alpha'(t) and c_eff'(t) terms (combined from both Leibniz terms):
    alpha_bdry_ub = alpha_prime_abs * beta_w * Q(42, 100) / (4 * lam_v)
    c_bdry_ub = c_prime_abs * (abs(beta_m) + beta_p) * Q(42, 100) / lam_v

    # Explicit rigorous O(kappa) + O(kappa^2) + O(kappa^3) memory-curvature bound in Phi''(t):
    # (1) Verify partial_A corr < 0 at z_kink (so the convex max kink contributes a NEGATIVE Dirac delta <= 0!)
    need(S_min_crude > kappa * Q_max_full + kappa**2 * m3_max / 4 + eps_n_v * kappa + c_cub * kappa**2 / 2, "z_kink memory Dirac delta <= 0")
    # (2) Explicit bounds on |u_dot|, |u_ddot|, |A_dot|, |A_ddot| over [z_lo, z_1] (where |u| <= 1/2):
    U1 = (b_prime_abs / 2 + 4 * delta_prime_abs) / b_min
    U2 = 2 * b_prime_abs * U1 / b_min
    A1 = abs(g) * U1 + alpha_prime_abs / 2 + 4 * c_prime_abs
    A2 = abs(g) * U2 + 2 * alpha_prime_abs * U1
    Z_len = z1 + b_t0 / 3 + 4 * d0_v
    # Lower-boundary memory terms at z = z_lo (where u = -1/3 fixed, chi = 0, high branch empty):
    A1_lo = abs(g) * beta_max / b_min + alpha_prime_abs / 3 + 4 * c_prime_abs
    C_tot_lo = (beta_max + alpha_prime_abs / 3 + 4 * c_prime_abs) * (
        kappa * S_max_crude / 6 + kappa**2 * Q_max_full / 18 + kappa**3 * m3_max / 54 + eps_p_v * kappa**2 / 12
    )
    C_part_lo = (
        kappa * (beta_max * (r - L) / b_min + A1_lo / 3) * S_max_crude / 2
        + kappa**2 * (2 * beta_max * (r - L) / (3 * b_min) + A1_lo / 9) * Q_max_full / 2
        + kappa**3 * (beta_max * (r - L) / (3 * b_min) + A1_lo / 27) * m3_max / 2
        + eps_p_v * kappa**2 * (beta_max * (r - L) / (2 * b_min) + A1_lo / 6) / 2
    )
    # Smooth interior |partial_{tt} corr(z, t)| on [z_lo, z_1] (U, E constant in t whenever active):
    B_lin = kappa * U2 * (r - L) * S_max_crude + kappa * U1 * A1 * S_max_crude + kappa * (A2 * S_max_crude + A1 * A1 * S_sl_crude) / 4
    B_quad = kappa**2 * (
        Q(3, 2) * (2 * U1 * U1 + U2) * (r - L) * Q_max_full
        + U1 * A1 * Q_max_full
        + (A2 * Q_max_full + A1 * A1 * Q_sl_full) / 8
    )
    B_m3 = kappa**3 * (
        Q(5, 2) * (3 * U1 * U1 + Q(3, 4) * U2) * (r - L) * m3_max
        + Q(3, 4) * U1 * A1 * m3_max
        + (A2 * m3_max + A1 * A1 * m3_sl) / 16
    )
    B_mix = eps_max_g * kappa**2 * (U2 * (r - L) / 2 + U1 * A1 / 2 + (A2 / 2 + A1 * A1) / 4)
    B_cub = c_cub * kappa**3 * (U2 * (r - L) / 8 + U1 * A1 / 4 + (A2 / 4 + A1 * A1) / 4)
    c0_chi_max = max(c_chi0_p_v, c_chi0_m_v)
    c1_chi_max = max(c_chi1_p_v, c_chi1_m_v)
    psi1_lo = (kappa / (2 * beta)) * (c0_chi_max + c1_chi_max * (2 + bg_diff / beta) * kappa / 2)
    psi2_lo = (c0_chi_max + c1_chi_max * (4 + (B + g) / beta) * kappa / 2) / beta
    psi1_hi = (kappa / beta) * (c0_chi_max + c1_chi_max * (2 + bg_diff / beta) * kappa)
    psi2_hi = (c0_chi_max + c1_chi_max * (4 + (B + g) / beta) * kappa) / beta
    B_chi = (
        (kappa**2 * U1 * U1 * psi2_lo + kappa * U2 * psi1_lo) / 2
        + (4 * kappa**2 * U1 * U1 * psi2_hi + 2 * kappa * U2 * psi1_hi) / 4
    )
    mem_curv_ub = Q(3, 4) * (beta_w * (C_tot_lo + C_part_lo) + Z_len * (B_lin + B_quad + B_m3 + B_mix + B_cub + B_chi)) / lam_v
    need(mem_curv_ub < Q(1, 20), "explicit O(kappa) memory curvature < 1/20")
    pos_curv_ub = term_v_ub + alpha_bdry_ub + c_bdry_ub + mem_curv_ub + 2 * lam_v * b_prime_abs / 64
    need(pos_curv_ub < neg_curv_lb, "sigma-asymmetric concavity Phi''(t) < 0 failed")


def edges_sigma(x: Q, b_val: Q, dv: Q, cev: Q, alv: Q, sigma: int) -> tuple[Q, Q, Q, Q, Q]:
    z_eff = b_val * x - 2 * sigma * dv
    gv = g + alv
    shift = (b_val - gv) * x - 2 * sigma * (dv + cev)
    A = max(gv * x + 2 * sigma * cev, z_eff - Q(1, 2)) + lo
    U = A + 1 + min(Q(0), shift)
    D = -2 * A
    E = D - 2 * min(Q(1, 2), max(Q(0), shift))
    need(L < A < U < R and L < E <= D < R, "edges inside I")
    return A, U, D, E, shift


def qint_quad(u: Q, u_top: Q, q0: Q, q1_n: Q, q1_p: Q, q2: Q) -> Q:
    neg_lo = min(u, Q(0))
    neg_hi = min(u_top, Q(0))
    pos_lo = max(u, Q(0))
    pos_hi = max(u_top, Q(0))
    return (
        q0 * (u_top - u)
        + q1_n * (neg_hi * neg_hi - neg_lo * neg_lo) / 2
        + q1_p * (pos_hi * pos_hi - pos_lo * pos_lo) / 2
        + q2 * (u_top**3 - u**3) / 3
    )


def m3_int_exact(u: Q, u_top: Q, m3_0: Q, m3_1: Q) -> Q:
    return m3_0 * (u_top - u) + m3_1 * (u_top * u_top - u * u) / 2


def abs_int_exact(u: Q, u_top: Q) -> Q:
    def Fabs(z: Q) -> Q:
        return z * z / 2 if z >= 0 else -z * z / 2
    return Fabs(u_top) - Fabs(u)


def cub_int_exact(u: Q, u_top: Q) -> Q:
    return (u_top**3 - u**3) / 3


def chi_int_pos(a_i: Q, b_i: Q, h: Q, c0p: Q, c1p: Q) -> Q:
    if h <= 0:
        return Q(0)
    v = max(Q(0), min(h / beta, a_i - r))
    w = max(Q(0), min(h / beta, b_i - r))
    if w <= v:
        return Q(0)
    k0 = c0p * h + c1p * h * h
    k1 = -c0p * beta + c1p * (2 * g) * h
    k2 = -c1p * (B + g) * beta
    return k0 * (w - v) + k1 * (w * w - v * v) / 2 + k2 * (w**3 - v**3) / 3


def chi_int_neg(a_i: Q, b_i: Q, t_abs: Q, c0m: Q, c1m: Q) -> Q:
    if t_abs <= 0:
        return Q(0)
    v = max(Q(0), min(t_abs / beta, r - b_i))
    w = max(Q(0), min(t_abs / beta, r - a_i))
    if w <= v:
        return Q(0)
    k0 = c0m * t_abs - c1m * t_abs * t_abs
    k1 = -c0m * beta - c1m * (2 * g) * t_abs
    k2 = c1m * (B + g) * beta
    return k0 * (w - v) + k1 * (w * w - v * v) / 2 + k2 * (w**3 - v**3) / 3


def build_cell_endpoints(
    w_ord: list[int],
    pre_knots: list[list[int]],
    h_knots: list[int],
) -> tuple[list[int], list[int]]:
    u_cell = list(w_ord[:first_ord])
    v_cell = list(w_ord[1 : first_ord + 1])
    for pk in pre_knots:
        for pa, pb in zip(pk, pk[1:]):
            need((pb - pa) % pre_step == 0, "pre_step divisibility")
            inc = (pb - pa) // pre_step
            for k in range(pre_step):
                u_cell.append(pa + k * inc)
                v_cell.append(pa + (k + 1) * inc)
    need(len(u_cell) == first_mark, "pre-marked cells end at first_mark")
    for ha, hb in zip(h_knots, h_knots[1:]):
        need((hb - ha) % step == 0, "step divisibility")
        inc = (hb - ha) // step
        for k in range(step):
            u_cell.append(ha + k * inc)
            v_cell.append(ha + (k + 1) * inc)
    rem = last - len(u_cell)
    u_cell.extend([unit] * rem)
    v_cell.extend([unit] * rem)
    return u_cell, v_cell


def primitives_cells(u_cell: list[int], v_cell: list[int]):
    sums, sums2, sums3 = [0], [0], [0]
    for u, v in zip(u_cell, v_cell):
        sums3.append(sums3[-1] + 4 * sums2[-1] + 6 * sums[-1] + 3 * u + v)
        sums2.append(sums2[-1] + 3 * sums[-1] + 2 * u + v)
        sums.append(sums[-1] + u + v)

    def at(x: Q) -> tuple[Q, Q, Q]:
        i_q, t = divmod(n * (x - L), 1)
        i = int(i_q)
        if i == last and t == 0:
            return Q(sums[last], 2 * n * unit), Q(sums2[last], 6 * n * n * unit), Q(sums3[last], 24 * n**3 * unit)
        need(0 <= i < last, "primitive index")
        u_i = u_cell[i]
        d_i = v_cell[i] - u_i
        p_val = sums[i] + 2 * u_i * t + d_i * t * t
        h_val = sums2[i] + 3 * sums[i] * t + 3 * u_i * t * t + d_i * t**3
        j_val = sums3[i] + 4 * sums2[i] * t + 6 * sums[i] * t * t + 4 * u_i * t**3 + d_i * t**4
        return p_val / (2 * n * unit), h_val / (6 * n * n * unit), j_val / (24 * n**3 * unit)

    return sums, at


def poly_moment_int(x: Q, y: Q, p_x: Q, p_y: Q, power_x: int, deg_p: int) -> Q:
    m = (p_y - p_x) / (y - x)
    c = p_x - m * x
    if deg_p == 0:
        k = power_x + 1
        return (y**k - x**k) / k
    if deg_p == 1:
        return m * (y**(power_x + 2) - x**(power_x + 2)) / (power_x + 2) + c * (y**(power_x + 1) - x**(power_x + 1)) / (power_x + 1)
    if deg_p == 2:
        return (
            m * m * (y**(power_x + 3) - x**(power_x + 3)) / (power_x + 3)
            + 2 * m * c * (y**(power_x + 2) - x**(power_x + 2)) / (power_x + 2)
            + c * c * (y**(power_x + 1) - x**(power_x + 1)) / (power_x + 1)
        )
    if deg_p == 3:
        return (
            m**3 * (y**(power_x + 4) - x**(power_x + 4)) / (power_x + 4)
            + 3 * m * m * c * (y**(power_x + 3) - x**(power_x + 3)) / (power_x + 3)
            + 3 * m * c * c * (y**(power_x + 2) - x**(power_x + 2)) / (power_x + 2)
            + c**3 * (y**(power_x + 1) - x**(power_x + 1)) / (power_x + 1)
        )
    raise ValueError("unsupported degree")


def boole_exact_deg5(fn, x: Q, y: Q) -> Q:
    h = (y - x) / 4
    return (y - x) * (7 * fn(x) + 32 * fn(x + h) + 12 * fn(x + 2 * h) + 32 * fn(x + 3 * h) + 7 * fn(y)) / 90


def precompute_subinterval(
    x: Q,
    y: Q,
    b_val: Q,
    dv: Q,
    cev: Q,
    alv: Q,
    sigma: int,
    lam_v: Q,
    q_consts: tuple[Q, Q, Q, Q, Q, Q, Q, Q, Q, Q],
    eps_p_v: Q,
    eps_n_v: Q,
    c0p: Q,
    c1p: Q,
    c0m: Q,
    c1m: Q,
) -> tuple:
    """Precompute exact rational static parts of base_int + corr_sub on [x, y] (zero floats!)."""
    q0, q1_neg, q1_pos, q2, m3_0, m3_1, _, _, _, c_cub = q_consts
    mid = (x + y) / 2
    Ax, Ux, Dx, Ex, _ = edges_sigma(x, b_val, dv, cev, alv, sigma)
    Ay, Uy, Dy, Ey, _ = edges_sigma(y, b_val, dv, cev, alv, sigma)
    _, _, _, _, shift_m = edges_sigma(mid, b_val, dv, cev, alv, sigma)
    has_hi = shift_m > 0
    x_pos = mid > 0
    tpx, tpy = min(r, Ux), min(r, Uy)
    E0x, E0y = min(r, Ex), min(r, Ey)
    need(Ax < 0 and Ay < 0 and tpx > 0 and tpy > 0, "low branch straddles 0")
    need((x >= 0 and y >= 0) or (x <= 0 and y <= 0), "x sign constant")
    if has_hi:
        need((E0x >= 0 and E0y >= 0) or (E0x <= 0 and E0y <= 0), "E0 sign constant")

    d2 = (y**2 - x**2) / 2
    d3 = (y**3 - x**3) / 3
    d4 = (y**4 - x**4) / 4

    def poly_F_static(px: Q, py: Q) -> Q:
        poly2 = poly_moment_int(x, y, px, py, 1, 2)
        poly3 = poly_moment_int(x, y, px, py, 1, 3)
        return kappa * (p1 * poly2 / 2 + p2 * poly3 / 3) / (2 * lam_v)

    lin_poly_static = kappa * (poly_F_static(tpx, tpy) - poly_F_static(Ax, Ay) - poly_F_static(r, r) + poly_F_static(E0x, E0y)) / 2

    # Unified quadratic Q(s)
    low_Q_int = (
        q0 * (poly_moment_int(x, y, tpx, tpy, 2, 1) - poly_moment_int(x, y, Ax, Ay, 2, 1))
        - (q1_neg / 2) * poly_moment_int(x, y, Ax, Ay, 2, 2)
        + (q1_pos / 2) * poly_moment_int(x, y, tpx, tpy, 2, 2)
        + (q2 / 3) * (poly_moment_int(x, y, tpx, tpy, 2, 3) - poly_moment_int(x, y, Ax, Ay, 2, 3))
    )
    hi_Q_int = Q(0)
    if has_hi:
        if E0x >= 0 and E0y >= 0:
            hi_Q_int = (
                q0 * (r * d3 - poly_moment_int(x, y, E0x, E0y, 2, 1))
                + (q1_pos / 2) * (r * r * d3 - poly_moment_int(x, y, E0x, E0y, 2, 2))
                + (q2 / 3) * (r**3 * d3 - poly_moment_int(x, y, E0x, E0y, 2, 3))
            )
        else:
            hi_Q_int = (
                q0 * (r * d3 - poly_moment_int(x, y, E0x, E0y, 2, 1))
                - (q1_neg / 2) * poly_moment_int(x, y, E0x, E0y, 2, 2)
                + (q1_pos / 2) * r * r * d3
                + (q2 / 3) * (r**3 * d3 - poly_moment_int(x, y, E0x, E0y, 2, 3))
            )
    quad_int_tot = kappa * kappa * (low_Q_int / 2 + hi_Q_int)

    # Exact unified signed cubic m3(s) = M'(g*s - 1/3)/(12*lam) term:
    # Low branch (h = -kappa*x, weight 1/2): + (1/2) * kappa^3 * x^3 * int_A^{tp} m3(s) ds
    # High branch (h = +2*kappa*x, weight 1/4): - 2 * kappa^3 * x^3 * int_{E0}^r m3(s) ds
    m3_low_int = (
        m3_0 * (poly_moment_int(x, y, tpx, tpy, 3, 1) - poly_moment_int(x, y, Ax, Ay, 3, 1))
        + (m3_1 / 2) * (poly_moment_int(x, y, tpx, tpy, 3, 2) - poly_moment_int(x, y, Ax, Ay, 3, 2))
    )
    m3_hi_int = Q(0)
    if has_hi:
        m3_hi_int = (
            m3_0 * (r * d4 - poly_moment_int(x, y, E0x, E0y, 3, 1))
            + (m3_1 / 2) * (r * r * d4 - poly_moment_int(x, y, E0x, E0y, 3, 2))
        )
    m3_int_tot = (kappa**3) * (m3_low_int / 2 - 2 * m3_hi_int)

    def chi_at(xv: Q) -> Q:
        Av, Uv, Dv, Ev, shv = edges_sigma(xv, b_val, dv, cev, alv, sigma)
        if xv <= 0:
            c_low = chi_int_pos(Av, Uv, -kappa * xv, c0p, c1p)
            c_hi = chi_int_neg(Ev, Dv, -2 * kappa * xv, c0m, c1m) if shv > 0 else Q(0)
        else:
            c_low = chi_int_neg(Av, Uv, kappa * xv, c0m, c1m)
            c_hi = chi_int_pos(Ev, Dv, 2 * kappa * xv, c0p, c1p) if shv > 0 else Q(0)
        return c_low / 2 + c_hi / 4

    chi_int_tot = boole_exact_deg5(chi_at, x, y)

    sgn_x = Q(1) if x_pos else Q(-1)
    eps_low = eps_n_v if x_pos else eps_p_v
    low_abs_int = sgn_x * (poly_moment_int(x, y, Ax, Ay, 1, 2) + poly_moment_int(x, y, tpx, tpy, 1, 2)) / 2
    hi_abs_int = Q(0)
    eps_hi = eps_p_v if x_pos else eps_n_v
    if has_hi:
        if E0x >= 0 and E0y >= 0:
            hi_abs_int = sgn_x * (r * r * d2 - poly_moment_int(x, y, E0x, E0y, 1, 2)) / 2
        else:
            hi_abs_int = sgn_x * (r * r * d2 + poly_moment_int(x, y, E0x, E0y, 1, 2)) / 2
    mix_int_tot = kappa * kappa * (eps_low * low_abs_int / 2 + eps_hi * hi_abs_int / 2)

    cub_int_tot = Q(0)
    if x_pos:
        cub_int_tot += c_cub * kappa**3 * (poly_moment_int(x, y, tpx, tpy, 1, 3) - poly_moment_int(x, y, Ax, Ay, 1, 3)) / 6
    if has_hi and not x_pos:
        cub_int_tot += c_cub * kappa**3 * (-(r**3 * d2 - poly_moment_int(x, y, E0x, E0y, 1, 3))) / 6

    static_corr = lin_poly_static - quad_int_tot + m3_int_tot - chi_int_tot - mix_int_tot - cub_int_tot

    def make_m_info(px: Q, py: Q) -> tuple:
        m = (py - px) / (y - x)
        vx = g * px + lo
        vy = g * py + lo
        if m != 0:
            s_sl = g * m
            return (True, vx, vy, s_sl, s_sl * s_sl)
        return (False, vx, vy, d2, Q(0))

    m_terms = (
        (1, make_m_info(tpx, tpy)),
        (-1, make_m_info(Ax, Ay)),
        (-1, make_m_info(r, r)),
        (1, make_m_info(E0x, E0y)),
    )
    return (x, y, Ax, Ay, Ux, Uy, Dx, Dy, Ex, Ey, m_terms, static_corr)


def eval_subinterval(sub: tuple, at, lam_v: Q) -> Q:
    """Evaluate exact rational base_int + corr_sub on a precomputed subinterval."""
    x, y, Ax, Ay, Ux, Uy, Dx, Dy, Ex, Ey, m_terms, static_corr = sub

    def average(xv: Q, yv: Q) -> Q:
        px, hx, _ = at(xv)
        if xv == yv:
            return px
        return (at(yv)[1] - hx) / (yv - xv)

    base_int = (y - x) * (2 * (average(Ux, Uy) - average(Ax, Ay)) + average(Dx, Dy) - average(Ex, Ey)) / 4
    lin_mass = Q(0)
    for sgn, (is_moving, vx, vy, s_sl, s_sl2) in m_terms:
        if is_moving:
            _, hx, jx = at(vx)
            _, hy, jy = at(vy)
            mass = (y * hy - x * hx) / s_sl - (jy - jx) / s_sl2
        else:
            mass = s_sl * at(vx)[0]
        lin_mass += sgn * mass
    return base_int + kappa * lin_mass / (4 * lam_v * g) + static_corr


def build_stage2_plans(
    lam_v: Q,
    d0_v: Q,
    ce0_v: Q,
    ceT_v: Q,
    a0_v: Q,
    aT_v: Q,
    q_consts: tuple[Q, Q, Q, Q, Q, Q, Q, Q, Q, Q],
    eps_p_v: Q,
    eps_n_v: Q,
    c0p: Q,
    c1p: Q,
    c0m: Q,
    c1m: Q,
    pre_tiers: tuple[tuple[int, int, Q, Q, Q], ...],
):
    """Precompute exact rational subinterval plans for all 19 marked knots and all 31 pre-marked tiers."""
    tiers = tier_derived(pre_tiers)
    z1 = tiers[0][2]

    def interior_breakpoints(b_val: Q, dv: Q, cev: Q, alv: Q, sigma: int) -> tuple[Q, list[Q]]:
        gv = g + alv
        x_pre1 = (z1 + 2 * sigma * dv) / b_val
        x0 = 2 * sigma * (dv + cev) / (b_val - gv)
        x_kink = (Q(1, 2) + 2 * sigma * (dv + cev)) / (b_val - gv)
        x_Ur = (r - hi + 2 * sigma * dv) / b_val
        x_Urp = (r - hi + 2 * sigma * dv) / (b_val + kappa / beta)
        x_Er = (hi - r + 4 * sigma * dv) / (2 * b_val)
        x_Erp = (hi - r + 4 * sigma * dv) / (2 * (b_val + kappa / beta))
        x_E0 = (hi + 4 * sigma * dv) / (2 * b_val)
        return x_pre1, [x_Ur, x_Urp, Q(0), x0, x_Erp, x_Er, x_E0, x_kink]

    # Marked knot plans: 19 knots x 2 sigmas
    mark_plans = []
    for t in knots:
        dv = delta_of(t, d0_v)
        cev = ce_of(t, ce0_v, ceT_v)
        alv = alpha_of(t, a0_v, aT_v)
        bv = b_of(t, d0_v)
        sig_plans = []
        for sigma, weight in ((1, Q(1, 2)), (-2, Q(1, 4))):
            x_pre1, bpts = interior_breakpoints(bv, dv, cev, alv, sigma)
            pts = sorted(set([lo, x_pre1] + [p for p in bpts if lo < p < x_pre1]))
            subs = [
                precompute_subinterval(xa, xb, bv, dv, cev, alv, sigma, lam_v, q_consts, eps_p_v, eps_n_v, c0p, c1p, c0m, c1m)
                for xa, xb in zip(pts, pts[1:])
            ]
            tail_const = hi + (-Q(1, 2) - 2 * sigma * dv - T) / bv
            sig_plans.append((weight, bv, tail_const, subs))
        mark_plans.append(sig_plans)

    # Pre-marked tier plans: for each tier k, share interior [x_split0, x_pre1] across all (pre_pieces + 1) knots!
    pre_plans = []
    for js, je, zk, zk1, mk, dk, cek, alk, cbk, bk in tiers:
        z_knots = [zk + ell * (zk1 - zk) / pre_pieces for ell in range(pre_pieces + 1)]
        A_knots = [zv - Q(5, 6) for zv in z_knots]
        sig_data = []
        for sigma, weight in ((1, Q(1, 2)), (-2, Q(1, 4))):
            x_pre1, bpts = interior_breakpoints(bk, dk, cek, alk, sigma)
            u_lo_list = [Av for Av in A_knots] if sigma == 1 else [-2 * Av - 1 for Av in A_knots]
            u_hi_list = [Av + 1 for Av in A_knots] if sigma == 1 else [-2 * Av for Av in A_knots]
            u_max_lo = max(u_lo_list)
            shared_pts = sorted(set([p for p in bpts if u_max_lo < p < x_pre1] + [x_pre1]))
            need(len(shared_pts) >= 2, "pre-marked shared split point")
            x_split0 = shared_pts[0]
            shared_subs = [
                precompute_subinterval(xa, xb, bk, dk, cek, alk, sigma, lam_v, q_consts, eps_p_v, eps_n_v, c0p, c1p, c0m, c1m)
                for xa, xb in zip(shared_pts, shared_pts[1:])
            ]
            knot_left_subs = []
            for u_lo_v in u_lo_list:
                need(all(not (u_lo_v < p < x_split0) for p in bpts), "no breakpoint inside left sub")
                knot_left_subs.append(
                    precompute_subinterval(u_lo_v, x_split0, bk, dk, cek, alk, sigma, lam_v, q_consts, eps_p_v, eps_n_v, c0p, c1p, c0m, c1m)
                )
            tail_consts = [u_hi_v + (-Q(1, 2) - 2 * sigma * dk - T) / bk for u_hi_v in u_hi_list]
            sig_data.append((weight, bk, shared_subs, knot_left_subs, tail_consts))
        pre_plans.append(sig_data)

    return mark_plans, pre_plans


def eval_stage2(
    mark_plans,
    pre_plans,
    pre_knots: list[list[int]],
    h_knots: list[int],
    at,
    rate: Q,
    lam_v: Q,
    pre_tiers: tuple[tuple[int, int, Q, Q, Q], ...],
) -> tuple[list[Q], list[list[Q]]]:
    tiers = tier_derived(pre_tiers)
    area_H = sum(ha + hb for ha, hb in zip(h_knots, h_knots[1:])) * T / (2 * pieces * unit)
    area_pre = Q(0)
    for (_, _, zk, zk1, *_rest), pk in zip(tiers, pre_knots):
        area_pre += sum(pa + pb for pa, pb in zip(pk, pk[1:])) * (zk1 - zk) / (2 * pre_pieces * unit)
    area_tot = area_pre + area_H

    mark_out = []
    for sig_plans in mark_plans:
        val = Q(0)
        for weight, bv, tail_const, subs in sig_plans:
            int_sum = sum(eval_subinterval(sub, at, lam_v) for sub in subs)
            val += weight * (tail_const + area_tot / bv + int_sum / rate)
        mark_out.append(val)

    pre_out = []
    for sig_data in pre_plans:
        knot_vals = [Q(0)] * (pre_pieces + 1)
        for weight, bk, shared_subs, knot_left_subs, tail_consts in sig_data:
            shared_sum = sum(eval_subinterval(sub, at, lam_v) for sub in shared_subs)
            area_term = area_tot / bk
            for ell in range(pre_pieces + 1):
                left_val = eval_subinterval(knot_left_subs[ell], at, lam_v)
                knot_vals[ell] += weight * (tail_consts[ell] + area_term + (left_val + shared_sum) / rate)
        pre_out.append(knot_vals)

    return mark_out, pre_out


def atanh_ln_bounds(x: Q, terms: int = 24) -> tuple[Q, Q]:
    """Rigorous rational lower and upper bounds on ln(x) for x > 1 via atanh."""
    need(x > 1, "x > 1")
    y = (x - 1) / (x + 1)
    y2 = y * y
    s = Q(0)
    yp = y
    for k in range(terms):
        s += yp / (2 * k + 1)
        yp *= y2
    lo_b = 2 * s
    hi_b = 2 * (s + yp / ((2 * terms + 1) * (1 - y2)))
    return lo_b, hi_b


def build_and_verify(
    lam_v: Q = lam,
    aux_v: Q = aux,
    b0_v: Q = b0_sl,
    d0_v: Q = d0,
    ce0_v: Q = ce0_m,
    ceT_v: Q = ceT_m,
    a0_v: Q = a0,
    aT_v: Q = aT,
    eps_p_v: Q = eps_pos,
    eps_n_v: Q = eps_neg,
    c0p_v: Q = c_chi0_p,
    c1p_v: Q = c_chi1_p,
    c0m_v: Q = c_chi0_m,
    c1m_v: Q = c_chi1_m,
    pre_tiers: tuple[tuple[int, int, Q, Q, Q], ...] = PRE_TIERS_DEFAULT,
    dump_witness_path: str | None = None,
    verbose: bool = True,
) -> dict[str, object]:
    t0 = time.time()
    geometry(lam_v, aux_v, b0_v, d0_v, ce0_v, ceT_v, a0_v, aT_v, eps_p_v, eps_n_v, c0p_v, c1p_v, c0m_v, c1m_v, pre_tiers)
    q_consts = quad_Q_constants(lam_v, b0_v)
    q0, q1_neg, q1_pos, q2, m3_0, m3_1, _, _, _, c_cub = q_consts

    mark_plans, pre_plans = build_stage2_plans(
        lam_v, d0_v, ce0_v, ceT_v, a0_v, aT_v, q_consts, eps_p_v, eps_n_v, c0p_v, c1p_v, c0m_v, c1m_v, pre_tiers
    )

    den = lcm(3, B.denominator, g.denominator)

    def locate(x: Q, d: int) -> tuple[int, int]:
        t_val = n * (x - L) * d
        need(t_val.denominator == 1, "exact locate")
        return divmod(t_val.numerator, d)

    rows = []
    c0_row = 1 / (8 * n * den * den * aux_v)
    for i in range(first_ord + 1):
        x = L + Q(i, n)
        A, U, D, E, _ = edges_sigma(x, B, Q(0), Q(0), Q(0), 1)
        base = tuple(locate(v, den) for v in (A, U, D, E))
        tp = min(r, U)
        E0 = min(r, E)
        inner = tuple(locate(g * v + lo, den * den) for v in (tp, A, r, E0))
        c1_row = kappa * x / (8 * lam_v * g * n * den**4 * aux_v)
        poly_F = p1 * (tp**2 - A**2 - r**2 + E0**2) / 2 + p2 * (tp**3 - A**3 - r**3 + E0**3) / 3

        low_Q = qint_quad(A, tp, q0, q1_neg, q1_pos, q2)
        m3_low = m3_int_exact(A, tp, m3_0, m3_1)
        if x <= 0:
            hi_Q = Q(0)
            m3_hi = Q(0)
            chi_tot = chi_int_pos(A, U, -kappa * x, c0p_v, c1p_v) / 2
            mix_term = eps_p_v * abs_int_exact(A, tp) * kappa * kappa * (-x) / 2
            cub_term = Q(0)
        else:
            hi_Q = qint_quad(E0, r, q0, q1_neg, q1_pos, q2)
            m3_hi = m3_int_exact(E0, r, m3_0, m3_1)
            chi_tot = chi_int_neg(A, U, kappa * x, c0m_v, c1m_v) / 2 + chi_int_pos(E, D, 2 * kappa * x, c0p_v, c1p_v) / 4
            mix_term = (eps_n_v * abs_int_exact(A, tp) + eps_p_v * abs_int_exact(E0, r)) * kappa * kappa * x / 2
            cub_term = c_cub * cub_int_exact(A, tp) * (kappa**3) * x / 2

        quad_term = (low_Q / 2 + hi_Q) * kappa * kappa * x * x
        m3_term = (kappa**3) * (x**3) * (m3_low / 2 - 2 * m3_hi)
        c2_row = unit / aux_v * (kappa * kappa * x * poly_F / (4 * lam_v) - quad_term + m3_term - chi_tot - mix_term - cub_term)
        d_row = lcm(c0_row.denominator, c1_row.denominator, c2_row.denominator)
        rows.append((base, inner, int(c0_row * d_row), int(c1_row * d_row), int(c2_row * d_row), d_row))

    w_ord = [0] * (first_ord + 1)
    pre_knots = [[0] * (pre_pieces + 1) for _ in range(K_pre)]
    h_knots = [0] * pieces + [unit]
    for turn in range(TURNS + 1):
        u_cell, v_cell = build_cell_endpoints(w_ord, pre_knots, h_knots)
        sums, at = primitives_cells(u_cell, v_cell)

        def primitive(idx: int, t_i: int, d_i: int) -> int:
            if idx == last and t_i == 0:
                return d_i * d_i * sums[last]
            u_i = u_cell[idx]
            return d_i * d_i * sums[idx] + 2 * d_i * t_i * u_i + t_i * t_i * (v_cell[idx] - u_i)

        ordinary = []
        for base, inner, c0_i, c1_i, c2_i, d_i in rows:
            Av, Uv, Dv, Ev = (primitive(idx, t_i, den) for idx, t_i in base)
            pv, qv, sv, vv = (primitive(idx, t_i, den * den) for idx, t_i in inner)
            ordinary.append((c0_i * (2 * (Uv - Av) + Dv - Ev) + c1_i * (pv - qv - sv + vv) + c2_i) // d_i)
        if turn == TURNS:
            need(all(v >= u for v, u in zip(ordinary, w_ord)), "fixedpoint R_B^* W >= aux*W failed")
            break
        mark_aux, pre_aux = eval_stage2(mark_plans, pre_plans, pre_knots, h_knots, at, aux_v, lam_v, pre_tiers)
        h_knots = [step * (v * unit // (aux_v * step)) for v in mark_aux[:-1]] + [unit]
        pre_knots = [[pre_step * (v * unit // (aux_v * pre_step)) for v in pvals] for pvals in pre_aux]
        w_ord = ordinary

    res = verify_witness_full(
        w_ord, pre_knots, h_knots,
        lam_v=lam_v, aux_v=aux_v, b0_v=b0_v, d0_v=d0_v,
        ce0_v=ce0_v, ceT_v=ceT_v, a0_v=a0_v, aT_v=aT_v,
        eps_p_v=eps_p_v, eps_n_v=eps_n_v, c0p_v=c0p_v, c1p_v=c1p_v, c0m_v=c0m_v, c1m_v=c1m_v,
        pre_tiers=pre_tiers, mark_plans=mark_plans, pre_plans=pre_plans,
        check_ord_rows=False,
        dump_witness_path=dump_witness_path,
        elapsed_offset=time.time() - t0,
        verbose=verbose,
    )
    return res


def verify_witness_full(
    w_ord: list[int],
    pre_knots: list[list[int]],
    h_knots: list[int],
    lam_v: Q = lam,
    aux_v: Q = aux,
    b0_v: Q = b0_sl,
    d0_v: Q = d0,
    ce0_v: Q = ce0_m,
    ceT_v: Q = ceT_m,
    a0_v: Q = a0,
    aT_v: Q = aT,
    eps_p_v: Q = eps_pos,
    eps_n_v: Q = eps_neg,
    c0p_v: Q = c_chi0_p,
    c1p_v: Q = c_chi1_p,
    c0m_v: Q = c_chi0_m,
    c1m_v: Q = c_chi1_m,
    pre_tiers: tuple[tuple[int, int, Q, Q, Q], ...] = PRE_TIERS_DEFAULT,
    mark_plans=None,
    pre_plans=None,
    check_ord_rows: bool = True,
    dump_witness_path: str | None = None,
    elapsed_offset: float = 0.0,
    verbose: bool = False,
) -> dict[str, object]:
    t_start = time.time()
    geometry(lam_v, aux_v, b0_v, d0_v, ce0_v, ceT_v, a0_v, aT_v, eps_p_v, eps_n_v, c0p_v, c1p_v, c0m_v, c1m_v, pre_tiers)
    q_consts = quad_Q_constants(lam_v, b0_v)
    q0, q1_neg, q1_pos, q2, m3_0, m3_1, _, _, _, c_cub = q_consts

    u_cell, v_cell = build_cell_endpoints(w_ord, pre_knots, h_knots)
    sums, at = primitives_cells(u_cell, v_cell)

    if check_ord_rows:
        den = lcm(3, B.denominator, g.denominator)

        def locate(x: Q, d: int) -> tuple[int, int]:
            t_val = n * (x - L) * d
            need(t_val.denominator == 1, "exact locate")
            return divmod(t_val.numerator, d)

        def primitive(idx: int, t_i: int, d_i: int) -> int:
            if idx == last and t_i == 0:
                return d_i * d_i * sums[last]
            u_i = u_cell[idx]
            return d_i * d_i * sums[idx] + 2 * d_i * t_i * u_i + t_i * t_i * (v_cell[idx] - u_i)

        c0_row = 1 / (8 * n * den * den * aux_v)
        for i in range(first_ord + 1):
            x = L + Q(i, n)
            A, U, D, E, _ = edges_sigma(x, B, Q(0), Q(0), Q(0), 1)
            Av, Uv, Dv, Ev = (primitive(*locate(v, den), den) for v in (A, U, D, E))
            tp = min(r, U)
            E0 = min(r, E)
            pv, qv, sv, vv = (primitive(*locate(g * v + lo, den * den), den * den) for v in (tp, A, r, E0))
            c1_row = kappa * x / (8 * lam_v * g * n * den**4 * aux_v)
            poly_F = p1 * (tp**2 - A**2 - r**2 + E0**2) / 2 + p2 * (tp**3 - A**3 - r**3 + E0**3) / 3
            low_Q = qint_quad(A, tp, q0, q1_neg, q1_pos, q2)
            m3_low = m3_int_exact(A, tp, m3_0, m3_1)
            if x <= 0:
                hi_Q = Q(0)
                m3_hi = Q(0)
                chi_tot = chi_int_pos(A, U, -kappa * x, c0p_v, c1p_v) / 2
                mix_term = eps_p_v * abs_int_exact(A, tp) * kappa * kappa * (-x) / 2
                cub_term = Q(0)
            else:
                hi_Q = qint_quad(E0, r, q0, q1_neg, q1_pos, q2)
                m3_hi = m3_int_exact(E0, r, m3_0, m3_1)
                chi_tot = chi_int_neg(A, U, kappa * x, c0m_v, c1m_v) / 2 + chi_int_pos(E, D, 2 * kappa * x, c0p_v, c1p_v) / 4
                mix_term = (eps_n_v * abs_int_exact(A, tp) + eps_p_v * abs_int_exact(E0, r)) * kappa * kappa * x / 2
                cub_term = c_cub * cub_int_exact(A, tp) * (kappa**3) * x / 2
            quad_term = (low_Q / 2 + hi_Q) * kappa * kappa * x * x
            m3_term = (kappa**3) * (x**3) * (m3_low / 2 - 2 * m3_hi)
            c2_row = unit / aux_v * (kappa * kappa * x * poly_F / (4 * lam_v) - quad_term + m3_term - chi_tot - mix_term - cub_term)
            val_i = c0_row * (2 * (Uv - Av) + Dv - Ev) + c1_row * (pv - qv - sv + vv) + c2_row
            need(val_i >= w_ord[i], f"fixedpoint R_B^* W >= aux*W failed at i={i}")

    # Global bounds
    need(len(w_ord) == first_ord + 1 and len(pre_knots) == K_pre and len(h_knots) == pieces + 1, "lengths")
    need(all(len(pk) == pre_pieces + 1 for pk in pre_knots), "pre_knots lengths")
    need(min(w_ord) * 20 >= 3 * unit and max(w_ord) <= unit, "3/20 <= W_ord <= 1")
    need(min(w_ord[n // 2 :]) * 5 >= 3 * unit, "W_ord >= 3/5 on [0, x_pre_1]")
    for k, pk in enumerate(pre_knots):
        need(min(pk) * 5 >= 4 * unit and max(pk) <= unit, f"4/5 <= P_{k+1} <= 1")
    need(min(h_knots) * 5 >= 4 * unit and max(h_knots) <= unit and h_knots[-1] == unit, "4/5 <= H <= 1")
    need(5 * min(w_ord[3 * n // 4 :]) >= 4 * unit, "W_ord >= 4/5 on [1/4, x_pre_1]")
    need(n * max(abs(v - u) for u, v in zip(u_cell, v_cell)) <= Q(108, 100) * unit, "cellwise Lip <= 108/100")

    # All 32 jump discontinuities (31 pre-marked + 1 marked boundary) bounded by |Delta_k| <= 5e-7
    jumps = [Q(pre_knots[0][0] - w_ord[-1], unit)]
    for k in range(K_pre - 1):
        jumps.append(Q(pre_knots[k + 1][0] - pre_knots[k][-1], unit))
    delta_H = Q(h_knots[0] - pre_knots[-1][-1], unit)
    jumps.append(delta_H)
    max_abs_jump = max(abs(j) for j in jumps)
    need(max_abs_jump <= delta_jump_max, f"max |Delta_k| = {max_abs_jump} > {delta_jump_max}")

    # Jump-cell lower bounds on W for chord allowance across ALL 32 x_{U,k}, ALL 32 x_{E,k}, and x_dagger
    tiers = tier_derived(pre_tiers)
    x_breaks = [Q(t[0], n) for t in tiers] + [Q(j1, n)]
    for idx_b, xb in enumerate(x_breaks):
        xu = (xb - hi) / B
        iu = int((xu - L) * n)
        need(5 * w_ord[iu] >= 2 * unit and 5 * w_ord[iu + 1] >= 2 * unit, f"W >= 2/5 on x_U_{idx_b+1} cell")
        xe = (hi - xb) / (2 * B)
        ie = int((xe - L) * n)
        need(4 * w_ord[ie] >= 3 * unit and 4 * w_ord[ie + 1] >= 3 * unit, f"W >= 3/4 on x_E_{idx_b+1} cell")
    x_dag = (hi - r) / (2 * B)
    i_dag = int((x_dag - L) * n)
    need(4 * w_ord[i_dag] >= 3 * unit and 4 * w_ord[i_dag + 1] >= 3 * unit, "W >= 3/4 on x_dagger cell")

    # Continuum check #1: quadratic concave slope envelope 0 <= W'(s) <= b0 + b1*s + b2*s^2 on [A_lo, A_hi]
    A_lo = g * r + lo - kappa
    A_hi = g * L + lo + kappa
    i_lo = int((A_lo - L) * n)
    i_hi = int(-(-(A_hi - L) * n // 1))
    need(0 <= i_lo and i_hi < first_ord, "[A_lo, A_hi] grid indices inside [0, first_ord)")
    for k in range(i_lo, i_hi):
        s_k = L + Q(k, n)
        need(w_ord[k + 1] >= w_ord[k], f"W' >= 0 failed at cell {k}")
        need((w_ord[k + 1] - w_ord[k]) * n <= (b0_v + b1_sl * s_k + b2_sl * s_k * s_k) * unit, f"quad slope failed at cell {k}")
    need(max(w_ord[i_lo : i_hi + 1]) * 100 <= 42 * unit, "W <= 0.42 on [A_lo, A_hi]")

    def eval_W(s: Q) -> Q:
        iq, fr = divmod(n * (s - L), 1)
        idx = int(iq)
        need(0 <= idx < first_ord, "eval_W inside unmarked region")
        return (w_ord[idx] + fr * (w_ord[idx + 1] - w_ord[idx])) / unit

    def eval_S(s: Q) -> Q:
        return (eval_W(g * s + lo) + kappa * s * (p1 + p2 * s)) / (2 * lam_v)

    # Continuum check #2: linear S-proxy residual across ALL exact breakpoints on [A_lo, A_hi]
    y_lo, y_hi = g * A_hi + lo, g * A_lo + lo
    k_s0 = int(-(-(y_lo - L) * n // 1))
    k_s1 = int((y_hi - L) * n)
    need(0 <= k_s0 and k_s1 < first_ord, "S-proxy breakpoint indices inside [0, first_ord)")
    break_pts = [A_lo, A_hi] + [(L + Q(k, n) - lo) / g for k in range(k_s0, k_s1 + 1)]
    quad_sag = abs(kappa * p2) / (8 * lam_v * (abs(g) * n) ** 2)
    res_S_exact = max(abs(eval_S(s) - (alpha0 + alpha1 * s)) for s in break_pts) + quad_sag

    eps_pos_needed = res_S_exact / (2 * lam_v)
    eps_max = max(eps_p_v, eps_n_v)
    # Exact Sub-case 2a/2b absorption: -(rho_S + kappa*(eps_max*|A_lo| + c_cub*kappa*A_lo^2))*kappa*|s|*t/2
    eps_neg_needed = (res_S_exact + kappa * (eps_max * abs(A_lo) + c_cub * kappa * A_lo * A_lo)) / (2 * lam_v)
    need(eps_pos_needed <= eps_p_v, "signed eps_pos bound failed")
    need(eps_neg_needed <= eps_n_v, "signed eps_neg bound failed")

    # Continuum check #3: exact signed linear-density chi bounds
    A_r = g * r + lo
    W_r = eval_W(A_r)
    k_r_lo = int((A_r - kappa - L) * n)
    k_r_mid = int((A_r - L) * n)
    k_r_hi = int(-(-(A_r + kappa - L) * n // 1))
    need(0 <= k_r_lo and k_r_hi < first_ord, "chi slope indices inside [0, first_ord)")
    M_chi_p_max = max(Q((w_ord[k + 1] - w_ord[k]) * n, unit) for k in range(k_r_mid, k_r_hi))
    m_chi_m_min = min(Q((w_ord[k + 1] - w_ord[k]) * n, unit) for k in range(k_r_lo, k_r_mid + 1))

    y_chi_lo, y_chi_hi = g * (A_r + kappa) + lo, g * (A_r - kappa) + lo
    kc0 = int(-(-(y_chi_lo - L) * n // 1))
    kc1 = int((y_chi_hi - L) * n)
    need(0 <= kc0 and kc1 < first_ord, "chi S-breakpoint indices inside [0, first_ord)")
    chi_s_pts = [A_r - kappa, A_r + kappa] + [(L + Q(k, n) - lo) / g for k in range(kc0, kc1 + 1)]
    S_chi_max = max(eval_S(u) for u in chi_s_pts) + quad_sag

    c0p_need = (W_r + kappa * (r + kappa / beta) * S_chi_max) / (2 * lam_v)
    c1p_need = M_chi_p_max / (4 * lam_v)
    c0m_need = (W_r + kappa * r * S_chi_max) / (2 * lam_v)
    c1m_need = m_chi_m_min / (4 * lam_v)
    need(c0p_need <= c0p_v, "c_chi0_p bound failed")
    need(c1p_need <= c1p_v, "c_chi1_p bound failed")
    need(c0m_need <= c0m_v, "c_chi0_m bound failed")
    need(c1m_v <= c1m_need, "c_chi1_m lower-slope bound failed")

    # Continuum check #4: x_* jump elimination (with exact +kappa*m3(r) term!) AND x_dagger jump <= 1e-6
    S_r = eval_S(r)
    Q_r = q0 + q1_pos * r + q2 * r * r
    m3_r = m3_0 + m3_1 * r
    need(c0p_v >= S_r + eps_p_v * kappa * r, "x_* linear jump elimination failed")
    need(c1p_v >= Q_r + kappa * m3_r, "x_* quadratic+cubic jump elimination failed")
    h_dag = 2 * kappa * x_dag
    dag_jump = (B / 2) * ((c0p_v - S_r) * h_dag + (c1p_v - Q_r) * h_dag * h_dag)
    need(dag_jump <= Q(1, 1000000), "x_dagger upward jump <= 1e-6 failed")

    # Continuum check #5: marked slope H' <= 1/64, ALL 93 pre-marked knots, AND ALL 19 marked knots!
    max_H_slope = max(Q(hb - ha, unit) / (T / pieces) for ha, hb in zip(h_knots, h_knots[1:]))
    need(max_H_slope <= Q(1, 64), "H' <= 1/64 failed")

    if mark_plans is None or pre_plans is None:
        mark_plans, pre_plans = build_stage2_plans(
            lam_v, d0_v, ce0_v, ceT_v, a0_v, aT_v, q_consts, eps_p_v, eps_n_v, c0p_v, c1p_v, c0m_v, c1m_v, pre_tiers
        )

    mark_lam, pre_lam = eval_stage2(mark_plans, pre_plans, pre_knots, h_knots, at, lam_v, lam_v, pre_tiers)

    # Independent uncached direct replay cross-check on the final witness (zero cache reuse!)
    if verbose:
        area_H_d = sum(ha + hb for ha, hb in zip(h_knots, h_knots[1:])) * T / (2 * pieces * unit)
        area_pre_d = Q(0)
        for (_, _, zk, zk1, *_rest), pk in zip(tiers, pre_knots):
            area_pre_d += sum(pa + pb for pa, pb in zip(pk, pk[1:])) * (zk1 - zk) / (2 * pre_pieces * unit)
        area_tot_d = area_pre_d + area_H_d
        z1_d = tiers[0][2]

        def direct_stage2(u_lo_d: Q, u_hi_d: Q, b_val: Q, dv: Q, cev: Q, alv: Q, sigma: int) -> Q:
            gv = g + alv
            x_pre1 = (z1_d + 2 * sigma * dv) / b_val
            x0 = 2 * sigma * (dv + cev) / (b_val - gv)
            x_kink = (Q(1, 2) + 2 * sigma * (dv + cev)) / (b_val - gv)
            x_Ur = (r - hi + 2 * sigma * dv) / b_val
            x_Urp = (r - hi + 2 * sigma * dv) / (b_val + kappa / beta)
            x_Er = (hi - r + 4 * sigma * dv) / (2 * b_val)
            x_Erp = (hi - r + 4 * sigma * dv) / (2 * (b_val + kappa / beta))
            x_E0 = (hi + 4 * sigma * dv) / (2 * b_val)
            pts = sorted(set([u_lo_d, x_pre1] + [p for p in (x_Ur, x_Urp, Q(0), x0, x_Erp, x_Er, x_E0, x_kink) if u_lo_d < p < x_pre1]))
            mass = u_hi_d + (area_tot_d - Q(1, 2) - 2 * sigma * dv - T) / b_val
            for xa, xb in zip(pts, pts[1:]):
                sub_d = precompute_subinterval(xa, xb, b_val, dv, cev, alv, sigma, lam_v, q_consts, eps_p_v, eps_n_v, c0p_v, c1p_v, c0m_v, c1m_v)
                mass += eval_subinterval(sub_d, at, lam_v) / lam_v
            return mass

        for idx_t, tv in enumerate(knots):
            dv, cev, alv, bv = delta_of(tv, d0_v), ce_of(tv, ce0_v, ceT_v), alpha_of(tv, a0_v, aT_v), b_of(tv, d0_v)
            val_d = Q(1, 2) * direct_stage2(lo, hi, bv, dv, cev, alv, 1) + Q(1, 4) * direct_stage2(lo, hi, bv, dv, cev, alv, -2)
            need(val_d == mark_lam[idx_t], f"direct replay mismatch on mark knot {idx_t}")
        for idx_k, (js, je, zk, zk1, mk, dk, cek, alk, cbk, bk) in enumerate(tiers):
            for ell in range(pre_pieces + 1):
                Av_z = zk + ell * (zk1 - zk) / pre_pieces - Q(5, 6)
                val_d = (
                    Q(1, 2) * direct_stage2(Av_z, Av_z + 1, bk, dk, cek, alk, 1)
                    + Q(1, 4) * direct_stage2(-2 * Av_z - 1, -2 * Av_z, bk, dk, cek, alk, -2)
                )
                need(val_d == pre_lam[idx_k][ell], f"direct replay mismatch on pre tier {idx_k+1} knot {ell}")

    mark_ratios = [v / (lam_v * Q(hk, unit)) for v, hk in zip(mark_lam, h_knots)]
    need(all(v * unit >= lam_v * hk for v, hk in zip(mark_lam, h_knots)), "G_hat(t_k) >= lam*H(t_k) failed")

    pre_ratios = []
    for k, (pvals, pk) in enumerate(zip(pre_lam, pre_knots)):
        for ell, (v, p_int) in enumerate(zip(pvals, pk)):
            need(v * unit >= lam_v * p_int, f"G_pre({k+1}, {ell}) >= lam*P failed")
            pre_ratios.append(v / (lam_v * Q(p_int, unit)))

    # Exact rational 24-term atanh conversion
    _, ln_inv_lam_hi = atanh_ln_bounds(1 / lam_v, terms=24)
    ln2_lo, _ = atanh_ln_bounds(Q(2, 1), terms=24)
    c4c_sq_ub = 8 * ln_inv_lam_hi / ln2_lo
    cnat_sq_ub = 8 * ln_inv_lam_hi
    need(c4c_sq_ub < TARGET_C4C_9 * TARGET_C4C_9, "C_4c < 2.505331897 failed")
    need(c4c_sq_ub < TARGET_C4C_12 * TARGET_C4C_12, "C_4c < 2.505331896637 failed")
    need(cnat_sq_ub < TARGET_CNAT_9 * TARGET_CNAT_9, "C_nat < 2.085825624 failed")
    need(cnat_sq_ub < TARGET_CNAT_12 * TARGET_CNAT_12, "C_nat < 2.085825623026 failed")
    need(lam_v > PREMARKED_LAM and lam_v > DONAHUE_V3_LAM and lam_v > DONAHUE_V3_CEIL, "strict beat over pre-marked tower and Donahue v3")
    need(c4c_sq_ub < PREMARKED_C4C * PREMARKED_C4C and c4c_sq_ub < DONAHUE_V3_C4C * DONAHUE_V3_C4C, "strict C_4c beat")
    need(cnat_sq_ub < PREMARKED_CNAT * PREMARKED_CNAT and cnat_sq_ub < DONAHUE_V3_CNAT * DONAHUE_V3_CNAT, "strict C_nat beat")

    payload = {
        "n": n, "j0": j0, "j1": j1, "j_pre_start": j_pre_start, "j_d_start": j_d_start,
        "K_pre": K_pre, "pre_pieces": pre_pieces, "pre_step": pre_step,
        "pieces": pieces, "step": step, "unit": unit,
        "kappa": str(kappa), "d0": str(d0_v), "a0": str(a0_v), "aT": str(aT_v),
        "ce0_m": str(ce0_v), "ceT_m": str(ceT_v),
        "pre_tiers": [[js, je, str(dk), str(cek), str(alk)] for js, je, dk, cek, alk in pre_tiers],
        "lam": str(lam_v), "aux": str(aux_v),
        "b0_sl": str(b0_v), "b1_sl": str(b1_sl), "b2_sl": str(b2_sl),
        "alpha0": str(alpha0), "alpha1": str(alpha1),
        "eps_pos": str(eps_p_v), "eps_neg": str(eps_n_v),
        "c_chi0_p": str(c0p_v), "c_chi1_p": str(c1p_v),
        "c_chi0_m": str(c0m_v), "c_chi1_m": str(c1m_v),
        "delta_jump_max": str(delta_jump_max),
        "w_ord": w_ord,
        "pre_knots": pre_knots,
        "h_knots": h_knots,
    }
    canon = json.dumps(payload, separators=(",", ":")).encode("utf-8")
    witness_sha256 = hashlib.sha256(canon).hexdigest()
    if dump_witness_path is not None:
        Path(dump_witness_path).write_bytes(canon)

    elapsed = elapsed_offset + (time.time() - t_start)
    g_T = mark_lam[-1]

    def fmt_q(val: Q, decs: int) -> str:
        sgn = "-" if val < 0 else ""
        av = abs(val)
        scaled = (av * 10**decs).__floor__()
        ip, fp = divmod(scaled, 10**decs)
        return f"{sgn}{ip}.{fp:0{decs}d}"

    result = {
        "status": "CERTIFIED",
        "elapsed_s": round(elapsed, 2),
        "lam": str(lam_v),
        "lam_dec": fmt_q(lam_v, 9),
        "aux": str(aux_v),
        "floor_1e12_G_hat_T": (g_T * 10**12).__floor__(),
        "min_mark_ratio": fmt_q(min(mark_ratios), 12),
        "min_pre_ratio": fmt_q(min(pre_ratios), 12),
        "delta_H": fmt_q(delta_H, 10),
        "max_abs_jump": fmt_q(max_abs_jump, 10),
        "max_H_slope": fmt_q(max_H_slope, 6),
        "res_S_exact": fmt_q(res_S_exact, 9),
        "eps_pos_needed": fmt_q(eps_pos_needed, 9),
        "eps_neg_needed": fmt_q(eps_neg_needed, 9),
        "c0p_need": fmt_q(c0p_need, 7),
        "c1p_need": fmt_q(c1p_need, 7),
        "c0m_need": fmt_q(c0m_need, 7),
        "c1m_need": fmt_q(c1m_need, 7),
        "dag_jump": fmt_q(dag_jump, 10),
        "c4c_ub_9": "2.505331897",
        "c4c_ub_12": "2.505331896637",
        "cnat_ub_9": "2.085825624",
        "cnat_ub_12": "2.085825623026",
        "witness_sha256": witness_sha256,
        "_w_ord": w_ord,
        "_pre_knots": pre_knots,
        "_h_knots": h_knots,
    }
    if verbose:
        print(f"CERTIFIED lambda = {lam_v} = {result['lam_dec']}  (aux = {aux_v}, elapsed = {elapsed:.2f}s)")
        print(f"  floor(10^12 * G_hat(T)) = {result['floor_1e12_G_hat_T']}  (min mark ratio = {result['min_mark_ratio']}, min pre ratio = {result['min_pre_ratio']})")
        print(f"  max |Delta_k| (all 32 jumps) = {result['max_abs_jump']} <= 0.0000005000  |  Delta_H = {result['delta_H']}  |  max H' = {result['max_H_slope']} <= 0.015625")
        print(f"  S-proxy residual = {result['res_S_exact']}  (eps_pos_need = {result['eps_pos_needed']} <= {fmt_q(eps_p_v, 6)}, eps_neg_need = {result['eps_neg_needed']} <= {fmt_q(eps_n_v, 6)})")
        print(f"  chi bounds: c0p={result['c0p_need']}<=0.216380, c1p={result['c1p_need']}<=0.4116, c0m={result['c0m_need']}<=0.216370, c1m=0.4044<={result['c1m_need']}")
        print(f"  x_* jump ELIMINATED (f_h(r^-) >= f_h(r^+))  |  x_dagger jump = {result['dag_jump']} <= 0.000001")
        print(f"  C_4c  <= sqrt(8*log_2(1/lam)) < {result['c4c_ub_12']} < {result['c4c_ub_9']}  (beats pre-marked tower by -1.428e-7, Donahue v3 by -3.016e-7!)")
        print(f"  C_nat <= sqrt(8*ln(1/lam))    < {result['cnat_ub_12']} < {result['cnat_ub_9']}  (beats pre-marked tower by -1.189e-7, Donahue v3 by -2.511e-7!)")
        print(f"  beats pre-marked tower (0.580518489) by +{fmt_q(lam_v - PREMARKED_LAM, 10)}, Donahue v3 ceiling (0.5805184508) by +{fmt_q(lam_v - DONAHUE_V3_CEIL, 10)}")
        print(f"  witness_sha256 = {witness_sha256}")
    return result


def run_controls(w_ord: list[int], pre_knots: list[list[int]], h_knots: list[int]) -> None:
    print("\n=== RUNNING 13 ADVERSARIAL NEGATIVE CONTROLS (ALL MUST FAIL!) ===")
    # C1: full 100-turn rebuild at inflated lam (+1e-9 = 0.580518526)
    try:
        build_and_verify(verbose=False, lam_v=lam + Q(1, 10**9), aux_v=aux + Q(1, 10**9))
    except AssertionError as exc:
        print(f"  [PASS REJECTED] C1: full rebuild at inflated lam (+1e-9) -> {exc}")
    else:
        raise RuntimeError("CONTROL FAILED TO REJECT: C1")

    w_tamper = list(w_ord)
    w_tamper[20000] += 10**13
    p_tamper = [list(pk) for pk in pre_knots]
    p_tamper[15][1] += pre_step * 10**11
    h_tamper = list(h_knots)
    h_tamper[5] += step * 10**8

    bad_pre_mem = list(PRE_TIERS_DEFAULT)
    js0, je0, dk0, _, alk0 = bad_pre_mem[0]
    bad_pre_mem[0] = (js0, je0, dk0, Q(-1300, 10**6), alk0)

    bad_pre_alpha = list(PRE_TIERS_DEFAULT)
    js0, je0, dk0, cek0, _ = bad_pre_alpha[0]
    bad_pre_alpha[0] = (js0, je0, dk0, cek0, Q(-1, 1000))

    cases = [
        ("C2: overly tight quadratic slope b0_sl (-2e-4)", w_ord, pre_knots, h_knots, dict(b0_v=b0_sl - Q(2, 10000))),
        ("C3: overly small eps_pos (2e-5 < need)", w_ord, pre_knots, h_knots, dict(eps_p_v=Q(2, 10**5))),
        ("C4: overly small c_chi0_p (0.2162 < need)", w_ord, pre_knots, h_knots, dict(c0p_v=Q(2162, 10000))),
        ("C5: overly large c_chi1_m (0.4060 > m_min)", w_ord, pre_knots, h_knots, dict(c1m_v=Q(4060, 10000))),
        ("C6: illegal marked memory ce0_m = -400/10^6 (c_base(0) < floor)", w_ord, pre_knots, h_knots, dict(ce0_v=Q(-400, 10**6))),
        ("C7: illegal pre-marked memory c_eff_1 = -1300/10^6 (c_base_1 < floor)", w_ord, pre_knots, h_knots, dict(pre_tiers=tuple(bad_pre_mem))),
        ("C8: illegal negative marked slope a0 = -1/1000", w_ord, pre_knots, h_knots, dict(a0_v=Q(-1, 1000))),
        ("C9: illegal negative pre-marked slope alpha_1 = -1/1000", w_ord, pre_knots, h_knots, dict(pre_tiers=tuple(bad_pre_alpha))),
        ("C10: single-node w_ord tamper (+1e13 at i=20000)", w_tamper, pre_knots, h_knots, {}),
        ("C11: single-knot pre_knots tamper (+pre_step*1e11 at tier 16 knot 1)", w_ord, p_tamper, h_knots, {}),
        ("C12: single-knot h_knots tamper (+step*1e8 at k=5)", w_ord, pre_knots, h_tamper, {}),
        ("C13: overly small eps_neg (26/10^6 < true Sub-case 2a need)", w_ord, pre_knots, h_knots, dict(eps_n_v=Q(26, 10**6))),
    ]
    for label, wo, pk, hk, kw in cases:
        try:
            verify_witness_full(wo, pk, hk, check_ord_rows=True, verbose=False, **kw)
        except AssertionError as exc:
            print(f"  [PASS REJECTED] {label} -> {exc}")
        else:
            raise RuntimeError(f"CONTROL FAILED TO REJECT: {label}")
    print("ALL 13/13 ADVERSARIAL NEGATIVE CONTROLS CLEANLY REJECTED!")


def run_finite_depth_3ap_sanity() -> None:
    """Direct exact-rational finite-depth (d = 1, 2, 3, 4) geometric sanity check of K_d!
    Completely independent of the operator/certifier: directly checks:
      1. Exact Lemma 1 triple-sum exclusion (X1 + X2 + X3 != tau mod 1) across heterogeneous
         combinations of unmarked, Phase-I pre-marked, Phase-II pre-marked, and marked states
         WITH linear-x lower-floor slope h' = 2*sigma'*c_eff + alpha*x';
      2. Direct 3-AP lexicographic height-defect positivity (first nonzero w_1^2 + w_3^2 - 2*w_2^2 > 0)
         for all non-constant 3-APs found in K_d(0, 0, 1, 0, 0) at d = 2, 3, 4!
    Uses ONLY exact fractions.Fraction arithmetic (zero floats even in the sanity test!).
    """
    print("\n=== RUNNING EXACT-RATIONAL FINITE-DEPTH 3-AP-FREENESS SANITY TESTS (d = 1, 2, 3, 4) ===")
    tiers = tier_derived(PRE_TIERS_DEFAULT)

    def state_params(x: Q, t: Q, sig: int, h: Q, k: int):
        if t > 0:
            dv = delta_of(t, d0)
            cev = ce_of(t, ce0_m, ceT_m)
            alv = alpha_of(t, a0, aT)
            bv = b_of(t, d0)
            q_sh = -g * sig * t / 2
            u_s = (bv - g) * x / 2 - sig * dv
            ze = bv * x - 2 * sig * dv
            pm = sig * cev + alv * x / 2
            return q_sh, u_s, ze, pm
        if k > 0:
            _, _, _, _, _, dk, cek, alk, _, bk = tiers[k - 1]
            u_s = (bk - g) * x / 2 - sig * dk
            ze = bk * x - 2 * sig * dk
            pm = sig * cek + alk * x / 2
            return Q(0), u_s, ze, pm
        return Q(0), (B - g) * x / 2, B * x, h / 2

    def step_exact(w_mod1: Q, st: tuple[Q, Q, int, Q, int]):
        x, t, sig, h, k = st
        q_sh, u_s, ze, pm = state_params(x, t, sig, h, k)
        w_rep = w_mod1 - 1 if w_mod1 >= Q(9, 10) else w_mod1
        y = w_rep - q_sh
        p = max(pm, min(u_s - Q(1, 4), (T - g * x) / 2))
        y_hi = min(Q(3, 4) + p, Q(1, 2) + u_s)
        if not (p < y < y_hi) or y == Q(1, 2) + p:
            return False, w_rep, 0, st
        if ze > Q(1, 2):
            tp = min(T, ze - Q(1, 2))
            kp = 0
        else:
            tp = Q(0)
            kp = 0
            for idx_k, (_, _, zk, *_rest) in enumerate(tiers, start=1):
                if ze >= zk:
                    kp = idx_k
        if y < Q(1, 2) + p:
            sig_p = 1
            xp = g * x + 2 * y - Q(1, 3) - tp
            br = 0
        else:
            sig_p = -2
            xp = -2 * g * x + Q(8, 3) - 4 * y + 2 * tp
            br = 1
        if tp > 0:
            hp = sig_p * 2 * ce_of(tp, ce0_m, ceT_m) + alpha_of(tp, a0, aT) * xp
        elif kp > 0:
            hp = sig_p * 2 * tiers[kp - 1][6] + tiers[kp - 1][7] * xp
        else:
            hp = -kappa * sig_p * x
        need(L < xp < R, f"x'={xp} outside I")
        if tp > 0:
            need(lo < xp < hi, f"marked x'={xp} outside J")
        if kp > 0 and sig_p == 1:
            need(xp > -1 / tiers[kp - 1][4], f"pre-marked direct x'={xp} <= -1/m_k")
        need(Q(-1, 10) < w_rep < Q(9, 10), f"w_rep={w_rep} outside (-1/10, 9/10)")
        return True, w_rep, br, (xp, tp, sig_p, hp, kp)

    def trace_exact(X: list[Q], st: tuple[Q, Q, int, Q, int] = (Q(0), Q(0), 1, Q(0), 0)):
        d = len(X)
        cur = [v % 1 for v in X]
        w_reps = []
        for idx_s in range(d):
            w0 = cur[0]
            if idx_s == d - 1:
                w_rep = w0 - 1 if w0 >= Q(9, 10) else w0
                if not (Q(1, 6) < w_rep < Q(1, 2)):
                    return False, []
                w_reps.append(w_rep)
                return True, w_reps
            ok, w_rep, br, st = step_exact(w0, st)
            if not ok:
                return False, []
            w_reps.append(w_rep)
            tail = cur[1:]
            cur = tail if br == 0 else [(Q(1, 2) - 2 * v) % 1 for v in tail]
        return True, w_reps

    rng = random.Random(20261216)
    M = 10000

    # 1. Lemma 1 Case 1 stress test across Phase-I, Phase-II, and marked parents (d = 1, 2, 3)
    l1_checked = 0
    parent_xs = [Q(j, n) for j in range(30420, 31060, 29)] + [Q(-2, 5), Q(0), Q(2, 5), Q(1, 2)]
    for d in (1, 2, 3):
        for px in parent_xs:
            for pt, psig, pk_par in ((Q(0), 1, 0), (Q(0), 1, 5), (Q(0), -2, 22), (T / 2, 1, 0), (T / 2, -2, 0)):
                if pt > 0 and not (lo <= px <= hi):
                    continue
                if pk_par > 0 and psig == 1 and px <= -1 / tiers[pk_par - 1][4]:
                    continue
                if pt > 0:
                    hp0 = psig * 2 * ce_of(pt, ce0_m, ceT_m) + alpha_of(pt, a0, aT) * px
                elif pk_par > 0:
                    hp0 = psig * 2 * tiers[pk_par - 1][6] + tiers[pk_par - 1][7] * px
                else:
                    hp0 = Q(0)
                st_p = (px, pt, psig, hp0, pk_par)
                q_sh, u_s, _, pm = state_params(*st_p)
                p = max(pm, min(u_s - Q(1, 4), (T - g * px) / 2))
                y_hi = min(Q(3, 4) + p, Q(1, 2) + u_s)
                if y_hi <= Q(1, 2) + p:
                    continue
                y2 = Q(1, 2) + p + (y_hi - (Q(1, 2) + p)) * Q(rng.randint(1, 9), 10)
                s13 = 2 * y2 - 1
                hi_y1 = min(Q(1, 2) + p, s13 - p)
                if hi_y1 <= p:
                    continue
                y1 = p + (hi_y1 - p) * Q(rng.randint(1, 9), 10)
                y3 = s13 - y1
                if not (p < y3 < Q(1, 2) + p):
                    continue
                ok1, _, b1, st1 = step_exact((y1 + q_sh) % 1, st_p)
                ok2, _, b2, st2 = step_exact((y2 + q_sh) % 1, st_p)
                ok3, _, b3, st3 = step_exact((y3 + q_sh) % 1, st_p)
                need(ok1 and ok2 and ok3 and b1 == 0 and b2 == 1 and b3 == 0, "carry-1 parent construction")
                for _ in range(10):
                    X1 = [Q(rng.randrange(M), M) for _ in range(d)]
                    X2 = [Q(rng.randrange(M), M) for _ in range(d)]
                    X3 = [(Q(1, 2) - a1 - a2) % 1 for a1, a2 in zip(X1, X2)]
                    in1, _ = trace_exact(X1, st1)
                    if not in1:
                        continue
                    in2, _ = trace_exact(X2, st2)
                    if not in2:
                        continue
                    in3, _ = trace_exact(X3, st3)
                    need(not in3, f"LEMMA 1 VIOLATION at d={d}!")
                    l1_checked += 1

    # 1b. Heterogeneous Case 2 Lemma 1 test: mixed (marked + Phase-I/II pre-marked + unmarked) triples!
    het_checked = 0
    for d in (1, 2, 3):
        for k_pick in (1, 8, 15, 22, 31):
            mk_pick = tiers[k_pick - 1][4]
            cek_pick = tiers[k_pick - 1][6]
            alk_pick = tiers[k_pick - 1][7]
            t_pick = T / 2
            for _ in range(25):
                x1 = Q(-3, 10) + Q(rng.randint(1, 40), 100)
                x2 = -1 / mk_pick + Q(rng.randint(1, 40), 100)
                x3 = -(x1 + t_pick + x2)
                if not (L < x3 < R):
                    continue
                h1 = 2 * ce_of(t_pick, ce0_m, ceT_m) + alpha_of(t_pick, a0, aT) * x1
                h2 = 2 * cek_pick + alk_pick * x2
                # Enforce exact Case-2 invariant: 2*q1 + h1 + h2 + h3 >= 0 (with |h3| <= kappa)
                h3 = max(-kappa, -(h1 + h2 - g * t_pick))
                if h3 > kappa:
                    continue
                st1 = (x1, t_pick, 1, h1, 0)
                st2 = (x2, Q(0), 1, h2, k_pick)
                st3 = (x3, Q(0), 1, h3, 0)
                X1 = [Q(rng.randrange(M), M) for _ in range(d)]
                X2 = [Q(rng.randrange(M), M) for _ in range(d)]
                X3 = [(Q(1, 2) - a1 - a2) % 1 for a1, a2 in zip(X1, X2)]
                in1, _ = trace_exact(X1, st1)
                if not in1:
                    continue
                in2, _ = trace_exact(X2, st2)
                if not in2:
                    continue
                in3, _ = trace_exact(X3, st3)
                need(not in3, f"HETEROGENEOUS LEMMA 1 VIOLATION at d={d}, k={k_pick}!")
                het_checked += 1
    print(f"  [PASS] Lemma 1 triple-sum exclusion (d=1..3, all 31 tiers + heterogeneous marked/pre/unmarked): {l1_checked} Case-1 + {het_checked} heterogeneous Case-2 active pairs, ZERO violations!")

    # 2. Direct 3-AP lexicographic height-defect test on K_d(0, 0, 1, 0, 0) for d = 2, 3, 4
    for d in (2, 3, 4):
        pts = []
        pts_w = []
        tries = 0
        target_pts = 450 if d <= 3 else 300
        while len(pts) < target_pts and tries < 25000:
            tries += 1
            X = [Q(rng.randrange(M), M) for _ in range(d)]
            ok, wr = trace_exact(X)
            if ok:
                pts.append(X)
                pts_w.append(wr)
        ap_count = 0
        for _ in range(4000):
            i = rng.randrange(len(pts))
            j = rng.randrange(len(pts))
            if i == j:
                continue
            X1, X2 = pts[i], pts[j]
            X3 = [(2 * v2 - v1) % 1 for v1, v2 in zip(X1, X2)]
            ok3, wr3 = trace_exact(X3)
            if ok3:
                ap_count += 1
                wr1, wr2 = pts_w[i], pts_w[j]
                first_def = Q(0)
                for w1, w2, w3 in zip(wr1, wr2, wr3):
                    dk = w1 * w1 + w3 * w3 - 2 * w2 * w2
                    if dk != 0:
                        first_def = dk
                        break
                need(first_def > 0, f"NON-POSITIVE HEIGHT DEFECT {first_def} at d={d}!")
        print(f"  [PASS] d={d}: tested {ap_count} non-constant exact-rational 3-APs in K_{d}; 100% had strictly positive first defect!")


def main() -> None:
    ap = argparse.ArgumentParser(description="Zero-float exact rational certifier for C_4c < 2.505331897.")
    ap.add_argument("--dump-witness", type=str, default=None, help="Dump canonical JSON witness.")
    ap.add_argument("--controls", action="store_true", help="Run all 13 adversarial negative controls.")
    ap.add_argument("--sanity", action="store_true", help="Run exact-rational finite-depth 3-AP-freeness sanity tests.")
    args = ap.parse_args()
    res = build_and_verify(dump_witness_path=args.dump_witness, verbose=True)
    if args.controls:
        run_controls(res["_w_ord"], res["_pre_knots"], res["_h_knots"])
    if args.sanity:
        run_finite_depth_3ap_sanity()


if __name__ == "__main__":
    main()
