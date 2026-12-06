/-
Libra quadratic GKR round extractor (Xie, Zhang, Zhang, Papamanthou, Song).

Three unit-separated challenges determine a quadratic round polynomial, so the
boolean sum `p(0)+p(1)` is forced. The same gap argument unbinds a masked claim
`(S_F - claim_F) + ρ · (S_R - claim_R)`.
-/

import Mathlib.Tactic.Ring
namespace VerifiedLibra.LibraRoundExtractor

variable {R : Type*} [CommRing R]

/-- Quadratic univariate sent in one Libra / GKR sumcheck round. -/
def quadraticRound (c0 c1 c2 x : R) : R :=
  c0 + c1 * x + c2 * x ^ 2

/-- Boolean hypercube sum of a quadratic is `2·c₀ + c₁ + c₂`. -/
theorem quadratic_poly_boolean_sum (c0 c1 c2 : R) :
    quadraticRound c0 c1 c2 0 + quadraticRound c0 c1 c2 1 = 2 * c0 + c1 + c2 := by
  unfold quadraticRound
  ring

/-- First divided difference of a quadratic factors through the node gap. -/
theorem quadratic_eval_gap (d0 d1 d2 r s : R) :
    quadraticRound d0 d1 d2 s - quadraticRound d0 d1 d2 r =
      (s - r) * (d1 + d2 * (s + r)) := by
  unfold quadraticRound
  ring

/-- Left-multiplication by a unit kills only the zero scalar. -/
theorem unit_gap_mul_eq_zero {u δ z : R} (hu : u * δ = 1) (hz : δ * z = 0) : z = 0 := by
  calc
    z = (u * δ) * z := by rw [hu, one_mul]
    _ = u * (δ * z) := by rw [mul_assoc]
    _ = u * 0 := by rw [hz]
    _ = 0 := by rw [mul_zero]

private theorem gap_slope (d0 d1 d2 r s : R)
    (er : quadraticRound d0 d1 d2 r = 0) (es : quadraticRound d0 d1 d2 s = 0)
    (u : R) (hu : u * (s - r) = 1) : d1 + d2 * (s + r) = 0 := by
  have hdiff : quadraticRound d0 d1 d2 s - quadraticRound d0 d1 d2 r = 0 := by
    rw [er, es]; exact sub_self 0
  rw [quadratic_eval_gap] at hdiff
  exact unit_gap_mul_eq_zero hu hdiff

/-- A quadratic with three unit-separated roots is the zero polynomial. -/
theorem quadratic_three_unit_roots
    (d0 d1 d2 r0 r1 r2 u01 u02 u12 : R)
    (h01 : u01 * (r1 - r0) = 1) (h02 : u02 * (r2 - r0) = 1) (h12 : u12 * (r2 - r1) = 1)
    (e0 : quadraticRound d0 d1 d2 r0 = 0) (e1 : quadraticRound d0 d1 d2 r1 = 0)
    (e2 : quadraticRound d0 d1 d2 r2 = 0) : d2 = 0 ∧ d1 = 0 ∧ d0 = 0 := by
  have step01 := gap_slope d0 d1 d2 r0 r1 e0 e1 u01 h01
  have step02 := gap_slope d0 d1 d2 r0 r2 e0 e2 u02 h02
  have hd2 : d2 = 0 := by
    have hsub : (d1 + d2 * (r2 + r0)) - (d1 + d2 * (r1 + r0)) = 0 := by
      rw [step01, step02]; exact sub_self 0
    have hfac : (d1 + d2 * (r2 + r0)) - (d1 + d2 * (r1 + r0)) = (r2 - r1) * d2 := by
      ring
    exact unit_gap_mul_eq_zero h12 (hfac ▸ hsub)
  have hd1 : d1 = 0 := by rw [hd2, zero_mul, add_zero] at step01; exact step01
  have hd0 : d0 = 0 := by
    have hpoly : quadraticRound d0 d1 d2 r0 = d0 := by unfold quadraticRound; rw [hd1, hd2]; ring
    exact hpoly ▸ e0
  exact ⟨hd2, hd1, hd0⟩

theorem quadratic_diff_vanishes (a0 a1 a2 b0 b1 b2 r : R)
    (hr : quadraticRound a0 a1 a2 r = quadraticRound b0 b1 b2 r) :
    quadraticRound (a0 - b0) (a1 - b1) (a2 - b2) r = 0 := by
  calc
    quadraticRound (a0 - b0) (a1 - b1) (a2 - b2) r
        = quadraticRound a0 a1 a2 r - quadraticRound b0 b1 b2 r := by
          unfold quadraticRound; ring
    _ = 0 := by rw [hr]; exact sub_self _

/-- Quadratics agreeing at three unit-separated challenges have equal coefficients. -/
theorem libra_three_point_poly_eq
    (a0 a1 a2 b0 b1 b2 r0 r1 r2 u01 u02 u12 : R)
    (h01 : u01 * (r1 - r0) = 1) (h02 : u02 * (r2 - r0) = 1) (h12 : u12 * (r2 - r1) = 1)
    (h0 : quadraticRound a0 a1 a2 r0 = quadraticRound b0 b1 b2 r0)
    (h1 : quadraticRound a0 a1 a2 r1 = quadraticRound b0 b1 b2 r1)
    (h2 : quadraticRound a0 a1 a2 r2 = quadraticRound b0 b1 b2 r2) :
    a2 = b2 ∧ a1 = b1 ∧ a0 = b0 := by
  have hzero := quadratic_three_unit_roots (a0 - b0) (a1 - b1) (a2 - b2) r0 r1 r2 u01 u02 u12
    h01 h02 h12 (quadratic_diff_vanishes a0 a1 a2 b0 b1 b2 r0 h0)
    (quadratic_diff_vanishes a0 a1 a2 b0 b1 b2 r1 h1)
    (quadratic_diff_vanishes a0 a1 a2 b0 b1 b2 r2 h2)
  exact ⟨sub_eq_zero.mp hzero.1, sub_eq_zero.mp hzero.2.1, sub_eq_zero.mp hzero.2.2⟩

/-- Three-point agreement forces the boolean round sums to coincide. -/
theorem libra_round_sum_soundness
    (a0 a1 a2 b0 b1 b2 r0 r1 r2 u01 u02 u12 : R)
    (h01 : u01 * (r1 - r0) = 1) (h02 : u02 * (r2 - r0) = 1) (h12 : u12 * (r2 - r1) = 1)
    (h0 : quadraticRound a0 a1 a2 r0 = quadraticRound b0 b1 b2 r0)
    (h1 : quadraticRound a0 a1 a2 r1 = quadraticRound b0 b1 b2 r1)
    (h2 : quadraticRound a0 a1 a2 r2 = quadraticRound b0 b1 b2 r2) :
    quadraticRound a0 a1 a2 0 + quadraticRound a0 a1 a2 1 =
      quadraticRound b0 b1 b2 0 + quadraticRound b0 b1 b2 1 := by
  obtain ⟨ha2, ha1, ha0⟩ :=
    libra_three_point_poly_eq a0 a1 a2 b0 b1 b2 r0 r1 r2 u01 u02 u12 h01 h02 h12 h0 h1 h2
  rw [ha0, ha1, ha2]

/-- Two masked openings at a unit gap unbind both the witness sum and the mask sum. -/
theorem libra_mask_unbinding_two_rho
    (S_F claim_F S_R claim_R ρ₀ ρ₁ inv : R)
    (h0 : (S_F - claim_F) + ρ₀ * (S_R - claim_R) = 0)
    (h1 : (S_F - claim_F) + ρ₁ * (S_R - claim_R) = 0)
    (hinv : inv * (ρ₁ - ρ₀) = 1) : S_F = claim_F ∧ S_R = claim_R := by
  have hB : (ρ₁ - ρ₀) * (S_R - claim_R) = 0 := by
    have hsub : ((S_F - claim_F) + ρ₁ * (S_R - claim_R)) -
        ((S_F - claim_F) + ρ₀ * (S_R - claim_R)) = 0 := by
      rw [h0, h1]; exact sub_self 0
    have hfac : ((S_F - claim_F) + ρ₁ * (S_R - claim_R)) -
        ((S_F - claim_F) + ρ₀ * (S_R - claim_R)) = (ρ₁ - ρ₀) * (S_R - claim_R) := by ring
    exact hfac ▸ hsub
  have hR : S_R - claim_R = 0 := unit_gap_mul_eq_zero hinv hB
  have hF : S_F - claim_F = 0 := by rw [hR, mul_zero, add_zero] at h0; exact h0
  exact ⟨sub_eq_zero.mp hF, sub_eq_zero.mp hR⟩

end VerifiedLibra.LibraRoundExtractor
