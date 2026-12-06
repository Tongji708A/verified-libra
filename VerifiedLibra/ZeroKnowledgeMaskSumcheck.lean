/-
Libra zero-knowledge masked sumcheck (Xie, Zhang, Zhang, Papamanthou, Song).

Each round publishes `F(X) + ρ * Mask(X)` instead of the witness polynomial `F`.
When `ρ` is a unit the mask is a one-time pad: every transcript value is hit by
exactly one mask. When `ρ = 0` the published value is the witness itself.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

open Finset BigOperators

namespace VerifiedLibra.ZeroKnowledgeMaskSumcheck

variable {R : Type*} [CommRing R]

/-- Masked evaluation of a witness polynomial at one point. -/
def maskedPoint (F_val Mask_val ρ : R) : R :=
  F_val + ρ * Mask_val

/-- The mask that sends a secret evaluation to a chosen transcript value. -/
def oneTimeMask (ρ_inv F_val T_val : R) : R :=
  ρ_inv * (T_val - F_val)

/-- A scalar passes through a finite sum. -/
theorem scalar_pull_sum {ι : Type*} (s : Finset ι) (a : R) (g : ι → R) :
    ∑ i ∈ s, a * g i = a * ∑ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [sum_cons hi, sum_cons hi, ih, mul_add]

/--
Hypercube claim of the masked polynomial splits into the witness sum plus
`ρ` times the mask sum.
-/
theorem zk_masked_hypercube_sum {H : Type*} [Fintype H]
    (F Mask : H → R) (ρ : R) :
    (∑ x : H, (F x + ρ * Mask x)) =
      (∑ x : H, F x) + ρ * (∑ x : H, Mask x) := by
  rw [sum_add_distrib, scalar_pull_sum]

/-- One boolean sumcheck round: evaluations at `0` and `1`. -/
theorem zk_masked_univariate_round
    (F Mask : R → R) (ρ : R) :
    (F 0 + ρ * Mask 0) + (F 1 + ρ * Mask 1) =
      (F 0 + F 1) + ρ * (Mask 0 + Mask 1) := by
  ring

/-- Left-multiplication by a unit is injective. -/
theorem unit_left_mul_inj {ρ ρ_inv : R} (hρ : ρ * ρ_inv = 1)
    {m1 m2 : R} (h : ρ * m1 = ρ * m2) : m1 = m2 := by
  have hleft : ρ_inv * ρ = 1 := by
    rw [mul_comm]
    exact hρ
  calc
    m1 = (ρ_inv * ρ) * m1 := by rw [hleft, one_mul]
    _ = ρ_inv * (ρ * m1) := by rw [mul_assoc]
    _ = ρ_inv * (ρ * m2) := by rw [h]
    _ = (ρ_inv * ρ) * m2 := by rw [mul_assoc]
    _ = m2 := by rw [hleft, one_mul]

/--
If `ρ` is a unit, the mask `ρ_inv * (T_val - F_val)` opens exactly to the
target transcript value, and that mask is the only one that does so.
-/
theorem zk_mask_one_time_pad_recovery
    {ρ ρ_inv : R} (hρ : ρ * ρ_inv = 1) (F_val T_val : R) :
    F_val + ρ * oneTimeMask ρ_inv F_val T_val = T_val ∧
      ∀ m1 m2 : R,
        F_val + ρ * m1 = F_val + ρ * m2 → m1 = m2 := by
  refine And.intro ?_ ?_
  · unfold oneTimeMask
    calc
      F_val + ρ * (ρ_inv * (T_val - F_val))
          = F_val + (ρ * ρ_inv) * (T_val - F_val) := by rw [mul_assoc]
      _ = F_val + (T_val - F_val) := by rw [hρ, one_mul]
      _ = T_val := by abel
  · intro m1 m2 h
    exact unit_left_mul_inj hρ (add_left_cancel h)

/-- A zero masking coefficient publishes the witness evaluation unchanged. -/
theorem zk_zero_rho_leaks_witness (F_val Mask_val ρ : R) (hρ : ρ = 0) :
    F_val + ρ * Mask_val = F_val := by
  rw [hρ, zero_mul, add_zero]

/-- The leaked value is the masked point at `ρ = 0`. -/
theorem zk_zero_rho_maskedPoint (F_val Mask_val : R) :
    maskedPoint F_val Mask_val 0 = F_val := by
  unfold maskedPoint
  exact zk_zero_rho_leaks_witness F_val Mask_val 0 rfl

end VerifiedLibra.ZeroKnowledgeMaskSumcheck
