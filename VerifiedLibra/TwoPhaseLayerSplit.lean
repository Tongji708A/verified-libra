/-
Libra two-phase layer split (Xie, Zhang, Zhang, Papamanthou, Song, CRYPTO 2019, Lemma 1).

A product-index GKR claim `∑ x, ∑ y, f1 x y * f2 x * f3 y` factors because `f2 x`
does not depend on `y`. Phase 1 sumchecks `∑ x, f2 x * h_g x` with
`h_g x = ∑ y, f1 x y * f3 y`. Phase 2 recovers the challenged row by summing over `y`.
The same split covers a combined addition and multiplication layer, and `h_g` is
linear in the previous-layer vector `f3`.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

open Finset BigOperators

namespace VerifiedLibra.TwoPhaseLayerSplit

variable {R : Type*} [CommRing R]

/-- Left factor passes through a finite sum. -/
theorem const_mul_sum {ι : Type*} (s : Finset ι) (a : R) (f : ι → R) :
    a * (∑ i ∈ s, f i) = ∑ i ∈ s, a * f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [sum_cons hi, sum_cons hi, mul_add, ih]

/-- Phase-1 table: for each `x`, sum the wiring predicate against `f3`. -/
def h_g {X Y : Type*} [Fintype Y] (f1 : X → Y → R) (f3 : Y → R) (x : X) : R :=
  ∑ y : Y, f1 x y * f3 y

/-- At a fixed `x`, `f2 x` factors out of the inner sum over `Y`. -/
theorem phase1_pull_f2 {X Y : Type*} [Fintype Y]
    (f1 : X → Y → R) (f2 : X → R) (f3 : Y → R) (x : X) :
    (∑ y : Y, f1 x y * f2 x * f3 y) = f2 x * h_g f1 f3 x := by
  rw [h_g, const_mul_sum]
  refine Finset.sum_congr rfl ?_
  intro y _
  ring

/-- Phase 2 is the definition of one table entry at the sumcheck challenge `u`. -/
theorem phase2_row {X Y : Type*} [Fintype Y]
    (f1 : X → Y → R) (f3 : Y → R) (u : X) :
    h_g f1 f3 u = ∑ y : Y, f1 u y * f3 y := rfl

/--
Decouple the `|X| × |Y|` product sum into a phase-1 sum over `x : X` of
`f2 x * h_g x`, with phase 2 recovering `h_g u` by summing over `y : Y`.
-/
theorem libra_two_phase_factorization {X Y : Type*} [Fintype X] [Fintype Y]
    (f1 : X → Y → R) (f2 : X → R) (f3 : Y → R) :
    (∑ x : X, ∑ y : Y, f1 x y * f2 x * f3 y) = ∑ x : X, f2 x * h_g f1 f3 x := by
  refine Finset.sum_congr rfl ?_
  intro x _
  exact phase1_pull_f2 f1 f2 f3 x

/-- One gate of a combined addition and multiplication layer, expanded. -/
theorem add_mul_gate_expand {X Y : Type*}
    (addGate mulGate : X → Y → R) (f2 : X → R) (f3 : Y → R) (x : X) (y : Y) :
    addGate x y * (f2 x + f3 y) + mulGate x y * (f2 x * f3 y) =
      f2 x * addGate x y + addGate x y * f3 y + f2 x * (mulGate x y * f3 y) := by
  ring

/-- The inner sum over `Y` for one `x` matches the phase-1 combined table. -/
theorem add_mul_inner_split {X Y : Type*} [Fintype Y]
    (addGate mulGate : X → Y → R) (f2 : X → R) (f3 : Y → R) (x : X) :
    (∑ y : Y, (addGate x y * (f2 x + f3 y) + mulGate x y * (f2 x * f3 y))) =
      f2 x * ((∑ y : Y, mulGate x y * f3 y) + (∑ y : Y, addGate x y))
        + (∑ y : Y, addGate x y * f3 y) := by
  simp_rw [add_mul_gate_expand addGate mulGate f2 f3 x]
  rw [sum_add_distrib, sum_add_distrib, ← const_mul_sum, ← const_mul_sum]
  ring

/--
Combined addition and multiplication GKR claim, rewritten so each outer summand
depends on `x` only through `f2 x` and three precomputed sums over `Y`.
-/
theorem libra_add_and_mul_combined_split {X Y : Type*} [Fintype X] [Fintype Y]
    (addGate mulGate : X → Y → R) (f2 : X → R) (f3 : Y → R) :
    (∑ x : X, ∑ y : Y,
        (addGate x y * (f2 x + f3 y) + mulGate x y * (f2 x * f3 y))) =
      ∑ x : X,
        (f2 x * ((∑ y : Y, mulGate x y * f3 y) + (∑ y : Y, addGate x y))
          + (∑ y : Y, addGate x y * f3 y)) := by
  refine Finset.sum_congr rfl ?_
  intro x _
  exact add_mul_inner_split addGate mulGate f2 f3 x

/-- `h_g` is linear in the previous-layer evaluations `f3`. -/
theorem libra_hg_linear_in_f3 {X Y : Type*} [Fintype Y]
    (f1 : X → Y → R) (f3_a f3_b : Y → R) (α : R) (x : X) :
    (∑ y : Y, f1 x y * (f3_a y + α * f3_b y)) =
      (∑ y : Y, f1 x y * f3_a y) + α * (∑ y : Y, f1 x y * f3_b y) := by
  have hterm (y : Y) :
      f1 x y * (f3_a y + α * f3_b y) =
        f1 x y * f3_a y + α * (f1 x y * f3_b y) := by
    ring
  simp_rw [hterm, sum_add_distrib, const_mul_sum]

/-- The same linearity, stated on the phase-1 table. -/
theorem h_g_add_smul {X Y : Type*} [Fintype Y]
    (f1 : X → Y → R) (f3_a f3_b : Y → R) (α : R) (x : X) :
    h_g f1 (fun y => f3_a y + α * f3_b y) x =
      h_g f1 f3_a x + α * h_g f1 f3_b x := by
  simpa only [h_g] using libra_hg_linear_in_f3 f1 f3_a f3_b α x

/-- Two phase-1 passes of length `N` are cheaper than one product pass of length `N * N`. -/
theorem libra_work_saving_bound :
    let N : Nat := 1024
    2 * N < N * N := by
  decide

/-- Concrete counts for a layer of width `1024`: `2048 < 1048576`. -/
theorem libra_work_saving_counts : 2 * 1024 < 1024 * 1024 := by
  decide

end VerifiedLibra.TwoPhaseLayerSplit
