/-
Libra bookkeeping-table fold (Xie, Zhang, Zhang, Papamanthou, Song, CRYPTO 2019).

One round replaces a Boolean layer `b ∈ {false, true}` by the linear combination
`A false · (1 - r) + A true · r`. Two successive rounds expand to the four-term
multilinear evaluation on `{0,1}²`. Summing the folded row is the same as folding
the two layer-sums, which is why the prover keeps an `O(N)` table.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

open Finset BigOperators

namespace VerifiedLibra.BookkeepingTableFold

variable {R : Type*} [CommRing R]

/-- One linear fold of a bookkeeping table along a Boolean layer. -/
def foldStep {β : Type*} (A : Bool → β → R) (r : R) (b : β) : R :=
  A false b * (1 - r) + A true b * r

theorem foldStep_zero {β : Type*} (A : Bool → β → R) (b : β) :
    foldStep A 0 b = A false b := by
  simp [foldStep]

theorem foldStep_one {β : Type*} (A : Bool → β → R) (b : β) :
    foldStep A 1 b = A true b := by
  simp [foldStep]

/-- The two Boolean specializations of a fold recover the two table rows. -/
theorem foldStep_boolean_sum {β : Type*} (A : Bool → β → R) (b : β) :
    foldStep A 0 b + foldStep A 1 b = A false b + A true b := by
  rw [foldStep_zero, foldStep_one]

theorem foldStep_add {β : Type*} (A B : Bool → β → R) (r : R) (b : β) :
    foldStep (fun bit row => A bit row + B bit row) r b =
      foldStep A r b + foldStep B r b := by
  simp only [foldStep]
  ring

/-- Right-multiplication passes through a finite sum. Proved here because the
ring-level big-operator file is outside this development's import set. -/
theorem sum_mul_right {ι : Type*} (s : Finset ι) (f : ι → R) (a : R) :
    (∑ i ∈ s, f i) * a = ∑ i ∈ s, f i * a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [sum_cons hi, sum_cons hi, add_mul, ih]

/-- Folding commutes with the sum over the remaining hypercube coordinates. -/
theorem foldStep_commutes_with_hypercube_sum {β : Type*} [Fintype β]
    (A : Bool → β → R) (r : R) :
    (∑ b : β, A false b) * (1 - r) + (∑ b : β, A true b) * r =
      ∑ b : β, foldStep A r b := by
  symm
  simp_rw [foldStep]
  rw [sum_add_distrib, sum_mul_right, sum_mul_right]

/-- The same identity on an arbitrary finite index set. -/
theorem foldStep_commutes_with_sum {β : Type*} (s : Finset β)
    (A : Bool → β → R) (r : R) :
    (∑ b ∈ s, A false b) * (1 - r) + (∑ b ∈ s, A true b) * r =
      ∑ b ∈ s, foldStep A r b := by
  symm
  simp_rw [foldStep]
  rw [sum_add_distrib, sum_mul_right, sum_mul_right]

/-- First-round table: the outer Boolean bit is still free. -/
def round1 {γ : Type*} (A : Bool → Bool → γ → R) (r0 : R) : Bool → γ → R :=
  fun b1 c => A false b1 c * (1 - r0) + A true b1 c * r0

/-- Second-round scalar: both Boolean bits have been folded. -/
def round2 {γ : Type*} (A : Bool → Bool → γ → R) (r0 r1 : R) (c : γ) : R :=
  round1 A r0 false c * (1 - r1) + round1 A r0 true c * r1

theorem round1_eq_foldStep {γ : Type*} (A : Bool → Bool → γ → R) (r0 : R)
    (b1 : Bool) (c : γ) :
    round1 A r0 b1 c = foldStep (fun b0 _pair => A b0 b1 c) r0 b1 := by
  simp [round1, foldStep]

theorem round2_eq_foldStep {γ : Type*} (A : Bool → Bool → γ → R) (r0 r1 : R) (c : γ) :
    round2 A r0 r1 c =
      foldStep (fun b1 row => foldStep (fun b0 _pair => A b0 b1 row) r0 b1) r1 c := by
  simp [round2, round1, foldStep]

/-- Two linear folds equal the four-corner multilinear evaluation. -/
theorem two_round_bookkeeping_equiv {γ : Type*} (A : Bool → Bool → γ → R)
    (r0 r1 : R) (c : γ) :
    round2 A r0 r1 c =
      A false false c * (1 - r0) * (1 - r1) +
      A true false c * r0 * (1 - r1) +
      A false true c * (1 - r0) * r1 +
      A true true c * r0 * r1 := by
  simp only [round2, round1]
  ring

theorem two_round_foldStep_equiv {γ : Type*} (A : Bool → Bool → γ → R)
    (r0 r1 : R) (c : γ) :
    foldStep (fun b1 row => foldStep (fun b0 _pair => A b0 b1 row) r0 b1) r1 c =
      A false false c * (1 - r0) * (1 - r1) +
      A true false c * r0 * (1 - r1) +
      A false true c * (1 - r0) * r1 +
      A true true c * r0 * r1 := by
  rw [← round2_eq_foldStep]
  exact two_round_bookkeeping_equiv A r0 r1 c

/-- At Boolean challenges the second round reads a single corner of `A`. -/
theorem round2_zero_zero {γ : Type*} (A : Bool → Bool → γ → R) (c : γ) :
    round2 A 0 0 c = A false false c := by
  simp [round2, round1]

theorem round2_one_one {γ : Type*} (A : Bool → Bool → γ → R) (c : γ) :
    round2 A 1 1 c = A true true c := by
  simp [round2, round1]

end VerifiedLibra.BookkeepingTableFold
