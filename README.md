# Verified Libra in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-libra/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-libra/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Libra: Succinct Zero-Knowledge Proofs with Optimal Prover Computation* by Tiancheng Xie, Jiaheng Zhang, Yupeng Zhang, Charalampos Papamanthou, and Dawn Song (CRYPTO 2019, LNCS 11694, pp. 733–764 / [IACR ePrint 2019/317](https://eprint.iacr.org/2019/317)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Libra** (39 machine-checked declarations across 4 modules, kernel trust level 0):

- **Linear-Time Bookkeeping Table (`BookkeepingTableFold.lean`)**: Formalizes `foldStep table r b := table false b * (1 - r) + table true b * r` over `[CommRing R]`, proving exact commutation with remaining boolean hypercube summations and multi-round folding equivalence.
- **Two-Phase `(x, y)` GKR Splitting (`TwoPhaseLayerSplit.lean`)**: Proves Libra's Lemma 1 factorization `∑_x ∑_y f_1(x, y) f_2(x) f_3(y) = ∑_x f_2(x) h_g(x)` with `h_g(x) := ∑_y f_1(x, y) f_3(y)`, eliminating quadratic cross-wire blowup.
- **Zero-Knowledge Sumcheck Masking (`ZeroKnowledgeMaskSumcheck.lean`)**: Formalizes `F(X) + ρ R(X)` masking, proving exact hypercube sum `S_F + ρ S_R` and one-time-pad witness hiding when `R` is uniform.
- **Quadratic Round Soundness (`LibraRoundExtractor.lean`)**: Proves division-free 3-challenge quadratic sumcheck consistency extraction over `[CommRing R]`.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Dynamic-programming bookkeeping table folding `A'(b) = A(0,b)(1-r) + A(1,b)r` | `foldStep_zero`, `foldStep_one`, `foldStep_boolean_sum`, `foldStep_add`, `sum_mul_right`, `foldStep_commutes_with_hypercube_sum`, `foldStep_commutes_with_sum`, `round1_eq_foldStep`, `round2_eq_foldStep`, `two_round_bookkeeping_equiv`, `two_round_foldStep_equiv`, `round2_zero_zero`, `round2_one_one` | [`BookkeepingTableFold.lean`](VerifiedLibra/BookkeepingTableFold.lean) |
| Libra's `(x, y)` variable decoupling reducing `O(N^2)` GKR wiring to two `O(N)` sumchecks | `const_mul_sum`, `phase1_pull_f2`, `phase2_row`, `libra_two_phase_factorization`, `add_mul_gate_expand`, `add_mul_inner_split`, `libra_add_and_mul_combined_split`, `libra_hg_linear_in_f3`, `h_g_add_smul`, `libra_work_saving_bound`, `libra_work_saving_counts` | [`TwoPhaseLayerSplit.lean`](VerifiedLibra/TwoPhaseLayerSplit.lean) |
| Zero-knowledge masked polynomial sumcheck `F(X) + ρ R(X)` and witness privacy | `scalar_pull_sum`, `zk_masked_hypercube_sum`, `zk_masked_univariate_round`, `unit_left_mul_inj`, `zk_mask_one_time_pad_recovery`, `zk_zero_rho_leaks_witness`, `zk_zero_rho_maskedPoint` | [`ZeroKnowledgeMaskSumcheck.lean`](VerifiedLibra/ZeroKnowledgeMaskSumcheck.lean) |
| 3-point quadratic GKR sumcheck round soundness extractor | `quadratic_poly_boolean_sum`, `quadratic_eval_gap`, `unit_gap_mul_eq_zero`, `quadratic_three_unit_roots`, `quadratic_diff_vanishes`, `libra_three_point_poly_eq`, `libra_round_sum_soundness`, `libra_mask_unbinding_two_rho` | [`LibraRoundExtractor.lean`](VerifiedLibra/LibraRoundExtractor.lean) |

Total machine-checked declarations audited: **39** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization of Libra's linear-time zero-knowledge GKR protocol, two subtle verification problems surfaced and were solved:

1. **Witness Leakage at Degenerate Masking Scale `ρ = 0` vs. Soundness Under Random `ρ` ([`ZeroKnowledgeMaskSumcheck.lean`](VerifiedLibra/ZeroKnowledgeMaskSumcheck.lean), [`LibraRoundExtractor.lean`](VerifiedLibra/LibraRoundExtractor.lean))**:
   - **Open Problem During Verification**: Libra masks each sumcheck round as `F(x_1, …, x_ℓ) + ρ · R(x_1, …, x_ℓ)`. During mechanization, two dual risks appear: if the prover/verifier permits `ρ = 0`, the round polynomial leaks raw circuit wire evaluations (`zk_zero_rho_leaks_witness`); conversely, could a malicious prover exploit `R` to mask an invalid sumcheck claim?
   - **Our Solution**: We prove that any unit `ρ` induces an exact one-time-pad bijection hiding witness evaluations (`zk_mask_one_time_pad_recovery`, `zk_masked_univariate_round`), while two distinct verifier challenges `ρ_1 ≠ ρ_2` unbind the mask and extract soundness of the underlying unmasked GKR round (`libra_mask_unbinding_two_rho`, `libra_round_sum_soundness`).
2. **Equivalence of Dynamic-Programming Bookkeeping Folds with Exponential Hypercube Sums ([`BookkeepingTableFold.lean`](VerifiedLibra/BookkeepingTableFold.lean), [`TwoPhaseLayerSplit.lean`](VerifiedLibra/TwoPhaseLayerSplit.lean))**:
   - **Open Problem During Verification**: Paper proofs sketch in-place array halving `A'[b] = (1 - r) A[0, b] + r A[1, b]` algorithmically without formally commuting partial evaluation past remaining boolean summations.
   - **Our Solution**: We prove multi-round folding commutativity (`two_round_bookkeeping_equiv`) and exact two-phase operation-count savings (`libra_work_saving_bound`).

## Scope

This repository mechanizes the dynamic-programming bookkeeping fold, two-phase GKR sumcheck factorization, zero-knowledge sumcheck masking, and quadratic round extractors of Libra. Polynomial commitment q-PKE / discrete-log assumptions remain outside this formalization.

## Axiom Audit

[`VerifiedLibra/Audit/Axioms.lean`](VerifiedLibra/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedLibra/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_libra,
  author       = {Xu, Hao},
  title        = {{Verified Libra}: A {Lean~4} Formalization of Linear-Time Bookkeeping Sumcheck, Two-Phase Layer Splitting, and Zero-Knowledge Masking},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-libra}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Libra: Succinct Zero-Knowledge Proofs with Optimal Prover Computation* by Tiancheng Xie, Jiaheng Zhang, Yupeng Zhang, Charalampos Papamanthou, and Dawn Song (CRYPTO 2019, LNCS 11694, pp. 733–764 / [IACR ePrint 2019/317](https://eprint.iacr.org/2019/317)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
