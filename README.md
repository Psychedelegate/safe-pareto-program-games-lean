# Safe Pareto Improvements for Expected Utility Maximizers in Program Games (Lean 4)

A machine-checked Lean 4 formalization, mathematical audit, and extension of:

> **Anthony DiGiovanni, Jesse Clifton, and Nicolas Macé** (Center on Long-Term Risk),
> *Safe Pareto Improvements for Expected Utility Maximizers in Program Games*,
> Proc. of the 24th International Conference on Autonomous Agents and Multiagent Systems (**AAMAS 2025**),
> [arXiv:2403.05103v5](https://arxiv.org/abs/2403.05103) (21 Feb 2025).

## Verification Summary

- **Toolchain:** `leanprover/lean4:v4.37.0-rc2`, Mathlib `af91b10639455980660a841248276e69b23846b7`.
- **Verified declarations:** **103 theorems** across 4 modules.
- **Zero `sorry`, zero `admit`, zero `native_decide`, standard axioms only** (`propext`, `Classical.choice`, `Quot.sound`; full output recorded in `axioms.txt` via `AxiomCheck.lean`).

| Module | Theorems | Scope |
| --- | ---: | --- |
| `SafeParetoProgramGames/Core.lean` | 48 | Base games, `n`-player Pareto orders & efficiency, program games, finite-support subjective equilibrium (Def. 1), weak & strict SPIs (Def. 2), renegotiation functions (Def. 3), Algorithm 1, Proposition 1 (weak + repaired strict), Assumption 4, Proposition 2 (`n`-player + 2-player specialization) |
| `SafeParetoProgramGames/CSR.lean` | 30 | PMM & PMP (Def. 5), transitive selection functions (Def. 6), CSR (Alg. 2), repaired Appendix B selection-function independence, PMP-extension (Def. 7), Assumption 8, repaired Theorem 3 & Proposition 4, Iterated CSR (Alg. 3) monotonicity/fixed-point theorems, Proposition 5 belief threshold |
| `SafeParetoProgramGames/Audit.lean` | 14 | Machine-checked counterexamples for 7 mathematical subtleties / omitted hypotheses in the PDF |
| `SafeParetoProgramGames/Extensions.lean` | 11 | Transitive selection-function characterization, exact corner-feasibility & free-disposal criterion, Scheduling Game (Table 1) verification, concrete `K`-round Proposition 5 bargaining witness |
| **Total** | **103** | **103 / 103 audited in `axioms.txt`** |

## PDF Audit Catches (Machine-Checked Counterexamples & Minimal Repairs)

Every subtlety below was identified directly from the AAMAS 2025 PDF (`arXiv:2403.05103v5`), refuted as literally stated via an explicit counterexample in `Audit.lean`, and paired with its minimal repaired theorem in `Core.lean` or `CSR.lean`:

1. **Proposition 1 strict-SPI reachability (`audit_prop1_strict_spi_counterexample` → `proposition1_strictSPI`):**
   Definition 2 requires a strict SPI to strictly Pareto-improve *some* program profile `p ∈ P`, whereas Definition 3 only requires `rn` to strictly improve *some* action profile `a ∈ A`. If every default program profile in `P` already plays a fixed point of `rn`, Algorithm 1 yields a weak SPI (`proposition1_weakSPI`) but not a strict SPI.
2. **Appendix A `n ≥ 3` Proposition 2 (`audit_prop2_n3_counterexample` → `NoPunishmentAssump4.counterpart_default_invariance` & `counterpart_default_invariance_twoPlayer`):**
   In the `n`-player proof of Proposition 2 (Appendix A), when a counterpart `p_j ∈ P_j^rn` faces `(p_i^*, p_{-ij})` with `p_i^* ∉ P_i^rn`, Algorithm 1 falls back to `p_j^def(p_i^*, p_{-ij})`. For `n = 2`, `p_{-ij}` is empty so this equals `p_j^def(p_i^*)` automatically (`counterpart_default_invariance_twoPlayer`). For `n ≥ 3`, `p_{-ij}` still contains renegotiation programs, and `audit_prop2_n3_counterexample` exhibits a 3-player game where player 0 strictly loses payoff when switching to a renegotiation program unless counterpart default invariance holds.
3. **Definition 6(2) vs. Appendix C empty CSR program (`audit_def6_empty_rn_violates_strictness`):**
   Definition 6(2) requires every `RN^i ∈ R_i` to strictly Pareto-improve some action profile, yet Appendix C's proof of Theorem 3 lifts non-CSR programs via the constantly-empty function `RN''^i ≡ ∅`, which violates Definition 6(2). Repaired by separating weak (`CSRSpace`) vs. strict (`CSRSpace.IsStrictRN`) set-valued renegotiation functions.
4. **Footnote 8 closed-set claim (`audit_footnote8_empty_no_efficient`, `audit_footnote8_unbounded_no_efficient`):**
   Footnote 8 asserts that every closed subset `S ∈ C(A)` contains Pareto-efficient points. This fails both for `S = ∅` and for unbounded closed sets such as `{(n, n) : n ∈ ℕ}`; nonemptiness and compactness (or finiteness) are required.
5. **Appendix B empty agreement set (`appendixB_selection_independence`):**
   Appendix B defines `RN'^i(·, â) = {sel(⋂_j RN^j(RN^{-j}, â))}`, which is undefined when the original agreement set `I = ∅`. Repaired via the piecewise translation `translatedAgreeSet` returning `{sel(I)}` when `I ≠ ∅` and `∅` when `I = ∅`.
6. **Theorem 3 omitted corner-feasibility hypothesis (`audit_theorem3_missing_corner_counterexample` → `theorem3_repaired`):**
   Theorem 3 assumes only that each `PMP_i(a)` is individually nonempty, but its final contradiction requires `⋂_i PMP_i(a) ≠ ∅`. On the 3-outcome game with payoffs `{(0,0), (2,1), (1,2)}`, the PMM is `(1,1)` and both `PMP_0((0,0))` and `PMP_1((0,0))` are nonempty, yet their intersection is empty.
7. **Proposition 4 default-PMP insufficiency (`audit_prop4_default_pmp_insufficient` → `proposition4_pmm_guarantee`):**
   Proposition 4 writes `PMP_i(a(p)) ⊆ RN^i(RN^j, a(p))` with unbound `p`. Requiring `PMP_i(a(p^def)) ⊆ RN^i` alone is insufficient when the agreement set also contains an outcome incomparable with `u_pmm` (e.g., `(3, 1/2)` alongside `(1, 1)`); the guarantee requires `PMP_i(a_res) ⊆ RN^i` for the resulting CSR outcome `a_res`.

## Novel Extensions (`Extensions.lean`)

1. **Transitive Selection Function Characterization:** Any selector maximizing a strictly Pareto-monotone linear order on action profiles is both Pareto-efficient (`linearOrder_selector_efficient`) and transitive (`linearOrder_selector_transitive`); positive-weighted utilitarian welfare is strictly Pareto-monotone (`utilitarian_strictly_pareto_monotone`). Conversely, an explicit 3-outcome counterexample (`exists_nontransitive_selectionFn`) shows Pareto efficiency does not imply transitivity.
2. **Corner-Feasibility & Free-Disposal Criterion:** For `n ≥ 2` players, `∀ a, (⋂_i PMP_i(a)).Nonempty` holds iff every corner payoff `(max(u_pmm j, u_j(a)))_j` is feasible (`cornerFeasibility_iff_iInter_pmp_nonempty`), which holds automatically under free disposal from the Pareto frontier (`freeDisposal_implies_cornerFeasibility`).
3. **Scheduling Game (Table 1) Full Verification:** Exact Pareto frontier (`scheduling_paretoEfficient_iff`), exact PMM `(1, 1)` (`scheduling_isPMM`), Example 3.2 Slot-3 strict renegotiation function (`scheduling_slot3_isRenegFn`), and Example 4.2 unconditional renegotiation failure (`example42_unconditional_failure`).
4. **Concrete `K`-Round Iterated CSR PMM-Tightness Witness (Proposition 5):** Explicit `K`-round strict-improvement trajectory on a continuous 2-player bargaining triangle staying below `u_pmm + Δ` for every `K ≥ 1` and `Δ > 0`, paired with an explicit belief weight `β ∈ (0, 1)` satisfying the exact Proposition 5 threshold (`proposition5_concrete_bargaining_witness`).

## Scope & Limitations

- Program games are modeled via abstract program types `Prog i` equipped with halting evaluation maps `eval`, matching the paper's halting assumption without committing to a specific Gödel-numbered programming language.
- Subjective beliefs are formalized as finite-support probability distributions (`Belief`), matching finite-support subjective equilibrium arguments; measure-theoretic continuous belief distributions are left for future work.
- Proposition 5's exact best-response belief threshold (`proposition5_belief_threshold`) and concrete `K`-round bargaining witness (`proposition5_concrete_bargaining_witness`) are formalized directly, while a general topological existence proof for arbitrary continuous non-zero-sum feasible sets is left as an open formalization target.

## Building & Checking

```bash
lake exe cache get
lake build
lake env lean AxiomCheck.lean
```

## License

Apache-2.0 (see `LICENSE`).
