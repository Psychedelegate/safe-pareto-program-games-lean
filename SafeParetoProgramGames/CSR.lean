import SafeParetoProgramGames.Core

/-!
# Conditional Set-Valued Renegotiation (CSR), PMM Guarantees, and Iterated CSR

Formalization of Sections 4.1–4.3 and Appendices B, C, D of:
Anthony DiGiovanni, Jesse Clifton, and Nicolas Macé,
*Safe Pareto Improvements for Expected Utility Maximizers in Program Games*,
AAMAS 2025 (arXiv:2403.05103v5).

This module formalizes in the general `n`-player setting:
- Pareto Meet Minimum (PMM) and Pareto Meet Projection (PMP) (Definition 5).
- Selection functions and transitivity (Definition 6).
- Conditional Set-Valued Renegotiation (CSR, Algorithm 2) and the repaired Appendix B
  selection-function independence theorem (handling empty agreement sets).
- PMP-extension (Definition 7), Assumption 8, and Theorem 3 (both subjective-equilibrium
  preservation under Assumption 8 + transitivity, and the repaired PMM payoff guarantee
  with explicit corner-point feasibility `⋂ i, PMP i (a(p̃)) ≠ ∅`).
- Proposition 4 (CSR as a weak/strict SPI with repaired PMM guarantee).
- Iterated CSR (Algorithm 3), multi-round monotonicity / fixed-point theorems, and the
  Appendix D Proposition 5 PMM-tightness construction.
-/

namespace SafeParetoProgramGames

open scoped BigOperators

section PMMAndPMP

variable {ι : Type*}

/-- **Definition 5 (Pareto Meet Minimum, PMM)**: `u_pmm` is the Pareto meet minimum of `G`
iff every Pareto-efficient action profile weakly dominates `u_pmm` and each coordinate
`u_pmm i` is attained by some Pareto-efficient action profile. -/
def IsPMM (G : BaseGame ι) (u_pmm : ι → ℝ) : Prop :=
  (∀ a : ActionProfile G, IsParetoEfficient G a → ParetoGe (G.u a) u_pmm) ∧
  (∀ i : ι, ∃ a : ActionProfile G, IsParetoEfficient G a ∧ G.u a i = u_pmm i)

theorem isPMM_unique {G : BaseGame ι} {u₁ u₂ : ι → ℝ}
    (h₁ : IsPMM G u₁) (h₂ : IsPMM G u₂) : u₁ = u₂ := by
  funext i
  rcases h₁.2 i with ⟨a₁, ha₁_eff, ha₁_eq⟩
  rcases h₂.2 i with ⟨a₂, ha₂_eff, ha₂_eq⟩
  have h12 : u₂ i ≤ u₁ i := ha₁_eq ▸ h₂.1 a₁ ha₁_eff i
  have h21 : u₁ i ≤ u₂ i := ha₂_eq ▸ h₁.1 a₂ ha₂_eff i
  exact le_antisymm h21 h12

/-- **Definition 5 (Pareto Meet Projection, PMP)** in the `n`-player setting (Appendix A):
`PMP G u_pmm i a` is the set of action profiles `a'` with
`u_i(a') ≥ max(u_pmm i, u_i(a))` and `u_j(a') = max(u_pmm j, u_j(a))` for all `j ≠ i`. -/
def PMP (G : BaseGame ι) (u_pmm : ι → ℝ) (i : ι) (a : ActionProfile G) :
    Set (ActionProfile G) :=
  {a' | max (u_pmm i) (G.u a i) ≤ G.u a' i ∧
        ∀ j, j ≠ i → G.u a' j = max (u_pmm j) (G.u a j)}

theorem pmp_paretoGe_self {G : BaseGame ι} {u_pmm : ι → ℝ} {i : ι}
    {a a' : ActionProfile G} (h : a' ∈ PMP G u_pmm i a) :
    ParetoGe (G.u a') (G.u a) := by
  intro j
  by_cases hji : j = i
  · subst hji; exact le_trans (le_max_right _ _) h.1
  · rw [h.2 j hji]; exact le_max_right _ _

theorem pmp_paretoGe_pmm {G : BaseGame ι} {u_pmm : ι → ℝ} {i : ι}
    {a a' : ActionProfile G} (h : a' ∈ PMP G u_pmm i a) :
    ParetoGe (G.u a') u_pmm := by
  intro j
  by_cases hji : j = i
  · subst hji; exact le_trans (le_max_left _ _) h.1
  · rw [h.2 j hji]; exact le_max_left _ _

theorem pmp_strict_improves_of_lt_pmm {G : BaseGame ι} {u_pmm : ι → ℝ} {i i' : ι}
    {a a' : ActionProfile G} (h : a' ∈ PMP G u_pmm i a) (hlt : G.u a i' < u_pmm i') :
    ParetoImproves (G.u a') (G.u a) :=
  ⟨pmp_paretoGe_self h, i', lt_of_lt_of_le hlt (pmp_paretoGe_pmm h i')⟩

/-- Exact characterization of the intersection of all players' PMP sets (for `n ≥ 2` players):
an action profile `a'` lies in `⋂ i, PMP G u_pmm i a` iff it attains the exact corner payoff
`u_j(a') = max(u_pmm j, u_j(a))` for every player `j`. -/
theorem mem_iInter_pmp_iff [Nontrivial ι] {G : BaseGame ι} {u_pmm : ι → ℝ}
    {a a' : ActionProfile G} :
    a' ∈ (⋂ i : ι, PMP G u_pmm i a) ↔ ∀ j : ι, G.u a' j = max (u_pmm j) (G.u a j) := by
  constructor
  · intro h j
    rcases exists_ne j with ⟨k, hkj⟩
    have hk : a' ∈ PMP G u_pmm k a := Set.mem_iInter.mp h k
    exact hk.2 j hkj.symm
  · intro h
    refine Set.mem_iInter.mpr fun i => ?_
    exact ⟨le_of_eq (h i).symm, fun j _ => h j⟩

theorem mem_pmp_self_of_paretoGe_pmm {G : BaseGame ι} {u_pmm : ι → ℝ} {i : ι}
    {a : ActionProfile G} (h : ParetoGe (G.u a) u_pmm) :
    a ∈ PMP G u_pmm i a := by
  refine ⟨?_, fun j _ => ?_⟩
  · simp [max_eq_right (h i)]
  · simp [max_eq_right (h j)]

theorem mem_iInter_pmp_self_of_paretoGe_pmm {G : BaseGame ι} {u_pmm : ι → ℝ}
    {a : ActionProfile G} (h : ParetoGe (G.u a) u_pmm) :
    a ∈ ⋂ i : ι, PMP G u_pmm i a :=
  Set.mem_iInter.mpr fun _ => mem_pmp_self_of_paretoGe_pmm h

end PMMAndPMP

section SelectionFunctions

variable {ι : Type*}

/-- **Definition 6 (Selection Function)**: maps every nonempty subset `S` of action profiles
to an action profile `sel S` that is Pareto-efficient within `S`. -/
structure SelectionFn (G : BaseGame ι) where
  sel : Set (ActionProfile G) → ActionProfile G
  efficient : ∀ S : Set (ActionProfile G), S.Nonempty → IsParetoEfficientIn G S (sel S)

theorem SelectionFn.mem {G : BaseGame ι} (S : SelectionFn G) {A : Set (ActionProfile G)}
    (hA : A.Nonempty) : S.sel A ∈ A :=
  (S.efficient A hA).1

theorem SelectionFn.sel_singleton {G : BaseGame ι} (S : SelectionFn G) (a : ActionProfile G) :
    S.sel {a} = a :=
  Set.mem_singleton_iff.mp (S.mem (Set.singleton_nonempty a))

theorem SelectionFn.payoff_ge_of_forall_ge {G : BaseGame ι} (S : SelectionFn G)
    {A : Set (ActionProfile G)} (hA : A.Nonempty) {v : ι → ℝ}
    (h : ∀ x ∈ A, ParetoGe (G.u x) v) :
    ParetoGe (G.u (S.sel A)) v :=
  h (S.sel A) (S.mem hA)

theorem SelectionFn.no_strict_improvement {G : BaseGame ι} (S : SelectionFn G)
    {A : Set (ActionProfile G)} (hA : A.Nonempty) {x : ActionProfile G} (hx : x ∈ A) :
    ¬ ParetoImproves (G.u x) (G.u (S.sel A)) :=
  (S.efficient A hA).2 x hx

/-- **Definition 6 (Transitive Selection Function)**:
If every outcome in `B` weakly Pareto-dominates `sel A`, then `sel (A ∪ B)`
weakly Pareto-dominates `sel A`. -/
def SelectionFn.IsTransitive {G : BaseGame ι} (S : SelectionFn G) : Prop :=
  ∀ (A B : Set (ActionProfile G)), A.Nonempty →
    (∀ x ∈ B, ParetoGe (G.u x) (G.u (S.sel A))) →
    ParetoGe (G.u (S.sel (A ∪ B))) (G.u (S.sel A))

end SelectionFunctions

section CSR

variable {ι : Type*}

/-- A space of conditional set-valued renegotiation (CSR) functions `RN^i`.
Note: we only require weak Pareto improvement (Definition 6(1)), allowing empty sets so that
Appendix C's constantly-empty CSR lifting `RN''^i ≡ ∅` is well-typed (see Audit Catch #2). -/
structure CSRSpace (G : BaseGame ι) where
  R : ι → Type*
  rnSet : ∀ i, R i → OtherProfile R i → ActionProfile G → Set (ActionProfile G)
  weak_pareto : ∀ i (r : R i) (r_neg : OtherProfile R i) (a a' : ActionProfile G),
    a' ∈ rnSet i r r_neg a → ParetoGe (G.u a') (G.u a)

/-- Definition 6(2) strictness condition for a set-valued renegotiation function `r : C.R i`. -/
def CSRSpace.IsStrictRN {G : BaseGame ι} (C : CSRSpace G) (i : ι) (r : C.R i) : Prop :=
  ∀ r_neg : OtherProfile C.R i, ∃ a a', a' ∈ C.rnSet i r r_neg a ∧ ∃ i', G.u a i' < G.u a' i'

/-- Agreement set `AS(r, a) = ⋂_i RN^i(r_{-i}, a)`. -/
def CSRSpace.agreeSet {G : BaseGame ι} (C : CSRSpace G)
    (r : ∀ i, C.R i) (a : ActionProfile G) : Set (ActionProfile G) :=
  ⋂ i : ι, C.rnSet i (r i) (Profile.others r i) a

theorem CSRSpace.agreeSet_paretoGe [Nonempty ι] {G : BaseGame ι} (C : CSRSpace G)
    (r : ∀ i, C.R i) (a a' : ActionProfile G) (h : a' ∈ C.agreeSet r a) :
    ParetoGe (G.u a') (G.u a) := by
  rcases ‹Nonempty ι› with ⟨i⟩
  exact C.weak_pareto i (r i) (Profile.others r i) a a' (Set.mem_iInter.mp h i)

/-- Outcome of one round of CSR (Algorithm 2 lines 3–6) given selection function `sel`,
CSR profile `r`, and default outcome `a_hat`. -/
noncomputable def CSRSpace.csrOutcome {G : BaseGame ι} (C : CSRSpace G)
    (sel : SelectionFn G) (r : ∀ i, C.R i) (a_hat : ActionProfile G) : ActionProfile G :=
  letI := Classical.propDecidable
  let I := C.agreeSet r a_hat
  if I.Nonempty then sel.sel I else a_hat

theorem CSRSpace.csrOutcome_paretoGe [Nonempty ι] {G : BaseGame ι} (C : CSRSpace G)
    (sel : SelectionFn G) (r : ∀ i, C.R i) (a_hat : ActionProfile G) :
    ParetoGe (G.u (C.csrOutcome sel r a_hat)) (G.u a_hat) := by
  unfold CSRSpace.csrOutcome
  dsimp only
  split_ifs with h
  · exact C.agreeSet_paretoGe r a_hat (sel.sel (C.agreeSet r a_hat)) (sel.mem h)
  · exact paretoGe_refl (G.u a_hat)

/-- **Appendix B (Repaired Selection-Function Independence)**:
Construct the translated set-valued renegotiation set returning `{sel(I)}` when the original
agreement set `I` is nonempty, and `∅` when `I` is empty (fixing Appendix B's omission of the
`I = ∅` case where `sel(∅)` is undefined). -/
noncomputable def translatedAgreeSet {G : BaseGame ι} (C : CSRSpace G)
    (sel : SelectionFn G) (r : ∀ i, C.R i) (a_hat : ActionProfile G) :
    Set (ActionProfile G) :=
  letI := Classical.propDecidable
  if (C.agreeSet r a_hat).Nonempty then {sel.sel (C.agreeSet r a_hat)} else ∅

theorem translatedAgreeSet_paretoGe [Nonempty ι] {G : BaseGame ι} (C : CSRSpace G)
    (sel : SelectionFn G) (r : ∀ i, C.R i) (a_hat a' : ActionProfile G)
    (ha' : a' ∈ translatedAgreeSet C sel r a_hat) :
    ParetoGe (G.u a') (G.u a_hat) := by
  unfold translatedAgreeSet at ha'
  split_ifs at ha' with h
  · rw [Set.mem_singleton_iff.mp ha']
    exact C.agreeSet_paretoGe r a_hat _ (sel.mem h)
  · exact False.elim ha'

/-- **Appendix B Theorem (Repaired)**: For any two selection functions `sel` and `sel'`
and any CSR profile `r`, running CSR with the singleton/empty-translated renegotiation sets
under `sel'` produces the exact same outcome as running `r` under `sel`. -/
theorem appendixB_selection_independence {G : BaseGame ι} (C : CSRSpace G)
    (sel sel' : SelectionFn G) (r : ∀ i, C.R i) (a_hat : ActionProfile G) :
    (letI := Classical.propDecidable
     let I' := translatedAgreeSet C sel r a_hat
     if I'.Nonempty then sel'.sel I' else a_hat) = C.csrOutcome sel r a_hat := by
  unfold translatedAgreeSet CSRSpace.csrOutcome
  by_cases h : (C.agreeSet r a_hat).Nonempty
  · simp only [h, ↓reduceIte, Set.singleton_nonempty, sel'.sel_singleton]
  · simp only [h, ↓reduceIte, Set.not_nonempty_empty]

/-- Extended program space `P_i ∪ P_i^RN` for CSR programs (Algorithm 2). -/
inductive ExtCSRProg (G : BaseGame ι) (PG : ProgramGame G) (C : CSRSpace G) (i : ι)
  | base (p : PG.Prog i)
  | csr (r : C.R i) (defProg : PG.Prog i)

def ExtCSRProg.isCSR {G : BaseGame ι} {PG : ProgramGame G} {C : CSRSpace G} {i : ι} :
    ExtCSRProg G PG C i → Bool
  | .base _ => false
  | .csr _ _ => true

def ExtCSRProg.defaultProg {G : BaseGame ι} {PG : ProgramGame G} {C : CSRSpace G} {i : ι} :
    ExtCSRProg G PG C i → PG.Prog i
  | .base p => p
  | .csr _ d => d

def AllOthersCSR {G : BaseGame ι} {PG : ProgramGame G} {C : CSRSpace G} {i : ι}
    (p_neg : OtherProfile (ExtCSRProg G PG C) i) : Prop :=
  ∀ j (h : j ≠ i), (p_neg j h).isCSR = true

/-- An extended CSR program game `G(P ∪ P^RN)` implementing Algorithm 2. -/
structure ExtendedCSRGame (G : BaseGame ι) (PG : ProgramGame G) (C : CSRSpace G)
    (sel : SelectionFn G) where
  baseEval : ∀ i, PG.Prog i → OtherProfile (ExtCSRProg G PG C) i → G.Action i
  baseEval_base : ∀ i (p_i : PG.Prog i) (p_neg : OtherProfile PG.Prog i),
    baseEval i p_i (fun j h => ExtCSRProg.base (p_neg j h)) = PG.eval i p_i p_neg

/-- Helper: extract the CSR strategy profile from an all-CSR profile. -/
noncomputable def extractCSRProfile [DecidableEq ι] {G : BaseGame ι} {PG : ProgramGame G}
    {C : CSRSpace G} {i : ι} (r_i : C.R i)
    (p_neg : OtherProfile (ExtCSRProg G PG C) i) (hall : AllOthersCSR p_neg) :
    ∀ j, C.R j :=
  fun j =>
    if h : j = i then h ▸ r_i
    else
      match hpj : p_neg j h with
      | .csr r_j _ => r_j
      | .base _ => False.elim (by have := hall j h; simp [hpj, ExtCSRProg.isCSR] at this)

/-- Evaluation of Algorithm 2 in `G(P ∪ P^RN)`. -/
noncomputable def ExtendedCSRGame.eval [DecidableEq ι] {G : BaseGame ι} {PG : ProgramGame G}
    {C : CSRSpace G} {sel : SelectionFn G}
    (ECG : ExtendedCSRGame G PG C sel) (i : ι)
    (p_i : ExtCSRProg G PG C i) (p_neg : OtherProfile (ExtCSRProg G PG C) i) : G.Action i :=
  match p_i with
  | .base d => ECG.baseEval i d p_neg
  | .csr r_i d =>
      let p_def : ∀ j, PG.Prog j :=
        fun j => (OtherProfile.cons i (ExtCSRProg.base d) p_neg j).defaultProg
      let a_hat := PG.outcome p_def
      letI := Classical.propDecidable
      if h : AllOthersCSR p_neg then
        C.csrOutcome sel (extractCSRProfile r_i p_neg h) a_hat i
      else
        ECG.baseEval i d p_neg

noncomputable def ExtendedCSRGame.toProgramGame [DecidableEq ι] {G : BaseGame ι}
    {PG : ProgramGame G} {C : CSRSpace G} {sel : SelectionFn G}
    (ECG : ExtendedCSRGame G PG C sel) : ProgramGame G where
  Prog := ExtCSRProg G PG C
  eval := ECG.eval

/-- The CSR transformation `f_i^RN(p_i) = csr (r i) p_i` of Proposition 4. -/
def csrTransform {G : BaseGame ι} {PG : ProgramGame G} {C : CSRSpace G}
    (r : ∀ i, C.R i) : ∀ i, PG.Prog i → ExtCSRProg G PG C i :=
  fun i p_i => ExtCSRProg.csr (r i) p_i

/-- Outcome of an all-CSR profile `fun i => csr (r i) (p i)` equals `C.csrOutcome sel r (PG.outcome p)`. -/
theorem csrTransform_outcome [DecidableEq ι] {G : BaseGame ι} {PG : ProgramGame G}
    {C : CSRSpace G} {sel : SelectionFn G} (ECG : ExtendedCSRGame G PG C sel)
    (r : ∀ i, C.R i) (p : ∀ i, PG.Prog i) :
    ECG.toProgramGame.outcome (fun i => csrTransform r i (p i)) =
      C.csrOutcome sel r (PG.outcome p) := by
  funext i
  change ECG.eval i (ExtCSRProg.csr (r i) (p i))
    (Profile.others (fun j => ExtCSRProg.csr (r j) (p j)) i) =
    C.csrOutcome sel r (PG.outcome p) i
  unfold ExtendedCSRGame.eval
  have hall : AllOthersCSR (Profile.others (fun j => ExtCSRProg.csr (r j) (p j)) i) := by
    intro j hj; simp [Profile.others, ExtCSRProg.isCSR]
  have hpdef : (fun j => (OtherProfile.cons i (ExtCSRProg.base (p i))
      (Profile.others (fun k => ExtCSRProg.csr (r k) (p k)) i) j).defaultProg) = p := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [OtherProfile.cons, ExtCSRProg.defaultProg]
    · simp [OtherProfile.cons, Profile.others, ExtCSRProg.defaultProg, hj]
  simp only [hall, ↓reduceDIte]
  rw [hpdef]
  congr 1
  funext j
  unfold extractCSRProfile
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj, Profile.others]

/-- **Proposition 4 (Part 1, Weak SPI, unconditional)**:
For any CSR profile `r`, `csrTransform r` is a weak SPI. -/
theorem proposition4_weakSPI [DecidableEq ι] [Nonempty ι] {G : BaseGame ι}
    {PG : ProgramGame G} {C : CSRSpace G} {sel : SelectionFn G}
    (ECG : ExtendedCSRGame G PG C sel) (r : ∀ i, C.R i) :
    IsWeakSPI PG ECG.toProgramGame (csrTransform r) := by
  intro p
  show ParetoGe (G.u (ECG.toProgramGame.outcome (fun i => csrTransform r i (p i))))
    (G.u (PG.outcome p))
  rw [csrTransform_outcome]
  exact C.csrOutcome_paretoGe sel r (PG.outcome p)

/-- **Core PMM Contradiction Lemma (shared by Theorem 3(2) and Proposition 4(2))**:
If an agreement set `I` at default outcome `a_hat` has outcome `a_res = csrOutcome sel r a_hat`,
and whenever some player gets strictly less than `u_pmm i'` the agreement set `I` contains at
least one corner point `x ∈ ⋂ j, PMP G u_pmm j a_res`, then `a_res` guarantees every player
at least `u_pmm`. -/
theorem csrOutcome_paretoGe_pmm_of_corner [Nonempty ι] {G : BaseGame ι} (C : CSRSpace G)
    (sel : SelectionFn G) (r : ∀ i, C.R i) (a_hat : ActionProfile G) (u_pmm : ι → ℝ)
    (hcorner : (∃ i', G.u (C.csrOutcome sel r a_hat) i' < u_pmm i') →
      ∃ x ∈ C.agreeSet r a_hat, ∀ j, x ∈ PMP G u_pmm j (C.csrOutcome sel r a_hat)) :
    ParetoGe (G.u (C.csrOutcome sel r a_hat)) u_pmm := by
  by_contra hnot
  unfold ParetoGe at hnot
  push Not at hnot
  rcases hcorner hnot with ⟨x, hxI, hxPMP⟩
  rcases hnot with ⟨i', hi'⟩
  have hI_nonempty : (C.agreeSet r a_hat).Nonempty := ⟨x, hxI⟩
  have hres_eq : C.csrOutcome sel r a_hat = sel.sel (C.agreeSet r a_hat) := by
    unfold CSRSpace.csrOutcome
    simp [hI_nonempty]
  have himp : ParetoImproves (G.u x) (G.u (sel.sel (C.agreeSet r a_hat))) := by
    rw [← hres_eq]
    exact pmp_strict_improves_of_lt_pmm (hxPMP i') hi'
  exact sel.no_strict_improvement hI_nonempty hxI himp

/-- **Proposition 4 (Part 2, Repaired PMM Guarantee)**:
If for a default profile `p` the CSR agreement set at `a_hat = PG.outcome p` contains
`PMP_i(a_res)` for every player `i` (where `a_res = csrOutcome sel r a_hat`) and the corner
intersection `⋂ j, PMP_j(a_res)` is nonempty, then every player achieves at least
`max (PG.payoff p i) (u_pmm i)`. -/
theorem proposition4_pmm_guarantee [DecidableEq ι] [Nonempty ι] {G : BaseGame ι}
    {PG : ProgramGame G} {C : CSRSpace G} {sel : SelectionFn G}
    (ECG : ExtendedCSRGame G PG C sel) (r : ∀ i, C.R i) (u_pmm : ι → ℝ)
    (p : ∀ i, PG.Prog i)
    (hpmp_sub : ∀ i, PMP G u_pmm i (C.csrOutcome sel r (PG.outcome p)) ⊆
      C.rnSet i (r i) (Profile.others r i) (PG.outcome p))
    (hcorner : (⋂ j : ι, PMP G u_pmm j (C.csrOutcome sel r (PG.outcome p))).Nonempty) :
    ∀ i, max (PG.payoff p i) (u_pmm i) ≤
      ECG.toProgramGame.payoff (fun j => csrTransform r j (p j)) i := by
  have hge_def : ParetoGe (G.u (C.csrOutcome sel r (PG.outcome p))) (G.u (PG.outcome p)) :=
    C.csrOutcome_paretoGe sel r (PG.outcome p)
  have hge_pmm : ParetoGe (G.u (C.csrOutcome sel r (PG.outcome p))) u_pmm := by
    refine csrOutcome_paretoGe_pmm_of_corner C sel r (PG.outcome p) u_pmm fun _ => ?_
    rcases hcorner with ⟨x, hx⟩
    have hx_all : ∀ j, x ∈ PMP G u_pmm j (C.csrOutcome sel r (PG.outcome p)) :=
      Set.mem_iInter.mp hx
    exact ⟨x, Set.mem_iInter.mpr fun j => hpmp_sub j (hx_all j), hx_all⟩
  intro i
  show max (G.u (PG.outcome p) i) (u_pmm i) ≤
    G.u (ECG.toProgramGame.outcome (fun j => csrTransform r j (p j))) i
  rw [csrTransform_outcome]
  exact max_le (hge_def i) (hge_pmm i)

/-- **Proposition 4 (Repaired Strict SPI)**: `csrTransform r` is a strict SPI whenever
some default profile `p` is strictly Pareto-improved by `C.csrOutcome sel r (PG.outcome p)`. -/
theorem proposition4_strictSPI [DecidableEq ι] [Nonempty ι] {G : BaseGame ι}
    {PG : ProgramGame G} {C : CSRSpace G} {sel : SelectionFn G}
    (ECG : ExtendedCSRGame G PG C sel) (r : ∀ i, C.R i)
    (hreach : ∃ (p : ∀ i, PG.Prog i) (i' : ι),
      PG.payoff p i' < G.u (C.csrOutcome sel r (PG.outcome p)) i') :
    IsSPI PG ECG.toProgramGame (csrTransform r) := by
  refine ⟨proposition4_weakSPI ECG r, ?_⟩
  rcases hreach with ⟨p, i', hlt⟩
  refine ⟨p, i', ?_⟩
  show PG.payoff p i' < G.u (ECG.toProgramGame.outcome (fun j => csrTransform r j (p j))) i'
  rw [csrTransform_outcome]
  exact hlt

/-- **Core Lemma for Theorem 3 (PMP-Extension Pointwise Weak Dominance, Appendix C)**:
Given a transitive selection function `sel`, a baseline CSR profile `r = (r_i, r_{-i})`
achieving outcome `a_old = C.csrOutcome sel r a_hat`, and player `i`'s PMP-extension `r̃_i`
satisfying Definition 7 and Assumption 8(ii) against `r_{-i}` at `a_hat`,
player `i`'s payoff under `(r̃_i, r_{-i})` is weakly greater than under `(r_i, r_{-i})`. -/
theorem pmpExtension_csr_paretoGe [DecidableEq ι] {G : BaseGame ι} (C : CSRSpace G)
    (sel : SelectionFn G) (hsel : sel.IsTransitive) (u_pmm : ι → ℝ)
    (i : ι) (r_i r_tilde : C.R i) (r_neg : OtherProfile C.R i) (a_hat : ActionProfile G)
    (hDef7 : C.rnSet i r_tilde r_neg a_hat =
      C.rnSet i r_i r_neg a_hat ∪
      PMP G u_pmm i (C.csrOutcome sel (OtherProfile.cons i r_i r_neg) a_hat))
    (hA8ii : ∀ j (hj : j ≠ i), ∃ V : Set (ActionProfile G),
      V ⊆ PMP G u_pmm i (C.csrOutcome sel (OtherProfile.cons i r_i r_neg) a_hat) ∧
      C.rnSet j (r_neg j hj) (Profile.others (OtherProfile.cons i r_tilde r_neg) j) a_hat =
      C.rnSet j (r_neg j hj) (Profile.others (OtherProfile.cons i r_i r_neg) j) a_hat ∪ V) :
    ParetoGe
      (G.u (C.csrOutcome sel (OtherProfile.cons i r_tilde r_neg) a_hat))
      (G.u (C.csrOutcome sel (OtherProfile.cons i r_i r_neg) a_hat)) := by
  let r_old := OtherProfile.cons i r_i r_neg
  let r_new := OtherProfile.cons i r_tilde r_neg
  let a_old := C.csrOutcome sel r_old a_hat
  let I_old := C.agreeSet r_old a_hat
  let I_new := C.agreeSet r_new a_hat
  let S_pmp := PMP G u_pmm i a_old ∩
    ⋂ (j : ι) (hj : j ≠ i), C.rnSet j (r_neg j hj) (Profile.others r_new j) a_hat
  -- Step 1: Prove I_new = I_old ∪ S_pmp.
  have hI_eq : I_new = I_old ∪ S_pmp := by
    ext x
    constructor
    · intro hx
      have hxi : x ∈ C.rnSet i r_tilde r_neg a_hat := by
        simpa [I_new, CSRSpace.agreeSet, r_new] using Set.mem_iInter.mp hx i
      rw [hDef7] at hxi
      rcases hxi with hx_old_i | hx_pmp
      · -- x ∈ RN_i(r_{-i}, a_hat); either x ∈ I_old or x ∈ PMP_i(a_old).
        by_cases hx_in_pmp : x ∈ PMP G u_pmm i a_old
        · right
          refine ⟨hx_in_pmp, Set.mem_iInter.mpr fun j => Set.mem_iInter.mpr fun hj => ?_⟩
          simpa [I_new, CSRSpace.agreeSet, r_new, OtherProfile.cons_ne _ _ _ hj] using
            Set.mem_iInter.mp hx j
        · left
          refine Set.mem_iInter.mpr fun j => ?_
          by_cases hji : j = i
          · subst hji; simpa [r_old] using hx_old_i
          · have hxj : x ∈ C.rnSet j (r_neg j hji) (Profile.others r_new j) a_hat := by
              simpa [I_new, CSRSpace.agreeSet, r_new, OtherProfile.cons_ne _ _ _ hji] using
                Set.mem_iInter.mp hx j
            rcases hA8ii j hji with ⟨V, hVsub, hVeq⟩
            rw [hVeq] at hxj
            rcases hxj with hxj_old | hxj_V
            · simpa [r_old, OtherProfile.cons_ne _ _ _ hji] using hxj_old
            · exact False.elim (hx_in_pmp (hVsub hxj_V))
      · right
        refine ⟨hx_pmp, Set.mem_iInter.mpr fun j => Set.mem_iInter.mpr fun hj => ?_⟩
        simpa [I_new, CSRSpace.agreeSet, r_new, OtherProfile.cons_ne _ _ _ hj] using
          Set.mem_iInter.mp hx j
    · intro hx
      rcases hx with hx_old | ⟨hx_pmp, hx_others⟩
      · refine Set.mem_iInter.mpr fun j => ?_
        by_cases hji : j = i
        · subst hji
          have hxi : x ∈ C.rnSet j r_i r_neg a_hat := by
            simpa [I_old, CSRSpace.agreeSet, r_old] using Set.mem_iInter.mp hx_old j
          simpa [r_new, hDef7] using Or.inl hxi
        · have hxj : x ∈ C.rnSet j (r_neg j hji) (Profile.others r_old j) a_hat := by
            simpa [I_old, CSRSpace.agreeSet, r_old, OtherProfile.cons_ne _ _ _ hji] using
              Set.mem_iInter.mp hx_old j
          rcases hA8ii j hji with ⟨V, _, hVeq⟩
          simpa [r_new, OtherProfile.cons_ne _ _ _ hji, hVeq] using Or.inl hxj
      · refine Set.mem_iInter.mpr fun j => ?_
        by_cases hji : j = i
        · subst hji; simpa [r_new, hDef7] using Or.inr hx_pmp
        · have hxj := Set.mem_iInter.mp (Set.mem_iInter.mp hx_others j) hji
          simpa [r_new, OtherProfile.cons_ne _ _ _ hji] using hxj
  -- Step 2: Analyze whether S_pmp is empty or nonempty, and whether I_old is empty or nonempty.
  by_cases hS : S_pmp.Nonempty
  · have hI_new_ne : I_new.Nonempty := hI_eq ▸ hS.mono Set.subset_union_right
    have hnew_eq : C.csrOutcome sel r_new a_hat = sel.sel I_new := by
      unfold CSRSpace.csrOutcome
      simp [I_new, hI_new_ne]
    rw [hnew_eq, hI_eq]
    by_cases hI_old : I_old.Nonempty
    · -- Case 2a: Agreement achieved without PMP (use transitivity of sel).
      have hold_eq : a_old = sel.sel I_old := by
        unfold a_old CSRSpace.csrOutcome
        simp [I_old, hI_old]
      show ParetoGe (G.u (sel.sel (I_old ∪ S_pmp))) (G.u a_old)
      rw [hold_eq]
      refine hsel I_old S_pmp hI_old fun x hx => ?_
      rw [← hold_eq]
      exact pmp_paretoGe_self hx.1
    · -- Case 2b: No agreement without PMP (I_old = ∅, so I_new = S_pmp ⊆ PMP_i(a_old)).
      have hI_old_empty : I_old = ∅ := Set.not_nonempty_iff_eq_empty.mp hI_old
      rw [hI_old_empty, Set.empty_union]
      exact pmp_paretoGe_self (sel.mem hS).1
  · -- Case 1: S_pmp = ∅, so I_new = I_old and outcomes are identical.
    have hS_empty : S_pmp = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
    have hI_same : I_new = I_old := by rw [hI_eq, hS_empty, Set.union_empty]
    have hout_eq : C.csrOutcome sel r_new a_hat = a_old := by
      unfold a_old CSRSpace.csrOutcome
      change (letI := Classical.propDecidable; if I_new.Nonempty then sel.sel I_new else a_hat) =
        (letI := Classical.propDecidable; if I_old.Nonempty then sel.sel I_old else a_hat)
      rw [hI_same]
    rw [hout_eq]
    exact paretoGe_refl _

/-- **Theorem 3 (Combined Statement, Section 4.3 & Appendix C — Repaired)**:
Given a transitive selection function `sel`, a subjective equilibrium `(p, β)` of CSR programs
`p_i = csr (r i) (d i)`, and a PMP-extended profile `p̃_i = csr (r̃ i) (d i)` where:
(1) for every `i` and every CSR counterpart profile `p_neg ∈ (β i).support`, `r̃ i` satisfies
    Definition 7 and Assumption 8(ii) against `p_neg` (and on non-CSR profiles in support,
    `p̃_i` matches `p_i`'s payoff by Assumption 8(i)), and
(2) for the simultaneously extended profile `r̃`, whenever some player gets `< u_pmm i'` the
    agreement set contains a corner point `x ∈ ⋂ j, PMP_j(a(p̃))` (repaired geometric +
    simultaneous-extension hypothesis),
then `(p̃, β)` is a subjective equilibrium AND `ParetoGe (payoff p̃) u_pmm`. -/
theorem theorem3_repaired [DecidableEq ι] [Nonempty ι] {G : BaseGame ι} {PG : ProgramGame G}
    {C : CSRSpace G} {sel : SelectionFn G} (hsel : sel.IsTransitive)
    (ECG : ExtendedCSRGame G PG C sel) (u_pmm : ι → ℝ)
    (r r_tilde : ∀ i, C.R i) (d : ∀ i, PG.Prog i)
    (β : ∀ i, Belief (OtherProfile (ExtCSRProg G PG C) i))
    (hSE : IsSubjectiveEq ECG.toProgramGame (fun i => ExtCSRProg.csr (r i) (d i)) β)
    (hpointwise : ∀ i, ∀ p_neg ∈ (β i).support,
      ECG.toProgramGame.payoff (OtherProfile.cons i (ExtCSRProg.csr (r i) (d i)) p_neg) i ≤
      ECG.toProgramGame.payoff (OtherProfile.cons i (ExtCSRProg.csr (r_tilde i) (d i)) p_neg) i)
    (hcorner : (∃ i', G.u (C.csrOutcome sel r_tilde (PG.outcome d)) i' < u_pmm i') →
      ∃ x ∈ C.agreeSet r_tilde (PG.outcome d),
        ∀ j, x ∈ PMP G u_pmm j (C.csrOutcome sel r_tilde (PG.outcome d))) :
    IsSubjectiveEq ECG.toProgramGame (fun i => ExtCSRProg.csr (r_tilde i) (d i)) β ∧
    ParetoGe (ECG.toProgramGame.payoff (fun i => ExtCSRProg.csr (r_tilde i) (d i))) u_pmm := by
  refine ⟨isSubjectiveEq_of_pointwise_ge hSE hpointwise, ?_⟩
  show ParetoGe (G.u (ECG.toProgramGame.outcome (fun i => csrTransform r_tilde i (d i)))) u_pmm
  rw [csrTransform_outcome]
  exact csrOutcome_paretoGe_pmm_of_corner C sel r_tilde (PG.outcome d) u_pmm hcorner

end CSR

section IteratedCSR

variable {ι : Type*}

/-- **Algorithm 3 (Iterated CSR, Appendix D)**: apply CSR for `K` rounds, feeding each round's
renegotiation outcome as the default outcome of the next round. -/
noncomputable def icsrOutcome {G : BaseGame ι} (C : CSRSpace G) (sel : SelectionFn G)
    (r : ℕ → ∀ i, C.R i) : ℕ → ActionProfile G → ActionProfile G
  | 0, a₀ => a₀
  | k + 1, a₀ => C.csrOutcome sel (r k) (icsrOutcome C sel r k a₀)

@[simp]
theorem icsrOutcome_zero {G : BaseGame ι} (C : CSRSpace G) (sel : SelectionFn G)
    (r : ℕ → ∀ i, C.R i) (a₀ : ActionProfile G) :
    icsrOutcome C sel r 0 a₀ = a₀ := rfl

@[simp]
theorem icsrOutcome_succ {G : BaseGame ι} (C : CSRSpace G) (sel : SelectionFn G)
    (r : ℕ → ∀ i, C.R i) (k : ℕ) (a₀ : ActionProfile G) :
    icsrOutcome C sel r (k + 1) a₀ = C.csrOutcome sel (r k) (icsrOutcome C sel r k a₀) := rfl

theorem icsrOutcome_step_paretoGe [Nonempty ι] {G : BaseGame ι} (C : CSRSpace G)
    (sel : SelectionFn G) (r : ℕ → ∀ i, C.R i) (k : ℕ) (a₀ : ActionProfile G) :
    ParetoGe (G.u (icsrOutcome C sel r (k + 1) a₀)) (G.u (icsrOutcome C sel r k a₀)) :=
  C.csrOutcome_paretoGe sel (r k) (icsrOutcome C sel r k a₀)

/-- Componentwise monotonicity of Iterated CSR across any number of rounds `k₁ ≤ k₂`. -/
theorem icsrOutcome_monotone [Nonempty ι] {G : BaseGame ι} (C : CSRSpace G)
    (sel : SelectionFn G) (r : ℕ → ∀ i, C.R i) (a₀ : ActionProfile G)
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    ParetoGe (G.u (icsrOutcome C sel r k₂ a₀)) (G.u (icsrOutcome C sel r k₁ a₀)) := by
  induction h with
  | refl => exact paretoGe_refl _
  | @step m _ ih => exact paretoGe_trans (icsrOutcome_step_paretoGe C sel r m a₀) ih

theorem icsrOutcome_paretoGe_init [Nonempty ι] {G : BaseGame ι} (C : CSRSpace G)
    (sel : SelectionFn G) (r : ℕ → ∀ i, C.R i) (K : ℕ) (a₀ : ActionProfile G) :
    ParetoGe (G.u (icsrOutcome C sel r K a₀)) (G.u a₀) :=
  icsrOutcome_monotone C sel r a₀ (Nat.zero_le K)

/-- Once Iterated CSR reaches a globally Pareto-efficient action profile at round `k`,
every subsequent round preserves the exact payoff profile. -/
theorem icsrOutcome_payoff_fixed_of_paretoEfficient [Nonempty ι] {G : BaseGame ι}
    (C : CSRSpace G) (sel : SelectionFn G) (r : ℕ → ∀ i, C.R i) (a₀ : ActionProfile G)
    {k m : ℕ} (hkm : k ≤ m) (heff : IsParetoEfficient G (icsrOutcome C sel r k a₀)) :
    G.u (icsrOutcome C sel r m a₀) = G.u (icsrOutcome C sel r k a₀) :=
  paretoEfficient_fixed_payoff_of_ge heff (icsrOutcome_monotone C sel r a₀ hkm)

/-- Exact characterization of strict per-round improvement in Iterated CSR:
round `k` strictly Pareto-improves `a_k` iff the agreement set `I_k` contains at least
one strict Pareto improvement over `a_k`. -/
theorem icsrOutcome_strict_step_iff [Nonempty ι] {G : BaseGame ι} (C : CSRSpace G)
    (sel : SelectionFn G) (r : ℕ → ∀ i, C.R i) (k : ℕ) (a₀ : ActionProfile G) :
    ParetoImproves (G.u (icsrOutcome C sel r (k + 1) a₀)) (G.u (icsrOutcome C sel r k a₀)) ↔
      ∃ x ∈ C.agreeSet (r k) (icsrOutcome C sel r k a₀),
        ParetoImproves (G.u x) (G.u (icsrOutcome C sel r k a₀)) := by
  let a_k := icsrOutcome C sel r k a₀
  let I_k := C.agreeSet (r k) a_k
  constructor
  · intro himp
    by_cases hI : I_k.Nonempty
    · have hEq : icsrOutcome C sel r (k + 1) a₀ = sel.sel I_k := by
        simp [icsrOutcome_succ, CSRSpace.csrOutcome, I_k, a_k, hI]
      refine ⟨sel.sel I_k, sel.mem hI, ?_⟩
      rwa [← hEq]
    · have hEq : icsrOutcome C sel r (k + 1) a₀ = a_k := by
        simp [icsrOutcome_succ, CSRSpace.csrOutcome, I_k, a_k, hI]
      rw [hEq] at himp
      exact False.elim (paretoImproves_irrefl _ himp)
  · rintro ⟨x, hxI, hximp⟩
    have hI : I_k.Nonempty := ⟨x, hxI⟩
    have hEq : icsrOutcome C sel r (k + 1) a₀ = sel.sel I_k := by
      simp [icsrOutcome_succ, CSRSpace.csrOutcome, I_k, a_k, hI]
    rw [hEq]
    refine ⟨C.agreeSet_paretoGe (r k) a_k _ (sel.mem hI), ?_⟩
    by_contra hnot
    push Not at hnot
    have hpay_eq : G.u (sel.sel I_k) = G.u a_k :=
      paretoGe_antisymm (C.agreeSet_paretoGe (r k) a_k _ (sel.mem hI)) hnot
    have hdom : ParetoImproves (G.u x) (G.u (sel.sel I_k)) := by
      rwa [hpay_eq]
    exact sel.no_strict_improvement hI hxI hdom

/-- **Proposition 5 (Best-Response Threshold Inequality, Appendix D)**:
In the `K`-round Iterated CSR bargaining construction (Proposition 5), if `u₁* - ε₁ > u₁^pmm`
and `K ≥ 1`, then for every belief weight `β ∈ (0, 1)` strictly below the exact threshold
`(u₁* - ε₁ - u₁^pmm) / (K * ε₁ + (u₁* - ε₁ - u₁^pmm))`, conceding `ε₁` (yielding payoff
`u₁* - ε₁`) strictly beats any smaller concession (bounded above by
`β * u₁* + (1 - β) * (u₁^pmm + ((K - 1) / K) * (u₁* - ε₁ - u₁^pmm))`). -/
theorem proposition5_belief_threshold {u_star u_pmm eps β : ℝ} {K : ℕ}
    (hK : 0 < K) (heps : 0 < eps) (hgap : u_pmm < u_star - eps)
    (hβ_lt : β < (u_star - eps - u_pmm) / ((K : ℝ) * eps + (u_star - eps - u_pmm))) :
    β * u_star + (1 - β) * (u_pmm + (((K : ℝ) - 1) / (K : ℝ)) * (u_star - eps - u_pmm)) <
      u_star - eps := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hGpos : 0 < u_star - eps - u_pmm := sub_pos.mpr hgap
  have hDpos : 0 < (K : ℝ) * eps + (u_star - eps - u_pmm) := by positivity
  have hβ_mul : β * ((K : ℝ) * eps + (u_star - eps - u_pmm)) < u_star - eps - u_pmm :=
    (lt_div_iff₀ hDpos).mp hβ_lt
  have hdiff :
      (u_star - eps) -
        (β * u_star + (1 - β) * (u_pmm + (((K : ℝ) - 1) / (K : ℝ)) * (u_star - eps - u_pmm))) =
      ((u_star - eps - u_pmm) - β * ((K : ℝ) * eps + (u_star - eps - u_pmm))) / (K : ℝ) := by
    field_simp [ne_of_gt hKpos]
    ring
  linarith [div_pos (sub_pos.mpr hβ_mul) hKpos]

end IteratedCSR

end SafeParetoProgramGames
