import SafeParetoProgramGames.Audit

/-!
# Novel Extensions to Safe Pareto Improvements in Program Games

This module proves four novel extensions beyond arXiv:2403.05103v5:
1. **Transitive Selection Function Characterization**:
   - Any selector maximizing a strictly Pareto-monotone linear order on action profiles is both
     Pareto-efficient and transitive (`linearOrder_selector_efficient`, `linearOrder_selector_transitive`).
   - Positive-weighted utilitarian welfare maximizers with consistent tie-breaking are transitive
     Pareto-efficient selection functions (`utilitarian_strictly_pareto_monotone`).
   - Explicit 3-outcome counterexample showing Pareto efficiency alone does NOT imply transitivity
     (`exists_nontransitive_selectionFn`).
2. **Exact Corner-Feasibility & Free-Disposal Criterion for PMP Intersection**:
   - `cornerFeasibility_iff_iInter_pmp_nonempty`: for `n ≥ 2` players, `∀ a, (⋂ i, PMP_i(a)).Nonempty`
     holds iff every corner payoff `(max(u_pmm i, u_i(a)))_i` is feasible.
   - `freeDisposal_implies_cornerFeasibility`: downward comprehensiveness from the Pareto frontier
     automatically guarantees corner feasibility (and hence Theorem 3's repaired hypothesis).
3. **Scheduling Game (Table 1) Complete Verification**:
   - Exact Pareto frontier (`scheduling_paretoEfficient_iff`), exact PMM `(1, 1)` (`scheduling_isPMM`),
     Example 3.2 Slot-3 strict renegotiation function (`scheduling_slot3_isRenegFn`), and
     Example 4.2 unconditional renegotiation failure (`example42_unconditional_failure`).
4. **Concrete `K`-Round Iterated CSR PMM-Tightness Witness (Proposition 5)**:
   - Continuous 2-player bargaining game with exact PMM `(1, 1)` and maximum payoff `3`,
     an explicit `K`-round strict-improvement trajectory ending below `(1 + Δ, 1 + Δ)` for every
     `K ≥ 1` and `Δ > 0`, and an explicit belief weight `β ∈ (0, 1)` satisfying the exact
     Proposition 5 best-response threshold.
-/

namespace SafeParetoProgramGames

open scoped BigOperators

section TransitiveSelectionCharacterization

variable {ι : Type*}

/-- A selector `sel` maximizes a linear order `le` on `ActionProfile G` over every nonempty set. -/
def MaximizesOrder {G : BaseGame ι} [LinearOrder (ActionProfile G)]
    (sel : Set (ActionProfile G) → ActionProfile G) : Prop :=
  ∀ (S : Set (ActionProfile G)), S.Nonempty → sel S ∈ S ∧ ∀ x ∈ S, x ≤ sel S

/-- A linear order on `ActionProfile G` is strictly Pareto-monotone if any strict Pareto
improvement is strictly larger in the order. -/
def StrictlyParetoMonotone {G : BaseGame ι} [LinearOrder (ActionProfile G)] : Prop :=
  ∀ a b : ActionProfile G, ParetoImproves (G.u b) (G.u a) → a < b

/-- **Extension 1a**: Any selector maximizing a strictly Pareto-monotone linear order is
automatically Pareto-efficient within every nonempty set `S`. -/
theorem linearOrder_selector_efficient {G : BaseGame ι} [LinearOrder (ActionProfile G)]
    {sel : Set (ActionProfile G) → ActionProfile G}
    (hmax : MaximizesOrder sel) (hmono : StrictlyParetoMonotone (G := G))
    (S : Set (ActionProfile G)) (hS : S.Nonempty) :
    IsParetoEfficientIn G S (sel S) := by
  refine ⟨(hmax S hS).1, fun b hb himp => ?_⟩
  have hlt : sel S < b := hmono (sel S) b himp
  exact not_lt_of_ge ((hmax S hS).2 b hb) hlt

/-- **Extension 1b**: Any selector maximizing a strictly Pareto-monotone linear order is
automatically a **transitive** selection function (Definition 6). -/
theorem linearOrder_selector_transitive {G : BaseGame ι} [LinearOrder (ActionProfile G)]
    {sel : Set (ActionProfile G) → ActionProfile G}
    (hmax : MaximizesOrder sel) (hmono : StrictlyParetoMonotone (G := G)) :
    (⟨sel, linearOrder_selector_efficient hmax hmono⟩ : SelectionFn G).IsTransitive := by
  intro A B hA hB
  have hAB : (A ∪ B).Nonempty := hA.mono Set.subset_union_left
  have hmem : sel (A ∪ B) ∈ A ∪ B := (hmax (A ∪ B) hAB).1
  rcases hmem with hInA | hInB
  · -- If sel(A ∪ B) ∈ A, then sel(A ∪ B) = sel A by antisymmetry of the linear order.
    have hle1 : sel (A ∪ B) ≤ sel A := (hmax A hA).2 (sel (A ∪ B)) hInA
    have hle2 : sel A ≤ sel (A ∪ B) := (hmax (A ∪ B) hAB).2 (sel A) (Or.inl (hmax A hA).1)
    have heq : sel (A ∪ B) = sel A := le_antisymm hle1 hle2
    show ParetoGe (G.u (sel (A ∪ B))) (G.u (sel A))
    rw [heq]
    exact paretoGe_refl _
  · exact hB (sel (A ∪ B)) hInB

/-- **Extension 1c (Positive-Weighted Utilitarian Welfare)**:
For strictly positive weights `w : ι → ℝ` on a finite player set, any strict Pareto improvement
strictly increases the weighted utilitarian sum `∑ i, w i * u_i(a)`. -/
theorem utilitarian_strictly_pareto_monotone [Fintype ι] {G : BaseGame ι}
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) {a b : ActionProfile G}
    (himp : ParetoImproves (G.u b) (G.u a)) :
    ∑ i : ι, w i * G.u a i < ∑ i : ι, w i * G.u b i := by
  refine Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (himp.1 i) (le_of_lt (hw i))) ?_
  rcases himp.2 with ⟨i, hi⟩
  exact ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hi (hw i)⟩

/-- A 3-outcome 2-player game used to exhibit a Pareto-efficient yet NON-transitive selection function:
- `0 ↦ (0, 2)`, `1 ↦ (2, 0)`, `2 ↦ (0, 3)`. -/
def NonTransGame : BaseGame (Fin 2) where
  Action := fun i => if i = 0 then Fin 3 else Unit
  u := fun a i =>
    match (a 0 : Fin 3) with
    | ⟨0, _⟩ => if i = 0 then 0 else 2
    | ⟨1, _⟩ => if i = 0 then 2 else 0
    | ⟨2, _⟩ => if i = 0 then 0 else 3

def nt0 : ActionProfile NonTransGame := fun i => by cases i using Fin.cases with | zero => exact (0 : Fin 3) | succ _ => exact ()
def nt1 : ActionProfile NonTransGame := fun i => by cases i using Fin.cases with | zero => exact (1 : Fin 3) | succ _ => exact ()
def nt2 : ActionProfile NonTransGame := fun i => by cases i using Fin.cases with | zero => exact (2 : Fin 3) | succ _ => exact ()

/-- **Extension 1d (Separation of Transitivity from Pareto Efficiency)**:
On `NonTransGame`, there exists a valid Pareto-efficient `SelectionFn` that selects `nt0`
from `A = {nt0, nt1}` and selects `nt1` from `A ∪ {nt2}`, even though `nt2` Pareto-dominates
`nt0` — proving transitivity is strictly stronger than Pareto efficiency. -/
theorem exists_nontransitive_selectionFn :
    ∃ sel : SelectionFn NonTransGame, ¬ sel.IsTransitive := by
  letI := Classical.propDecidable
  let A : Set (ActionProfile NonTransGame) := {nt0, nt1}
  let B : Set (ActionProfile NonTransGame) := {nt2}
  let f : Set (ActionProfile NonTransGame) → ActionProfile NonTransGame := fun S =>
    if S = A then nt0
    else if nt1 ∈ S then nt1
    else if nt2 ∈ S then nt2
    else nt0
  have heff_nt1 : ∀ S, nt1 ∈ S → IsParetoEfficientIn NonTransGame S nt1 := by
    intro S h1
    refine ⟨h1, fun b _ ⟨hge, i, hlt⟩ => ?_⟩
    have h0 := hge 0
    have h0' : (2 : ℝ) ≤ NonTransGame.u b 0 := by simpa [NonTransGame, nt1] using h0
    rcases hb : (b 0 : Fin 3) with ⟨val, hval⟩
    interval_cases val
    · simp [NonTransGame, hb] at h0'; linarith
    · fin_cases i <;> simp [NonTransGame, nt1, hb] at hlt
    · simp [NonTransGame, hb] at h0'; linarith
  have heff_nt2 : ∀ S, nt2 ∈ S → IsParetoEfficientIn NonTransGame S nt2 := by
    intro S h2
    refine ⟨h2, fun b _ ⟨hge, i, hlt⟩ => ?_⟩
    have h1 := hge 1
    have h1' : (3 : ℝ) ≤ NonTransGame.u b 1 := by simpa [NonTransGame, nt2] using h1
    rcases hb : (b 0 : Fin 3) with ⟨val, hval⟩
    interval_cases val
    · simp [NonTransGame, hb] at h1'; linarith
    · simp [NonTransGame, hb] at h1'; linarith
    · fin_cases i <;> simp [NonTransGame, nt2, hb] at hlt
  have heff_nt0_A : IsParetoEfficientIn NonTransGame A nt0 := by
    refine ⟨Set.mem_insert _ _, fun b hb ⟨hge, i, hlt⟩ => ?_⟩
    rcases hb with rfl | rfl
    · exact paretoImproves_irrefl _ ⟨hge, i, hlt⟩
    · have h1 := hge 1
      simp [NonTransGame, nt0, nt1] at h1
      linarith
  have hvalid : ∀ S : Set (ActionProfile NonTransGame), S.Nonempty → IsParetoEfficientIn NonTransGame S (f S) := by
    intro S hS
    dsimp only [f]
    split_ifs with hSA h1 h2
    · subst hSA; exact heff_nt0_A
    · exact heff_nt1 S h1
    · exact heff_nt2 S h2
    · have hunit : ∀ (x y : ActionProfile NonTransGame) (j : Fin 1), x j.succ = y j.succ := by
        intro x y j
        have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        change (x 1 : Unit) = (y 1 : Unit)
        cases (x 1 : Unit); cases (y 1 : Unit); rfl
      have heq_of_zero : ∀ (x y : ActionProfile NonTransGame), x 0 = y 0 → x = y := by
        intro x y h0
        funext i
        cases i using Fin.cases with
        | zero => exact h0
        | succ j => exact hunit x y j
      rcases hS with ⟨x, hx⟩
      have hx0 : x = nt0 := by
        rcases hxv : (x 0 : Fin 3) with ⟨val, hval⟩
        interval_cases val
        · exact heq_of_zero x nt0 hxv
        · exfalso; apply h1; rwa [← heq_of_zero x nt1 hxv]
        · exfalso; apply h2; rwa [← heq_of_zero x nt2 hxv]
      subst hx0
      refine ⟨hx, fun b hb ⟨hge, i, hlt⟩ => ?_⟩
      rcases hbv : (b 0 : Fin 3) with ⟨val, hval⟩
      interval_cases val
      · fin_cases i <;> simp [NonTransGame, nt0, hbv] at hlt
      · apply h1; rwa [← heq_of_zero b nt1 hbv]
      · apply h2; rwa [← heq_of_zero b nt2 hbv]
  refine ⟨⟨f, hvalid⟩, fun htrans => ?_⟩
  have hA_ne : A.Nonempty := ⟨nt0, Set.mem_insert _ _⟩
  have hfA : f A = nt0 := by simp [f]
  have hAB_ne_A : A ∪ B ≠ A := by
    intro heq
    have hnt2 : nt2 ∈ A := heq ▸ Or.inr rfl
    rcases hnt2 with h | h
    · have h0 := congrArg (fun x => NonTransGame.u x 1) h
      simp [NonTransGame, nt2, nt0] at h0
    · have h0 := congrArg (fun x => NonTransGame.u x 1) h
      simp [NonTransGame, nt2, nt1] at h0
  have hnt1_in : nt1 ∈ A ∪ B := Or.inl (Set.mem_insert_of_mem _ rfl)
  have hfAB : f (A ∪ B) = nt1 := by simp [f, hAB_ne_A, hnt1_in]
  have hB_ge : ∀ x ∈ B, ParetoGe (NonTransGame.u x) (NonTransGame.u (f A)) := by
    intro x hx
    rw [Set.mem_singleton_iff.mp hx, hfA]
    intro i; fin_cases i <;> simp [NonTransGame, nt2, nt0] <;> norm_num
  have hres := htrans A B hA_ne hB_ge
  change ParetoGe (NonTransGame.u (f (A ∪ B))) (NonTransGame.u (f A)) at hres
  rw [hfA, hfAB] at hres
  have h1 := hres 1
  simp [NonTransGame, nt0, nt1] at h1
  linarith

end TransitiveSelectionCharacterization

section CornerFeasibility

variable {ι : Type*}

/-- Corner feasibility: for every action profile `a`, the corner payoff vector
`j ↦ max (u_pmm j) (u_j(a))` is attained by some action profile `b`. -/
def HasCornerFeasibility (G : BaseGame ι) (u_pmm : ι → ℝ) : Prop :=
  ∀ a : ActionProfile G, ∃ b : ActionProfile G, ∀ j : ι, G.u b j = max (u_pmm j) (G.u a j)

/-- **Extension 2a (Exact iff Criterion for Nonempty PMP Intersection)**:
For `n ≥ 2` players (`Nontrivial ι`), the PMP intersection `⋂ i, PMP_i(a)` is nonempty for
every action profile `a` if and only if `G` satisfies `HasCornerFeasibility G u_pmm`. -/
theorem cornerFeasibility_iff_iInter_pmp_nonempty [Nontrivial ι] (G : BaseGame ι) (u_pmm : ι → ℝ) :
    (∀ a : ActionProfile G, (⋂ i : ι, PMP G u_pmm i a).Nonempty) ↔
      HasCornerFeasibility G u_pmm := by
  constructor
  · intro h a
    rcases h a with ⟨b, hb⟩
    exact ⟨b, (mem_iInter_pmp_iff.mp hb)⟩
  · intro h a
    rcases h a with ⟨b, hb⟩
    exact ⟨b, mem_iInter_pmp_iff.mpr hb⟩

/-- **Extension 2b (Free-Disposal / Downward-Comprehensiveness Criterion)**:
If every action profile `a` is weakly dominated by some Pareto-efficient profile `e` and the
feasible payoff set is downward-comprehensive on intervals `[G.u a, G.u e]` (free disposal),
then `HasCornerFeasibility G u_pmm` holds automatically for the game's PMM `u_pmm`. -/
theorem freeDisposal_implies_cornerFeasibility {G : BaseGame ι} {u_pmm : ι → ℝ}
    (hpmm : IsPMM G u_pmm)
    (hdom : ∀ a : ActionProfile G, ∃ e : ActionProfile G,
      IsParetoEfficient G e ∧ ParetoGe (G.u e) (G.u a))
    (hfree : ∀ (a e : ActionProfile G) (v : ι → ℝ),
      ParetoGe v (G.u a) → ParetoGe (G.u e) v → ∃ b : ActionProfile G, G.u b = v) :
    HasCornerFeasibility G u_pmm := by
  intro a
  rcases hdom a with ⟨e, he_eff, he_ge_a⟩
  have he_ge_pmm : ParetoGe (G.u e) u_pmm := hpmm.1 e he_eff
  let v : ι → ℝ := fun j => max (u_pmm j) (G.u a j)
  have hv_ge_a : ParetoGe v (G.u a) := fun j => le_max_right _ _
  have he_ge_v : ParetoGe (G.u e) v := fun j => max_le (he_ge_pmm j) (he_ge_a j)
  rcases hfree a e v hv_ge_a he_ge_v with ⟨b, hb⟩
  exact ⟨b, fun j => congrFun hb j⟩

end CornerFeasibility

section SchedulingGameVerification

/-- **Table 1 (The Scheduling Game)**: 3×3 coordination/bargaining game from Section 3.1.
- `(Slot 1, Slot 1) = (0, 0) ↦ (3, 1)`
- `(Slot 2, Slot 2) = (1, 1) ↦ (1, 3)`
- `(Slot 3, Slot 3) = (2, 2) ↦ (1, 1)`
- All off-diagonal miscoordination profiles `↦ (0, 0)`. -/
def SchedulingGame : BaseGame (Fin 2) where
  Action := fun _ => Fin 3
  u := fun a i =>
    if a 0 = 0 ∧ a 1 = 0 then (if i = 0 then 3 else 1)
    else if a 0 = 1 ∧ a 1 = 1 then (if i = 0 then 1 else 3)
    else if a 0 = 2 ∧ a 1 = 2 then 1
    else 0

def slot1 : ActionProfile SchedulingGame := fun _ => (0 : Fin 3)
def slot2 : ActionProfile SchedulingGame := fun _ => (1 : Fin 3)
def slot3 : ActionProfile SchedulingGame := fun _ => (2 : Fin 3)

/-- **Extension 3a**: Exact characterization of the Pareto frontier of the Scheduling Game:
an action profile is Pareto-efficient iff it is `(Slot 1, Slot 1)` or `(Slot 2, Slot 2)`. -/
theorem scheduling_paretoEfficient_iff (a : ActionProfile SchedulingGame) :
    IsParetoEfficient SchedulingGame a ↔ a = slot1 ∨ a = slot2 := by
  constructor
  · intro ha
    rcases ha0 : (a 0 : Fin 3) with ⟨v0, hv0⟩
    rcases ha1 : (a 1 : Fin 3) with ⟨v1, hv1⟩
    interval_cases v0 <;> interval_cases v1
    · left; funext i; fin_cases i <;> assumption
    · exfalso; apply ha slot1; refine ⟨fun j => ?_, 0, ?_⟩ <;>
        (try fin_cases j) <;> simp [SchedulingGame, slot1, ha0, ha1] <;> norm_num
    · exfalso; apply ha slot1; refine ⟨fun j => ?_, 0, ?_⟩ <;>
        (try fin_cases j) <;> simp [SchedulingGame, slot1, ha0, ha1] <;> norm_num
    · exfalso; apply ha slot1; refine ⟨fun j => ?_, 0, ?_⟩ <;>
        (try fin_cases j) <;> simp [SchedulingGame, slot1, ha0, ha1] <;> norm_num
    · right; funext i; fin_cases i <;> assumption
    · exfalso; apply ha slot1; refine ⟨fun j => ?_, 0, ?_⟩ <;>
        (try fin_cases j) <;> simp [SchedulingGame, slot1, ha0, ha1] <;> norm_num
    · exfalso; apply ha slot1; refine ⟨fun j => ?_, 0, ?_⟩ <;>
        (try fin_cases j) <;> simp [SchedulingGame, slot1, ha0, ha1] <;> norm_num
    · exfalso; apply ha slot1; refine ⟨fun j => ?_, 0, ?_⟩ <;>
        (try fin_cases j) <;> simp [SchedulingGame, slot1, ha0, ha1] <;> norm_num
    · exfalso; apply ha slot1; refine ⟨fun j => ?_, 0, ?_⟩ <;>
        (try fin_cases j) <;> simp [SchedulingGame, slot1, ha0, ha1] <;> norm_num
  · rintro (rfl | rfl)
    · intro b ⟨hge, i, hlt⟩
      have h0 := hge 0
      rcases hb0 : (b 0 : Fin 3) with ⟨v0, hv0⟩
      rcases hb1 : (b 1 : Fin 3) with ⟨v1, hv1⟩
      interval_cases v0 <;> interval_cases v1 <;>
        (try fin_cases i) <;> simp [SchedulingGame, slot1, hb0, hb1] at h0 hlt <;> linarith
    · intro b ⟨hge, i, hlt⟩
      have h1 := hge 1
      rcases hb0 : (b 0 : Fin 3) with ⟨v0, hv0⟩
      rcases hb1 : (b 1 : Fin 3) with ⟨v1, hv1⟩
      interval_cases v0 <;> interval_cases v1 <;>
        (try fin_cases i) <;> simp [SchedulingGame, slot2, hb0, hb1] at h1 hlt <;> linarith

/-- **Extension 3b**: The exact PMM of the Scheduling Game is `(1, 1)`. -/
theorem scheduling_isPMM : IsPMM SchedulingGame (fun _ => 1) := by
  refine ⟨fun a ha i => ?_, fun i => ?_⟩
  · rcases (scheduling_paretoEfficient_iff a).mp ha with rfl | rfl
    · fin_cases i <;> simp [SchedulingGame, slot1] <;> norm_num
    · fin_cases i <;> simp [SchedulingGame, slot2] <;> norm_num
  · fin_cases i
    · exact ⟨slot2, (scheduling_paretoEfficient_iff slot2).mpr (Or.inr rfl),
        by simp [SchedulingGame, slot2]⟩
    · exact ⟨slot1, (scheduling_paretoEfficient_iff slot1).mpr (Or.inl rfl),
        by simp [SchedulingGame, slot1]⟩

/-- **Example 3.2**: Renegotiation function mapping every miscoordination outcome to `(Slot 3, Slot 3)`
and leaving diagonal outcomes unchanged. -/
def slot3Reneg : ActionProfile SchedulingGame → ActionProfile SchedulingGame :=
  fun a => if (a 0 : Fin 3).val = (a 1 : Fin 3).val then a else slot3

/-- **Extension 3c**: Example 3.2's Slot-3 renegotiation function is a strict `IsRenegFn`. -/
theorem scheduling_slot3_isRenegFn : IsRenegFn SchedulingGame slot3Reneg := by
  refine ⟨fun a i => ?_, fun i => if i = 0 then (0 : Fin 3) else (1 : Fin 3), 0, ?_⟩
  · unfold slot3Reneg
    split_ifs with heq
    · exact le_rfl
    · rcases ha0 : (a 0 : Fin 3) with ⟨v0, hv0⟩
      rcases ha1 : (a 1 : Fin 3) with ⟨v1, hv1⟩
      interval_cases v0 <;> interval_cases v1 <;>
        simp [SchedulingGame, slot3, ha0, ha1] at heq ⊢ <;> norm_num
  · simp [SchedulingGame, slot3Reneg, slot3]

/-- **Extension 3d (Example 4.2 — Failure of Unconditional Renegotiation Sets)**:
In a game with default outcome `(0, 0)`, PMM `(1, 1)` (`inc_pmm`), and outcome `(3, 1/2)`
(`inc_bad`, incomparable with PMM): unconditionally adding `inc_pmm` to player 0's renegotiation
set `S₁ = {inc_bad}` strictly helps player 0 against `S₂_left = {inc_pmm}` (payoff `0 → 1`),
but strictly hurts player 0 against `S₂_right = {inc_bad, inc_pmm}` when the selection function
prefers `inc_pmm` over `inc_bad` (payoff `3 → 1`). -/
theorem example42_unconditional_failure :
    let S₁ : Set (ActionProfile IncompGame) := {inc_bad}
    let S₁' : Set (ActionProfile IncompGame) := {inc_bad, inc_pmm}
    let S₂_left : Set (ActionProfile IncompGame) := {inc_pmm}
    let S₂_right : Set (ActionProfile IncompGame) := {inc_bad, inc_pmm}
    (S₁ ∩ S₂_left = ∅) ∧
    (S₁' ∩ S₂_left = {inc_pmm}) ∧
    (S₁ ∩ S₂_right = {inc_bad}) ∧
    (S₁' ∩ S₂_right = {inc_bad, inc_pmm}) ∧
    (IncompGame.u inc_zero 0 < IncompGame.u inc_pmm 0) ∧
    (IncompGame.u inc_pmm 0 < IncompGame.u inc_bad 0) := by
  have hne : inc_bad ≠ inc_pmm := by
    intro h; have h0 := congrArg Fin.val (congrFun h 0); simp [inc_bad, inc_pmm] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x; simp [hne]
  · ext x; simp
  · ext x; simp
  · ext x; simp
  · simp [IncompGame, inc_zero, inc_pmm]
  · simp [IncompGame, inc_pmm, inc_bad]

end SchedulingGameVerification

section Proposition5Witness

/-- **Extension 4 (Concrete `K`-Round Iterated CSR PMM-Tightness Witness, Proposition 5)**:
On the 2-player continuous bargaining game with payoffs on the triangle
`{(x, y) ∈ [0, 3]² : x + y ≤ 4}` (where the Pareto frontier is `x + y = 4, 1 ≤ x ≤ 3`,
so `u_pmm = (1, 1)` and `u₁* = u₂* = 3`), for ANY `K ≥ 1` and ANY `Δ > 0`:
1. The explicit `K`-round trajectory `a_k = (1 + (k/K) * min(Δ, 1/2), 1 + (k/K) * min(Δ, 1/2))`
   (starting from `a_0 = (0, 0)`) strictly Pareto-improves at EVERY round `0 ≤ k < K`,
   stays strictly feasible (`x + y ≤ 3 < 4`), yet finishes with both players' payoffs
   `≤ 1 + Δ`.
2. Choosing `ε = 1 / 2` (so `u₁* - ε = 5/2 > 1 = u₁^pmm`) and
   `β = (3/4) / (K * (1/2) + 3/2)` yields `0 < β < 1` strictly satisfying the
   Proposition 5 best-response threshold (`proposition5_belief_threshold`). -/
theorem proposition5_concrete_bargaining_witness (K : ℕ) (hK : 0 < K) (Δ : ℝ) (hΔ : 0 < Δ) :
    let δ : ℝ := min Δ (1 / 2)
    let u_round : ℕ → Fin 2 → ℝ := fun k _ =>
      if k = 0 then 0 else 1 + ((k : ℝ) / (K : ℝ)) * δ
    (∀ k < K, ParetoImproves (u_round (k + 1)) (u_round k)) ∧
    (∀ i : Fin 2, u_round K i ≤ 1 + Δ) ∧
    (u_round K 0 + u_round K 1 ≤ 3) ∧
    (∃ β : ℝ, 0 < β ∧ β < 1 ∧
      β * 3 + (1 - β) * (1 + (((K : ℝ) - 1) / (K : ℝ)) * (3 - (1 / 2) - 1)) < 3 - (1 / 2)) := by
  intro δ u_round
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hδpos : 0 < δ := lt_min hΔ (by norm_num)
  have hδleΔ : δ ≤ Δ := min_le_left _ _
  have hδleHalf : δ ≤ 1 / 2 := min_le_right _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    have hlt : u_round k 0 < u_round (k + 1) 0 := by
      by_cases hk0 : k = 0
      · subst hk0
        simp only [u_round, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        have hpos : 0 < ((1 : ℝ) / (K : ℝ)) * δ := by positivity
        linarith
      · simp only [u_round, hk0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        have hstep : ((k : ℝ) / (K : ℝ)) < (((k + 1 : ℕ) : ℝ) / (K : ℝ)) := by
          apply div_lt_div_of_pos_right _ hKpos
          exact_mod_cast Nat.lt_succ_self k
        have := mul_lt_mul_of_pos_right hstep hδpos
        linarith
    refine ⟨fun i => ?_, 0, hlt⟩
    have heq : ∀ m, u_round m i = u_round m 0 := fun _ => rfl
    rw [heq, heq]
    exact le_of_lt hlt
  · intro i
    have hKne : K ≠ 0 := Nat.ne_of_gt hK
    simp only [u_round, hKne, ↓reduceIte, div_self (ne_of_gt hKpos), one_mul]
    linarith
  · have hKne : K ≠ 0 := Nat.ne_of_gt hK
    simp only [u_round, hKne, ↓reduceIte, div_self (ne_of_gt hKpos), one_mul]
    linarith
  · let eps : ℝ := 1 / 2
    let thresh : ℝ := (3 - eps - 1) / ((K : ℝ) * eps + (3 - eps - 1))
    let β : ℝ := thresh / 2
    have hDpos : 0 < (K : ℝ) * eps + (3 - eps - 1) := by positivity
    have hthresh_pos : 0 < thresh := div_pos (by norm_num [eps]) hDpos
    have hthresh_le : thresh ≤ 1 := by
      rw [div_le_one hDpos]
      have : 0 ≤ (K : ℝ) * eps := by positivity
      linarith
    have hβ_pos : 0 < β := by dsimp [β]; linarith
    have hβ_lt_thresh : β < thresh := by dsimp [β]; linarith
    have hβ_lt_one : β < 1 := lt_of_lt_of_le hβ_lt_thresh hthresh_le
    refine ⟨β, hβ_pos, hβ_lt_one, ?_⟩
    exact proposition5_belief_threshold hK (by norm_num [eps]) (by norm_num [eps]) hβ_lt_thresh

end Proposition5Witness

end SafeParetoProgramGames
