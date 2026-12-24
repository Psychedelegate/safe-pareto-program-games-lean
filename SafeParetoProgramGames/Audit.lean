import SafeParetoProgramGames.CSR

/-!
# PDF Audit Counterexamples for arXiv:2403.05103v5

Machine-checked counterexamples for the mathematical subtleties and omitted hypotheses
identified in the AAMAS 2025 PDF of DiGiovanni, Clifton, and Macé
(*Safe Pareto Improvements for Expected Utility Maximizers in Program Games*,
arXiv:2403.05103v5). Each counterexample is paired with its repaired theorem in
`Core.lean` or `CSR.lean`.

1. **Proposition 1 strictness (`audit_prop1_strict_spi_counterexample`)**:
   A strict renegotiation function (`IsRenegFn`) fails to induce a strict SPI (`IsSPI`)
   when every default program profile in `P` already plays a Pareto-efficient outcome.
2. **Definition 6(2) vs. Appendix C (`audit_def6_empty_rn_violates_strictness`)**:
   The constantly-empty CSR function `RN''^i ≡ ∅` constructed in Appendix C's proof of
   Theorem 3 violates Definition 6(2)'s strictness requirement.
3. **Footnote 8 (`audit_footnote8_empty_no_efficient`, `audit_footnote8_unbounded_no_efficient`)**:
   Closed subsets of action profiles need not contain Pareto-efficient points when empty
   or unbounded in payoff space.
4. **Theorem 3 corner-feasibility omission (`audit_theorem3_missing_corner_counterexample`)**:
   Individual nonemptiness of each `PMP_i(a)` does not imply `⋂_i PMP_i(a) ≠ ∅`, and
   CSR can fail to guarantee `u_pmm` when the corner payoff is infeasible.
5. **Proposition 4 default-PMP insufficiency (`audit_prop4_default_pmp_insufficient`)**:
   Containing `PMP_i(a(p^def))` alone does not guarantee `U(f^RN(p^def)) ≽ u_pmm` when the
   agreement set also contains an outcome incomparable with `u_pmm`.
6. **Appendix A `n ≥ 3` Proposition 2 (`audit_prop2_n3_counterexample`)**:
   Without `counterpart_default_invariance` (automatic for `n = 2`, omitted in Appendix A
   for `n ≥ 3`), wrapping a best-response base program into a renegotiation program can
   strictly decrease player 0's payoff.
-/

namespace SafeParetoProgramGames

section AuditProp1

/-- A 2-player game with two actions per player: `false` gives `(0, 0)` if both play `false`,
and `(1, 1)` otherwise. -/
def TwoOutcomeGame : BaseGame (Fin 2) where
  Action := fun _ => Bool
  u := fun a _ => if a 0 = false ∧ a 1 = false then 0 else 1

/-- Strict renegotiation function mapping every action profile to `(true, true)`. -/
def twoOutcomeReneg : ActionProfile TwoOutcomeGame → ActionProfile TwoOutcomeGame :=
  fun _ _ => true

theorem twoOutcomeReneg_isRenegFn : IsRenegFn TwoOutcomeGame twoOutcomeReneg := by
  refine ⟨fun a i => ?_, fun _ => false, 0, ?_⟩
  · simp [TwoOutcomeGame, twoOutcomeReneg]
    split_ifs <;> norm_num
  · simp [TwoOutcomeGame, twoOutcomeReneg]

/-- A trivial program game where every player's only default program always plays `true`. -/
def AlwaysTruePG : ProgramGame TwoOutcomeGame where
  Prog := fun _ => Unit
  eval := fun _ _ _ => true

def AlwaysTrueERG : ExtendedRenegGame TwoOutcomeGame AlwaysTruePG where
  baseEval := fun _ _ _ => true
  baseEval_base := fun _ _ _ => rfl

/-- **Audit Catch #1**: Even though `twoOutcomeReneg` is a strict renegotiation function
(`IsRenegFn`), the Algorithm 1 transformation on `AlwaysTruePG` is NOT a strict SPI
(`¬ IsSPI`), because every default program profile already achieves `(1, 1)`.
Repair: `proposition1_strictSPI` in `Core.lean`. -/
theorem audit_prop1_strict_spi_counterexample :
    IsRenegFn TwoOutcomeGame twoOutcomeReneg ∧
    ¬ IsSPI AlwaysTruePG AlwaysTrueERG.toProgramGame
        (renegTransform twoOutcomeReneg twoOutcomeReneg_isRenegFn.1) := by
  refine ⟨twoOutcomeReneg_isRenegFn, ?_⟩
  rintro ⟨_, p, i', hlt⟩
  have hout := renegTransform_outcome AlwaysTrueERG twoOutcomeReneg twoOutcomeReneg_isRenegFn.1 p
  change TwoOutcomeGame.u (AlwaysTruePG.outcome p) i' <
    TwoOutcomeGame.u (AlwaysTrueERG.toProgramGame.outcome
      (fun i => renegTransform twoOutcomeReneg twoOutcomeReneg_isRenegFn.1 i (p i))) i' at hlt
  rw [hout] at hlt
  simp [TwoOutcomeGame, AlwaysTruePG, ProgramGame.outcome, twoOutcomeReneg] at hlt

end AuditProp1

section AuditDef6AndFootnote8

/-- **Audit Catch #2 (Definition 6(2) vs. Appendix C)**:
Any constantly-empty CSR function `r_empty` (as constructed in Appendix C's proof of Theorem 3)
violates Definition 6(2)'s strictness requirement `IsStrictRN`. -/
theorem audit_def6_empty_rn_violates_strictness {ι : Type*} {G : BaseGame ι}
    (C : CSRSpace G) (i : ι) (r_empty : C.R i)
    (h_other : Nonempty (OtherProfile C.R i))
    (hempty : ∀ r_neg a, C.rnSet i r_empty r_neg a = ∅) :
    ¬ C.IsStrictRN i r_empty := by
  intro hstrict
  rcases h_other with ⟨r_neg⟩
  rcases hstrict r_neg with ⟨a, a', ha', _⟩
  rw [hempty] at ha'
  exact ha'

/-- **Audit Catch #3a (Footnote 8 — empty closed set)**:
The empty set is closed yet has no Pareto-efficient points. -/
theorem audit_footnote8_empty_no_efficient {ι : Type*} (G : BaseGame ι) :
    ∀ a : ActionProfile G, ¬ IsParetoEfficientIn G ∅ a :=
  fun _ h => h.1

/-- An unbounded-payoff 2-player game whose payoff image `{(n, n) : n ∈ ℕ}` is a closed
(discrete) subset of `ℝ²`, yet has no Pareto-efficient action profile. -/
def UnboundedDiagGame : BaseGame (Fin 2) where
  Action := fun _ => ℕ
  u := fun a _ => (a 0 : ℝ)

/-- **Audit Catch #3b (Footnote 8 — unbounded closed set)**:
`Set.univ` in `UnboundedDiagGame` has closed payoff image `{(n, n) : n ∈ ℕ}`, yet contains
zero Pareto-efficient points. Compactness (closed + bounded) and nonemptiness are required. -/
theorem audit_footnote8_unbounded_no_efficient :
    ∀ a : ActionProfile UnboundedDiagGame, ¬ IsParetoEfficient UnboundedDiagGame a := by
  intro a ha
  let n : ℕ := a 0
  let b : ActionProfile UnboundedDiagGame := fun _ => n + 1
  apply ha b
  refine ⟨fun i => ?_, 0, ?_⟩
  · change (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ)
    exact_mod_cast Nat.le_succ n
  · change (n : ℝ) < ((n + 1 : ℕ) : ℝ)
    exact_mod_cast Nat.lt_succ_self n

end AuditDef6AndFootnote8

section AuditTheorem3Corner

/-- A 2-player 3-outcome game whose payoffs are `(0, 0)`, `(2, 1)`, and `(1, 2)`.
The PMM is `(1, 1)`, which is infeasible. -/
def ThreeOutcomeGame : BaseGame (Fin 2) where
  Action := fun _ => Bool
  u := fun a i =>
    if a 0 = false ∧ a 1 = false then 0
    else if a 0 = true ∧ a 1 = false then (if i = 0 then 2 else 1)
    else (if i = 0 then 1 else 2)

def to_zero : ActionProfile ThreeOutcomeGame := fun _ => false
def to_p0 : ActionProfile ThreeOutcomeGame := fun i => if i = 0 then true else false
def to_p1 : ActionProfile ThreeOutcomeGame := fun _ => true

theorem threeOutcome_u_zero : ThreeOutcomeGame.u to_zero = fun _ => 0 := by
  funext i; fin_cases i <;> simp [ThreeOutcomeGame, to_zero]

theorem threeOutcome_u_p0 : ThreeOutcomeGame.u to_p0 = fun i => if i = 0 then 2 else 1 := by
  funext i; fin_cases i <;> simp [ThreeOutcomeGame, to_p0]

theorem threeOutcome_u_p1 : ThreeOutcomeGame.u to_p1 = fun i => if i = 0 then 1 else 2 := by
  funext i; fin_cases i <;> simp [ThreeOutcomeGame, to_p1]

theorem threeOutcome_p0_efficient : IsParetoEfficient ThreeOutcomeGame to_p0 := by
  intro b ⟨hge, i, hlt⟩
  have h0 := hge 0
  have h1 := hge 1
  simp only [ThreeOutcomeGame, to_p0] at h0 h1 hlt
  cases hb0 : b 0 <;> cases hb1 : b 1 <;> fin_cases i <;>
    simp [hb0, hb1] at h0 h1 hlt <;> linarith

theorem threeOutcome_p1_efficient : IsParetoEfficient ThreeOutcomeGame to_p1 := by
  intro b ⟨hge, i, hlt⟩
  have h0 := hge 0
  have h1 := hge 1
  simp only [ThreeOutcomeGame, to_p1] at h0 h1 hlt
  cases hb0 : b 0 <;> cases hb1 : b 1 <;> fin_cases i <;>
    simp [hb0, hb1] at h0 h1 hlt <;> linarith

theorem threeOutcome_isPMM : IsPMM ThreeOutcomeGame (fun _ => 1) := by
  refine ⟨fun a ha i => ?_, fun i => ?_⟩
  · cases ha0 : a 0 <;> cases ha1 : a 1
    · exfalso
      apply ha to_p0
      refine ⟨fun j => ?_, 0, ?_⟩
      · fin_cases j <;> simp [ThreeOutcomeGame, to_p0, ha0, ha1] <;> norm_num
      · simp [ThreeOutcomeGame, to_p0, ha0, ha1]
    · fin_cases i <;> simp [ThreeOutcomeGame, ha0, ha1]
    · fin_cases i <;> simp [ThreeOutcomeGame, ha0, ha1]
    · fin_cases i <;> simp [ThreeOutcomeGame, ha0, ha1]
  · fin_cases i
    · exact ⟨to_p1, threeOutcome_p1_efficient, by simp [ThreeOutcomeGame, to_p1]⟩
    · exact ⟨to_p0, threeOutcome_p0_efficient, by simp [ThreeOutcomeGame, to_p0]⟩

/-- **Audit Catch #5 (Theorem 3 omitted corner-feasibility hypothesis)**:
In `ThreeOutcomeGame`, the PMM is `(1, 1)`. Both `PMP_0(to_zero)` (containing `to_p0`)
and `PMP_1(to_zero)` (containing `to_p1`) are individually nonempty, yet their intersection
`⋂ i, PMP_i(to_zero)` is EMPTY. Consequently, a CSR profile where each player announces
`PMP_i(to_zero)` has empty agreement set and remains at `(0, 0) < (1, 1)`.
Repair: `theorem3_repaired` in `CSR.lean`. -/
theorem audit_theorem3_missing_corner_counterexample :
    (PMP ThreeOutcomeGame (fun _ => 1) 0 to_zero).Nonempty ∧
    (PMP ThreeOutcomeGame (fun _ => 1) 1 to_zero).Nonempty ∧
    (⋂ i : Fin 2, PMP ThreeOutcomeGame (fun _ => 1) i to_zero) = ∅ := by
  refine ⟨⟨to_p0, ?_⟩, ⟨to_p1, ?_⟩, ?_⟩
  · refine ⟨by simp [ThreeOutcomeGame, to_p0, to_zero], fun j hj => ?_⟩
    fin_cases j
    · exact False.elim (hj rfl)
    · simp [ThreeOutcomeGame, to_p0, to_zero]
  · refine ⟨by simp [ThreeOutcomeGame, to_p1, to_zero], fun j hj => ?_⟩
    fin_cases j
    · simp [ThreeOutcomeGame, to_p1, to_zero]
    · exact False.elim (hj rfl)
  · ext a
    simp only [Set.mem_empty_iff_false, iff_false]
    intro ha
    have hiff := (mem_iInter_pmp_iff (G := ThreeOutcomeGame) (u_pmm := fun _ => 1)
      (a := to_zero) (a' := a)).mp ha
    have h0 := hiff 0
    have h1 := hiff 1
    simp only [ThreeOutcomeGame, to_zero] at h0 h1
    cases ha0 : a 0 <;> cases ha1 : a 1 <;> simp [ha0, ha1] at h0 h1 <;> norm_num at h0 h1

end AuditTheorem3Corner

section AuditProp4DefaultPMP

/-- A 2-player game with payoffs:
- `(0, 0)` at `(0, 0)`
- `(1, 1)` (PMM) at `(1, 1)`
- `(3, 1/2)` (incomparable with PMM!) at `(0, 1)`
- `(3, 1)` at `(1, 0)`
- `(1, 3)` at `(2, 2)` (and `(0, 0)` elsewhere). -/
noncomputable def IncompGame : BaseGame (Fin 2) where
  Action := fun _ => Fin 3
  u := fun a i =>
    if a 0 = 1 ∧ a 1 = 1 then 1
    else if a 0 = 0 ∧ a 1 = 1 then (if i = 0 then 3 else (1 / 2 : ℝ))
    else if a 0 = 1 ∧ a 1 = 0 then (if i = 0 then 3 else 1)
    else if a 0 = 2 ∧ a 1 = 2 then (if i = 0 then 1 else 3)
    else 0

def inc_zero : ActionProfile IncompGame := fun _ => (0 : Fin 3)
def inc_pmm : ActionProfile IncompGame := fun _ => (1 : Fin 3)
def inc_bad : ActionProfile IncompGame := fun i => if i = 0 then (0 : Fin 3) else (1 : Fin 3)

/-- **Audit Catch #6 (Proposition 4 fails if `PMP_i` is only required at `a(p^def)`)**:
In `IncompGame`, the agreement set `I = {inc_pmm, inc_bad}` contains `inc_pmm ∈ ⋂_i PMP_i(inc_zero)`
(with PMM `(1, 1)`), yet `inc_bad` (payoff `(3, 1/2)`) is Pareto-efficient within `I` and gives
player 1 strictly less than `1 = u_pmm 1`. Thus requiring `PMP_i(a(p^def)) ⊆ RN^i` is insufficient
without requiring `PMP_i(a_res) ⊆ RN^i`. Repair: `proposition4_pmm_guarantee` in `CSR.lean`. -/
theorem audit_prop4_default_pmp_insufficient :
    let I : Set (ActionProfile IncompGame) := {inc_pmm, inc_bad}
    (inc_pmm ∈ ⋂ i : Fin 2, PMP IncompGame (fun _ => 1) i inc_zero) ∧
    (inc_pmm ∈ I) ∧
    IsParetoEfficientIn IncompGame I inc_bad ∧
    IncompGame.u inc_bad 1 < 1 := by
  refine ⟨?_, Set.mem_insert _ _, ⟨Set.mem_insert_of_mem _ rfl, ?_⟩, ?_⟩
  · refine Set.mem_iInter.mpr fun i => ?_
    fin_cases i
    · refine ⟨?_, fun j hj => ?_⟩
      · simp [IncompGame, inc_pmm, inc_zero]
      · fin_cases j
        · exact False.elim (hj rfl)
        · simp [IncompGame, inc_pmm, inc_zero]
    · refine ⟨?_, fun j hj => ?_⟩
      · simp [IncompGame, inc_pmm, inc_zero]
      · fin_cases j
        · simp [IncompGame, inc_pmm, inc_zero]
        · exact False.elim (hj rfl)
  · intro b hb ⟨hge, i, hlt⟩
    rcases hb with rfl | rfl
    · have h0 := hge 0
      simp [IncompGame, inc_pmm, inc_bad] at h0
    · exact paretoImproves_irrefl _ ⟨hge, i, hlt⟩
  · simp [IncompGame, inc_bad]
    norm_num

end AuditProp4DefaultPMP

section AuditProp2N3

/-- A 3-player game where player 0's payoff equals player 1's action (1 if `true`, 0 if `false`). -/
def ThreePlayerPunishGame : BaseGame (Fin 3) where
  Action := fun _ => Bool
  u := fun a _ => if a 1 = true then 1 else 0

/-- Base program game where every player's default program plays `false`, giving payoff `(0, 0, 0)`. -/
def ThreePlayerPG : ProgramGame ThreePlayerPunishGame where
  Prog := fun _ => Unit
  eval := fun _ _ _ => false

/-- Extended 3-player game where player 1's default program `()` plays `true` ONLY when player 0
plays `base ()` AND player 2 plays a renegotiation program; otherwise it plays `false`.
Thus player 1's default program violates `counterpart_default_invariance`. -/
def ThreePlayerERG : ExtendedRenegGame ThreePlayerPunishGame ThreePlayerPG where
  baseEval := fun i _ p_neg =>
    if h1 : i = 1 then
      let p0 := p_neg 0 (by omega)
      let p2 := p_neg 2 (by omega)
      if p0.isReneg = false ∧ p2.isReneg = true then true else false
    else false
  baseEval_base := by
    intro i p_i p_neg
    by_cases h1 : i = 1
    · subst h1; simp [ThreePlayerPG, ExtProg.isReneg]; rfl
    · simp [ThreePlayerPG, h1]; rfl

/-- **Audit Catch #7 (Appendix A `n ≥ 3` Proposition 2 omitted `counterpart_default_invariance`)**:
In `ThreePlayerERG` (`n = 3`), when players 1 and 2 use identity renegotiation programs and
player 0 switches from `base ()` to `reneg id _ ()`, player 0's payoff strictly DROPS from `1`
to `0` — even though `other_invariance` (vacuous since they agree on `id`) and
`default_invariance` (player 0's own `baseEval` is constant `false`) both hold!
Repair: `counterpart_default_invariance` in `NoPunishmentAssump4` (`Core.lean`), which is
automatically discharged for `n = 2` by `counterpart_default_invariance_twoPlayer`. -/
theorem audit_prop2_n3_counterexample :
    let rn : ActionProfile ThreePlayerPunishGame → ActionProfile ThreePlayerPunishGame := id
    let hrn : IsWeakRenegFn ThreePlayerPunishGame rn := isWeakRenegFn_id _
    let p_neg : OtherProfile (ExtProg ThreePlayerPunishGame ThreePlayerPG) 0 :=
      fun _ _ => ExtProg.reneg rn hrn ()
    ThreePlayerERG.toProgramGame.payoff
      (OtherProfile.cons (0 : Fin 3) (ExtProg.reneg rn hrn ()) p_neg) 0 <
    ThreePlayerERG.toProgramGame.payoff
      (OtherProfile.cons (0 : Fin 3) (ExtProg.base ()) p_neg) 0 := by
  intro rn hrn p_neg
  have h1 : (ThreePlayerERG.toProgramGame.outcome
      (OtherProfile.cons (0 : Fin 3) (ExtProg.reneg rn hrn ()) p_neg) 1 : Bool) = false := by
    have hagree : AgreeOnReneg rn p_neg
        (ThreePlayerPG.outcome (fun k => (OtherProfile.cons (0 : Fin 3) (ExtProg.base ()) p_neg k).defaultProg)) := by
      intro j hj
      exact ⟨rn, hrn, (), rfl, rfl⟩
    rw [outcome_reneg_agree ThreePlayerERG hagree]
    rfl
  have h2 : (ThreePlayerERG.toProgramGame.outcome
      (OtherProfile.cons (0 : Fin 3) (ExtProg.base ()) p_neg) 1 : Bool) = true := by
    have hne : (1 : Fin 3) ≠ 0 := by decide
    change (ThreePlayerERG.eval 1 (OtherProfile.cons (0 : Fin 3) (ExtProg.base ()) p_neg 1)
      (Profile.others (OtherProfile.cons (0 : Fin 3) (ExtProg.base ()) p_neg) 1) : Bool) = true
    rw [OtherProfile.cons_ne _ _ _ hne]
    dsimp only [p_neg]
    unfold ExtendedRenegGame.eval
    have hnotall : ¬ AllOthersReneg
        (Profile.others (OtherProfile.cons (0 : Fin 3) (ExtProg.base ()) p_neg) 1) := by
      intro hall
      have h0 := hall 0 (by decide)
      simp [Profile.others, OtherProfile.cons, ExtProg.isReneg] at h0
    split_ifs with h
    · exact False.elim (hnotall h)
    · simp [ThreePlayerERG, Profile.others, OtherProfile.cons, p_neg, ExtProg.isReneg]; rfl
  have h_u_f : ∀ a : ActionProfile ThreePlayerPunishGame,
      (a 1 : Bool) = false → ThreePlayerPunishGame.u a 0 = 0 := by
    intro a ha; unfold ThreePlayerPunishGame; dsimp; rw [ha]; simp
  have h_u_t : ∀ a : ActionProfile ThreePlayerPunishGame,
      (a 1 : Bool) = true → ThreePlayerPunishGame.u a 0 = 1 := by
    intro a ha; unfold ThreePlayerPunishGame; dsimp; rw [ha]; simp
  show ThreePlayerPunishGame.u
      (ThreePlayerERG.toProgramGame.outcome (OtherProfile.cons (0 : Fin 3) (ExtProg.reneg rn hrn ()) p_neg)) 0 <
    ThreePlayerPunishGame.u
      (ThreePlayerERG.toProgramGame.outcome (OtherProfile.cons (0 : Fin 3) (ExtProg.base ()) p_neg)) 0
  rw [h_u_f _ h1, h_u_t _ h2]
  norm_num

end AuditProp2N3

end SafeParetoProgramGames
