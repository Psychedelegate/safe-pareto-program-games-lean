import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Safe Pareto Improvements for Expected Utility Maximizers in Program Games — Core

Formalization of Sections 3.1–3.3 and Appendix A of:
Anthony DiGiovanni, Jesse Clifton, and Nicolas Macé,
*Safe Pareto Improvements for Expected Utility Maximizers in Program Games*,
AAMAS 2025 (arXiv:2403.05103v5).

This module formalizes in the general `n`-player setting:
- Base games, Pareto order (`≽`, `≻`, strict Pareto improvement), and Pareto efficiency.
- Program games and finite-support subjective equilibrium (Definition 1).
- Weak and strict Safe Pareto Improvements (Definition 2).
- Renegotiation functions (Definition 3), Algorithm 1, and Proposition 1 (both weak SPI
  unconditionally and strict SPI under the repaired reachability hypothesis).
- Assumption 4 (certainty that renegotiation will not be punished, Appendix A `n`-player form,
  explicitly surfacing the `n ≥ 3` counterpart default-invariance hypothesis that is automatic
  for `n = 2`) and Proposition 2 (every subjective equilibrium can be lifted to a renegotiation
  subjective equilibrium without reducing any player's expected utility).
-/

namespace SafeParetoProgramGames

open scoped BigOperators

section BaseGame

variable {ι : Type*}

/-- A base game of complete information with player index type `ι`,
action spaces `Action i`, and real-valued utility functions `u`. -/
structure BaseGame (ι : Type*) where
  Action : ι → Type*
  u : (∀ i, Action i) → ι → ℝ

/-- An action profile in the base game `G`. -/
abbrev ActionProfile (G : BaseGame ι) : Type _ := ∀ i, G.Action i

/-- Weak Pareto dominance on payoff vectors: `x ≽ y` iff `x i ≥ y i` for all `i`. -/
def ParetoGe (x y : ι → ℝ) : Prop := ∀ i, y i ≤ x i

/-- Strict componentwise dominance on payoff vectors: `x ≻ y` iff `x i > y i` for all `i`. -/
def ParetoStrictAll (x y : ι → ℝ) : Prop := ∀ i, y i < x i

/-- Strict Pareto improvement: `x ≽ y` and `x i > y i` for at least one player `i`. -/
def ParetoImproves (x y : ι → ℝ) : Prop := ParetoGe x y ∧ ∃ i, y i < x i

theorem paretoGe_refl (x : ι → ℝ) : ParetoGe x x := fun _ => le_rfl

theorem paretoGe_trans {x y z : ι → ℝ} (hxy : ParetoGe x y) (hyz : ParetoGe y z) :
    ParetoGe x z :=
  fun i => le_trans (hyz i) (hxy i)

theorem paretoGe_antisymm {x y : ι → ℝ} (hxy : ParetoGe x y) (hyx : ParetoGe y x) :
    x = y :=
  funext fun i => le_antisymm (hyx i) (hxy i)

theorem paretoStrictAll_imp_paretoGe {x y : ι → ℝ} (h : ParetoStrictAll x y) :
    ParetoGe x y :=
  fun i => le_of_lt (h i)

theorem paretoStrictAll_imp_paretoImproves [Nonempty ι] {x y : ι → ℝ}
    (h : ParetoStrictAll x y) : ParetoImproves x y :=
  ⟨paretoStrictAll_imp_paretoGe h, let ⟨i⟩ := ‹Nonempty ι›; ⟨i, h i⟩⟩

theorem paretoImproves_irrefl (x : ι → ℝ) : ¬ ParetoImproves x x := by
  rintro ⟨_, i, hi⟩
  exact lt_irrefl _ hi

theorem paretoImproves_asymm {x y : ι → ℝ} (h : ParetoImproves x y) :
    ¬ ParetoImproves y x := by
  rintro ⟨hyx, _, _⟩
  rcases h with ⟨hxy, i, hi⟩
  exact not_lt_of_ge (hyx i) hi

theorem paretoImproves_trans {x y z : ι → ℝ}
    (hxy : ParetoImproves x y) (hyz : ParetoImproves y z) :
    ParetoImproves x z :=
  ⟨paretoGe_trans hxy.1 hyz.1, let ⟨i, hi⟩ := hyz.2; ⟨i, lt_of_lt_of_le hi (hxy.1 i)⟩⟩

theorem paretoImproves_trans_ge_left {x y z : ι → ℝ}
    (hxy : ParetoGe x y) (hyz : ParetoImproves y z) :
    ParetoImproves x z :=
  ⟨paretoGe_trans hxy hyz.1, let ⟨i, hi⟩ := hyz.2; ⟨i, lt_of_lt_of_le hi (hxy i)⟩⟩

theorem paretoImproves_trans_ge_right {x y z : ι → ℝ}
    (hxy : ParetoImproves x y) (hyz : ParetoGe y z) :
    ParetoImproves x z :=
  ⟨paretoGe_trans hxy.1 hyz, let ⟨i, hi⟩ := hxy.2; ⟨i, lt_of_le_of_lt (hyz i) hi⟩⟩

/-- Action profile `a` is Pareto-efficient within a subset `S` of action profiles. -/
def IsParetoEfficientIn (G : BaseGame ι) (S : Set (ActionProfile G))
    (a : ActionProfile G) : Prop :=
  a ∈ S ∧ ∀ b ∈ S, ¬ ParetoImproves (G.u b) (G.u a)

/-- Action profile `a` is globally Pareto-efficient in `G`. -/
def IsParetoEfficient (G : BaseGame ι) (a : ActionProfile G) : Prop :=
  ∀ b : ActionProfile G, ¬ ParetoImproves (G.u b) (G.u a)

theorem isParetoEfficient_iff_univ (G : BaseGame ι) (a : ActionProfile G) :
    IsParetoEfficient G a ↔ IsParetoEfficientIn G Set.univ a := by
  simp [IsParetoEfficient, IsParetoEfficientIn]

theorem isParetoEfficientIn_antitone {G : BaseGame ι} {S T : Set (ActionProfile G)}
    {a : ActionProfile G} (hTS : T ⊆ S) (haT : a ∈ T) (hS : IsParetoEfficientIn G S a) :
    IsParetoEfficientIn G T a :=
  ⟨haT, fun b hb => hS.2 b (hTS hb)⟩

theorem paretoEfficient_fixed_payoff_of_ge {G : BaseGame ι} {a b : ActionProfile G}
    (ha : IsParetoEfficient G a) (hge : ParetoGe (G.u b) (G.u a)) :
    G.u b = G.u a := by
  funext i
  by_contra hne
  have hlt : G.u a i < G.u b i := lt_of_le_of_ne (hge i) (Ne.symm hne)
  exact ha b ⟨hge, i, hlt⟩

theorem paretoEfficientIn_fixed_payoff_of_ge {G : BaseGame ι} {S : Set (ActionProfile G)}
    {a b : ActionProfile G} (ha : IsParetoEfficientIn G S a) (hb : b ∈ S)
    (hge : ParetoGe (G.u b) (G.u a)) : G.u b = G.u a := by
  funext i
  by_contra hne
  have hlt : G.u a i < G.u b i := lt_of_le_of_ne (hge i) (Ne.symm hne)
  exact ha.2 b hb ⟨hge, i, hlt⟩

end BaseGame

section ProgramGames

variable {ι : Type*}

/-- Profile of counterparts' elements `p_{-i}`. -/
def OtherProfile (P : ι → Type*) (i : ι) : Type _ :=
  ∀ j, j ≠ i → P j

/-- Restrict a full profile `p` to the counterparts of player `i`. -/
def Profile.others {P : ι → Type*} (p : ∀ j, P j) (i : ι) : OtherProfile P i :=
  fun j _ => p j

/-- Combine player `i`'s element `x` with counterparts' profile `p_neg`. -/
def OtherProfile.cons [DecidableEq ι] {P : ι → Type*} (i : ι) (x : P i)
    (p_neg : OtherProfile P i) : ∀ j, P j :=
  fun j => if h : j = i then h ▸ x else p_neg j h

@[simp]
theorem OtherProfile.cons_self [DecidableEq ι] {P : ι → Type*} (i : ι) (x : P i)
    (p_neg : OtherProfile P i) :
    OtherProfile.cons i x p_neg i = x := by
  simp [OtherProfile.cons]

@[simp]
theorem OtherProfile.cons_ne [DecidableEq ι] {P : ι → Type*} (i : ι) (x : P i)
    (p_neg : OtherProfile P i) {j : ι} (h : j ≠ i) :
    OtherProfile.cons i x p_neg j = p_neg j h := by
  simp [OtherProfile.cons, h]

@[simp]
theorem Profile.others_cons [DecidableEq ι] {P : ι → Type*} (i : ι) (x : P i)
    (p_neg : OtherProfile P i) :
    Profile.others (OtherProfile.cons i x p_neg) i = p_neg := by
  funext j h
  simp [Profile.others, OtherProfile.cons, h]

@[simp]
theorem OtherProfile.cons_others [DecidableEq ι] {P : ι → Type*}
    (p : ∀ j, P j) (i : ι) :
    OtherProfile.cons i (p i) (Profile.others p i) = p := by
  funext j
  by_cases h : j = i
  · subst h; simp [OtherProfile.cons]
  · simp [OtherProfile.cons, Profile.others, h]

/-- A program game `G(P)` over base game `G`: each player `i` submits a halting program
`p_i : Prog i` which evaluates against counterparts' programs `p_{-i}` to an action in `G.Action i`. -/
structure ProgramGame (G : BaseGame ι) where
  Prog : ι → Type*
  eval : ∀ i, Prog i → OtherProfile Prog i → G.Action i

/-- Induced action profile `a(p)` in the base game `G`. -/
def ProgramGame.outcome {G : BaseGame ι} (PG : ProgramGame G)
    (p : ∀ i, PG.Prog i) : ActionProfile G :=
  fun i => PG.eval i (p i) (Profile.others p i)

/-- Induced payoff `U_i(p) = u_i(a(p))` in the program game `G(P)`. -/
def ProgramGame.payoff {G : BaseGame ι} (PG : ProgramGame G)
    (p : ∀ i, PG.Prog i) (i : ι) : ℝ :=
  G.u (PG.outcome p) i

/-- A finite-support probability distribution (belief) over a type `α`. -/
structure Belief (α : Type*) where
  support : Finset α
  weight : α → ℝ
  weight_pos : ∀ x ∈ support, 0 < weight x
  sum_eq_one : ∑ x ∈ support, weight x = 1

/-- Expected value of `f` under belief `β`. -/
def Belief.expect {α : Type*} (β : Belief α) (f : α → ℝ) : ℝ :=
  ∑ x ∈ β.support, β.weight x * f x

theorem Belief.support_nonempty {α : Type*} (β : Belief α) : β.support.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h0 : ∑ x ∈ β.support, β.weight x = 0 := by simp [h]
  linarith [β.sum_eq_one]

theorem Belief.expect_const {α : Type*} (β : Belief α) (c : ℝ) :
    β.expect (fun _ => c) = c := by
  unfold Belief.expect
  rw [← Finset.sum_mul, β.sum_eq_one, one_mul]

theorem Belief.expect_congr {α : Type*} (β : Belief α) {f g : α → ℝ}
    (h : ∀ x ∈ β.support, f x = g x) : β.expect f = β.expect g := by
  unfold Belief.expect
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [h x hx]

theorem Belief.expect_mono {α : Type*} (β : Belief α) {f g : α → ℝ}
    (h : ∀ x ∈ β.support, f x ≤ g x) : β.expect f ≤ β.expect g := by
  unfold Belief.expect
  refine Finset.sum_le_sum fun x hx => ?_
  exact mul_le_mul_of_nonneg_left (h x hx) (le_of_lt (β.weight_pos x hx))

theorem Belief.expect_strict_mono_of_exists {α : Type*} (β : Belief α) {f g : α → ℝ}
    (hle : ∀ x ∈ β.support, f x ≤ g x) (hlt : ∃ x ∈ β.support, f x < g x) :
    β.expect f < β.expect g := by
  unfold Belief.expect
  refine Finset.sum_lt_sum (fun x hx => mul_le_mul_of_nonneg_left (hle x hx)
    (le_of_lt (β.weight_pos x hx))) ?_
  rcases hlt with ⟨x, hx, hfx⟩
  exact ⟨x, hx, mul_lt_mul_of_pos_left hfx (β.weight_pos x hx)⟩

/-- Point-mass belief placing probability 1 on a single element `x`. -/
def Belief.pointMass {α : Type*} (x : α) : Belief α where
  support := {x}
  weight := fun _ => 1
  weight_pos := fun _ _ => zero_lt_one
  sum_eq_one := by simp

@[simp]
theorem Belief.expect_pointMass {α : Type*} (x : α) (f : α → ℝ) :
    (Belief.pointMass x).expect f = f x := by
  simp [Belief.expect, Belief.pointMass]

/-- Player `i`'s program `p_i` is a best response to belief `β` in `PG`. -/
def IsBestResponse [DecidableEq ι] {G : BaseGame ι} (PG : ProgramGame G) (i : ι)
    (β : Belief (OtherProfile PG.Prog i)) (p_i : PG.Prog i) : Prop :=
  ∀ q_i : PG.Prog i,
    β.expect (fun p_neg => PG.payoff (OtherProfile.cons i q_i p_neg) i) ≤
    β.expect (fun p_neg => PG.payoff (OtherProfile.cons i p_i p_neg) i)

/-- **Definition 1 (Subjective Equilibrium)**: `(p, β)` is a subjective equilibrium of `PG`
iff every player `i`'s program `p i` maximizes expected utility under `β i`. -/
def IsSubjectiveEq [DecidableEq ι] {G : BaseGame ι} (PG : ProgramGame G)
    (p : ∀ i, PG.Prog i) (β : ∀ i, Belief (OtherProfile PG.Prog i)) : Prop :=
  ∀ i, IsBestResponse PG i (β i) (p i)

/-- Pure Nash equilibrium in a program game. -/
def IsNashEq [DecidableEq ι] {G : BaseGame ι} (PG : ProgramGame G)
    (p : ∀ i, PG.Prog i) : Prop :=
  ∀ i (q_i : PG.Prog i),
    PG.payoff (OtherProfile.cons i q_i (Profile.others p i)) i ≤ PG.payoff p i

theorem isNashEq_imp_isSubjectiveEq_pointMass [DecidableEq ι] {G : BaseGame ι}
    (PG : ProgramGame G) {p : ∀ i, PG.Prog i} (h : IsNashEq PG p) :
    IsSubjectiveEq PG p (fun i => Belief.pointMass (Profile.others p i)) := by
  intro i q_i
  simp only [Belief.expect_pointMass, OtherProfile.cons_others]
  exact h i q_i

theorem isBestResponse_of_pointwise_ge [DecidableEq ι] {G : BaseGame ι}
    {PG : ProgramGame G} {i : ι} {β : Belief (OtherProfile PG.Prog i)}
    {p_i q_i : PG.Prog i} (hp : IsBestResponse PG i β p_i)
    (hge : ∀ p_neg ∈ β.support,
      PG.payoff (OtherProfile.cons i p_i p_neg) i ≤
      PG.payoff (OtherProfile.cons i q_i p_neg) i) :
    IsBestResponse PG i β q_i := by
  intro r_i
  exact le_trans (hp r_i) (β.expect_mono hge)

theorem pointwise_eq_of_bestResponse_and_pointwise_ge [DecidableEq ι] {G : BaseGame ι}
    {PG : ProgramGame G} {i : ι} {β : Belief (OtherProfile PG.Prog i)}
    {p_i q_i : PG.Prog i} (hp : IsBestResponse PG i β p_i)
    (hge : ∀ p_neg ∈ β.support,
      PG.payoff (OtherProfile.cons i p_i p_neg) i ≤
      PG.payoff (OtherProfile.cons i q_i p_neg) i) :
    ∀ p_neg ∈ β.support,
      PG.payoff (OtherProfile.cons i q_i p_neg) i =
      PG.payoff (OtherProfile.cons i p_i p_neg) i := by
  intro p_neg hp_neg
  by_contra hne
  have hlt : PG.payoff (OtherProfile.cons i p_i p_neg) i <
      PG.payoff (OtherProfile.cons i q_i p_neg) i :=
    lt_of_le_of_ne (hge p_neg hp_neg) (Ne.symm hne)
  have hexp := β.expect_strict_mono_of_exists hge ⟨p_neg, hp_neg, hlt⟩
  exact not_lt_of_ge (hp q_i) hexp

theorem isSubjectiveEq_of_pointwise_ge [DecidableEq ι] {G : BaseGame ι}
    {PG : ProgramGame G} {p q : ∀ i, PG.Prog i}
    {β : ∀ i, Belief (OtherProfile PG.Prog i)}
    (hp : IsSubjectiveEq PG p β)
    (hge : ∀ i, ∀ p_neg ∈ (β i).support,
      PG.payoff (OtherProfile.cons i (p i) p_neg) i ≤
      PG.payoff (OtherProfile.cons i (q i) p_neg) i) :
    IsSubjectiveEq PG q β :=
  fun i => isBestResponse_of_pointwise_ge (hp i) (hge i)

end ProgramGames

section SPIAndRenegotiation

variable {ι : Type*}

/-- Weak Safe Pareto Improvement: every player is weakly better off for every program profile. -/
def IsWeakSPI {G : BaseGame ι} (PG PG' : ProgramGame G)
    (f : ∀ i, PG.Prog i → PG'.Prog i) : Prop :=
  ∀ p : ∀ i, PG.Prog i, ParetoGe (PG'.payoff (fun i => f i (p i))) (PG.payoff p)

/-- **Definition 2 (Safe Pareto Improvement, SPI)**:
a weak SPI that strictly improves some player's payoff on at least one program profile. -/
def IsSPI {G : BaseGame ι} (PG PG' : ProgramGame G)
    (f : ∀ i, PG.Prog i → PG'.Prog i) : Prop :=
  IsWeakSPI PG PG' f ∧ ∃ (p : ∀ i, PG.Prog i) (i' : ι),
    PG.payoff p i' < PG'.payoff (fun i => f i (p i)) i'

theorem isSPI_imp_isWeakSPI {G : BaseGame ι} {PG PG' : ProgramGame G}
    {f : ∀ i, PG.Prog i → PG'.Prog i} (h : IsSPI PG PG' f) :
    IsWeakSPI PG PG' f :=
  h.1

theorem isWeakSPI_id {G : BaseGame ι} (PG : ProgramGame G) :
    IsWeakSPI PG PG (fun _ p => p) :=
  fun p => paretoGe_refl (PG.payoff p)

theorem isWeakSPI_comp {G : BaseGame ι} {PG₁ PG₂ PG₃ : ProgramGame G}
    {f : ∀ i, PG₁.Prog i → PG₂.Prog i} {g : ∀ i, PG₂.Prog i → PG₃.Prog i}
    (hf : IsWeakSPI PG₁ PG₂ f) (hg : IsWeakSPI PG₂ PG₃ g) :
    IsWeakSPI PG₁ PG₃ (fun i p => g i (f i p)) :=
  fun p => paretoGe_trans (hg (fun i => f i (p i))) (hf p)

theorem isSPI_comp_left {G : BaseGame ι} {PG₁ PG₂ PG₃ : ProgramGame G}
    {f : ∀ i, PG₁.Prog i → PG₂.Prog i} {g : ∀ i, PG₂.Prog i → PG₃.Prog i}
    (hf : IsSPI PG₁ PG₂ f) (hg : IsWeakSPI PG₂ PG₃ g) :
    IsSPI PG₁ PG₃ (fun i p => g i (f i p)) := by
  refine ⟨isWeakSPI_comp hf.1 hg, ?_⟩
  rcases hf.2 with ⟨p, i', hlt⟩
  exact ⟨p, i', lt_of_lt_of_le hlt (hg (fun i => f i (p i)) i')⟩

/-- A weak renegotiation function maps every action profile to a weak Pareto improvement. -/
def IsWeakRenegFn (G : BaseGame ι) (rn : ActionProfile G → ActionProfile G) : Prop :=
  ∀ a : ActionProfile G, ParetoGe (G.u (rn a)) (G.u a)

/-- **Definition 3 (Renegotiation Function)**: a weak renegotiation function that
strictly Pareto-improves at least one action profile. -/
def IsRenegFn (G : BaseGame ι) (rn : ActionProfile G → ActionProfile G) : Prop :=
  IsWeakRenegFn G rn ∧ ∃ (a : ActionProfile G) (i' : ι), G.u a i' < G.u (rn a) i'

theorem isRenegFn_imp_weak {G : BaseGame ι} {rn : ActionProfile G → ActionProfile G}
    (h : IsRenegFn G rn) : IsWeakRenegFn G rn :=
  h.1

theorem isWeakRenegFn_id (G : BaseGame ι) : IsWeakRenegFn G id :=
  fun a => paretoGe_refl (G.u a)

theorem isWeakRenegFn_comp {G : BaseGame ι} {rn₁ rn₂ : ActionProfile G → ActionProfile G}
    (h₁ : IsWeakRenegFn G rn₁) (h₂ : IsWeakRenegFn G rn₂) :
    IsWeakRenegFn G (rn₂ ∘ rn₁) :=
  fun a => paretoGe_trans (h₂ (rn₁ a)) (h₁ a)

theorem weakRenegFn_preserves_payoff_of_paretoEfficient {G : BaseGame ι}
    {rn : ActionProfile G → ActionProfile G} (hrn : IsWeakRenegFn G rn)
    {a : ActionProfile G} (ha : IsParetoEfficient G a) :
    G.u (rn a) = G.u a :=
  paretoEfficient_fixed_payoff_of_ge ha (hrn a)

/-- The extended program space `P_i ∪ P_i^rn` for player `i`: either a default (base)
program in `PG.Prog i`, or a renegotiation program (Algorithm 1) wrapping a default program
and a weak renegotiation function. -/
inductive ExtProg (G : BaseGame ι) (PG : ProgramGame G) (i : ι)
  | base (p : PG.Prog i)
  | reneg (rn : ActionProfile G → ActionProfile G) (hrn : IsWeakRenegFn G rn) (defProg : PG.Prog i)

/-- Whether an extended program is a renegotiation program (`p_i ∈ P_i^rn`). -/
def ExtProg.isReneg {G : BaseGame ι} {PG : ProgramGame G} {i : ι} :
    ExtProg G PG i → Bool
  | .base _ => false
  | .reneg _ _ _ => true

/-- Extract the underlying default program `p_i^def ∈ P_i`. -/
def ExtProg.defaultProg {G : BaseGame ι} {PG : ProgramGame G} {i : ι} :
    ExtProg G PG i → PG.Prog i
  | .base p => p
  | .reneg _ _ d => d

/-- Predicate: all counterparts in `p_neg` are renegotiation programs. -/
def AllOthersReneg {G : BaseGame ι} {PG : ProgramGame G} {i : ι}
    (p_neg : OtherProfile (ExtProg G PG) i) : Prop :=
  ∀ j (h : j ≠ i), (p_neg j h).isReneg = true

/-- Predicate: all counterparts are renegotiation programs whose renegotiation functions
agree with `rn_i` at the default outcome `a_hat`. -/
def AgreeOnReneg {G : BaseGame ι} {PG : ProgramGame G} {i : ι}
    (rn_i : ActionProfile G → ActionProfile G)
    (p_neg : OtherProfile (ExtProg G PG) i) (a_hat : ActionProfile G) : Prop :=
  ∀ j (h : j ≠ i), ∃ rn_j hrn_j def_j,
    p_neg j h = ExtProg.reneg rn_j hrn_j def_j ∧ rn_j a_hat = rn_i a_hat

theorem agreeOnReneg_imp_allOthersReneg {G : BaseGame ι} {PG : ProgramGame G} {i : ι}
    {rn_i : ActionProfile G → ActionProfile G} {p_neg : OtherProfile (ExtProg G PG) i}
    {a_hat : ActionProfile G} (h : AgreeOnReneg rn_i p_neg a_hat) :
    AllOthersReneg p_neg := by
  intro j hj
  rcases h j hj with ⟨rn_j, hrn_j, def_j, heq, _⟩
  simp [heq, ExtProg.isReneg]

/-- An extended program game `G(P ∪ P^rn)` specifying how base programs respond to
arbitrary extended counterpart profiles, while renegotiation programs execute Algorithm 1. -/
structure ExtendedRenegGame (G : BaseGame ι) (PG : ProgramGame G) where
  baseEval : ∀ i, PG.Prog i → OtherProfile (ExtProg G PG) i → G.Action i
  baseEval_base : ∀ i (p_i : PG.Prog i) (p_neg : OtherProfile PG.Prog i),
    baseEval i p_i (fun j h => ExtProg.base (p_neg j h)) = PG.eval i p_i p_neg

/-- Evaluation of Algorithm 1 in the extended program game `G(P ∪ P^rn)`. -/
noncomputable def ExtendedRenegGame.eval [DecidableEq ι] {G : BaseGame ι} {PG : ProgramGame G}
    (ERG : ExtendedRenegGame G PG) (i : ι) (p_i : ExtProg G PG i)
    (p_neg : OtherProfile (ExtProg G PG) i) : G.Action i :=
  match p_i with
  | .base d => ERG.baseEval i d p_neg
  | .reneg rn_i _ d =>
      let p_def : ∀ j, PG.Prog j :=
        fun j => (OtherProfile.cons i (ExtProg.base d) p_neg j).defaultProg
      let a_hat := PG.outcome p_def
      letI := Classical.propDecidable
      if AllOthersReneg p_neg then
        if AgreeOnReneg rn_i p_neg a_hat then
          rn_i a_hat i
        else
          a_hat i
      else
        ERG.baseEval i d p_neg

/-- The induced `ProgramGame` on `ExtProg G PG`. -/
noncomputable def ExtendedRenegGame.toProgramGame [DecidableEq ι] {G : BaseGame ι}
    {PG : ProgramGame G} (ERG : ExtendedRenegGame G PG) : ProgramGame G where
  Prog := ExtProg G PG
  eval := ERG.eval

/-- The Algorithm 1 transformation `f_i(p_i) = reneg rn hrn p_i`. -/
def renegTransform {G : BaseGame ι} {PG : ProgramGame G}
    (rn : ActionProfile G → ActionProfile G) (hrn : IsWeakRenegFn G rn) :
    ∀ i, PG.Prog i → ExtProg G PG i :=
  fun _ p_i => ExtProg.reneg rn hrn p_i

/-- When all players apply `renegTransform rn hrn`, the induced outcome is `rn (PG.outcome p)`. -/
theorem renegTransform_outcome [DecidableEq ι] {G : BaseGame ι} {PG : ProgramGame G}
    (ERG : ExtendedRenegGame G PG) (rn : ActionProfile G → ActionProfile G)
    (hrn : IsWeakRenegFn G rn) (p : ∀ i, PG.Prog i) :
    ERG.toProgramGame.outcome (fun i => renegTransform rn hrn i (p i)) = rn (PG.outcome p) := by
  funext i
  change ERG.eval i (ExtProg.reneg rn hrn (p i))
    (Profile.others (fun j => ExtProg.reneg rn hrn (p j)) i) = rn (PG.outcome p) i
  unfold ExtendedRenegGame.eval
  have hall : AllOthersReneg (Profile.others (fun j => ExtProg.reneg rn hrn (p j)) i) := by
    intro j hj
    simp [Profile.others, ExtProg.isReneg]
  have hpdef : (fun j => (OtherProfile.cons i (ExtProg.base (p i))
      (Profile.others (fun k => ExtProg.reneg rn hrn (p k)) i) j).defaultProg) = p := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [OtherProfile.cons, ExtProg.defaultProg]
    · simp [OtherProfile.cons, Profile.others, ExtProg.defaultProg, hj]
  have hagree : AgreeOnReneg rn (Profile.others (fun j => ExtProg.reneg rn hrn (p j)) i)
      (PG.outcome p) := by
    intro j hj
    exact ⟨rn, hrn, p j, by simp [Profile.others], rfl⟩
  simp only [hall, ↓reduceIte]
  split_ifs with h
  · rw [hpdef]
  · exfalso; exact h (hpdef.symm ▸ hagree)

/-- **Proposition 1 (Weak SPI, unconditional)**: For any weak renegotiation function `rn`,
the Algorithm 1 transformation is a weak SPI. -/
theorem proposition1_weakSPI [DecidableEq ι] {G : BaseGame ι} {PG : ProgramGame G}
    (ERG : ExtendedRenegGame G PG) (rn : ActionProfile G → ActionProfile G)
    (hrn : IsWeakRenegFn G rn) :
    IsWeakSPI PG ERG.toProgramGame (renegTransform rn hrn) := by
  intro p
  show ParetoGe (G.u (ERG.toProgramGame.outcome (fun i => renegTransform rn hrn i (p i))))
    (G.u (PG.outcome p))
  rw [renegTransform_outcome]
  exact hrn (PG.outcome p)

/-- **Proposition 1 (Repaired Strict SPI)**: The Algorithm 1 transformation is a strict SPI
(Definition 2) whenever `rn` strictly Pareto-improves the outcome of at least one default
program profile `p ∈ P`. (Without this reachability hypothesis, strict SPI can fail even
when `rn` is a strict renegotiation function.) -/
theorem proposition1_strictSPI [DecidableEq ι] {G : BaseGame ι} {PG : ProgramGame G}
    (ERG : ExtendedRenegGame G PG) (rn : ActionProfile G → ActionProfile G)
    (hrn : IsWeakRenegFn G rn)
    (hreach : ∃ (p : ∀ i, PG.Prog i) (i' : ι),
      PG.payoff p i' < G.u (rn (PG.outcome p)) i') :
    IsSPI PG ERG.toProgramGame (renegTransform rn hrn) := by
  refine ⟨proposition1_weakSPI ERG rn hrn, ?_⟩
  rcases hreach with ⟨p, i', hlt⟩
  refine ⟨p, i', ?_⟩
  show PG.payoff p i' < G.u (ERG.toProgramGame.outcome (fun i => renegTransform rn hrn i (p i))) i'
  rw [renegTransform_outcome]
  exact hlt

/-- **Assumption 4 (Appendix A, `n`-player certainty that renegotiation won't be punished)**:
For any player `i`, any renegotiation program `p_i = reneg rn hrn d`, and any `p_neg` in the
support of `β i`:
(1) `other_invariance`: if `(p_i, p_neg)` does not renegotiate, every counterpart `j ≠ i` plays
    the same action against `p_i` as against `base d`.
(2) `default_invariance`: if `base d` is a best response to `β i` and all counterparts in
    `p_neg` are renegotiation programs, then `d` responds identically to `p_neg` as to `p_neg^def`.
(3) `counterpart_default_invariance`: when all counterparts in `p_neg` are renegotiation programs,
    each counterpart `j ≠ i`'s default program responds identically to `(base d, p_{-ij})` as to
    `(d, p_{-ij}^def)`. Note: for `n = 2` (`Fin 2`), this condition holds automatically from
    `baseEval_base` (see `counterpart_default_invariance_twoPlayer`), whereas for `n ≥ 3` it is
    an omitted hypothesis in Appendix A's proof of Proposition 2. -/
structure NoPunishmentAssump4 [DecidableEq ι] {G : BaseGame ι} {PG : ProgramGame G}
    (ERG : ExtendedRenegGame G PG)
    (β : ∀ i, Belief (OtherProfile (ExtProg G PG) i)) : Prop where
  other_invariance :
    ∀ (i : ι) (rn : ActionProfile G → ActionProfile G) (hrn : IsWeakRenegFn G rn)
      (d : PG.Prog i) (p_neg : OtherProfile (ExtProg G PG) i),
      p_neg ∈ (β i).support →
      ¬ AgreeOnReneg rn p_neg
          (PG.outcome (fun j => (OtherProfile.cons i (ExtProg.base d) p_neg j).defaultProg)) →
      ∀ (j : ι) (hj : j ≠ i),
        ERG.eval j (p_neg j hj)
          (Profile.others (OtherProfile.cons i (ExtProg.reneg rn hrn d) p_neg) j) =
        ERG.eval j (p_neg j hj)
          (Profile.others (OtherProfile.cons i (ExtProg.base d) p_neg) j)
  default_invariance :
    ∀ (i : ι) (d : PG.Prog i) (p_neg : OtherProfile (ExtProg G PG) i),
      p_neg ∈ (β i).support →
      IsBestResponse ERG.toProgramGame i (β i) (ExtProg.base d) →
      AllOthersReneg p_neg →
      ERG.baseEval i d p_neg =
        PG.eval i d (fun j hj => (p_neg j hj).defaultProg)
  counterpart_default_invariance :
    ∀ (i : ι) (d : PG.Prog i) (p_neg : OtherProfile (ExtProg G PG) i),
      p_neg ∈ (β i).support →
      AllOthersReneg p_neg →
      ∀ (j : ι) (hj : j ≠ i),
        ERG.baseEval j (p_neg j hj).defaultProg
          (Profile.others (OtherProfile.cons i (ExtProg.base d) p_neg) j) =
        PG.eval j (p_neg j hj).defaultProg
          (Profile.others (fun k => (OtherProfile.cons i (ExtProg.base d) p_neg k).defaultProg) j)

/-- In any 2-player game (`ι = Fin 2`), `counterpart_default_invariance` holds automatically
without any extra assumption, because the only counterpart of `j ≠ i` is `i`, who plays `base d`. -/
theorem counterpart_default_invariance_twoPlayer {G : BaseGame (Fin 2)} {PG : ProgramGame G}
    (ERG : ExtendedRenegGame G PG) (i : Fin 2) (d : PG.Prog i)
    (p_neg : OtherProfile (ExtProg G PG) i) (j : Fin 2) (hj : j ≠ i) :
    ERG.baseEval j (p_neg j hj).defaultProg
      (Profile.others (OtherProfile.cons i (ExtProg.base d) p_neg) j) =
    PG.eval j (p_neg j hj).defaultProg
      (Profile.others (fun k => (OtherProfile.cons i (ExtProg.base d) p_neg k).defaultProg) j) := by
  have heq : Profile.others (OtherProfile.cons i (ExtProg.base d) p_neg) j =
      fun k hk => ExtProg.base
        (Profile.others (fun m => (OtherProfile.cons i (ExtProg.base d) p_neg m).defaultProg) j k hk) := by
    funext k hk
    have hki : k = i := by omega
    subst hki
    simp [Profile.others, OtherProfile.cons, ExtProg.defaultProg]
  rw [heq, ERG.baseEval_base]

/-- Helper: when all players are renegotiation programs and agree at `a_hat`,
every player `j` plays `rn_i a_hat j`. -/
theorem outcome_reneg_agree [DecidableEq ι] {G : BaseGame ι} {PG : ProgramGame G}
    (ERG : ExtendedRenegGame G PG) {i : ι}
    {rn_i : ActionProfile G → ActionProfile G} {hrn_i : IsWeakRenegFn G rn_i}
    {d : PG.Prog i} {p_neg : OtherProfile (ExtProg G PG) i}
    (hagree : AgreeOnReneg rn_i p_neg
      (PG.outcome (fun k => (OtherProfile.cons i (ExtProg.base d) p_neg k).defaultProg))) :
    ERG.toProgramGame.outcome (OtherProfile.cons i (ExtProg.reneg rn_i hrn_i d) p_neg) =
      rn_i (PG.outcome (fun k => (OtherProfile.cons i (ExtProg.base d) p_neg k).defaultProg)) := by
  let p_full := OtherProfile.cons i (ExtProg.reneg rn_i hrn_i d) p_neg
  let p_def : ∀ k, PG.Prog k :=
    fun k => (OtherProfile.cons i (ExtProg.base d) p_neg k).defaultProg
  have hpdef_eq : ∀ j,
      (fun k => (OtherProfile.cons j (ExtProg.base (p_full j).defaultProg)
        (Profile.others p_full j) k).defaultProg) = p_def := by
    intro j; funext k
    by_cases hkj : k = j
    · subst hkj
      by_cases hki : k = i
      · subst hki; simp [p_full, p_def, OtherProfile.cons, ExtProg.defaultProg]
      · simp [p_full, p_def, OtherProfile.cons, ExtProg.defaultProg, hki]
    · by_cases hki : k = i
      · subst hki; simp [p_full, p_def, Profile.others, OtherProfile.cons, ExtProg.defaultProg, hkj]
      · simp [p_full, p_def, Profile.others, OtherProfile.cons, ExtProg.defaultProg, hkj, hki]
  funext j
  change ERG.eval j (p_full j) (Profile.others p_full j) = rn_i (PG.outcome p_def) j
  by_cases hji : j = i
  · subst hji
    have hall : AllOthersReneg p_neg := agreeOnReneg_imp_allOthersReneg hagree
    simp only [p_full, OtherProfile.cons_self, Profile.others_cons]
    unfold ExtendedRenegGame.eval
    simp only [hall, ↓reduceIte, hagree]; rfl
  · rcases hagree j hji with ⟨rn_j, hrn_j, def_j, hpj, hrnj⟩
    have hjfull : p_full j = ExtProg.reneg rn_j hrn_j def_j := by
      simp [p_full, hji, hpj]
    have hall_j : AllOthersReneg (Profile.others p_full j) := by
      intro k hkj
      by_cases hki : k = i
      · subst hki; simp [Profile.others, p_full, ExtProg.isReneg]
      · rcases hagree k hki with ⟨rn_k, hrn_k, def_k, hpk, _⟩
        simp [Profile.others, p_full, hki, hpk, ExtProg.isReneg]
    have hagree_j : AgreeOnReneg rn_j (Profile.others p_full j) (PG.outcome p_def) := by
      intro k hkj
      by_cases hki : k = i
      · subst hki
        refine ⟨rn_i, hrn_i, d, ?_, hrnj.symm⟩
        simp [Profile.others, p_full]
      · rcases hagree k hki with ⟨rn_k, hrn_k, def_k, hpk, hrnk⟩
        refine ⟨rn_k, hrn_k, def_k, ?_, hrnk.trans hrnj.symm⟩
        simp [Profile.others, p_full, hki, hpk]
    rw [hjfull]
    unfold ExtendedRenegGame.eval
    have hdef_j : (fun k => (OtherProfile.cons j (ExtProg.base def_j)
        (Profile.others p_full j) k).defaultProg) = p_def := by
      have h := hpdef_eq j
      rw [hjfull] at h
      simpa [ExtProg.defaultProg] using h
    simp only [hall_j, ↓reduceIte]
    split_ifs with h
    · rw [hdef_j]; exact congrFun hrnj j
    · exfalso; exact h (hdef_j.symm ▸ hagree_j)

/-- Helper: when `base d` plays against all-renegotiation counterparts `p_neg` under Assumption 4,
the induced outcome equals the default outcome `PG.outcome p_def`. -/
theorem outcome_base_against_allReneg [DecidableEq ι] {G : BaseGame ι} {PG : ProgramGame G}
    (ERG : ExtendedRenegGame G PG)
    {β : ∀ i, Belief (OtherProfile (ExtProg G PG) i)}
    (hA4 : NoPunishmentAssump4 ERG β)
    {i : ι} {d : PG.Prog i} {p_neg : OtherProfile (ExtProg G PG) i}
    (hp_neg : p_neg ∈ (β i).support)
    (hbr : IsBestResponse ERG.toProgramGame i (β i) (ExtProg.base d))
    (hall : AllOthersReneg p_neg) :
    ERG.toProgramGame.outcome (OtherProfile.cons i (ExtProg.base d) p_neg) =
      PG.outcome (fun k => (OtherProfile.cons i (ExtProg.base d) p_neg k).defaultProg) := by
  let p_def : ∀ k, PG.Prog k :=
    fun k => (OtherProfile.cons i (ExtProg.base d) p_neg k).defaultProg
  funext j
  by_cases hji : j = i
  · subst hji
    simp only [ProgramGame.outcome, ExtendedRenegGame.toProgramGame, OtherProfile.cons_self,
      Profile.others_cons, ExtendedRenegGame.eval]
    have h1 := hA4.default_invariance j d p_neg hp_neg hbr hall
    have hpdef_oth : Profile.others (fun k => (OtherProfile.cons j (ExtProg.base d) p_neg k).defaultProg) j =
        fun k hk => (p_neg k hk).defaultProg := by
      funext k hk
      simp [Profile.others, OtherProfile.cons, hk]
    rw [hpdef_oth]
    exact h1
  · simp only [ProgramGame.outcome, ExtendedRenegGame.toProgramGame, OtherProfile.cons_ne _ _ _ hji]
    have hjr : (p_neg j hji).isReneg = true := hall j hji
    cases hpj : p_neg j hji with
    | base b => simp [hpj, ExtProg.isReneg] at hjr
    | reneg rn_j hrn_j def_j =>
      have hnotall : ¬ AllOthersReneg (Profile.others (OtherProfile.cons i (ExtProg.base d) p_neg) j) := by
        intro h
        have hi := h i (Ne.symm hji)
        simp [Profile.others, OtherProfile.cons, ExtProg.isReneg] at hi
      unfold ExtendedRenegGame.eval
      simp only [hnotall, ↓reduceIte]
      have hcdi := hA4.counterpart_default_invariance i d p_neg hp_neg hall j hji
      rw [hpj, ExtProg.defaultProg] at hcdi
      simpa [ExtProg.defaultProg] using hcdi

/-- Core Lemma for Proposition 2: under Assumption 4, wrapping a best-response base program `d`
into `reneg rn hrn d` is pointwise weakly better for player `i` against every `p_neg` in the
support of `β i`. -/
theorem reneg_pointwise_ge_base [DecidableEq ι] {G : BaseGame ι} {PG : ProgramGame G}
    (ERG : ExtendedRenegGame G PG)
    {β : ∀ i, Belief (OtherProfile (ExtProg G PG) i)}
    (hA4 : NoPunishmentAssump4 ERG β)
    (i : ι) (rn : ActionProfile G → ActionProfile G) (hrn : IsWeakRenegFn G rn)
    (d : PG.Prog i) (hbr : IsBestResponse ERG.toProgramGame i (β i) (ExtProg.base d))
    (p_neg : OtherProfile (ExtProg G PG) i) (hp_neg : p_neg ∈ (β i).support) :
    ERG.toProgramGame.payoff (OtherProfile.cons i (ExtProg.base d) p_neg) i ≤
    ERG.toProgramGame.payoff (OtherProfile.cons i (ExtProg.reneg rn hrn d) p_neg) i := by
  let p_def : ∀ k, PG.Prog k :=
    fun k => (OtherProfile.cons i (ExtProg.base d) p_neg k).defaultProg
  by_cases hall : AllOthersReneg p_neg
  · by_cases hagree : AgreeOnReneg rn p_neg (PG.outcome p_def)
    · -- Case 1: All counterparts are renegotiation programs and agree on rn(a_hat).
      have hbase_out := outcome_base_against_allReneg ERG hA4 hp_neg hbr hall
      have hreneg_out := outcome_reneg_agree ERG (hrn_i := hrn) (d := d) hagree
      show G.u (ERG.toProgramGame.outcome (OtherProfile.cons i (ExtProg.base d) p_neg)) i ≤
        G.u (ERG.toProgramGame.outcome (OtherProfile.cons i (ExtProg.reneg rn hrn d) p_neg)) i
      rw [hbase_out, hreneg_out]
      exact hrn (PG.outcome p_def) i
    · -- Case 2: All counterparts are renegotiation programs, but they do not agree at a_hat.
      have hbase_out := outcome_base_against_allReneg ERG hA4 hp_neg hbr hall
      have hreneg_eq :
          ERG.toProgramGame.outcome (OtherProfile.cons i (ExtProg.reneg rn hrn d) p_neg) =
          ERG.toProgramGame.outcome (OtherProfile.cons i (ExtProg.base d) p_neg) := by
        funext j
        by_cases hji : j = i
        · subst hji
          rw [hbase_out]
          simp only [ProgramGame.outcome, ExtendedRenegGame.toProgramGame, OtherProfile.cons_self,
            Profile.others_cons]
          unfold ExtendedRenegGame.eval
          simp only [hall, ↓reduceIte]
          split_ifs with h
          · exact absurd h hagree
          · simp [ProgramGame.outcome, OtherProfile.cons_self]
        · simp only [ProgramGame.outcome, ExtendedRenegGame.toProgramGame,
            OtherProfile.cons_ne _ _ _ hji]
          exact hA4.other_invariance i rn hrn d p_neg hp_neg hagree j hji
      show G.u (ERG.toProgramGame.outcome (OtherProfile.cons i (ExtProg.base d) p_neg)) i ≤
        G.u (ERG.toProgramGame.outcome (OtherProfile.cons i (ExtProg.reneg rn hrn d) p_neg)) i
      rw [hreneg_eq]
  · -- Case 3: Some counterpart is not a renegotiation program.
    have hnotagree : ¬ AgreeOnReneg rn p_neg (PG.outcome p_def) :=
      fun h => hall (agreeOnReneg_imp_allOthersReneg h)
    have hreneg_eq :
        ERG.toProgramGame.outcome (OtherProfile.cons i (ExtProg.reneg rn hrn d) p_neg) =
        ERG.toProgramGame.outcome (OtherProfile.cons i (ExtProg.base d) p_neg) := by
      funext j
      by_cases hji : j = i
      · subst hji
        simp only [ProgramGame.outcome, ExtendedRenegGame.toProgramGame, OtherProfile.cons_self,
          Profile.others_cons]
        unfold ExtendedRenegGame.eval
        simp only [hall, ↓reduceIte]
      · simp only [ProgramGame.outcome, ExtendedRenegGame.toProgramGame,
          OtherProfile.cons_ne _ _ _ hji]
        exact hA4.other_invariance i rn hrn d p_neg hp_neg hnotagree j hji
    show G.u (ERG.toProgramGame.outcome (OtherProfile.cons i (ExtProg.base d) p_neg)) i ≤
      G.u (ERG.toProgramGame.outcome (OtherProfile.cons i (ExtProg.reneg rn hrn d) p_neg)) i
    rw [hreneg_eq]

/-- The lifted profile `p'` of Proposition 2: keeps any existing renegotiation program unchanged,
and wraps any base program `base d` into `reneg rn hrn d`. -/
def liftToReneg {G : BaseGame ι} {PG : ProgramGame G}
    (rn : ActionProfile G → ActionProfile G) (hrn : IsWeakRenegFn G rn)
    (p : ∀ i, ExtProg G PG i) (i : ι) : ExtProg G PG i :=
  match p i with
  | .base d => ExtProg.reneg rn hrn d
  | .reneg rn_i hrn_i d => ExtProg.reneg rn_i hrn_i d

theorem liftToReneg_isReneg {G : BaseGame ι} {PG : ProgramGame G}
    (rn : ActionProfile G → ActionProfile G) (hrn : IsWeakRenegFn G rn)
    (p : ∀ i, ExtProg G PG i) (i : ι) :
    (liftToReneg rn hrn p i).isReneg = true := by
  unfold liftToReneg
  cases p i <;> rfl

/-- **Proposition 2 (Full `n`-player version, Section 3.3 & Appendix A)**:
For every subjective equilibrium `(p*, β)` of `G(P ∪ P^rn)` satisfying Assumption 4,
and any weak renegotiation function `rn`, the lifted profile `p' = liftToReneg rn hrn p*`
consists entirely of renegotiation programs and is also a subjective equilibrium under `β`. -/
theorem proposition2 [DecidableEq ι] {G : BaseGame ι} {PG : ProgramGame G}
    (ERG : ExtendedRenegGame G PG)
    {p_star : ∀ i, ExtProg G PG i}
    {β : ∀ i, Belief (OtherProfile (ExtProg G PG) i)}
    (hSE : IsSubjectiveEq ERG.toProgramGame p_star β)
    (hA4 : NoPunishmentAssump4 ERG β)
    (rn : ActionProfile G → ActionProfile G) (hrn : IsWeakRenegFn G rn) :
    (∀ i, (liftToReneg rn hrn p_star i).isReneg = true) ∧
    IsSubjectiveEq ERG.toProgramGame (liftToReneg rn hrn p_star) β := by
  refine ⟨fun i => liftToReneg_isReneg rn hrn p_star i, ?_⟩
  refine isSubjectiveEq_of_pointwise_ge hSE ?_
  intro i p_neg hp_neg
  unfold liftToReneg
  cases hpi : p_star i with
  | base d =>
    have hbr : IsBestResponse ERG.toProgramGame i (β i) (ExtProg.base d) := by
      simpa [hpi] using hSE i
    exact reneg_pointwise_ge_base ERG hA4 i rn hrn d hbr p_neg hp_neg
  | reneg rn_i hrn_i d =>
    exact le_rfl

/-- **Corollary to Proposition 2**: Because `p*` is already a subjective equilibrium, the lifted
renegotiation program `p'_i` achieves the exact same payoff as `p*_i` against every counterpart
profile in the support of `β_i`. -/
theorem proposition2_support_payoff_eq [DecidableEq ι] {G : BaseGame ι} {PG : ProgramGame G}
    (ERG : ExtendedRenegGame G PG)
    {p_star : ∀ i, ExtProg G PG i}
    {β : ∀ i, Belief (OtherProfile (ExtProg G PG) i)}
    (hSE : IsSubjectiveEq ERG.toProgramGame p_star β)
    (hA4 : NoPunishmentAssump4 ERG β)
    (rn : ActionProfile G → ActionProfile G) (hrn : IsWeakRenegFn G rn)
    (i : ι) (p_neg : OtherProfile (ExtProg G PG) i) (hp_neg : p_neg ∈ (β i).support) :
    ERG.toProgramGame.payoff (OtherProfile.cons i (liftToReneg rn hrn p_star i) p_neg) i =
    ERG.toProgramGame.payoff (OtherProfile.cons i (p_star i) p_neg) i := by
  refine pointwise_eq_of_bestResponse_and_pointwise_ge (hSE i) ?_ p_neg hp_neg
  intro q_neg hq_neg
  unfold liftToReneg
  cases hpi : p_star i with
  | base d =>
    have hbr : IsBestResponse ERG.toProgramGame i (β i) (ExtProg.base d) := by
      simpa [hpi] using hSE i
    exact reneg_pointwise_ge_base ERG hA4 i rn hrn d hbr q_neg hq_neg
  | reneg rn_i hrn_i d =>
    exact le_rfl


/-- **Proposition 2 (2-player specialization, Section 3.3)**:
In a 2-player program game (`ι = Fin 2`), `counterpart_default_invariance` holds automatically,
so only parts (1) and (2) of Assumption 4 are required. -/
theorem proposition2_twoPlayer {G : BaseGame (Fin 2)} {PG : ProgramGame G}
    (ERG : ExtendedRenegGame G PG)
    {p_star : ∀ i, ExtProg G PG i}
    {β : ∀ i, Belief (OtherProfile (ExtProg G PG) i)}
    (hSE : IsSubjectiveEq ERG.toProgramGame p_star β)
    (h1 : ∀ (i : Fin 2) (rn : ActionProfile G → ActionProfile G) (hrn : IsWeakRenegFn G rn)
      (d : PG.Prog i) (p_neg : OtherProfile (ExtProg G PG) i),
      p_neg ∈ (β i).support →
      ¬ AgreeOnReneg rn p_neg
          (PG.outcome (fun j => (OtherProfile.cons i (ExtProg.base d) p_neg j).defaultProg)) →
      ∀ (j : Fin 2) (hj : j ≠ i),
        ERG.eval j (p_neg j hj)
          (Profile.others (OtherProfile.cons i (ExtProg.reneg rn hrn d) p_neg) j) =
        ERG.eval j (p_neg j hj)
          (Profile.others (OtherProfile.cons i (ExtProg.base d) p_neg) j))
    (h2 : ∀ (i : Fin 2) (d : PG.Prog i) (p_neg : OtherProfile (ExtProg G PG) i),
      p_neg ∈ (β i).support →
      IsBestResponse ERG.toProgramGame i (β i) (ExtProg.base d) →
      AllOthersReneg p_neg →
      ERG.baseEval i d p_neg = PG.eval i d (fun j hj => (p_neg j hj).defaultProg))
    (rn : ActionProfile G → ActionProfile G) (hrn : IsWeakRenegFn G rn) :
    (∀ i, (liftToReneg rn hrn p_star i).isReneg = true) ∧
    IsSubjectiveEq ERG.toProgramGame (liftToReneg rn hrn p_star) β :=
  proposition2 ERG hSE
    ⟨h1, h2, fun i d p_neg _ _ j hj => counterpart_default_invariance_twoPlayer ERG i d p_neg j hj⟩
    rn hrn

end SPIAndRenegotiation

end SafeParetoProgramGames
