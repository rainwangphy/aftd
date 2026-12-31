import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTerminalSeed
import AFTD.Kb.GameTheoryEconomics.EfxTerminalExtension
import AFTD.Kb.GameTheoryEconomics.EfxReachLeaveInsider
import AFTD.Kb.GameTheoryEconomics.EfxSparesBoundedByUnenviedOutsiders
import AFTD.Kb.GameTheoryEconomics.EfxPartialReplacementBarrier
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.EfxSlotAugment
import AFTD.Kb.GameTheoryEconomics.EfxSlotAccepts
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxFailedCompletionFreePair
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BundleOfPermuteAgents
import AFTD.Kb.GameTheoryEconomics.EfxSeated
import AFTD.Kb.GameTheoryEconomics.EfxVacancy
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationEraseOfMem

/-!
# efx_terminal_pair_options

Topic: fair_division   Node: 5181bca44a0c

Provenance: helper lemma. IN-3662, OP-7 stage 2. Helper for efx_additive_exists_of_five_le, arXiv:2208.08782 §4.1 question 2. N29 of the conditions graph, from the fixed reachable group and the free-pair improvement argument in derivations.md.

In a terminal partition some outsider strictly prefers both her slot and the vacancy to her original slot. For every omitted insider the same two slots work. One may keep the outsider on her new slot and seat all other agents except the omitted insider, or exchange the two slots. Both are jointly vacant for the outsider with that insider omitted.
-/

namespace EfxTerminal
open Finset EfxReach EfxSparePath
variable {n m : ℕ} (u : Fin n → Fin m → ℝ) (f : Fin n → ℝ) (e : Fin n)
  (X : Table n m)

def Options (σ : Fin m → Fin n) (a : Fin n) : Prop :=
  a ∉ group u f X e ∧
  additive_valuation (u a) (X a) <
    min (additive_valuation (u a) (bundle_of σ a)) (additive_valuation (u a) (bundle_of σ e)) ∧
  ∀ b ∈ group u f X e,
    (∃ ρ : Fin m → Fin n, bundle_of ρ b = bundle_of σ e ∧
      (∀ i, i ∉ group u f X e → bundle_of ρ i = bundle_of σ i) ∧
      ∀ i, i ≠ b → efx_seated u ρ i) ∧
    efx_vacancy u b (bundle_of σ a) ∧
    (∃ ρ : Fin m → Fin n, b ≠ a ∧ bundle_of ρ a = bundle_of σ a ∧
       bundle_of ρ b = bundle_of σ e ∧ ∀ i, i ≠ a → i ≠ b → efx_seated u ρ i)

lemma cover_reject (hu : ∀ i g, 0 < u i g)
    {i : Fin n} (hi : i ∈ group u f X e) {B D : Finset (Fin m)}
    (h : atOld u f X e i B) (bad : ¬ accepts u f X e D) (g) (hg : g ∈ D) :
    additive_valuation (u i) (D.erase g) ≤ additive_valuation (u i) B := by
  rw [additive_valuation_erase_of_mem _ _ _ hg]
  apply (sub_le_self _ (hu i g).le).trans
  exact le_of_not_gt fun lt => bad ⟨i,hi,below u f e X h lt.le⟩

lemma seating (hu : ∀ i g, 0 < u i g) (hx : legal u f e X)
    {σ : Fin m → Fin n} (s : Terminal u f e X σ)
    {b : Fin n} (hb : b ∈ group u f X e) :
    ∃ p : Equiv.Perm (Fin n), p b = e ∧
    (∀ i, i ∉ group u f X e → p i = i) ∧
    ∀ i, i ≠ b → ∀ j, ∀ g ∈ bundle_of σ j,
      additive_valuation (u i) ((bundle_of σ j).erase g) ≤ additive_valuation (u i) (bundle_of σ (p i)) := by
  obtain ⟨p,pe,fix,out⟩ := efx_reach_leave_insider u f e X hx b hb
  refine ⟨p,pe,fix,fun i ne j => ?_⟩
  by_cases hi : i ∈ group u f X e
  · have pn : p i ≠ e := fun eq => ne (p.injective (eq.trans pe.symm))
    have pi : p i ∈ group u f X e := by
      by_contra bad
      have eq : p i = i := p.injective (fix (p i) bad)
      exact bad (eq.symm ▸ hi)
    rw [s.same _ pi pn]
    have ok := out i hi ne
    by_cases je : j = e
    · subst j; exact cover_reject u f e X hu hi ok s.stop
    by_cases hj : j ∈ group u f X e
    · rw [s.same j hj je]
      exact ok.2 j (mem_erase.mpr ⟨je,mem_univ _⟩)
    exact cover_reject u f e X hu hi ok (s.reject j hj)
  rw [fix i hi]
  have ie : i ≠ e := fun eq => hi (eq.symm ▸ inside u f X e)
  by_cases je : j = e
  · subst j;exact s.test i ie
  exact (s.good i ie).2 j je

end EfxTerminal

open Finset EfxReach EfxTerminal

theorem efx_terminal_pair_options {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 < u i g) (f : Fin n → ℝ) (e : Fin n) (X : EfxReach.Table n m)
    (hx : EfxReach.legal u f e X) {σ : Fin m → Fin n} (s : EfxTerminal.Terminal u f e X σ) :
    ∃ a, EfxTerminal.Options u f e X σ a := by
  obtain ⟨a,ne,high,better,other⟩ := s.pair
  have out : a ∉ group u f X e := by
    intro hi
    rw [s.same a hi ne] at high
    exact lt_irrefl _ high
  refine ⟨a,out,lt_min high better,fun b hb => ?_⟩
  have ba : b ≠ a := fun eq => out (eq ▸ hb)
  obtain ⟨p,pe,fix,ok⟩ := seating u f e X hu hx s hb
  let ρ := fun g => p.symm (σ g)
  have vals (i) : bundle_of ρ i = bundle_of σ (p i) := bundle_of_permute_agents σ p i
  have one : bundle_of ρ b = bundle_of σ e := (vals _).trans (congrArg _ pe)
  have ext (i) (hi : i ∉ group u f X e) : bundle_of ρ i = bundle_of σ i :=
    (vals _).trans (congrArg _ (fix i hi))
  have seated (i) (ib : i ≠ b) : efx_seated u ρ i := by
    intro j _ g hg
    rw [vals] at hg
    rw [vals,vals]
    exact ok i ib _ g hg
  refine ⟨⟨ρ,one,ext,seated⟩,?_,⟨ρ,ba,ext a out,one,fun i _ => seated i⟩⟩
  let q := (Equiv.swap b a).trans p
  have qb : q b = a := by simp [q,fix a out]
  have qa : q a = e := by simp [q,pe]
  refine ⟨fun g => q.symm (σ g),?_,?_⟩
  · rw [bundle_of_permute_agents,qb]
  intro i ib j ij g hg
  rw [bundle_of_permute_agents] at hg
  rw [bundle_of_permute_agents,bundle_of_permute_agents]
  by_cases ia : i = a
  · subst i
    rw [qa]
    exact (other (q j) (fun je => ij (q.injective (qa.trans je.symm))) g hg).le
  have eq : q i = p i := congrArg p (Equiv.swap_apply_of_ne_of_ne ib ia)
  rw [eq]
  exact ok i ib _ g hg
