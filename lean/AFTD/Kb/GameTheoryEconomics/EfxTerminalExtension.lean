import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTerminalSeed
import AFTD.Kb.GameTheoryEconomics.EfxReachPermuteNew
import AFTD.Kb.GameTheoryEconomics.EfxSparesBoundedByUnenviedOutsiders
import AFTD.Kb.GameTheoryEconomics.EfxPartialReplacementBarrier
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.EfxSlotAugment
import AFTD.Kb.GameTheoryEconomics.EfxSlotAccepts
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxFailedCompletionFreePair
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation

/-!
# efx_terminal_extension

Topic: fair_division   Node: 7d8f730dad8d

Provenance: helper lemma. IN-3662, OP-7 stage 2. Helper for efx_additive_exists_of_five_le, arXiv:2208.08782 §4.1 question 2. N29 of the conditions graph, from the fixed reachable group and the free-pair improvement argument in derivations.md.

Starting with a full partition satisfying the seed conditions at a positive legal best table, there is a terminal partition weakly preserving every regular utility of the seed. It retains the seed conditions, has a rejected vacancy, and all regulars now cover its deletions as well.
-/

namespace EfxTerminal
open Finset EfxReach EfxSparePath
variable {n m : ℕ} (u : Fin n → Fin m → ℝ) (f : Fin n → ℝ) (e : Fin n)
  (X : Table n m)

lemma disj (σ : Fin m → Fin n) : is_partial_allocation (bundle_of σ) := by
  intro i j ne
  exact disjoint_left.mpr fun _ hi hj => ne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)

-- An accepted part whose deletions pass would provide a legal strict improvement.
lemma no_close (hu : ∀ i g, 0 < u i g) (hx : legal u f e X) (opt : best u f e X)
    {σ : Fin m → Fin n} (s : Seed u f e X σ) {V : Finset (Fin m)}
    (sub : V ⊆ bundle_of σ e) (acc : accepts u f X e V)
    (ok : safe u e (bundle_of σ) V) : False := by
  let Y := Function.update (bundle_of σ) e V
  have eq : Y e = V := Function.update_self _ _ _
  have old (i : Fin n) (ne : i ≠ e) : Y i = bundle_of σ i := Function.update_of_ne ne _ _
  have hd : is_partial_allocation Y :=
    EfxReach.separate e (bundle_of σ) (disj σ) (sub.trans subset_union_left)
  have ge (i) (ne : i ≠ e) : additive_valuation (u i) (X i) ≤ additive_valuation (u i) (Y i) := by
    rw [old i ne];exact (s.good i ne).1
  have diag (i) (ne : i ≠ e) : efx_slot_accepts u f Y univ i (Y i) := by
    refine ⟨(hx.2.1 i ne).1.trans (ge i ne),fun j _ => ?_⟩
    rw [old i ne]
    by_cases je : j = e
    · subst j;rw [eq];exact ok i ne
    rw [old j je];exact (s.good i ne).2 j je
  have same (i) (hi : i ∈ group u f X e) (ne : i ≠ e) : Y i = X i :=
    (old i ne).trans (s.same i hi ne)
  have bad (i) (ho : i ∉ group u f X e) : ¬ accepts u f X e (Y i) := by
    rw [old i (fun h => ho (h.symm ▸ inside u f X e))]
    exact s.reject i ho
  have hY : legal u f e Y := ⟨hd,diag,efx_reach_permute_new u f e X
    (fun i g => (hu i g).le) Y diag same bad (eq.symm ▸ acc)⟩
  obtain ⟨a,ha,win,_⟩ := s.pair
  have le := (opt Y hY ge).1 a ha
  rw [old a ha] at le
  exact not_lt_of_ge le win

end EfxTerminal

open Finset EfxReach EfxSparePath EfxTerminal

theorem efx_terminal_extension {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 < u i g) (f : Fin n → ℝ) (e : Fin n) (X : EfxReach.Table n m)
    (hx : EfxReach.legal u f e X) (opt : EfxReach.best u f e X)
    {σ₀ : Fin m → Fin n} (seed : EfxTerminal.Seed u f e X σ₀) :
    ∃ σ, EfxTerminal.Terminal u f e X σ ∧ ∀ i, i ≠ e →
      additive_valuation (u i) (bundle_of σ₀ i) ≤ additive_valuation (u i) (bundle_of σ i) := by
  classical
  let F := univ.filter fun σ : Fin m → Fin n => Seed u f e X σ ∧ ∀ i, i ≠ e →
    additive_valuation (u i) (bundle_of σ₀ i) ≤ additive_valuation (u i) (bundle_of σ i)
  obtain ⟨σ,hσ,bestσ⟩ := F.exists_max_image
    (fun σ => ∑ i ∈ univ.erase e, additive_valuation (u i) (bundle_of σ i))
    ⟨σ₀,mem_filter.mpr ⟨mem_univ _,seed,fun _ _ => le_rfl⟩⟩
  obtain ⟨s,ge⟩ := (mem_filter.mp hσ).2
  have no {D} (ss : D ⊂ bundle_of σ e) (bad : ¬ accepts u f X e D) :
      ¬ want u e (bundle_of σ) D := by
    intro w
    obtain ⟨ρ,r,g,a,ha,lt⟩ := upgrade u f e X hu hx s.toFixed ss bad w
    have hρ : ρ ∈ F := mem_filter.mpr ⟨mem_univ _,r,fun i hi => (ge i hi).trans (g i hi)⟩
    exact not_lt_of_ge (bestσ ρ hρ)
      (sum_lt_sum (fun i hi => g i (mem_erase.mp hi).1)
        ⟨a,mem_erase.mpr ⟨ha,mem_univ _⟩,lt⟩)
  have test {V : Finset (Fin m)} (sub : V ⊆ bundle_of σ e)
      (rej : ∀ x ∈ V, ¬ accepts u f X e (V.erase x)) : safe u e (bundle_of σ) V := by
    intro i hi g hg
    apply le_of_not_gt
    intro gt
    exact no ⟨(erase_subset _ _).trans sub,
      fun h => notMem_erase g V (h (sub hg))⟩ (rej g hg) ⟨i,hi,gt⟩
  have stop : ¬ accepts u f X e (bundle_of σ e) := by
    intro ha
    let A := (bundle_of σ e).powerset.filter (accepts u f X e)
    obtain ⟨V,hv,mn⟩ := A.exists_min_image card
      ⟨bundle_of σ e,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ha⟩⟩
    obtain ⟨mem,acc⟩ := mem_filter.mp hv
    have sub := mem_powerset.mp mem
    apply no_close u f e X hu hx opt s sub acc
    apply test sub
    intro x hxv hyes
    exact not_lt_of_ge (mn (V.erase x) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),hyes⟩)) (card_erase_lt_of_mem hxv)
  exact ⟨σ,⟨s,stop,test (Subset.refl _) (fun _ _ => down u f e X hu stop (erase_subset _ _))⟩,ge⟩
