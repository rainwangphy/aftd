import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# epistemic_priority_preserves_forward

Topic: fair_division   Node: 39853bd6cd03

Provenance: helper lemma. OP-4721, IN-3686. Joint epistemic EFX and reverse epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. For a proposed monotone transformation in the joint existence problem and the obstruction epistemic_priority_efx_failure.

Given any monotone real row u, add u of the full set plus one to precisely the bundles admitting a forward EEFX certificate for n agents at factor one. The resulting valuation is monotone and has exactly the same forward-eligible bundles at that factor.
-/

namespace ForwardRank
open Finset
open scoped Classical
variable {m n : ℕ} {u : Finset (Fin m) → ℝ}

noncomputable def lift (n : ℕ) (u : Finset (Fin m) → ℝ) (X : Finset (Fin m)) : ℝ :=
  if is_alpha_eefx_bundle u n 1 X then u X + (u univ + 1) else u X

lemma up (hu : is_monotone_valuation u) {S T : Finset (Fin m)}
    (h : is_alpha_eefx_bundle u n 1 S) (sub : S ⊆ T) : is_alpha_eefx_bundle u n 1 T := by
  obtain ⟨X,ds,cov,f⟩ := h
  refine ⟨fun i => X i \ T,?_,?_,?_⟩
  · intro i j ne
    exact (ds _ _ ne).mono sdiff_subset sdiff_subset
  · ext g
    have e : g ∈ univ.biUnion X ↔ g ∈ univ \ S := by rw [cov]
    simp only [mem_biUnion,mem_sdiff,mem_univ,true_and] at e ⊢
    constructor
    · rintro ⟨i,_,h⟩
      exact h
    · intro h
      obtain ⟨i,hi⟩ := e.mpr (fun t => h (sub t))
      exact ⟨i,hi,h⟩
  · intro i g hg
    simp only [one_mul] at f ⊢
    exact (hu.2 _ _ (erase_subset_erase g sdiff_subset)).trans
      ((f _ _ (mem_sdiff.mp hg).1).trans (hu.2 _ _ sub))

lemma nonneg (hu : is_monotone_valuation u) (X : Finset (Fin m)) : 0 ≤ u X :=
  hu.1.trans (hu.2 _ _ (empty_subset _))
lemma below (hu : is_monotone_valuation u) (n) (X : Finset (Fin m)) :
    u X ≤ lift n u X := by
  unfold lift
  split
  · linarith [nonneg hu univ]
  · exact le_rfl
lemma compare (hu : is_monotone_valuation u) {S T : Finset (Fin m)}
    (h : is_alpha_eefx_bundle u n 1 T)
    (le : is_alpha_eefx_bundle u n 1 S → u S ≤ u T) : lift n u S ≤ lift n u T := by
  unfold lift
  rw [if_pos h]
  split
  · exact add_le_add_left (le (by assumption)) _
  · exact le_trans (hu.2 _ _ (subset_univ _)) (by linarith [nonneg hu T])

end ForwardRank

open ForwardRank

theorem epistemic_priority_preserves_forward {m n : ℕ} (u : Finset (Fin m) → ℝ)
    (hu : is_monotone_valuation u) :
    is_monotone_valuation (ForwardRank.lift n u) ∧
    ∀ S, is_alpha_eefx_bundle (ForwardRank.lift n u) n 1 S ↔ is_alpha_eefx_bundle u n 1 S := by
  classical
  constructor
  · refine ⟨hu.1.trans (below hu n _),?_⟩
    intro S T sub
    by_cases h : is_alpha_eefx_bundle u n 1 T
    · exact compare hu h (fun _ => hu.2 _ _ sub)
    · have no : ¬is_alpha_eefx_bundle u n 1 S := fun f => h (up hu f sub)
      simp only [ForwardRank.lift, if_neg no, if_neg h]
      exact hu.2 _ _ sub
  intro S
  constructor
  · rintro ⟨X,d,c,f⟩
    by_contra h
    apply h
    refine ⟨X,d,c,?_⟩
    intro i g hg
    rw [one_mul]
    have q := f i g hg
    rw [one_mul,show ForwardRank.lift n u S = u S by exact if_neg h] at q
    exact (below hu n _).trans q
  · intro h
    obtain ⟨X,d,c,f⟩ := h
    refine ⟨X,d,c,?_⟩
    intro i g hg
    rw [one_mul]
    exact compare hu ⟨X,d,c,f⟩ (fun _ => by simpa using f i g hg)
