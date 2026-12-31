import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ReverseOfferConflict
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle

/-!
# epistemic_two_observers_no_common_bundle

Topic: fair_division   Node: 7d66d474baeb

Provenance: original. Related work: OP-4721, IN-3658. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Experiments 95901, 95902, 95904, 95906, 95910 and 95917. A menu on a single partition would require two of the three slots acceptable to each known observer and hence at least one common slot.

There exists a profile v of three monotone valuations of six goods, each zero on the empty set, for which there is no assignment σ of the six goods to the three agents satisfying both of the following. For every i different from zero, the bundle of agent zero in σ passes is_alpha_eefx_bundle (v i) 3 1, the forward EEFX test for valuation i using two slots in its complement. Also for every i different from zero and every good g in zero's bundle, agent i values her own bundle in σ at least as much as zero's bundle with g removed. The forward tests concern the very same bundle of zero for both other valuations.
-/

namespace NoCommon
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open Finset
abbrev Goods := Finset (Fin 6)
abbrev Allocation := Fin 6 → Fin 3
abbrev Offer := Goods × ℕ

def offers (i : Fin 3) : Finset Offer := insert (∅,0)
  ((![∅,
     {({0},2),({0,1},5),({1,2},3),({3,4},1),({3,5},4)},
     {({0,1},1),({0,3},1),({1,3},1),({4},2),({3,4},4),({2,5},3)}] : Fin 3 → Finset Offer) i)

abbrev rank := ReverseOffer.rank offers
noncomputable abbrev val := ReverseOffer.val offers
open ReverseOffer

lemma zeros : ∀ i, (∅,0) ∈ offers i := fun _ => mem_insert_self _ _
lemma valued {c : ℝ} (hc : 0 ≤ c) (i : Fin 3) :
    is_monotone_valuation (val c i) ∧ val c i ∅ = 0 := by
  have z : ∀ j, rank j ∅ = 0 := by decide +kernel
  have e : val c i ∅ = 0 := by change liftRank c (rank i ∅) = 0; rw [z i]; simp [liftRank]
  exact ⟨⟨e.ge,fun _ _ h => (ord hc).monotone (ranks offers h)⟩,e⟩

lemma front {S : Goods} (i : Fin 3) (ok : is_alpha_eefx_bundle (val 0 i) 3 1 S)
    (T : Goods) (x a b y : Fin 6)
    (strict : rank i T < rank i {x} ∧ rank i T < rank i {a,b})
    (outside : x ∉ T ∧ a ∉ T ∧ b ∉ T ∧ y ∉ T)
    (diff : x ≠ a ∧ x ≠ b ∧ x ≠ y ∧ a ≠ y ∧ b ≠ y) : ¬ S ⊆ T := by
  intro sub
  obtain ⟨Y,_,full,fair⟩ := ok
  have fit (p) (g) (hg : g ∈ Y p) (Z : Goods) (hz : Z ⊆ (Y p).erase g) :
      rank i Z ≤ rank i T := by
    have f := fair p g hg
    rw [one_mul] at f
    exact (ranks offers hz).trans (((ord (le_refl 0)).le_iff_le.mp f).trans (ranks offers sub))
  have loc (g : Fin 6) (hg : g ∉ T) : ∃ p, g ∈ Y p := by
    have h : g ∈ univ.biUnion Y := by
      rw [full]
      exact mem_sdiff.mpr ⟨mem_univ _,fun h => hg (sub h)⟩
    obtain ⟨p,_,t⟩ := mem_biUnion.mp h
    exact ⟨p,t⟩
  obtain ⟨p,hp⟩ := loc x outside.1
  obtain ⟨q,hq⟩ := loc a outside.2.1
  obtain ⟨r,hr⟩ := loc b outside.2.2.1
  obtain ⟨s,hs⟩ := loc y outside.2.2.2
  have lone (z) (g) (hg : g ∈ Y z) (ne : x ≠ g) : p ≠ z := by
    rintro rfl
    exact strict.1.not_ge (fit p g hg {x} (singleton_subset_iff.mpr (mem_erase.mpr ⟨ne,hp⟩)))
  have coll : ∀ p q r : Fin (3-1), p ≠ q → p ≠ r → q = r := by decide
  have eq := coll p q r (lone _ _ hq diff.1) (lone _ _ hr diff.2.1)
  have eq' := coll p q s (lone _ _ hq diff.1) (lone _ _ hs diff.2.2.1)
  subst r
  subst s
  exact strict.2.not_ge (fit q y hs {a,b} (by simp [insert_subset_iff,hq,hr,diff.2.2.2.1,diff.2.2.2.2]))

lemma blocked (σ : Allocation)
    (f : ∀ i : Fin 3, i ≠ 0 → is_alpha_eefx_bundle (val 0 i) 3 1 (bundle_of σ 0))
    (ok : ∀ i : Fin 3, i ≠ 0 → ∀ g ∈ bundle_of σ 0, val 0 i ((bundle_of σ 0).erase g) ≤ val 0 i (bundle_of σ i)) :
    False := by
  have ban := reverse_offer_conflict offers zeros (le_refl 0) (σ := σ) 0 1 2 (by decide) (by decide) (by decide) ⟨σ,rfl,ok⟩
  have r7 := ban {0,1,2} 2 2 5 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have r11 := ban {0,1,3} 3 3 5 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have r13 := ban {0,2,3} 3 2 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have r14 := ban {1,2,3} 3 2 3 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have r17 := ban {0,4} 4 0 2 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have r20 := ban {2,4} 4 2 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have r26 := ban {1,3,4} 1 1 1 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have r35 := ban {0,1,5} 5 5 5 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have r37 := ban {0,2,5} 5 0 2 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have r38 := ban {1,2,5} 5 1 3 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have r41 := ban {0,3,5} 0 5 4 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have r42 := ban {1,3,5} 1 5 4 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have r44 := ban {2,3,5} 2 3 4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have r48 := ban {4,5} 5 5 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have f18 := front 1 (f _ (by decide)) {1,4} 0 3 5 2 (by decide +kernel) (by decide) (by decide)
  have f24 := front 1 (f _ (by decide)) {3,4} 0 1 2 5 (by decide +kernel) (by decide) (by decide)
  have f34 := front 1 (f _ (by decide)) {1,5} 0 3 4 2 (by decide +kernel) (by decide) (by decide)
  have f36 := front 1 (f _ (by decide)) {2,5} 0 3 4 1 (by decide +kernel) (by decide) (by decide)
  have f3 := front 2 (f _ (by decide)) {0,1} 4 2 5 3 (by decide +kernel) (by decide) (by decide)
  have f5 := front 2 (f _ (by decide)) {0,2} 4 1 3 5 (by decide +kernel) (by decide) (by decide)
  have f6 := front 2 (f _ (by decide)) {1,2} 4 0 3 5 (by decide +kernel) (by decide) (by decide)
  have f9 := front 2 (f _ (by decide)) {0,3} 4 2 5 1 (by decide +kernel) (by decide) (by decide)
  have f10 := front 2 (f _ (by decide)) {1,3} 4 2 5 0 (by decide +kernel) (by decide) (by decide)
  have f12 := front 2 (f _ (by decide)) {2,3} 4 0 1 5 (by decide +kernel) (by decide) (by decide)
  have f33 := front 2 (f _ (by decide)) {0,5} 4 1 3 2 (by decide +kernel) (by decide) (by decide)
  have f40 := front 2 (f _ (by decide)) {3,5} 4 0 1 2 (by decide +kernel) (by decide) (by decide)
  simp only [insert_subset_iff,singleton_subset_iff] at r7 r11 r13 r14 r17 r20 r26 r35 r37 r38 r41 r42 r44 r48

  have close (T : Goods) (h : ¬bundle_of σ 0 ⊆ T) : ∃ g, g ∈ bundle_of σ 0 ∧ g ∉ T := by
    by_contra! bad
    exact h (fun _ hg => bad _ hg)
  have h18 : (0 : Fin 6) ∈ bundle_of σ 0 ∨ (2 : Fin 6) ∈ bundle_of σ 0 ∨ (3 : Fin 6) ∈ bundle_of σ 0 ∨ (5 : Fin 6) ∈ bundle_of σ 0 := by
    obtain ⟨u,hu,nu⟩ := close _ f18
    clear *- hu nu
    fin_cases u
    · exact (Or.inl hu)
    · exact (nu (by decide)).elim
    · exact (Or.inr (Or.inl hu))
    · exact (Or.inr (Or.inr (Or.inl hu)))
    · exact (nu (by decide)).elim
    · exact (Or.inr (Or.inr (Or.inr (hu))))
  have h24 : (0 : Fin 6) ∈ bundle_of σ 0 ∨ (1 : Fin 6) ∈ bundle_of σ 0 ∨ (2 : Fin 6) ∈ bundle_of σ 0 ∨ (5 : Fin 6) ∈ bundle_of σ 0 := by
    obtain ⟨u,hu,nu⟩ := close _ f24
    clear *- hu nu
    fin_cases u
    · exact (Or.inl hu)
    · exact (Or.inr (Or.inl hu))
    · exact (Or.inr (Or.inr (Or.inl hu)))
    · exact (nu (by decide)).elim
    · exact (nu (by decide)).elim
    · exact (Or.inr (Or.inr (Or.inr (hu))))
  have h34 : (0 : Fin 6) ∈ bundle_of σ 0 ∨ (2 : Fin 6) ∈ bundle_of σ 0 ∨ (3 : Fin 6) ∈ bundle_of σ 0 ∨ (4 : Fin 6) ∈ bundle_of σ 0 := by
    obtain ⟨u,hu,nu⟩ := close _ f34
    clear *- hu nu
    fin_cases u
    · exact (Or.inl hu)
    · exact (nu (by decide)).elim
    · exact (Or.inr (Or.inl hu))
    · exact (Or.inr (Or.inr (Or.inl hu)))
    · exact (Or.inr (Or.inr (Or.inr (hu))))
    · exact (nu (by decide)).elim
  have h36 : (0 : Fin 6) ∈ bundle_of σ 0 ∨ (1 : Fin 6) ∈ bundle_of σ 0 ∨ (3 : Fin 6) ∈ bundle_of σ 0 ∨ (4 : Fin 6) ∈ bundle_of σ 0 := by
    obtain ⟨u,hu,nu⟩ := close _ f36
    clear *- hu nu
    fin_cases u
    · exact (Or.inl hu)
    · exact (Or.inr (Or.inl hu))
    · exact (nu (by decide)).elim
    · exact (Or.inr (Or.inr (Or.inl hu)))
    · exact (Or.inr (Or.inr (Or.inr (hu))))
    · exact (nu (by decide)).elim
  have h3 : (2 : Fin 6) ∈ bundle_of σ 0 ∨ (3 : Fin 6) ∈ bundle_of σ 0 ∨ (4 : Fin 6) ∈ bundle_of σ 0 ∨ (5 : Fin 6) ∈ bundle_of σ 0 := by
    obtain ⟨u,hu,nu⟩ := close _ f3
    clear *- hu nu
    fin_cases u
    · exact (nu (by decide)).elim
    · exact (nu (by decide)).elim
    · exact (Or.inl hu)
    · exact (Or.inr (Or.inl hu))
    · exact (Or.inr (Or.inr (Or.inl hu)))
    · exact (Or.inr (Or.inr (Or.inr (hu))))
  have h5 : (1 : Fin 6) ∈ bundle_of σ 0 ∨ (3 : Fin 6) ∈ bundle_of σ 0 ∨ (4 : Fin 6) ∈ bundle_of σ 0 ∨ (5 : Fin 6) ∈ bundle_of σ 0 := by
    obtain ⟨u,hu,nu⟩ := close _ f5
    clear *- hu nu
    fin_cases u
    · exact (nu (by decide)).elim
    · exact (Or.inl hu)
    · exact (nu (by decide)).elim
    · exact (Or.inr (Or.inl hu))
    · exact (Or.inr (Or.inr (Or.inl hu)))
    · exact (Or.inr (Or.inr (Or.inr (hu))))
  have h6 : (0 : Fin 6) ∈ bundle_of σ 0 ∨ (3 : Fin 6) ∈ bundle_of σ 0 ∨ (4 : Fin 6) ∈ bundle_of σ 0 ∨ (5 : Fin 6) ∈ bundle_of σ 0 := by
    obtain ⟨u,hu,nu⟩ := close _ f6
    clear *- hu nu
    fin_cases u
    · exact (Or.inl hu)
    · exact (nu (by decide)).elim
    · exact (nu (by decide)).elim
    · exact (Or.inr (Or.inl hu))
    · exact (Or.inr (Or.inr (Or.inl hu)))
    · exact (Or.inr (Or.inr (Or.inr (hu))))
  have h9 : (1 : Fin 6) ∈ bundle_of σ 0 ∨ (2 : Fin 6) ∈ bundle_of σ 0 ∨ (4 : Fin 6) ∈ bundle_of σ 0 ∨ (5 : Fin 6) ∈ bundle_of σ 0 := by
    obtain ⟨u,hu,nu⟩ := close _ f9
    clear *- hu nu
    fin_cases u
    · exact (nu (by decide)).elim
    · exact (Or.inl hu)
    · exact (Or.inr (Or.inl hu))
    · exact (nu (by decide)).elim
    · exact (Or.inr (Or.inr (Or.inl hu)))
    · exact (Or.inr (Or.inr (Or.inr (hu))))
  have h10 : (0 : Fin 6) ∈ bundle_of σ 0 ∨ (2 : Fin 6) ∈ bundle_of σ 0 ∨ (4 : Fin 6) ∈ bundle_of σ 0 ∨ (5 : Fin 6) ∈ bundle_of σ 0 := by
    obtain ⟨u,hu,nu⟩ := close _ f10
    clear *- hu nu
    fin_cases u
    · exact (Or.inl hu)
    · exact (nu (by decide)).elim
    · exact (Or.inr (Or.inl hu))
    · exact (nu (by decide)).elim
    · exact (Or.inr (Or.inr (Or.inl hu)))
    · exact (Or.inr (Or.inr (Or.inr (hu))))
  have h12 : (0 : Fin 6) ∈ bundle_of σ 0 ∨ (1 : Fin 6) ∈ bundle_of σ 0 ∨ (4 : Fin 6) ∈ bundle_of σ 0 ∨ (5 : Fin 6) ∈ bundle_of σ 0 := by
    obtain ⟨u,hu,nu⟩ := close _ f12
    clear *- hu nu
    fin_cases u
    · exact (Or.inl hu)
    · exact (Or.inr (Or.inl hu))
    · exact (nu (by decide)).elim
    · exact (nu (by decide)).elim
    · exact (Or.inr (Or.inr (Or.inl hu)))
    · exact (Or.inr (Or.inr (Or.inr (hu))))
  have h33 : (1 : Fin 6) ∈ bundle_of σ 0 ∨ (2 : Fin 6) ∈ bundle_of σ 0 ∨ (3 : Fin 6) ∈ bundle_of σ 0 ∨ (4 : Fin 6) ∈ bundle_of σ 0 := by
    obtain ⟨u,hu,nu⟩ := close _ f33
    clear *- hu nu
    fin_cases u
    · exact (nu (by decide)).elim
    · exact (Or.inl hu)
    · exact (Or.inr (Or.inl hu))
    · exact (Or.inr (Or.inr (Or.inl hu)))
    · exact (Or.inr (Or.inr (Or.inr (hu))))
    · exact (nu (by decide)).elim
  have h40 : (0 : Fin 6) ∈ bundle_of σ 0 ∨ (1 : Fin 6) ∈ bundle_of σ 0 ∨ (2 : Fin 6) ∈ bundle_of σ 0 ∨ (4 : Fin 6) ∈ bundle_of σ 0 := by
    obtain ⟨u,hu,nu⟩ := close _ f40
    clear *- hu nu
    fin_cases u
    · exact (Or.inl hu)
    · exact (Or.inr (Or.inl hu))
    · exact (Or.inr (Or.inr (Or.inl hu)))
    · exact (nu (by decide)).elim
    · exact (Or.inr (Or.inr (Or.inr (hu))))
    · exact (nu (by decide)).elim

  grind

end NoCommon

theorem epistemic_two_observers_no_common_bundle :
    ∃ v : Fin 3 → Finset (Fin 6) → ℝ, (∀ i, is_monotone_valuation (v i) ∧ v i ∅ = 0) ∧
      ¬ ∃ σ : Fin 6 → Fin 3,
        (∀ i, i ≠ 0 → is_alpha_eefx_bundle (v i) 3 1 (bundle_of σ 0)) ∧
        ∀ i, i ≠ 0 → ∀ g ∈ bundle_of σ 0, v i ((bundle_of σ 0).erase g) ≤ v i (bundle_of σ i) := by
  refine ⟨NoCommon.val 0,NoCommon.valued (le_refl 0),?_⟩
  rintro ⟨σ,f,ok⟩
  exact NoCommon.blocked σ f ok
