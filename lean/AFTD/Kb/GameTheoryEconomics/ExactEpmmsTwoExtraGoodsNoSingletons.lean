import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsHallUnderSurplusTwo
import AFTD.Kb.GameTheoryEconomics.EpmmsAllocationOfAcceptance
import AFTD.Kb.GameTheoryEconomics.IsAlphaEpmmsGoods
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsCandidateRedivide
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.PairwiseMaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# exact_epmms_two_extra_goods_no_singletons

Topic: fair_division   Node: 439ad2ae479b

Provenance: original. Related work: OP-3130 (arXiv:2612.06515, Section 6). New extension of arXiv:2612.28336, Theorem 4.5, by allowing two exceptional bundles.

For any positive number n of agents with nonnegative additive valuations on m at most 2n+2 goods, suppose no agent accepts a bundle of size zero or one. In full, whenever any agent finds one part of any complete partition into n parts pairwise maximin satisfactory toward every part of that partition, the first part has size at least two. Then some complete allocation is exact epistemic pairwise maximin share fair. Rankings can differ across agents.
-/

set_option maxHeartbeats 2000000
open Finset E3130

theorem exact_epmms_two_extra_goods_no_singletons (n m : ℕ) (hn : 1 ≤ n) (hm : m ≤ 2*n+2)
    (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g)
    (hs : ∀ (i : Fin n) (x : Fin n → Finset (Fin m)),
      (∀ a b, a ≠ b → Disjoint (x a) (x b)) → univ.biUnion x = univ →
      ∀ a, (∀ j, pairwise_maximin_share (additive_valuation (u i)) (x a ∪ x j) ≤
        additive_valuation (u i) (x a)) → 2 ≤ (x a).card) :
    ∃ σ : Fin m → Fin n, is_alpha_epmms_goods 1 u σ := by
  classical
  have hmin (i b) (h : takes u i b) : 2 ≤ b.card := by
    obtain ⟨x,hx,a,rfl,w⟩ := h
    exact hs i x hx.1 hx.2 a w
  obtain ⟨P,hP,hall⟩ := epmms_hall_under_surplus_two hn hm u hu hmin
  let d := fun b : P => voters u b.val
  have h (S : Finset P) : S.card ≤ (S.biUnion d).card := by
    have sub : S.image Subtype.val ⊆ P := by
      intro b hb
      obtain ⟨a,_,rfl⟩ := mem_image.mp hb
      exact a.property
    have eq : nb (voters u) (S.image Subtype.val) = S.biUnion d := by
      ext i
      simp [nb,d]
    have hd := hall _ sub
    rw [eq,card_image_of_injective _ Subtype.val_injective] at hd
    exact hd
  obtain ⟨f,hf,af⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective d).mp h
  have eq : Fintype.card P = Fintype.card (Fin n) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact (sizes u hmin P hP).1
  have sur := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,eq⟩
  obtain ⟨⟨x,hx,hp⟩,_⟩ := chosen.mp hP
  have exists_slot (g : Fin m) : ∃ a, g ∈ x a := by
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp (show g ∈ univ.biUnion x by rw [hx.2]; simp)
    exact ⟨a,ha⟩
  choose owner belongs using exists_slot
  let X (a) : P := ⟨x a,by rw [← hp]; exact mem_image_of_mem x (mem_univ _)⟩
  let σ (g) := f (X (owner g))
  refine ⟨σ,epmms_allocation_of_acceptance u σ ?_⟩
  intro i
  obtain ⟨b,rfl⟩ := sur.2 i
  have e : bundle_of σ (f b) = b.val := by
    ext g
    simp only [bundle_of,mem_filter,mem_univ,true_and,σ,hf.eq_iff]
    constructor
    · intro w
      rw [← w]
      exact belongs g
    intro gb
    obtain ⟨j,_,hj⟩ := mem_image.mp (show b.val ∈ univ.image x by rw [hp];exact b.property)
    have oj : owner g = j := by
      by_contra ne
      exact disjoint_left.mp (hx.1 _ _ ne) (belongs g) (hj.symm ▸ gb)
    exact Subtype.ext (by change x (owner g) = b.val; rw [oj,hj])
  rw [e]
  exact voter.mp (af b)
