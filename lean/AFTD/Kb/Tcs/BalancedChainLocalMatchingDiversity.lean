import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainMatchingRichCut
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# balanced_chain_local_matching_diversity

Topic: combinatorics   Node: 421b41c8aae2

Provenance: original. Related work: OP-4444, arXiv:2612.39219 §7 asks how close nesting can come to the quadratic single-layer lower bound. Related single-layer bounds include https://doi.org/10.4230/LIPIcs.ICALP.2019.72. This necessary condition measures the distinct matchings inside chains through individual layer vertices.

Let d=p+t, where p is prime, t is at least 2 and d ≤ 4t, and let t < k < p. Let W be any finite collection of increasing chains on 2d labels indexed from 0 through 2d, with exactly i elements at index i. For every d-set Y suppose some chain in W has twice its intersection size with Y within one of the index at every step. Write I for the distinct sets in W at rank 2k. There is a subfamily G of I with 2|G| ≥ p such that for each Z in G, every natural m and every rule selecting m distinct indices from 0 through d−1 for each chain of W through Z at rank 2k, the following holds. Each such chain produces the unordered set of pairs of labels added from rank 2i to rank 2i+2 over its selected indices i. If L is the number of distinct such sets of pairs across those chains then p times 128^m is at most 2 times |I| times L times 127^m. The rule may depend on the entire chain and is unrestricted off the chains through Z.
-/

open Finset
set_option maxHeartbeats 1000000 in

theorem balanced_chain_local_matching_diversity
    {d p t k : ℕ} [Fact p.Prime] (hd : d = p+t)
    (ht : 2 ≤ t) (hs : d ≤ 4*t) (hl : t < k) (hu : k < p)
    (W : Finset (Fin (2*d+1) → Finset (Fin (2*d))))
    (path : ∀ w ∈ W, Monotone w ∧ ∀ i, (w i).card = i.val)
    (cover : ∀ Y : Finset (Fin (2*d)), Y.card = d →
      ∃ w ∈ W, ∀ i : Fin (2*d+1), i.val ≤ 2*(w i ∩ Y).card + 1 ∧ 2*(w i ∩ Y).card ≤ i.val + 1) :
    let atK := fun w : Fin (2*d+1) → Finset (Fin (2*d)) => w ⟨2*k, by omega⟩
    let I := W.image atK
    let pair := fun (w : Fin (2*d+1) → Finset (Fin (2*d))) (i : Fin d) =>
      w ⟨2*i.val+2, by omega⟩ \ w ⟨2*i.val, by omega⟩
    ∃ G ⊆ I, p ≤ 2 * G.card ∧
      ∀ Z ∈ G, ∀ m : ℕ,
      ∀ S : (Fin (2*d+1) → Finset (Fin (2*d))) → Finset (Fin d),
      (∀ w ∈ W, atK w = Z → (S w).card = m) →
        p * 128^m ≤ 2 * I.card *
          (((W.filter fun w => atK w = Z).image fun w => (S w).image (pair w)).card * 127^m) := by
  intro atK I pair
  let U : Finset (Fin (2*d)) := univ
  let works (w : Fin (2*d+1) → Finset (Fin (2*d))) (Y : Finset (Fin (2*d))) :=
    ∀ i : Fin (2*d+1), i.val ≤ 2*(w i ∩ Y).card + 1 ∧ 2*(w i ∩ Y).card ≤ i.val + 1
  let R (Z : Finset (Fin (2*d))) := (U.powersetCard d).filter
    fun Y => ∃ w ∈ W, atK w = Z ∧ works w Y
  have serve (Y : Finset (Fin (2*d))) (hY : Y ⊆ U) (hy : Y.card = p+t) :
      ∃ Z ∈ I, Y ∈ R Z ∧ (Y ∩ Z).card = k := by
    obtain ⟨w,hw,h⟩ := cover Y (hy.trans hd.symm)
    refine ⟨atK w, mem_image_of_mem atK hw,
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hY,hy.trans hd.symm⟩,w,hw,rfl,h⟩, ?_⟩
    have hx := h ⟨2*k, by omega⟩
    rw [inter_comm]
    dsimp only [atK] at *
    omega
  have hU : U.card = 2*(p+t) := by simp [U,hd]
  obtain ⟨G,hG,hp,hgood⟩ := balanced_chain_matching_rich_cut U hU ht (by omega) I id (fun _ => k) R
    (fun _ _ => ⟨hl,hu⟩) serve
  refine ⟨G, hG, hp, ?_⟩
  intro Z hZ m S hS
  let code := fun w => (S w).image (pair w)
  let M := (W.filter fun w => atK w = Z).image code
  apply hgood Z hZ m M
  · intro P hP
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hP
    obtain ⟨hw,hz⟩ := mem_filter.mp hw
    obtain ⟨hmono,hwc⟩ := path w hw
    have size (i : Fin d) : (pair w i).card = 2 := by
      dsimp only [pair]
      rw [card_sdiff_of_subset (hmono (by simp [Fin.le_def])), hwc, hwc]
      simp
    have sep (i j : Fin d) (hij : i < j) : Disjoint (pair w i) (pair w j) := by
      dsimp only [pair]
      exact disjoint_sdiff.mono_left (sdiff_subset.trans (hmono (by rw [Fin.le_def]; dsimp; omega)))
    have inj : Function.Injective (pair w) := by
      intro i j e
      rcases lt_trichotomy i j with h|h|h
      · have hempty := sep i j h
        rw [e, disjoint_self_iff_empty] at hempty
        have := size j
        simp [hempty] at this
      · exact h
      · have hempty := sep j i h
        rw [e, disjoint_self_iff_empty] at hempty
        have := size j
        simp [hempty] at this
    refine ⟨(card_image_of_injective _ inj).trans (hS w hw hz), ?_, ?_⟩
    · intro e he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact ⟨subset_univ _,size i⟩
    · intro e he f hf hne
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      obtain ⟨j,_,rfl⟩ := mem_image.mp hf
      exact (lt_or_gt_of_ne (ne_of_apply_ne _ hne)).elim (sep i j) (fun h => (sep j i h).symm)
  · intro Y hY
    obtain ⟨_,w,hw,hz,hbal⟩ := mem_filter.mp hY
    refine ⟨code w,mem_image_of_mem code (mem_filter.mpr ⟨hw,hz⟩),?_⟩
    intro e he hsub
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    let l : Fin (2*d+1) := ⟨2*i.val,by omega⟩
    let r : Fin (2*d+1) := ⟨2*i.val+2,by omega⟩
    have hle : w l ⊆ w r := (path w hw).1 (by simp [l,r,Fin.le_def])
    have heq : w r \ w l = (w r ∩ Y) \ (w l ∩ Y) := by
      change w r \ w l ⊆ Y at hsub
      ext a
      simp only [mem_sdiff,mem_inter]
      constructor
      · exact fun ha => ⟨⟨ha.1,hsub (mem_sdiff.mpr ha)⟩,fun h => ha.2 h.1⟩
      · exact fun ha => ⟨ha.1.1,fun h => ha.2 ⟨h,ha.1.2⟩⟩
    have hc := congrArg Finset.card heq
    rw [card_sdiff_of_subset hle, card_sdiff_of_subset (inter_subset_inter hle (Subset.refl _)),
        (path w hw).2, (path w hw).2] at hc
    have bl := hbal l
    have br := hbal r
    dsimp only [l,r] at bl br hc
    omega
