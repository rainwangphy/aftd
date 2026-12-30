import AFTD.Prelude
import AFTD.Kb.Tcs.KneserBipartiteMissCount

/-!
# kneser_covered_endpoint_count

Topic: combinatorics   Node: faf94cfc35d3

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Walk reduction for the case of one completely covered point. Tested the class bound in experiment 94490.

For N+1=2k+s with s positive and a<k, count the k-subsets of [0,N) with more than a or at most a−s members in the initial block of size 2a+1 (using integer subtraction). This count plus kneser_bipartite_miss_count k s a equals C(N,k).
-/

open Finset in
theorem kneser_covered_endpoint_count {N k s : ℕ} (n : N+1 = 2*k+s) (hs : 0 < s)
    (a : ℕ) (ha : a < k) :
    (((range N).powersetCard k).filter fun P => a < (P ∩ range (2*a+1)).card ∨
        (P ∩ range (2*a+1)).card+s ≤ a).card + kneser_bipartite_miss_count k s a =
        N.choose k := by
  classical
  let L := range (2*a+1)
  let U := range N \ L
  let W := (range N).powersetCard k
  let val (P : Finset ℕ) := (P ∩ L).card
  let good (P) := a < val P ∨ val P+s ≤ a
  let bad := W.filter fun P => ¬ good P
  have left : L ⊆ range N := range_mono (by omega)
  have lc : L.card = 2*a+1 := card_range _
  have uc : U.card = 2*(k-a)+s-2 := by
    unfold U
    rw [card_sdiff_of_subset left,lc,card_range]
    omega
  have dj : Disjoint L U := disjoint_sdiff_self_right
  let f (P : Finset ℕ) := a-val P
  have level (i) (hi : i ∈ range (min s (a+1))) :
      (bad.filter fun P => f P = i).card =
      (2*a+1).choose (a-i) * (2*(k-a)+s-2).choose (k-a+i) := by
    have il := mem_range.mp hi
    let parts := L.powersetCard (a-i) ×ˢ U.powersetCard (k-a+i)
    let join (p : Finset ℕ × Finset ℕ) := p.1 ∪ p.2
    have data (p) (hp : p ∈ parts) : p.1 ⊆ L ∧ p.1.card = a-i ∧
        p.2 ⊆ U ∧ p.2.card = k-a+i := by
      simpa only [parts,mem_product,mem_powersetCard,and_assoc] using hp
    have first (p) (hp : p ∈ parts) : join p ∩ L = p.1 := by
      obtain ⟨u,_,v,_⟩ := data p hp
      ext x
      simp only [join,mem_inter,mem_union]
      exact ⟨fun h => h.1.resolve_right (fun e => disjoint_left.mp dj h.2 (v e)),
        fun h => ⟨Or.inl h,u h⟩⟩
    have second (p) (hp : p ∈ parts) : join p ∩ U = p.2 := by
      obtain ⟨u,_,v,_⟩ := data p hp
      ext x
      simp only [join,mem_inter,mem_union]
      exact ⟨fun h => h.1.resolve_left (fun e => disjoint_left.mp dj (u e) h.2),
        fun h => ⟨Or.inr h,v h⟩⟩
    have eq : bad.filter (fun P => f P = i) = parts.image join := by
      ext P
      constructor
      · intro h
        obtain ⟨hb,eq⟩ := mem_filter.mp h
        obtain ⟨hw,ng⟩ := mem_filter.mp hb
        obtain ⟨sub,sz⟩ := mem_powersetCard.mp hw
        have split : (P ∩ L) ∪ (P ∩ U) = P := by
          rw [← inter_union_distrib_left,union_sdiff_of_subset left,inter_eq_left.mpr sub]
        have dis : Disjoint (P ∩ L) (P ∩ U) := disjoint_of_subset_left inter_subset_right
          (disjoint_of_subset_right inter_subset_right dj)
        have card := card_union_of_disjoint dis
        rw [split,sz] at card
        unfold good at ng
        unfold f at eq
        unfold val at eq ng
        refine mem_image.mpr ⟨(P ∩ L,P ∩ U),mem_product.mpr
          ⟨mem_powersetCard.mpr ⟨inter_subset_right,?_⟩,
           mem_powersetCard.mpr ⟨inter_subset_right,?_⟩⟩,split⟩
        · change (P ∩ L).card = a-i
          omega
        · change (P ∩ U).card = k-a+i
          omega
      · intro h
        obtain ⟨p,hp,rfl⟩ := mem_image.mp h
        obtain ⟨u,a',v,b'⟩ := data p hp
        have valp : val (join p) = a-i := by unfold val; rw [first p hp,a']
        have mem : join p ∈ W := by
          refine mem_powersetCard.mpr ⟨union_subset (Subset.trans u left)
            (Subset.trans v sdiff_subset),?_⟩
          unfold join
          rw [card_union_of_disjoint (disjoint_of_subset_left u (disjoint_of_subset_right v dj))]
          omega
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem,by unfold good; omega⟩,by unfold f; omega⟩
    rw [eq,card_image_of_injOn]
    · unfold parts
      rw [card_product,card_powersetCard,card_powersetCard,lc,uc]
    · intro p hp q hq e
      exact Prod.ext (by rw [← first p hp,← first q hq,e])
        (by rw [← second p hp,← second q hq,e])
  have cnt : bad.card = kneser_bipartite_miss_count k s a := by
    have m : (bad : Set (Finset ℕ)).MapsTo f (range (min s (a+1))) := by
      intro P hP
      have ng : ¬good P := (mem_filter.mp hP).2
      unfold good at ng
      apply mem_range.mpr
      unfold f
      omega
    rw [card_eq_sum_card_fiberwise m]
    exact sum_congr rfl level
  change (W.filter good).card + _ = _
  rw [← cnt]
  unfold bad
  rw [card_filter_add_card_filter_not,show W.card = N.choose k by simp [W]]
