import AFTD.Prelude

/-!
# kneser_overlap_tail_projection

Topic: combinatorics   Node: 2a5bed3815c9

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Walk reduction for the case of one completely covered point. Tested the class bound in experiment 94490.

Let N+1=2k+s with positive k,s. A finite set D consists of pairs U,V of subsets of [0,N) with U strictly before V. Either U is empty and |V|=k or |U|=s and |V|=k−1. For a<k the number of pairs with more than a members of V in the first 2a+1 positions is at most the number of k-sets whose prefix count is above a or at most a−s (in integer arithmetic).
-/

open Finset in
theorem kneser_overlap_tail_projection (N k s : ℕ) (hk : 0 < k) (hs : 0 < s)
    (n : N+1 = 2*k+s)
    (D : Finset (Finset ℕ × Finset ℕ))
    (legal : ∀ x ∈ D, x.1 ⊆ range N ∧ x.2 ⊆ range N ∧
      (x.1 = ∅ ∧ x.2.card = k ∨ x.1.card = s ∧ x.2.card = k-1) ∧
      ∀ u ∈ x.1, ∀ v ∈ x.2, u < v) :
    let f (x : Finset ℕ × Finset ℕ) := if x.1 = ∅ then x.2 else range N \ (x.1 ∪ x.2)
    ∀ t < k, ((D.filter fun x => t < (x.2 ∩ range (2*t+1)).card).card ≤
      (((range N).powersetCard k).filter fun P =>
        t < (P ∩ range (2*t+1)).card ∨ (P ∩ range (2*t+1)).card+s ≤ t).card) := by
  classical
  intro f t ht
  let J := range (2*t+1)
  let val (P : Finset ℕ) := (P ∩ J).card
  let M := D.filter fun x => t < val x.2
  have dj (x) (hx : x ∈ D) : Disjoint x.1 x.2 := by
    rw [disjoint_left]
    exact fun u hu hv => Nat.lt_irrefl _ ((legal x hx).2.2.2 u hu u hv)
  have part (x) (hx : x ∈ M) :
      f x ∈ (range N).powersetCard k ∧
      (x.1 = ∅ ∧ t < val (f x) ∨ x.1 ≠ ∅ ∧ val (f x)+s ≤ t) := by
    obtain ⟨xd,lt⟩ := mem_filter.mp hx
    obtain ⟨us,vs,e,o⟩ := legal x xd
    rcases e with ⟨e,r⟩|⟨e,r⟩
    · have a : f x = x.2 := if_pos e
      rw [a]
      exact ⟨mem_powersetCard.mpr ⟨vs,r⟩,Or.inl ⟨e,lt⟩⟩
    have ne : x.1 ≠ ∅ := fun h => by rw [h,card_empty] at e; omega
    have uv := union_subset us vs
    have fs : f x = range N \ (x.1 ∪ x.2) := if_neg ne
    have pk : f x ∈ (range N).powersetCard k := by
      rw [fs,mem_powersetCard,card_sdiff_of_subset uv,card_range,card_union_of_disjoint (dj x xd)]
      exact ⟨sdiff_subset,by omega⟩
    refine ⟨pk,Or.inr ⟨ne,?_⟩⟩
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (x.2 ∩ J).card from (Nat.zero_le _).trans_lt lt)
    obtain ⟨hv,vj⟩ := mem_inter.mp hv
    have uj : x.1 ⊆ J := by
      intro u hu
      exact mem_range.mpr ((o u hu v hv).trans (mem_range.mp vj))
    let L := x.1 ∪ (x.2 ∩ J)
    have size : L.card = s + val x.2 := by
      unfold L
      rw [card_union_of_disjoint (disjoint_of_subset_right inter_subset_left (dj x xd)),e]
    have sd : Disjoint L (f x ∩ J) := by
      rw [fs]
      exact disjoint_of_subset_left (union_subset_union (Subset.refl _) inter_subset_left)
        (disjoint_of_subset_right inter_subset_left disjoint_sdiff_self_right)
    have reach : L ∪ (f x ∩ J) ⊆ J :=
      union_subset (union_subset uj inter_subset_right) inter_subset_right
    have b := card_le_card reach
    rw [card_union_of_disjoint sd,size,show J.card = 2*t+1 from card_range _] at b
    change s + val x.2 + val (f x) ≤ 2*t+1 at b
    omega
  apply card_le_card_of_injOn f
  · intro x hx
    obtain ⟨h,a|a⟩ := part x hx
    · exact mem_filter.mpr ⟨h,Or.inl a.2⟩
    exact mem_filter.mpr ⟨h,Or.inr a.2⟩
  intro x hx y hy eq
  obtain ⟨hx₁,hx₂⟩ := part x hx
  obtain ⟨hy₁,hy₂⟩ := part y hy
  rw [eq] at hx₂
  obtain ⟨ux,vx,ex,ox⟩ := legal x (mem_filter.mp hx).1
  obtain ⟨uy,vy,ey,oy⟩ := legal y (mem_filter.mp hy).1
  rcases hx₂ with ⟨x0,a⟩|⟨nx,a⟩
  · rcases hy₂ with ⟨y0,b⟩|⟨_,b⟩
    · exact Prod.ext (x0.trans y0.symm) (by simpa [f,x0,y0] using eq)
    omega
  rcases hy₂ with ⟨_,b⟩|⟨ny,b⟩
  · omega
  have same := congrArg (fun T => range N \ T) eq
  simp only [f,if_neg nx,if_neg ny,Finset.sdiff_sdiff_eq_self (union_subset ux vx),
    Finset.sdiff_sdiff_eq_self (union_subset uy vy)] at same
  have ce : x.1.card = y.1.card := by
    rw [((ex.resolve_left fun z => nx z.1).1),((ey.resolve_left fun z => ny z.1).1)]
  have sub : x.1 ⊆ y.1 := by
    by_contra miss
    obtain ⟨u,hu,no⟩ := not_subset.mp miss
    have rev : ¬ y.1 ⊆ x.1 :=
      fun inc => miss (eq_of_subset_of_card_le inc ce.le).symm.subset
    obtain ⟨v,hv,nv⟩ := not_subset.mp rev
    have a : u ∈ y.2 := (mem_union.mp (same ▸ mem_union_left x.2 hu)).resolve_left no
    have b : v ∈ x.2 := (mem_union.mp (same.symm ▸ mem_union_left y.2 hv)).resolve_left nv
    exact (Nat.lt_asymm (ox u hu v b) (oy v hv u a))
  have eu := eq_of_subset_of_card_le sub ce.ge
  refine Prod.ext eu ?_
  have del (z) (hz : z ∈ M) : (z.1 ∪ z.2) \ z.1 = z.2 := by
    have dis := dj z (mem_filter.mp hz).1
    ext v
    simp only [mem_sdiff,mem_union]
    have sep : v ∈ z.1 → v ∉ z.2 := fun h => disjoint_left.mp dis h
    tauto
  rw [← del x hx,← del y hy,same,eu]
