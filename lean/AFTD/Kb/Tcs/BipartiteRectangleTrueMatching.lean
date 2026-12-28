import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteRectangleSplitPairs
import AFTD.Kb.Tcs.BipartiteBalancedBlocksMatching

/-!
# bipartite_rectangle_true_matching

Topic: graphs   Node: 8ffbf95dbc08

Provenance: helper lemma. Helper toward OP-3897, arXiv:2612.27174 §4. Count split row pairs in the graph of diagonals. Inspired by the matching reduction for OP-3190, with integer charges for components in place of rational edge weights.

A Boolean matrix has a positive number of rows and has half of each row and column true. The graph on all true cells joining pairs whose two opposite rectangle corners are false has a perfect matching. There is no capacity constraint on the false cells in this lemma.
-/

set_option maxHeartbeats 1200000

open Finset in
theorem bipartite_rectangle_count_product {m : ℕ} {W : Type}
    [Fintype W] [DecidableEq W]
    (L R : Fin m × Fin m → Finset W) (C : Finset W)
    (D : Fin m → Fin m → Prop) [DecidableRel D]
    (h : ∀ i k, D i k → ∃ a ∈ L (i,k), ∃ b ∈ R (i,k),
        (a ∈ C ∧ b ∉ C) ∨ (b ∈ C ∧ a ∉ C))
    (low : m ≤ ∑ i, (univ.filter (D i)).card) :
    m ≤ (univ.filter fun p => ∃ u ∈ L p, ∃ v ∈ R p,
        (u ∈ C ∧ v ∉ C) ∨ (v ∈ C ∧ u ∉ C)).card := by
  have eq : (univ.filter fun p : Fin m × Fin m => D p.1 p.2).card =
        ∑ i, (univ.filter (D i)).card := by
    have cnt {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
        (univ.filter p).card = ∑ i, if p i then 1 else 0 := by rw [← sum_filter]; simp
    simp only [cnt,Fintype.sum_prod_type]
  rw [← eq] at low
  apply le_trans low
  apply card_le_card
  rintro ⟨i,k⟩ hp
  exact mem_filter.mpr ⟨mem_univ _, h i k (mem_filter.mp hp).2⟩

open Finset in
theorem bipartite_rectangle_true_matching {m n : ℕ} (hm : 0 < m)
    (A : Fin m → Fin n → Bool)
    (hr : ∀ i, 2 * (univ.filter (fun j => A i j = true)).card = n)
    (hc : ∀ j, 2 * (univ.filter (fun i => A i j = true)).card = m)
    (G : SimpleGraph {x : Fin m × Fin n // A x.1 x.2 = true})
    (adj : ∀ a b, G.Adj a b ↔ A a.val.1 b.val.2 = false ∧ A b.val.1 a.val.2 = false) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  let W := {x : Fin m × Fin n // A x.1 x.2 = true}
  let L := fun (p : Fin m × Fin m) =>
    univ.filter fun a : W => a.val.1 = p.1 ∧ A p.2 a.val.2 = false
  let R := fun (p : Fin m × Fin m) => L p.swap
  have size (i k) : (L (i,k)).card =
      (univ.filter fun j => A i j = true ∧ A k j = false).card := by
    apply card_bij (fun a _ => a.val.2)
    · intro a ha
      obtain ⟨hi,hk⟩ := (mem_filter.mp ha).2
      exact mem_filter.mpr ⟨mem_univ _,by change a.val.1 = i at hi; rw [← hi]; exact a.property,hk⟩
    · intro a ha b hb eq
      exact Subtype.ext (Prod.ext (((mem_filter.mp ha).2.1).trans (mem_filter.mp hb).2.1.symm) eq)
    · intro j hj
      obtain ⟨x,y⟩ := (mem_filter.mp hj).2
      exact ⟨⟨(i,j),x⟩,mem_filter.mpr ⟨mem_univ _,rfl,y⟩,rfl⟩
  have even : Even (Fintype.card W) := by
    let B := fun j => univ.filter fun i => A i j = true
    have sz : Fintype.card W = ∑ j, (B j).card := by
      change Fintype.card {x : Fin m × Fin n // A x.1 x.2 = true} = _
      rw [Fintype.card_subtype]
      have cnt {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
          (univ.filter p).card = ∑ i, if p i then 1 else 0 := by rw [← sum_filter]; simp
      simp only [B,cnt]
      rw [Fintype.sum_prod_type,sum_comm]
    have hn := hr ⟨0,hm⟩
    have b : ∀ j, (B j).card = m/2 := by
      intro j
      unfold B
      have := hc j
      omega
    rw [sz]
    simp only [b,sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
    exact (show Even n from ⟨(univ.filter (fun j => A ⟨0,hm⟩ j = true)).card,by simpa [two_mul] using hn.symm⟩).mul_right _
  apply bipartite_balanced_blocks_matching G L R m hm even
  · rintro ⟨i,k⟩
    change (L (i,k)).card = (L (k,i)).card
    rw [size,size]
    have eq := RectangleSplit.swapped (A i) (A k) (by simpa using hr i) (by simpa using hr k)
    rw [eq]
    congr 1
    ext j
    simp [and_comm]
  · rintro ⟨i,k⟩ a ha b hb
    obtain ⟨ai,ak⟩ := (mem_filter.mp ha).2
    obtain ⟨bk,bi⟩ := (mem_filter.mp hb).2
    exact (adj a b).mpr ⟨by rw [ai]; exact bi,by rw [bk]; exact ak⟩
  · intro a
    let Y := univ.filter fun i => A i a.val.2 = false
    have sub : (univ.filter fun p => a ∈ L p ∪ R p) ⊆
        (Y.image fun i => (a.val.1,i)) ∪ (Y.image fun i => (i,a.val.1)) := by
      rintro ⟨i,k⟩ hp
      rcases mem_union.mp (mem_filter.mp hp).2 with hh|hh
      · obtain ⟨ai,ak⟩ := (mem_filter.mp hh).2
        exact mem_union_left _ (mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,ak⟩,Prod.ext ai rfl⟩)
      · obtain ⟨ak,ai⟩ := (mem_filter.mp hh).2
        exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ai⟩,Prod.ext rfl ak⟩)
    have h : 2*Y.card=m := by
      simpa [Y] using RectangleSplit.negate (fun i => A i a.val.2) (by simpa using hc a.val.2)
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      ((Nat.add_le_add card_image_le card_image_le).trans (by rw [← two_mul,h])))
  · intro C odd proper
    let D := fun i k => ∃ a ∈ L (i,k), ∃ b ∈ R (i,k),
      (a ∈ C ∧ b ∉ C) ∨ (b ∈ C ∧ a ∉ C)
    let f (i : Fin m) (j : Fin n) := if h : A i j = true then decide ((⟨(i,j),h⟩ : W) ∈ C) else false
    have var : ∃ i j k l, A i j = true ∧ A k l = true ∧ f i j ≠ f k l := by
      have live : C.Nonempty := card_pos.mp (by obtain ⟨u,e⟩ := odd; omega)
      obtain ⟨⟨⟨i,j⟩,ij⟩,x⟩ := live
      have out : ∃ b, b ∉ C := by
        by_contra! h
        exact proper (eq_univ_of_forall h)
      obtain ⟨⟨⟨k,l⟩,kl⟩,y⟩ := out
      exact ⟨i,j,k,l,ij,kl,by simp [f,ij,kl,x,y]⟩
    have sym (i k) (h : D i k) : D k i := by
      obtain ⟨a,ha,b,hb,e⟩ := h
      exact ⟨b,hb,a,ha,e.symm⟩
    have sep (i j k l) (ij : A i j = true) (kj : A k j = false)
        (kl : A k l = true) (il : A i l = false) (diff : f i j ≠ f k l) : D i k := by
      refine ⟨⟨(i,j),ij⟩,mem_filter.mpr ⟨mem_univ _,rfl,kj⟩,
        ⟨(k,l),kl⟩,mem_filter.mpr ⟨mem_univ _,rfl,il⟩,?_⟩
      by_cases x : (⟨(i,j),ij⟩ : W) ∈ C
      · left
        refine ⟨x,fun y => diff ?_⟩
        simp [f,ij,kl,x,y]
      · right
        refine ⟨?_,x⟩
        by_contra y
        apply diff
        simp [f,ij,kl,x,y]
    exact bipartite_rectangle_count_product L R C D (fun _ _ h => h)
      (bipartite_rectangle_split_pairs A f hr hc var D sym sep)
