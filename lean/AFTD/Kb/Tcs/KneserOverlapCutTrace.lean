import AFTD.Prelude

/-!
# kneser_overlap_cut_trace

Topic: combinatorics   Node: f8ea200414f3

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

Let P,Q be cross-intersecting families of k-sets. Suppose a set U has size at least 2k−1 and every move into a vacant position of U from outside U preserves membership in P. Then P and Q have cross-intersecting traces on U.
-/

open Finset in
theorem kneser_overlap_cut_trace {k : ℕ} (U : Finset ℕ) (P Q : Finset (Finset ℕ))
    (big : 2*k ≤ U.card+1)
    (up : ∀ X ∈ P, X.card = k) (uq : ∀ Y ∈ Q, Y.card = k)
    (cross : ∀ A ∈ P, ∀ B ∈ Q, ¬Disjoint A B)
    (move : ∀ i ∈ U, ∀ j ∉ U, ∀ A ∈ P, j ∈ A → i ∉ A → insert i (A.erase j) ∈ P) :
    ∀ A ∈ P, ∀ B ∈ Q, ¬Disjoint (A ∩ U) (B ∩ U) := by
  intro A a B b d
  let E := P.filter fun X => Disjoint (X ∩ U) (B ∩ U)
  obtain ⟨X,hx,mn⟩ := exists_min_image E (fun X => (X ∩ B).card)
    ⟨A,mem_filter.mpr ⟨a,d⟩⟩
  obtain ⟨x,dx⟩ := mem_filter.mp hx
  obtain ⟨j,jx,jb⟩ := not_disjoint_iff.mp (cross X x B b)
  have ju : j ∉ U := fun e => Finset.disjoint_left.mp dx (mem_inter.mpr ⟨jx,e⟩)
    (mem_inter.mpr ⟨jb,e⟩)
  have ex : ¬ U ⊆ X ∪ B := by
    intro h
    have strict : U ⊂ X ∪ B := ⟨h,fun h' => ju (h' (mem_union_left _ jx))⟩
    have := card_lt_card strict
    have sz := card_union_add_card_inter X B
    have pos := card_pos.mpr (show (X ∩ B).Nonempty from ⟨j,mem_inter.mpr ⟨jx,jb⟩⟩)
    have sx := up X x
    have sb := uq B b
    omega
  obtain ⟨i,iu,ne⟩ := not_subset.mp ex
  have ix : i ∉ X := fun e => ne (mem_union_left _ e)
  have ib : i ∉ B := fun e => ne (mem_union_right _ e)
  let Y := insert i (X.erase j)
  have less : Y ∩ B ⊂ X ∩ B := by
    refine ⟨?_,fun h => ?_⟩
    · intro z hz
      obtain ⟨u,v⟩ := mem_inter.mp hz
      rcases mem_insert.mp u with e|e
      · subst z
        contradiction
      exact mem_inter.mpr ⟨(mem_erase.mp e).2,v⟩
    · have jy := (mem_inter.mp (h (mem_inter.mpr ⟨jx,jb⟩))).1
      exact (mem_insert.mp jy).elim (fun e => ju (e.symm ▸ iu)) (fun e => (mem_erase.mp e).1 rfl)
  have yy : Y ∈ E := by
    refine mem_filter.mpr ⟨move i iu j ju X x jx ix,Finset.disjoint_left.mpr ?_⟩
    intro z hz hz'
    have m := less.1 (mem_inter.mpr ⟨(mem_inter.mp hz).1,(mem_inter.mp hz').1⟩)
    exact Finset.disjoint_left.mp dx (mem_inter.mpr ⟨(mem_inter.mp m).1,(mem_inter.mp hz).2⟩) hz'
  exact (Nat.not_lt_of_le (mn Y yy)) (card_lt_card less)
