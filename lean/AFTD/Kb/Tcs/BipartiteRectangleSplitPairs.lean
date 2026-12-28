import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteRectangleDegreeSum

/-!
# bipartite_rectangle_split_pairs

Topic: graphs   Node: 63d8b735b820

Provenance: helper lemma. Helper toward OP-3897, arXiv:2612.27174 §4. Count split row pairs in the graph of diagonals. Inspired by the matching reduction for OP-3190, with integer charges for components in place of rational edge weights.

Let the rows and columns of a Boolean matrix with m rows be half true. Give the true cells two colors using both colors. Let D be a symmetric relation on the rows containing every pair that admits an alternating rectangle with differently colored true corners. Then the number of ordered pairs in D is at least m.
-/

namespace RectangleSplit
open Finset

lemma negate {α : Type} [Fintype α] (p : α → Bool)
    (hp : 2 * (univ.filter (fun i => p i = true)).card = Fintype.card α) :
    2 * (univ.filter (fun i => (!p i) = true)).card = Fintype.card α := by
  have eq := card_filter_add_card_filter_not (s := (univ : Finset α)) (fun i => p i = true)
  rw [card_univ] at eq
  have a : univ.filter (fun i => (!p i) = true) = univ.filter (fun i => ¬p i = true) := by
    ext i
    simp
  rw [a]
  omega

lemma flip {α : Type} [Fintype α] (p q : α → Bool)
    (hp : 2 * (univ.filter (fun i => p i = true)).card = Fintype.card α)
    (hq : 2 * (univ.filter (fun i => q i = true)).card = Fintype.card α) :
    (univ.filter (fun i => p i = true ∧ q i = true)).card =
    (univ.filter (fun i => p i = false ∧ q i = false)).card := by
  classical
  let X := univ.filter (fun i => p i = true)
  let Y := univ.filter (fun i => q i = true)
  have a : univ.filter (fun i => p i = true ∧ q i = true) = X ∩ Y := by
    ext i
    simp [X,Y]
  have b : univ.filter (fun i => p i = false ∧ q i = false) = (X ∪ Y)ᶜ := by
    ext i
    simp [X,Y,not_or]
  rw [a,b,card_compl]
  change 2 * X.card = _ at hp
  change 2 * Y.card = _ at hq
  have eq := card_union_add_card_inter X Y
  omega

lemma swapped {α : Type} [Fintype α] (p q : α → Bool)
    (hp : 2 * (univ.filter (fun i => p i = true)).card = Fintype.card α)
    (hq : 2 * (univ.filter (fun i => q i = true)).card = Fintype.card α) :
    (univ.filter (fun i => p i = true ∧ q i = false)).card =
    (univ.filter (fun i => p i = false ∧ q i = true)).card := by
  simpa using flip p (fun i => !q i) hp (negate q hq)

lemma opposite {α : Type} [Fintype α] (p q : α → Bool)
    (hp : 2 * (univ.filter (fun i => p i = true)).card = Fintype.card α)
    (hq : 2 * (univ.filter (fun i => q i = true)).card = Fintype.card α)
    (x : α) (xp : p x = true) (xq : q x = false) :
    ∃ y, p y = false ∧ q y = true := by
  have pos : 0 < (univ.filter (fun i => p i = true ∧ q i = false)).card :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,xp,xq⟩⟩
  rw [swapped p q hp hq] at pos
  obtain ⟨y,hy⟩ := card_pos.mp pos
  exact ⟨y,(mem_filter.mp hy).2⟩

end RectangleSplit

open Finset in
theorem bipartite_rectangle_split_pairs {m n : ℕ} (A f : Fin m → Fin n → Bool)
    (hr : ∀ i, 2 * (univ.filter (fun j => A i j = true)).card = n)
    (hc : ∀ j, 2 * (univ.filter (fun i => A i j = true)).card = m)
    (varied : ∃ i j k l, A i j = true ∧ A k l = true ∧ f i j ≠ f k l)
    (D : Fin m → Fin m → Prop) [DecidableRel D]
    (sym : ∀ i k, D i k → D k i)
    (sep : ∀ i j k l, A i j = true → A k j = false →
      A k l = true → A i l = false → f i j ≠ f k l → D i k) :
    m ≤ ∑ i, (univ.filter (D i)).card := by
  classical
  by_contra! low
  obtain ⟨z,clean⟩ : ∃ z, ∀ y, ¬D z y := by
    by_contra! none
    have bound : ∑ _i : Fin m, 1 ≤ ∑ i, (univ.filter (D i)).card := by
      apply sum_le_sum
      intro i _
      obtain ⟨y,hy⟩ := none i
      exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
    simp at bound
    omega
  have row (i) : 2 * (univ.filter (fun j => A i j = true)).card =
      Fintype.card (Fin n) := by simpa using hr i
  have col (j) : 2 * (univ.filter (fun i => A i j = true)).card =
      Fintype.card (Fin m) := by simpa using hc j
  have mate (j k) (hj : A z j = true) (hk : A z k = true) : f z j = f z k := by
    have pos : 0 < (univ.filter (fun i => A i j = true ∧ A i k = true)).card :=
      card_pos.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hj,hk⟩⟩
    rw [RectangleSplit.flip _ _ (col j) (col k)] at pos
    obtain ⟨y,hy⟩ := card_pos.mp pos
    obtain ⟨yj,yk⟩ := (mem_filter.mp hy).2
    obtain ⟨l,zl,yl⟩ := RectangleSplit.opposite _ _ (row z) (row y) j hj yj
    have eq1 : f z j = f y l := by
      by_contra h
      exact clean y (sep z j y l hj yj yl zl h)
    have eq2 : f z k = f y l := by
      by_contra h
      exact clean y (sep z k y l hk yk yl zl h)
    exact eq1.trans eq2.symm
  obtain ⟨u,p,v,q,up,vq,neq⟩ := varied
  obtain ⟨w,hw⟩ : ∃ w, A z w = true := by
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le p.val) p.isLt
    have h := hr z
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (univ.filter (fun j => A z j = true)).card by omega)
    exact ⟨j,(mem_filter.mp hj).2⟩
  let S := univ.filter (fun i => ∃ j, A i j = true ∧ f i j ≠ f z w)
  have ne : S.Nonempty := by
    by_cases h : f u p = f z w
    · exact ⟨v,mem_filter.mpr ⟨mem_univ _,q,vq,fun e => neq (h.trans e.symm)⟩⟩
    · exact ⟨u,mem_filter.mpr ⟨mem_univ _,p,up,h⟩⟩
  have common (i j) (ij : A i j = true) (dif : f i j ≠ f z w) : A z j = true := by
    cases h : A z j
    · obtain ⟨k,ik,zk⟩ := RectangleSplit.opposite _ _ (row i) (row z) j ij h
      exact (clean i (sym i z (sep i j z k ij h zk ik (by rw [mate k w zk hw]; exact dif)))).elim
    · rfl
  have two (i) (hi : i ∈ S) : 2 ≤ (univ.filter (D i)).card := by
    obtain ⟨j,ij,dif⟩ := (mem_filter.mp hi).2
    have zj := common i j ij dif
    have iz : i ≠ z := by
      intro eq
      subst i
      exact dif (mate j w ij hw)
    have pos : 0 < (univ.filter (fun k => A i k = true ∧ A z k = true)).card :=
      card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,ij,zj⟩⟩
    rw [RectangleSplit.flip _ _ (row i) (row z)] at pos
    obtain ⟨k,hk⟩ := card_pos.mp pos
    obtain ⟨ik,zk⟩ := (mem_filter.mp hk).2
    have sub : ({i,z} : Finset (Fin m)) ⊆
        univ.filter (fun y => A y j = true ∧ A y k = false) := by
      intro y hy
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl
      · exact mem_filter.mpr ⟨mem_univ _,ij,ik⟩
      · exact mem_filter.mpr ⟨mem_univ _,zj,zk⟩
    have both := card_le_card sub
    rw [card_insert_of_notMem (by simpa using iz),card_singleton] at both
    rw [RectangleSplit.swapped _ _ (col j) (col k)] at both
    refine both.trans (card_le_card ?_)
    intro y hy
    obtain ⟨yj,yk⟩ := (mem_filter.mp hy).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,sep i j y k ij yj yk ik ?_⟩
    intro same
    have other := common y k yk (by rw [← same]; exact dif)
    simp [other] at zk
  let r := m/2
  have many (i) (hi : i ∈ S) : r+1 ≤ S.card + (Sᶜ.filter (D i)).card := by
    obtain ⟨j,ij,dif⟩ := (mem_filter.mp hi).2
    let Y := univ.filter (fun y => A y j = false)
    have yr : Y.card = r := by
      have e := RectangleSplit.negate _ (col j)
      simp at e
      unfold r Y
      omega
    have sub : insert i Y ⊆ S ∪ Sᶜ.filter (D i) := by
      intro y hy
      by_cases ys : y ∈ S
      · exact mem_union_left _ ys
      rcases mem_insert.mp hy with rfl|hy
      · exact (ys hi).elim
      have yj := (mem_filter.mp hy).2
      obtain ⟨k,ik,yk⟩ := RectangleSplit.opposite _ _ (row i) (row y) j ij yj
      refine mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr ys,sep i j y k ij yj yk ik ?_⟩)
      intro eq
      exact ys (mem_filter.mpr ⟨mem_univ _,k,yk,by rw [← eq]; exact dif⟩)
    have b := (card_le_card sub).trans (card_union_le _ _)
    rw [card_insert_of_notMem (by simp [Y,ij]),yr] at b
    exact b
  have lower := bipartite_rectangle_degree_sum D S r sym ne two many
  have := hc w
  unfold r at lower
  omega
