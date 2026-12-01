import AFTD.Prelude
import AFTD.Kb.Tcs.EvenLinkedDoubleStar
import AFTD.Kb.Tcs.EvenLinkedDoubleStarLeavesOnSpine
import AFTD.Kb.Tcs.EvenLinkedDoubleStarShorterLeafAnchors

/-!
# even_linked_double_star_one_leaf_cut

Topic: combinatorics   Node: a9dd6b22ea37

Provenance: helper lemma. Structural reductions for OP-1853 from https://arxiv.org/abs/2611.19632, particularly its polarized pair and shorter-tree construction. The diagonal even-cycle input, where assumed, is the upper bound in https://doi.org/10.1016/0012-365X(74)90151-4.

In a fixed shorter tree with n+1 large-end leaves, absence of a red target and a polarized pair forces each exterior vertex to be blue-adjacent to both first spine vertices and to have at least two red neighbors among the large leaves.
-/

open SimpleGraph Classical Fin.NatCast
open scoped BigOperators
private theorem ds1321_one_leaf_cut_list_copy {V : Type*} [DecidableEq V] (G : SimpleGraph V) (p n m : ℕ)
    (hk : 0 < p) (P : List V) (plen : P.length=2*p) (pn : P.Nodup) (path : P.IsChain G.Adj)
    (u z : V) (first : P.head?=some u) (last : P.getLast?=some z)
    (L R : Finset V) (ln : n ≤ L.card) (rm : m ≤ R.card) (lr : Disjoint L R)
    (leaves : ∀ x∈L, x∉P ∧ G.Adj u x) (ends : ∀ x∈R, x∉P ∧ G.Adj z x) :
    (even_linked_double_star p n m).IsContained G := by
  let e : Fin (2*p) ↪ V := ⟨fun i => P.get ⟨i.val,by omega⟩,fun i j h =>
    Fin.ext (congrArg (fun z : Fin P.length => z.val) (pn.injective_get h))⟩
  have ed i j (hij : i.val+1=j.val) : G.Adj (e i) (e j) := by
    have he := List.isChain_iff_getElem.mp path i.val (by omega)
    change G.Adj P[i.val] P[j.val]; simpa only [hij] using he
  have h0 : e ⟨0,by omega⟩=u := by
    cases P with
    | nil => simp at first
    | cons v l => exact Option.some.inj first
  have pne : P≠[] := by rintro rfl; simp at first
  have h1 : e ⟨2*p-1,by omega⟩=z := by
    rw [List.getLast?_eq_getLast_of_ne_nil pne] at last
    have he : (⟨2*p-1,by omega⟩ : Fin P.length)=⟨P.length-1,by omega⟩ := Fin.ext (by dsimp; omega)
    change P.get _=z; rw [he]; simpa only [List.getLast_eq_getElem, List.get_eq_getElem] using Option.some.inj last
  apply even_linked_double_star_leaves_on_spine G p n m hk e ed L R ln rm
    (by rw [Finset.card_union_of_disjoint lr]; omega)
  · intro x hx
    refine ⟨?_,h0 ▸ (leaves _ hx).2⟩; rintro ⟨i,rfl⟩; exact (leaves _ hx).1 (List.get_mem ..)
  · intro x hx
    refine ⟨?_,h1 ▸ (ends _ hx).2⟩; rintro ⟨i,rfl⟩; exact (ends _ hx).1 (List.get_mem ..)

theorem even_linked_double_star_one_leaf_cut {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p n m : ℕ) (hp : 2 ≤ p) (u v z : V) (T : List V) (X Y : Finset V)
    (hlen : (u::v::T).length=2*(p-1)) (hn : (u::v::T).Nodup) (path : (u::v::T).IsChain G.Adj)
    (last : (v::T).getLast?=some z) (hc : X.card=n+1) (hyc : Y.card=m) (dis : Disjoint X Y)
    (xl : ∀ x∈X, x∉u::v::T ∧ G.Adj u x) (yl : ∀ y∈Y, y∉u::v::T ∧ G.Adj z y)
    (noTree : ¬(even_linked_double_star p n m).IsContained G)
    (noPair : ∀ r b : V, ∀ A : Finset V, (∀ a∈A, G.Adj r a) → (∀ a∈A, Gᶜ.Adj b a) → A.card ≤ n) :
    (∃ x∈X, G.Adj v x) ∧ ∀ w, w∉u::v::T → w∉X → w∉Y →
      Gᶜ.Adj u w ∧ Gᶜ.Adj v w ∧ 2 ≤ (X.filter (G.Adj w)).card := by
  classical
  have vu : v≠u := fun e => (List.nodup_cons.mp hn).1 (by simp [e])
  have uv := (List.isChain_cons_cons.mp path).1
  have vx : v∉X := fun h => (xl v h).1 (by simp)
  have see (w) (wx : w∉X) : ∃ a∈X, G.Adj w a := by
    by_contra! neg
    have size := noPair u w X (fun a h => (xl a h).2)
      (fun a h => ⟨fun e => wx (e ▸ h),neg a h⟩)
    omega
  refine ⟨see v vx,?_⟩
  intro w wp wx wy
  have wu : w≠u := fun e => wp (by simp [e])
  have wv : w≠v := fun e => wp (by simp [e])
  have uw : Gᶜ.Adj u w := by
    refine ⟨wu.symm,?_⟩
    intro e
    have xw : (insert w X).card=n+2 := by rw [Finset.card_insert_of_notMem wx,hc]
    obtain ⟨A,sub,ac,b,_,_,_,blue,_⟩ := even_linked_double_star_shorter_leaf_anchors G p n m hp u v z T
      (insert w X) Y hlen hn path last xw hyc (Finset.disjoint_left.mpr fun i h iy =>
        (Finset.mem_insert.mp h).elim (fun eq => wy (eq ▸ iy)) (fun h => Finset.disjoint_left.mp dis h iy))
      (by intro a h; rcases Finset.mem_insert.mp h with h|h; exact h ▸ ⟨wp,e⟩; exact xl a h) yl noTree
    have bound := noPair u b A (fun i h => by
      rcases Finset.mem_insert.mp (sub h) with eq|h
      · exact eq ▸ e
      · exact (xl i h).2) blue
    omega
  obtain ⟨a,ha,wa⟩ := see w wx
  have vw : Gᶜ.Adj v w := by
    refine ⟨wv.symm,?_⟩
    intro edge
    apply noTree
    let P := u::a::w::v::T
    have ap := (xl a ha).1
    have aw : a≠w := fun e => wx (e ▸ ha)
    have off (s : V) (sP : s∉u::v::T) (sa : s≠a) (sw : s≠w) : s∉P := by
      simp only [P,List.mem_cons,not_or] at sP ⊢; tauto
    refine ds1321_one_leaf_cut_list_copy G p n m (by omega) P (by simp only [P,List.length_cons] at hlen ⊢; omega)
      (by simp only [P,List.nodup_cons,List.mem_cons,not_or] at hn ap wp ⊢; grind)
      (List.IsChain.cons_cons (xl a ha).2 (List.IsChain.cons_cons wa.symm
        (List.IsChain.cons_cons edge.symm (List.isChain_cons_cons.mp path).2))) u z rfl
      (by simpa only [P,List.getLast?_cons_cons] using last) (X.erase a) Y (by rw [Finset.card_erase_of_mem ha]; omega)
      hyc.ge (dis.mono_left (Finset.erase_subset ..)) ?_ ?_
    · intro s h; obtain ⟨sa,sx⟩ := Finset.mem_erase.mp h
      exact ⟨off s (xl s sx).1 sa (fun e => wx (e ▸ sx)),(xl s sx).2⟩
    · intro s sy
      exact ⟨off s (yl s sy).1 (fun e => Finset.disjoint_left.mp dis ha (e ▸ sy)) (fun e => wy (e ▸ sy)),(yl s sy).2⟩
  refine ⟨uw,vw,?_⟩
  let B := X.filter (fun a => ¬G.Adj w a)
  have bv : v∉B := fun h => vx (Finset.mem_filter.mp h).1
  have bound := noPair u w (insert v B) (by
    intro a h; rcases Finset.mem_insert.mp h with eq|h
    · exact eq ▸ uv
    · exact (xl a (Finset.mem_filter.mp h).1).2) (by
    intro a h; rcases Finset.mem_insert.mp h with eq|h
    · exact eq ▸ vw.symm
    · exact ⟨fun e => wx (e ▸ (Finset.mem_filter.mp h).1),(Finset.mem_filter.mp h).2⟩)
  rw [Finset.card_insert_of_notMem bv] at bound
  have sum := Finset.card_filter_add_card_filter_not (s:=X) (p:=G.Adj w)
  change (X.filter (G.Adj w)).card+B.card=X.card at sum
  omega
