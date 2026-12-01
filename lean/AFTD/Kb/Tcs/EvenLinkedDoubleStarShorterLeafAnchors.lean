import AFTD.Prelude
import AFTD.Kb.Tcs.EvenLinkedDoubleStar
import AFTD.Kb.Tcs.EvenLinkedDoubleStarLeavesOnSpine

/-!
# even_linked_double_star_shorter_leaf_anchors

Topic: combinatorics   Node: 7c59c30edbe1

Provenance: helper lemma. Structural reductions for OP-1853 from https://arxiv.org/abs/2611.19632, particularly its polarized pair and shorter-tree construction. The diagonal even-cycle input, where assumed, is the upper bound in https://doi.org/10.1016/0012-365X(74)90151-4.

A shorter monochromatic linked tree with n+2 and m leaves at opposite ends of a spine on 2p−2 vertices yields n+1 fixed large leaves and a second center of the opposite color if the full tree is absent. Every exterior vertex of the shorter copy has some neighbor among the fixed leaves in the opposite color.
-/

open SimpleGraph Classical Fin.NatCast
open scoped BigOperators
private theorem ds1321_shorter_leaf_anchors_list_copy {V : Type*} [DecidableEq V] (G : SimpleGraph V) (p n m : ℕ)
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

theorem even_linked_double_star_shorter_leaf_anchors {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (p n m : ℕ) (hp : 2 ≤ p) (u v z : V) (T : List V) (X Y : Finset V)
    (hlen : (u::v::T).length=2*(p-1)) (hn : (u::v::T).Nodup) (hpath : (u::v::T).IsChain G.Adj)
    (hend : (v::T).getLast?=some z) (hX : X.card=n+2) (hY : Y.card=m) (hXY : Disjoint X Y)
    (hx : ∀ x∈X, x∉u::v::T ∧ G.Adj u x) (hy : ∀ y∈Y, y∉u::v::T ∧ G.Adj z y)
    (noTree : ¬ (even_linked_double_star p n m).IsContained G) :
    ∃ A ⊆ X, A.card=n+1 ∧ ∃ b, b∉A ∧ b≠u ∧ (b=v ∨ b∈X) ∧
      (∀ a∈A, Gᶜ.Adj b a) ∧
      ∀ w, w∉u::v::T → w∉X → w∉Y → ∃ a∈A, Gᶜ.Adj w a := by
  classical
  have vu : v≠u := fun he => (List.nodup_cons.mp hn).1 (by rw [←he]; simp)
  have notmem (w) (hw : w∈X) : w≠u ∧ w≠v ∧ w∉T := by simpa using (hx _ hw).1
  have ext (A : Finset V) (sub : A⊆X) (size : A.card=n+1) (w : V)
      (wp : w∉u::v::T) (wx : w∉X) (wy : w∉Y) : ∃ a∈A, Gᶜ.Adj w a := by
    by_contra! ha
    have wa a (ha' : a∈A) : G.Adj w a := by
      by_contra hh
      exact ha a ha' ⟨fun he => wx (he ▸ sub ha'),hh⟩
    obtain ⟨a,am⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    have ax := sub am
    apply noTree
    apply ds1321_shorter_leaf_anchors_list_copy G p n m (by omega) (w::a::u::v::T) (by simp at hlen ⊢; omega)
      (by simp only [List.nodup_cons,List.mem_cons,not_or] at *; grind)
      (by apply List.IsChain.cons_cons (wa a am); exact List.IsChain.cons_cons (hx a ax).2.symm hpath)
      w z rfl (by simpa only [List.getLast?_cons_cons] using hend)
      (A.erase a) Y (by rw [Finset.card_erase_of_mem am]; omega) hY.ge
      (Finset.disjoint_left.mpr fun x h y => Finset.disjoint_left.mp hXY (sub (Finset.mem_erase.mp h).2) y)
    · intro x h; obtain ⟨ne,mA⟩ := Finset.mem_erase.mp h
      exact ⟨by simp [ne,(hx x (sub mA)).1,show x≠w by rintro rfl; exact wx (sub mA)],wa x mA⟩
    · intro y h
      have ya : y≠a := fun he => Finset.disjoint_left.mp hXY ax (he ▸ h)
      have yw : y≠w := by rintro rfl; exact wy h
      exact ⟨by simp [yw,ya,(hy y h).1],(hy y h).2⟩
  by_cases vhit : ∃ x∈X, G.Adj v x
  · obtain ⟨x,xm,vx⟩ := vhit
    let A := X.erase x
    have sub : A⊆X := Finset.erase_subset .. 
    have size : A.card=n+1 := by simp [A,Finset.card_erase_of_mem xm,hX]
    refine ⟨A,sub,size,x,by simp [A],(notmem x xm).1,Or.inr xm,?_,ext A sub size⟩
    intro a am
    obtain ⟨ax,ahX⟩ := Finset.mem_erase.mp am
    refine ⟨ax.symm,?_⟩
    intro red
    apply noTree
    let L := A.erase a
    have hls : L⊆X := (Finset.erase_subset ..).trans sub
    have hT := List.nodup_cons.mp hn
    have hnew : (u::a::x::v::T).Nodup := by
      have xa := notmem x xm; have aa := notmem a ahX
      simp only [List.nodup_cons,List.mem_cons,not_or] at hn ⊢; grind
    apply ds1321_shorter_leaf_anchors_list_copy G p n m (by omega) (u::a::x::v::T) (by simp at hlen ⊢; omega) hnew
      (List.IsChain.cons_cons (hx a ahX).2 (List.IsChain.cons_cons red.symm (List.IsChain.cons_cons vx.symm hpath.tail)))
      u z rfl (by simpa only [List.getLast?_cons_cons] using hend) L Y
      (by dsimp [L]; rw [Finset.card_erase_of_mem am,size]; omega) hY.ge
      (Finset.disjoint_left.mpr fun y h y' => Finset.disjoint_left.mp hXY (hls h) y')
    · intro w hw
      have ha' := (Finset.mem_erase.mp hw).1
      have hx' := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      have old := (hx w (hls hw)).1
      simp only [List.mem_cons,not_or] at old
      exact ⟨by simp [old,ha',hx'],(hx w (hls hw)).2⟩
    · intro w hw
      have off (a) (ha : a∈X) : w≠a := by rintro rfl; exact Finset.disjoint_left.mp hXY ha hw
      have old := (hy w hw).1; simp only [List.mem_cons,not_or] at old
      exact ⟨by simp [old,off _ ahX,off _ xm],(hy w hw).2⟩
  · obtain ⟨A,sub,size⟩ := Finset.exists_subset_card_eq (show n+1 ≤ X.card by omega)
    refine ⟨A,sub,size,v,fun h => (notmem v (sub h)).2.1 rfl,vu,Or.inl rfl,?_,ext A sub size⟩
    intro a h; exact ⟨(notmem a (sub h)).2.1.symm,fun e => vhit ⟨a,sub h,e⟩⟩
