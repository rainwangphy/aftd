import AFTD.Prelude
import AFTD.Kb.Tcs.EvenLinkedDoubleStar

/-!
# even_linked_double_star_smaller_arm_subgraph

Topic: combinatorics   Node: 60bcc8bda042

Provenance: helper lemma. https://arxiv.org/abs/2611.19632; subgraph relation for the tree in OP-1853.

For any natural p, n and m≤M, the linked double star with m leaves on the smaller arm is a subgraph of the one with M leaves on that arm. The other arm size n and the path order 2p are unchanged.
-/

open SimpleGraph Classical
open scoped BigOperators

private theorem ds_copy_of_arrays {V : Type*} {G : SimpleGraph V} {p n m : ℕ}
    (path : Fin (2*p) → V) (left : Fin n → V) (right : Fin m → V)
    (hinj : Function.Injective (Sum.elim path (Sum.elim left right)))
    (hp : ∀ i j : Fin (2*p), i.val+1=j.val → G.Adj (path i) (path j))
    (hl : ∀ i : Fin (2*p), i.val=0 → ∀ l, G.Adj (path i) (left l))
    (hr : ∀ i : Fin (2*p), i.val+1=2*p → ∀ l, G.Adj (path i) (right l)) :
    (even_linked_double_star p n m).IsContained G := by
  let f := Sum.elim path (Sum.elim left right)
  refine ⟨⟨⟨f,?_⟩,hinj⟩⟩
  intro x y h
  rcases h.2 with h | h <;>
    rcases h with ⟨i,j,rfl,rfl,h|h⟩ | ⟨i,j,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ | ⟨i,j,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  all_goals dsimp [f]
  all_goals first
    | exact hp _ _ (by assumption)
    | exact (hp _ _ (by assumption)).symm
    | exact hl _ (by assumption) _
    | exact (hl _ (by assumption) _).symm
    | exact hr _ (by assumption) _
    | exact (hr _ (by assumption) _).symm

private theorem ds_sum_inj {α β γ : Type*} {f : α → γ} {g : β → γ}
    (hf : Function.Injective f) (hg : Function.Injective g) (h : ∀ i j, f i ≠ g j) :
    Function.Injective (Sum.elim f g) := by
  rintro (x|x) (y|y) he
  · exact congrArg Sum.inl (hf he)
  · exact (h x y he).elim
  · exact (h y x he.symm).elim
  · exact congrArg Sum.inr (hg he)

theorem even_linked_double_star_smaller_arm_subgraph (p n m M : ℕ) (hm : m ≤ M) :
    (even_linked_double_star p n m).IsContained (even_linked_double_star p n M) := by
  let path (i : Fin (2*p)) : Fin (2*p) ⊕ Fin n ⊕ Fin M := .inl i
  let left (i : Fin n) : Fin (2*p) ⊕ Fin n ⊕ Fin M := .inr (.inl i)
  let right (i : Fin m) : Fin (2*p) ⊕ Fin n ⊕ Fin M := .inr (.inr (i.castLE hm))
  apply ds_copy_of_arrays path left right
  · apply ds_sum_inj Sum.inl_injective
    · apply ds_sum_inj (f := left) (g := right)
      · intro i j h; exact Sum.inl.inj (Sum.inr.inj h)
      · intro i j h
        have hh : i.castLE hm = j.castLE hm := Sum.inr.inj (Sum.inr.inj h)
        exact Fin.ext (congrArg (fun a : Fin M => a.val) hh)
      · intro i j h; cases h
    · rintro i (j|j) h <;> cases h
  · intro i j h
    refine ⟨?_,Or.inl (Or.inl ⟨i,j,rfl,rfl,Or.inl h⟩)⟩
    intro he; have := congrArg Fin.val (Sum.inl.inj he); omega
  · intro i hi l
    exact ⟨by simp [path,left],Or.inl (Or.inr (.inl ⟨i,l,hi,.inl ⟨rfl,rfl⟩⟩))⟩
  · intro i hi l
    exact ⟨by simp [path,right],Or.inl (Or.inr (.inr ⟨i,l.castLE hm,hi,.inl ⟨rfl,rfl⟩⟩))⟩
