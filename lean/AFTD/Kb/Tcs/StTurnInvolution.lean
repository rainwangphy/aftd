import AFTD.Prelude

/-!
# st_turn_involution

Topic: graphs   Node: 9d12e3d7c42b

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. Use the parity principle in https://www.sciencedirect.com/science/article/pii/S009589561930125X and the rotation argument of arXiv:2406.07942, Lemma 2.4.

Let l be a simple chain of a symmetric irreflexive relation R. Let v occur in l and be adjacent to its head. Reversing the part strictly before v preserves simplicity, the vertices up to permutation, the last vertex, the chain property and adjacency of v to the new head. The operation is involutive and fixes the list exactly when v is second.
-/

namespace STSpin

variable {V : Type*} [DecidableEq V]

def turn (v : V) (l : List V) : List V :=
  (l.takeWhile (· != v)).reverse ++ l.dropWhile (· != v)

private lemma turn_split {v : V} {a : List V} (b : List V) (hv : v ∉ a) :
    turn v (a ++ v :: b) = a.reverse ++ v :: b := by
  have pos : ∀ w ∈ a, (w != v) = true := by
    intro w hw
    exact bne_iff_ne.mpr (fun h => hv (h ▸ hw))
  unfold turn
  rw [List.takeWhile_append_of_pos (p := (· != v)) pos,
    List.dropWhile_append_of_pos (p := (· != v)) pos]
  simp

end STSpin

open STSpin

theorem st_turn_involution {V : Type*} [DecidableEq V] {R : V → V → Prop}
    (sym : ∀ ⦃a b⦄, R a b → R b a) (irr : ∀ a, ¬ R a a)
    (l : List V) (x v : V) (nodup : l.Nodup) (chain : l.IsChain R)
    (mem : v ∈ l) (edge : R (l.headD x) v) :
    (turn v l).Perm l ∧ (turn v l).getLast? = l.getLast? ∧
    (turn v l).IsChain R ∧ R ((turn v l).headD x) v ∧
    turn v (turn v l) = l ∧ (turn v l = l ↔ l[1]? = some v) := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem mem
  have va : v ∉ a := fun h => nodup.disjoint h (by simp)
  have ne : a ≠ [] := by
    rintro rfl
    exact irr v edge
  have revne : a.reverse ≠ [] := by simpa using ne
  rw [turn_split b va]
  refine ⟨List.Perm.append_right _ (List.reverse_perm a), ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.getLast?_append_of_ne_nil a.reverse (List.cons_ne_nil v b),
      List.getLast?_append_of_ne_nil a (List.cons_ne_nil v b)]
  · have rev : a.reverse.IsChain R := List.isChain_reverse.mpr (chain.left_of_append.imp sym)
    apply rev.append chain.right_of_append
    rw [List.headD_eq_head?_getD, List.head?_append_of_ne_nil a ne,
      List.head?_eq_some_head ne] at edge
    rw [List.getLast?_reverse, List.head?_eq_some_head ne]
    simpa [Option.mem_def] using edge
  · rw [List.headD_eq_head?_getD, List.head?_append_of_ne_nil _ revne,
      List.head?_reverse, List.getLast?_eq_some_getLast ne]
    exact chain.rel_getLast_head_of_append ne (List.cons_ne_nil v b)
  · rw [turn_split b (show v ∉ a.reverse by simpa using va), List.reverse_reverse]
  · constructor
    · intro eq
      have same := congrArg List.head? (List.append_cancel_right eq)
      rw [List.head?_reverse, List.getLast?_eq_some_getLast ne,
        List.head?_eq_some_head ne, Option.some_inj] at same
      obtain ⟨u,rfl⟩ :=
        (List.Nodup.head_eq_getLast_iff ne nodup.of_append_left).mp same.symm
      rfl
    · intro eq
      cases a with
      | nil => exact (ne rfl).elim
      | cons u t =>
        cases t with
        | nil => rfl
        | cons w t =>
          change some w = some v at eq
          exact (va (by simp [Option.some.inj eq])).elim
