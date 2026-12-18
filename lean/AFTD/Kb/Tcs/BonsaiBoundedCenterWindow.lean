import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiSpineGapWindow
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder

/-!
# bonsai_bounded_center_window

Topic: combinatorics   Node: a86f381c551a

Provenance: original. Related work: OP-3598, arXiv:2612.18870, Conjecture 6.9 via Corollary 7.7. Extending uniform reconstruction to a bounded chain of ancestors above the central vertex. Experiments 66948 and 66956.

For every natural D there is a natural k such that for n>k+D, let A and B be inclusive rooted ancestor orders on Fin n with distinguished vertices p and q respectively. In each order at most D vertices are outside the distinguished vertex’s descendant set. Each proper descendant of the distinguished vertex has at most D inclusive descendants. If the hook moments at orders n−j agree for every natural j≤k, there is a permutation of Fin n sending p to q and preserving and reflecting the two orders.
-/

theorem bonsai_bounded_center_window (D : ℕ) :
    ∃ k : ℕ, ∀ {n : ℕ}, k+D < n → ∀ A B : Fin n → Fin n → Prop,
      is_bonsai_ancestor_order A → is_bonsai_ancestor_order B →
      ∀ p q : Fin n, {x | ¬ A p x}.ncard ≤ D → {x | ¬ B q x}.ncard ≤ D →
      (∀ x, A p x → x≠p → {y | A x y}.ncard ≤ D) →
      (∀ x, B q x → x≠q → {y | B x y}.ncard ≤ D) →
      (∀ j ≤ k, bonsai_hook_moment A (n-j) = bonsai_hook_moment B (n-j)) →
      ∃ e : Equiv.Perm (Fin n), e p = q ∧ ∀ x y, A x y ↔ B (e x) (e y) := by
  obtain ⟨k,_,win⟩ := bonsai_spine_gap_window D
  refine ⟨k,?_⟩
  intro n hn A B ha hb p q pu qv sa sb h
  have l : D < n-k := by omega
  obtain ⟨f,e,b,i⟩ := win hn A B ha hb p q pu qv
    (fun x a b => (sa x a b).trans_lt l) (fun x a b => (sb x a b).trans_lt l)
    (fun x a b => .inl (sa x a b)) (fun x a b => .inl (sb x a b)) h
  have inj : Function.Injective f := fun {x y} t =>
    b.injOn (show A p x → x≠p → _ from sa x) (show A p y → y≠p → _ from sa y) t
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),e,fun x y =>
    i x (sa x) y (sa y)⟩
