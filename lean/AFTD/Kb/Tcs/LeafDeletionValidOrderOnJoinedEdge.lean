import AFTD.Prelude

/-!
# leaf_deletion_valid_order_on_joined_edge

Topic: graphs   Node: f80ebc366337

Provenance: helper lemma. arXiv:2612.02091v1, Conjecture 4.4, Corollary 4.6 and Appendix G. The known core has unit edges.

For a core obtained by joining two graphs by a bridge, when its left joint vertex precedes its right joint vertex, each vertex has at most one later neighbor precisely when both restricted orders are valid and the left joint vertex has no later neighbor on its own side.
-/

open SimpleGraph
namespace EdgeDeletionOrders
def valid {V : Type*} (E : V → V → Prop) (time : V → ℕ) : Prop :=
  ∀ v x y,E v x → E v y → time v<time x → time v<time y → x=y
def sink {V : Type*} (E : V → V → Prop) (time : V → ℕ) (v : V) : Prop :=
  ∀ x,E v x → time x≤time v
def edge {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W) :
    V⊕W → V⊕W → Prop
  | .inl x,.inl y => G.Adj x y
  | .inr x,.inr y => H.Adj x y
  | .inl x,.inr y => x=a ∧ y=b
  | .inr x,.inl y => x=b ∧ y=a
end EdgeDeletionOrders

open SimpleGraph EdgeDeletionOrders in
theorem leaf_deletion_valid_order_on_joined_edge {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W) (time : V⊕W → ℕ)
    (earlier : time (.inl a)<time (.inr b)) :
    valid (edge G H a b) time ↔
    valid G.Adj (fun x => time (.inl x)) ∧ valid H.Adj (fun y => time (.inr y)) ∧
      sink G.Adj (fun x => time (.inl x)) a := by
  constructor
  · intro ok
    refine ⟨fun v x y vx vy hx hy => Sum.inl.inj (ok (.inl v) (.inl x) (.inl y) vx vy hx hy),
      fun v x y vx vy hx hy => Sum.inr.inj (ok (.inr v) (.inr x) (.inr y) vx vy hx hy),?_⟩
    intro x hx
    by_contra! lt
    have impossible := ok (.inl a) (.inl x) (.inr b) hx ⟨rfl,rfl⟩ lt earlier
    contradiction
  · rintro ⟨L,R,stop⟩ v x y vx vy hx hy
    rcases v with v|v <;> rcases x with x|x <;> rcases y with y|y
    · exact congrArg Sum.inl (L v x y vx vy hx hy)
    · obtain ⟨rfl,rfl⟩:=vy; exact False.elim ((not_lt_of_ge (stop x vx)) hx)
    · obtain ⟨rfl,rfl⟩:=vx; exact False.elim ((not_lt_of_ge (stop y vy)) hy)
    · exact congrArg Sum.inr (vx.2.trans vy.2.symm)
    · exact congrArg Sum.inl (vx.2.trans vy.2.symm)
    · obtain ⟨rfl,rfl⟩:=vx; exact False.elim ((not_lt_of_ge earlier.le) hx)
    · obtain ⟨rfl,rfl⟩:=vy; exact False.elim ((not_lt_of_ge earlier.le) hy)
    · exact congrArg Sum.inr (R v x y vx vy hx hy)
