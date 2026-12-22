import AFTD.Prelude

/-!
# condorcet_pruned_resampling

Topic: social_choice   Node: b1b70a91080b

Provenance: helper lemma. OP-4157, IN-2563. Helper on the shared-branch route to the finite election problem at https://hexagonmath.org/pdf/2611.00898v1. The full proposed argument is in state/campaigns/condorcet_four_tools/pruned_gates.md.

For a uniform assignment of finite marks to a finite set X, a function seeing only the marks outside Q in its first argument and only those inside Q in its second argument has the same expectation on the diagonal as on two independent assignments. The sums clear the denominators.
-/

open Finset
set_option maxHeartbeats 1300000

theorem condorcet_pruned_resampling {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (Q : Finset X) (g : (X → Y) → (X → Y) → ℝ)
    (outside : ∀ u v w, (∀ x ∉ Q, u x = v x) → g u w = g v w)
    (inside : ∀ u v w, (∀ x ∈ Q, u x = v x) → g w u = g w v) :
    (Fintype.card (X → Y) : ℝ) * (∑ u, g u u) = ∑ u, ∑ v, g u v := by
  let U := X → Y
  let mix (u v : U) : U := fun x => if x ∈ Q then v x else u x
  let swap (p : U × U) : U × U := (mix p.1 p.2, mix p.2 p.1)
  have invol : Function.Involutive swap := by
    intro p
    apply Prod.ext <;> funext x <;> simp only [swap,mix] <;> split <;> rfl
  let e : U × U ≃ U × U := ⟨swap,swap,invol,invol⟩
  let f (p : U × U) := g p.1 p.1
  have split_sum : (∑ p : U × U, f (e p)) = ∑ p : U × U, g p.1 p.2 := by
    refine sum_congr rfl fun p _ => ?_
    change g (mix p.1 p.2) (mix p.1 p.2) = _
    rw [outside _ p.1 _ (fun x hx => if_neg hx), inside _ p.2 _ (fun x hx => if_pos hx)]
  rw [Equiv.sum_comp e f] at split_sum
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at split_sum
  simpa [f,U,Finset.mul_sum] using split_sum
