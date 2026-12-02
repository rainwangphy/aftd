import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraphHighDensityReducesToTwoBoundaries
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting
import AFTD.Kb.Tcs.SupertokenGraph

/-!
# supertoken_graph_near_saturation_one_vacancy_restriction

Topic: graphs   Node: b78a39b8d8dd

Provenance: helper lemma. Independent routing argument for Conjecture 4.5 of arXiv:2611.06275, OP-1169.

When twice the number of vacancies is at most the capacity, a bound of m moves per label follows from the same bound for the one-vacancy restrictions of these particular endpoints.
-/

open SimpleGraph Finset TokenCycleBalanced DenseCapacityRoute

theorem supertoken_graph_near_saturation_one_vacancy_restriction {n : ℕ} [NeZero n]
    (G : SimpleGraph (Fin n)) (m s k h : ℕ) (hh : 0<h) (near : 2*h ≤ s) (tot : k+h=n*s)
    (x y : TokenCycleBalanced.C n k s)
    (one : ∀ a j, 2 ≤ a → j+1=n*a → ∀ f : Fin j ↪ Fin k, ∀ X Y : TokenCycleBalanced.C n j a,
      (∀ i,X.val i=x.val (f i) ∧ Y.val i=y.val (f i)) →
      ∃ p : (supertoken_graph G j a).Walk X Y,p.length ≤ j*m) :
    ∃ w : (supertoken_graph G k s).Walk x y,w.length ≤ k*m := by
  apply reduce G m x.val y.val s h (fun j eq => one 2 j (by decide) eq) _ s k h (by omega) hh (by omega) tot rfl
    (Function.Embedding.refl _) x y (by simp)
  intro a j b ha hb bound sz inv edge
  have b1 : b=1 := by omega
  subst b; exact one a j ha sz
