import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraphOneVacancyTwoLayerReduction
import AFTD.Kb.Tcs.SupertokenGraphHighDensityReducesToTwoBoundaries
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting
import AFTD.Kb.Tcs.SupertokenGraph

/-!
# supertoken_graph_even_capacity_near_saturation_from_rooted_double

Topic: graphs   Node: 7fbd01261643

Provenance: helper lemma. Independent routing argument for Conjecture 4.5 of arXiv:2611.06275 (OP-1169).

On an n-site graph assume the one-vacancy walk bound jm at capacity two and the rooted 2nm bound for moving two full layers. For even capacity 2t and any number of vacancies h with 0<h≤t and k+h=2nt, every endpoint pair admits a walk of length at most km.
-/

open SimpleGraph Finset TokenCycleBalanced DenseCapacityRoute SupertokenRooted

theorem supertoken_graph_even_capacity_near_saturation_from_rooted_double {n : ℕ} [NeZero n]
    (G : SimpleGraph (Fin n)) (m : ℕ) (rooted : SupertokenRooted.doubleRoute G m)
    (base : ∀ j,j+1=n*2 → ∀ X Y : C n j 2,∃ p : (supertoken_graph G j 2).Walk X Y,p.length ≤ j*m)
    (t h k : ℕ) (hh : 0<h) (ht : h ≤ t) (total : k+h=n*(2*t))
    (x y : C n k (2*t)) : ∃ p : (supertoken_graph G k (2*t)).Walk x y,p.length ≤ k*m := by
  have one (q : ℕ) : ∀ j,j+1=n*(2*(q+1)) → ∀ X Y : C n j (2*(q+1)),
      ∃ p : (supertoken_graph G j (2*(q+1))).Walk X Y,p.length ≤ j*m := by
    induction q with
    | zero => simpa using base
    | succ q ih =>
      rw [show 2*(q+1+1)=2+(2*(q+1)) by omega]
      intro j sz X Y
      exact SupertokenRooted.route G m (by omega) sz rooted ih X Y
  apply DenseCapacityRoute.reduce G m x.val y.val (2*t) h
    (fun j eq _ X Y _ => base j eq X Y) _ (2*t) k h (by omega) hh (by omega) total rfl
    (Function.Embedding.refl _) x y (by simp)
  intro a j b ha hb hb' sz invariant edge f X Y coords
  have b1 : b=1 := by omega
  subst b
  obtain ⟨q,hq⟩ : ∃ q,a=2*(q+1) := ⟨t+1-h-1,by omega⟩
  subst a; exact one q j sz X Y
