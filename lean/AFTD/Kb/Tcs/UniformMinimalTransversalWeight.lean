import AFTD.Prelude

/-!
# uniform_minimal_transversal_weight

Topic: graphs   Node: e68f11426c21

Provenance: formalization of a published result. Source: Allagan, Bobga Jr., Pereyra, Ngwane and Gao, Beyond the First Two Choice-Number Thresholds of Complete Bipartite Graphs, §2 and Conjecture 8.2, https://arxiv.org/html/2612.00371v1.

For any finite type V with decidable equality, a natural s, and a finite set A of finite subsets of V, this real value is the sum of (1/(s:ℝ))^|T| over all finite subsets T of V satisfying both conditions: T intersects every B in A, and no proper subset U of T intersects every B in A. This definition uses ordinary total real division for every s, with no uniformity or positivity requirement on the inputs of the definition.
-/

noncomputable def uniform_minimal_transversal_weight {V : Type*} [Fintype V]
    [DecidableEq V] (s : ℕ) (A : Finset (Finset V)) : ℝ := by
  classical
  let hits (T : Finset V) := ∀ B ∈ A, (T ∩ B).Nonempty
  exact ∑ T ∈ (Finset.univ.filter (fun T : Finset V =>
    hits T ∧ ∀ U ⊂ T, ¬ hits U)), (1 / (s : ℝ)) ^ T.card
