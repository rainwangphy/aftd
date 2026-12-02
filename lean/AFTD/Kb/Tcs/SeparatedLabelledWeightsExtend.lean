import AFTD.Prelude

/-!
# separated_labelled_weights_extend

Topic: algorithms   Node: 6d0c08fed0ee

Provenance: helper lemma. Helper for OP-2680, arXiv:2611.40522, Corollary 4; formalization of the one-point-sum comparison adversary.

If two indexed collections of distinct real weights are separated by a strict gap, their concatenation extends to weights on all vertex pairs of a graph with those edge labels, and is injective on the graph edges.
-/

open scoped Classical

private lemma labelled_edge_weight_extension_1390 {n m : ℕ}
    (G : SimpleGraph (Fin n)) (edges : Fin m ≃ G.edgeSet) (v : Fin m → ℝ) :
    ∃ w : Sym2 (Fin n) → ℝ, ∀ i, w (edges i).val = v i := by
  classical
  let w : Sym2 (Fin n) → ℝ := fun e => if he : e ∈ G.edgeSet then v (edges.symm ⟨e,he⟩) else 0
  refine ⟨w, fun i => ?_⟩
  simp [w]

private lemma separated_weights_injective_1390 {a b : ℕ} (u : Fin a → ℝ) (v : Fin b → ℝ)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (sep : ∀ i j, u i < v j) : Function.Injective (Fin.addCases u v) := by
  intro i j he
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => exact congrArg (Fin.castAdd b) (hu (by simpa using he))
    | right j => exact (ne_of_lt (sep i j) (by simpa using he)).elim
  | right i =>
    induction j using Fin.addCases with
    | left j => exact (ne_of_gt (sep j i) (by simpa using he)).elim
    | right j => exact congrArg (Fin.natAdd a) (hv (by simpa using he))

theorem separated_labelled_weights_extend {n a b : ℕ}
    (G : SimpleGraph (Fin n)) (edges : Fin (a+b) ≃ G.edgeSet)
    (u : Fin a → ℝ) (v : Fin b → ℝ) (hu : Function.Injective u) (hv : Function.Injective v)
    (sep : ∀ i j, u i < v j) :
    ∃ w : Sym2 (Fin n) → ℝ,
      (∀ i, w (edges i).val = Fin.addCases u v i) ∧
      Function.Injective (fun i => w (edges i).val) := by
  obtain ⟨w,hw⟩ := labelled_edge_weight_extension_1390 G edges (Fin.addCases u v)
  refine ⟨w,hw,?_⟩
  have heq : (fun i => w (edges i).val) = Fin.addCases u v := funext hw
  rw [heq]
  exact separated_weights_injective_1390 u v hu hv sep
