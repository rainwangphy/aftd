import AFTD.Prelude
import AFTD.Kb.Tcs.ComparisonWeightsFitOpenInterval

/-!
# interval_labelled_weights_exist

Topic: algorithms   Node: 81d7a18e6cf5

Provenance: helper lemma. Helper for OP-2680, arXiv:2611.40522, Corollary 4; formalization of the one-point-sum comparison adversary.

Any finite graph with labelled edges admits injective real edge weights lying in any specified nonempty open interval.
-/

open scoped Classical

theorem interval_labelled_weights_exist {n m : ℕ} (G : SimpleGraph (Fin n))
    (edges : Fin m ≃ G.edgeSet) (lo hi : ℝ) (hlo : lo < hi) :
    ∃ w : Sym2 (Fin n) → ℝ, Function.Injective (fun i => w (edges i).val) ∧
      ∀ i, lo < w (edges i).val ∧ w (edges i).val < hi := by
  classical
  obtain ⟨a,b,ha,hinterval⟩ := comparison_weights_fit_open_interval (fun i : Fin m => (i.val : ℝ)) lo hi hlo
  let v : Fin m → ℝ := fun i => a * (i.val : ℝ) + b
  have hv : Function.Injective v := by
    intro i j h
    have he : (i.val : ℝ) = (j.val : ℝ) := by dsimp [v] at h; nlinarith
    apply Fin.ext
    exact_mod_cast he
  let w : Sym2 (Fin n) → ℝ := fun e => if he : e ∈ G.edgeSet then v (edges.symm ⟨e,he⟩) else 0
  have hw (i : Fin m) : w (edges i).val = v i := by simp [w]
  refine ⟨w,?_,?_⟩
  · intro i j h
    apply hv
    simpa only [hw] using h
  · intro i
    rw [hw]
    exact hinterval i
