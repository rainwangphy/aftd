import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.GroundedLaplacianZeroSolution

/-!
# simple_walk_mean_hit_dirichlet_rec

Topic: graphs   Node: 8747af15add4

Provenance: helper lemma. step towards lollipop_maximizes_hitting_time_index

For a connected finite simple graph G and target vertex t, the KB mean hitting time vanishes at t and satisfies the Dirichlet (harmonic) recurrence at every other vertex: deg(u)*H(u,t) − sum over neighbours v of u of H(v,t) = deg(u).
-/

open Finset Matrix

private noncomputable def hsGroundMatrix {V : Type*} [Fintype V]
    (G : SimpleGraph V) (t : V) : Matrix V V ℚ := by
  classical
  exact fun i j => if i = t then (if i = j then 1 else 0)
    else if i = j then (G.degree i : ℚ) else if G.Adj i j then -1 else 0

private noncomputable def hsGroundRhs {V : Type*} [Fintype V]
    (G : SimpleGraph V) (t : V) : V → ℚ := by
  classical
  exact fun i => if i = t then 0 else (G.degree i : ℚ)

private lemma hs_degree_instance {V : Type*} (G : SimpleGraph V) (u : V)
    (I J : Fintype (G.neighborSet u)) :
    @SimpleGraph.degree V G u I = @SimpleGraph.degree V G u J := by
  exact congrArg (fun F : Fintype (G.neighborSet u) => @SimpleGraph.degree V G u F)
    (Subsingleton.elim I J)

private lemma hs_ground_row {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t u : V) (x : V → ℚ) :
    (hsGroundMatrix G t *ᵥ x) u =
      if u = t then x u else (G.degree u : ℚ)*x u - ∑ v ∈ G.neighborFinset u, x v := by
  by_cases hu : u = t
  · subst u
    simp [hsGroundMatrix, Matrix.mulVec, dotProduct]
  · have hrow : hsGroundMatrix G t u = (G.lapMatrix ℚ) u := by
      funext j
      by_cases hj : u = j
      · subst j
        simp [hsGroundMatrix, hu, SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
        exact hs_degree_instance G u _ _
      · simp [hsGroundMatrix, hu, hj, SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
        split_ifs <;> norm_num
    simp only [if_neg hu]
    change (∑ v, hsGroundMatrix G t u v*x v) = _
    rw [hrow]
    exact G.lapMatrix_mulVec_apply u x

private lemma hs_ground_det_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : V) (hc : G.Connected) :
    (hsGroundMatrix G t).det ≠ 0 := by
  intro hdet
  obtain ⟨x, hxne, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have ht : x t = 0 := by
    have he := congrFun hx t
    simpa [hs_ground_row] using he
  have hrec : ∀ u, u ≠ t → (G.degree u : ℚ)*x u -
      ∑ v ∈ G.neighborFinset u, x v = 0 := by
    intro u hu
    have he := congrFun hx u
    simpa [hs_ground_row, hu] using he
  apply hxne
  funext u
  exact grounded_laplacian_zero_solution G t x hc ht hrec u

/-- The mean hitting time is the unique solution of the grounded-Laplacian Dirichlet problem: it vanishes at the target and satisfies the random-walk recurrence elsewhere. -/
theorem simple_walk_mean_hit_dirichlet_rec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : V) (hconn : G.Connected) :
    simple_walk_mean_hit G t t = 0 ∧ ∀ u : V, u ≠ t →
      (G.degree u : ℚ) * simple_walk_mean_hit G u t
        - ∑ v ∈ G.neighborFinset u, simple_walk_mean_hit G v t = (G.degree u : ℚ) := by
  rename_i instF dV dG
  have hdV : dV = Classical.decEq V := Subsingleton.elim _ _
  subst dV
  have hdG : dG = Classical.decRel G.Adj := Subsingleton.elim _ _
  subst dG
  classical
  let A := hsGroundMatrix G t
  let d : V → ℚ := fun i => if i = t then 0 else (G.degree i : ℚ)
  let x : V → ℚ := A⁻¹ *ᵥ d
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr (hs_ground_det_ne_zero G t hconn)
  have hAx : A *ᵥ x = d := by
    dsimp [x]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec]
  have hx : ∀ u, x u = simple_walk_mean_hit G u t := by
    intro u
    rfl
  constructor
  · rw [← hx t]
    have he := congrFun hAx t
    simpa [A, d, hs_ground_row] using he
  · intro u hu
    simp_rw [← hx]
    have he := congrFun hAx u
    simpa [A, d, hs_ground_row, hu] using he
