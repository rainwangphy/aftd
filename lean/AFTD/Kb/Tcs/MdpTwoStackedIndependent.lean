import AFTD.Prelude
import AFTD.Kb.Tcs.MdpFourDistinctCubicZeros

/-!
# mdp_two_stacked_independent

Topic: information   Node: e83266280132

Provenance: helper lemma. arXiv:2612.26570, Theorem V.3. Supporting step in the two-row maximum distance profile construction.

For n ≥ 5 distinct evaluation points in a field K and arbitrary c, the four rows evaluating 1, X, X² and X³+cX² are linearly independent.
-/

theorem mdp_two_stacked_independent {K : Type*} [Field K] {n : ℕ} (hn : 5 ≤ n)
    (x : Fin n → K) (inj : Function.Injective x) (c : K) :
    let S : Matrix (Fin 4) (Fin n) K :=
      Matrix.of fun i j => ![1,x j,x j^2,x j^3+c*x j^2] i
    LinearIndependent K S.row := by
  intro S
  rw [← Matrix.vecMul_injective_iff]
  intro u v eq
  have row (i : Fin n) :
      (u 2-v 2)*x i^2 + (u 3-v 3)*(x i^3+c*x i^2) + ((u 0-v 0)+(u 1-v 1)*x i) = 0 := by
    have e := congrFun eq i
    simp [Matrix.vecMul, dotProduct, S, Fin.sum_univ_succ] at e
    linear_combination e
  obtain ⟨i,j,k,l,_,_,_,_,ij,ik,il,jk,jl,kl⟩ := Finset.three_lt_card_iff.mp
    (show 3 < (Finset.univ : Finset (Fin n)).card by simp; omega)
  obtain ⟨a,b,d,e⟩ := mdp_four_distinct_cubic_zeros (inj.ne ij) (inj.ne ik) (inj.ne il)
    (inj.ne jk) (inj.ne jl) (inj.ne kl) (row i) (row j) (row k) (row l)
  funext r
  fin_cases r
  · exact sub_eq_zero.mp d
  · exact sub_eq_zero.mp e
  · exact sub_eq_zero.mp a
  · exact sub_eq_zero.mp b
