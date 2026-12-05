import AFTD.Prelude

/-!
# nodal_quadrature_doubles_polynomial_exactness

Topic: online_algorithms   Node: 444c9c130b55

Provenance: helper lemma. OP-3053, proposed here following arXiv:2612.01408 and arXiv:2406.15876. The general large-capacity limit with unknown t-wise activation law is not stated in those papers.

For a monic polynomial H of positive degree n, a finite weighted evaluation rule on its roots that is exact below degree n is exact below degree 2n, provided the functional annihilates H times every polynomial of degree below n.
-/

open Finset Polynomial

theorem nodal_quadrature_doubles_polynomial_exactness {I : Type*} [Fintype I]
    (L : Polynomial ℝ →ₗ[ℝ] ℝ) (H : Polynomial ℝ) (hm : H.Monic) (hn : 0<H.natDegree)
    (x w : I → ℝ) (hx : ∀ i,H.eval (x i)=0)
    (orth : ∀ Q : Polynomial ℝ,Q.natDegree<H.natDegree → L (H*Q)=0)
    (low : ∀ Q : Polynomial ℝ,Q.natDegree<H.natDegree → L Q=∑ i,w i*Q.eval (x i))
    (P : Polynomial ℝ) (hp : P.natDegree<2*H.natDegree) :
    L P=∑ i,w i*P.eval (x i) := by
  have hne : H≠1 := fun h => by simp [h] at hn
  have rem := natDegree_modByMonic_lt P hm hne
  have quot : (P /ₘ H).natDegree<H.natDegree := by rw [natDegree_divByMonic P hm]; omega
  have eqn := modByMonic_add_div P H
  have hL := congrArg L eqn
  rw [map_add,orth _ quot,add_zero,low _ rem] at hL
  rw [← hL]
  apply sum_congr rfl
  intro i _
  have h := congrArg (Polynomial.eval (x i)) eqn
  rw [eval_add,eval_mul,hx,zero_mul,add_zero] at h
  rw [h]
