import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiRationalPacketAffine
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_rational_common_parameter

Topic: combinatorics   Node: 023da19b7049

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2386, experiment 69902. Arithmetic refinement of bonsai_rational_packet_affine. Common polynomial component background at https://www.algebra.uni-linz.ac.at/~xbx/pub/issac/paper.pdf

Let x and y be two sequences of natural numbers tending to infinity, with x eventually at most y and x not eventually rational affine in y. There is one rational-coefficient polynomial P of degree at least two such that for any two rational functions f,g with rational coefficients satisfying f(x)=g(y) eventually, both the reduced numerator and the reduced denominator of f are polynomials in P.
-/

namespace BonsaiCenters
open Polynomial Filter BonsaiDirections
open scoped Topology
noncomputable section
set_option maxHeartbeats 480000
variable {x y : ℕ → ℕ} {p q r s : ℚ[X]}

def poly (x y : ℕ → ℕ) (p : ℚ[X]) :=
  ∃ r : ℚ[X], ∀ᶠ i in atTop, p.eval (x i:ℚ) = r.eval (y i:ℚ)
def same (x y : ℕ → ℕ) (p q r s : ℚ[X]) :=
  ∀ᶠ i in atTop, p.eval (x i:ℚ)/q.eval (x i:ℚ) = r.eval (y i:ℚ)/s.eval (y i:ℚ)

lemma split (p q : ℚ[X]) {a : ℚ} (t : q.eval a ≠ 0) :
    p.eval a/q.eval a - (p/q).eval a = (p%q).eval a/q.eval a := by
  have h := congrArg (Polynomial.eval a) (EuclideanDomain.mod_add_div p q)
  rw [eval_add,eval_mul] at h
  field_simp
  linarith

lemma close (hx : Tendsto x atTop atTop) (p q : ℚ[X]) (hq : q ≠ 0) :
    Tendsto (fun i => p.eval (x i:ℚ)/q.eval (x i:ℚ) - (p/q).eval (x i:ℚ)) atTop (𝓝 0) := by
  have L := ((p%q).div_tendsto_atTop_zero_of_degree_lt q (degree_mod_lt _ hq)).comp (castTop hx)
  apply L.congr'
  filter_upwards [(castTop hx).eventually (q.eventually_atTop_not_isRoot hq)] with i a
  exact (split p q a).symm

lemma discrete (p r : ℚ[X])
    (h : Tendsto (fun i => p.eval (x i:ℚ)-r.eval (y i:ℚ)) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, p.eval (x i:ℚ)=r.eval (y i:ℚ) := by
  obtain ⟨a,ha,u⟩ := grid p
  obtain ⟨b,hb,v⟩ := grid r
  have sm : ∀ᶠ i in atTop, |((a:ℚ)*b)*(p.eval (x i:ℚ)-r.eval (y i:ℚ))| < 1 :=
    (h.const_mul ((a:ℚ)*b)).abs.eventually (gt_mem_nhds (by simp))
  filter_upwards [sm] with i s
  obtain ⟨c,hc⟩ := u (x i)
  obtain ⟨d,hd⟩ := v (y i)
  have e : ((a:ℚ)*b)*(p.eval (x i:ℚ)-r.eval (y i:ℚ)) =
      (b:ℚ)*(c:ℚ)-(a:ℚ)*d := by rw [←hc,←hd]; ring
  rw [e] at s
  have t : |(b:ℤ)*c-(a:ℤ)*d| < 1 := by exact_mod_cast s
  rw [abs_lt] at t
  have f : (b:ℤ)*c-(a:ℤ)*d=0 := by omega
  have g : (b:ℚ)*(c:ℚ)-(a:ℚ)*d=0 := by exact_mod_cast f
  exact sub_eq_zero.mp ((mul_eq_zero.mp (e.trans g)).resolve_left (by positivity))

lemma parts (hx : Tendsto x atTop atTop) (hy : Tendsto y atTop atTop)
    (hq : q ≠ 0) (hs : s ≠ 0) (h : same x y p q r s) :
    poly x y (p/q) ∧ same x y q (p%q) s (r%s) := by
  have t : ∀ᶠ i in atTop, (p/q).eval (x i:ℚ)=(r/s).eval (y i:ℚ) := by
    apply discrete
    have a := (close hy r s hs).sub (close hx p q hq)
    rw [sub_zero] at a
    apply a.congr'
    filter_upwards [h] with i e
    rw [e]
    ring
  refine ⟨⟨_,t⟩,?_⟩
  filter_upwards [t,h,(castTop hx).eventually (q.eventually_atTop_not_isRoot hq),
    (castTop hy).eventually (s.eventually_atTop_not_isRoot hs)] with i e f a b
  rw [←inv_div,←inv_div (eval (y i:ℚ) (r%s)),←split _ _ a,←split _ _ b,e,f]

lemma away (hx : Tendsto x atTop atTop) (hy : Tendsto y atTop atTop)
    (hq : q ≠ 0) (hs : s ≠ 0) (h : same x y p q r s) :
    p%q ≠ 0 → r%s ≠ 0 := by
  intro g ne
  have t := (parts hx hy hq hs h).2
  obtain ⟨i,u,a,b⟩ := (t.and (((castTop hx).eventually
    (q.eventually_atTop_not_isRoot hq)).and ((castTop hx).eventually
    ((p%q).eventually_atTop_not_isRoot g)))).exists
  rw [ne,eval_zero,div_zero] at u
  exact div_ne_zero a b u

lemma times (hp : poly x y p) (hq : poly x y q) : poly x y (p*q) := by
  obtain ⟨r,a⟩ := hp
  obtain ⟨s,b⟩ := hq
  refine ⟨r*s,?_⟩
  filter_upwards [a,b] with i u v
  rw [eval_mul,eval_mul,u,v]

lemma plus (hp : poly x y p) (hq : poly x y q) : poly x y (p+q) := by
  obtain ⟨r,a⟩ := hp
  obtain ⟨s,b⟩ := hq
  refine ⟨r+s,?_⟩
  filter_upwards [a,b] with i u v
  rw [eval_add,eval_add,u,v]

lemma tiny (hp : p.natDegree=0) : poly x y p := by
  rw [eq_C_of_natDegree_eq_zero hp]
  exact ⟨C (p.coeff 0),by simp⟩

lemma both (hx : Tendsto x atTop atTop) (hy : Tendsto y atTop atTop)
    (hq : q ≠ 0) (hs : s ≠ 0) (h : same x y p q r s) (c : IsCoprime p q) :
    poly x y p ∧ poly x y q := by
  induction q using degree_lt_wf.induction
      generalizing p r s with
  | h q ih =>
    obtain ⟨d,e⟩ := parts hx hy hq hs h
    have z : IsCoprime q (p%q) := by
      apply IsCoprime.of_add_mul_left_right (z:=p/q)
      rwa [EuclideanDomain.mod_add_div, isCoprime_comm]
    have u : poly x y q ∧ poly x y (p%q) := by
      by_cases f : p%q = 0
      · rw [f] at z ⊢
        have v : IsUnit q := isCoprime_zero_right.mp z
        exact ⟨tiny (natDegree_eq_of_degree_eq_some (isUnit_iff_degree_eq_zero.mp v)),
          tiny natDegree_zero⟩
      exact ih _ (degree_mod_lt _ hq) f (away hx hy hq hs h f) e z
    exact ⟨by simpa only [EuclideanDomain.mod_add_div] using plus u.2 (times u.1 d),u.1⟩

lemma minComp (hx : Tendsto x atTop atTop) (hy : Tendsto y atTop atTop)
    {P : ℚ[X]} (hP : poly x y P) (d : 0 < P.natDegree)
    (mn : ∀ f, poly x y f → 0 < f.natDegree → P.natDegree ≤ f.natDegree)
    (p : ℚ[X]) (hp : poly x y p) : ∃ Q : ℚ[X], p = Q.comp P := by
  have nz : P ≠ 0 := ne_zero_of_natDegree_gt d
  have deg : 0 < P.degree := by
    rw [degree_eq_natDegree nz]
    exact_mod_cast d
  obtain ⟨S,hs⟩ := hP
  have nS : S ≠ 0 := by
    obtain ⟨i,a,b⟩ := (hs.and ((castTop hx).eventually (P.eventually_atTop_not_isRoot nz))).exists
    intro e
    rw [e,eval_zero] at a
    exact b a
  induction p using degree_lt_wf.induction with
  | h p ih =>
    by_cases h : p=0
    · exact ⟨0,by simp [h]⟩
    obtain ⟨r,t⟩ := hp
    have a : poly x y (p/P) := (parts hx hy nz nS
        (show same x y p P r S from by
          unfold same
          filter_upwards [hs,t] with i u v
          rw [u,v])).1
    have b : poly x y (p%P) := by
      obtain ⟨R,hR⟩ := a
      refine ⟨r-S*R,?_⟩
      have e : p%P = p-P*(p/P) := eq_sub_of_add_eq (EuclideanDomain.mod_add_div p P)
      filter_upwards [t,hR,hs] with i f g k
      rw [e,eval_sub,eval_mul,eval_sub,eval_mul,f,g,k]
    have small : (p%P).natDegree = 0 := by
      by_contra hh
      have d' := Nat.pos_of_ne_zero hh
      exact (mn _ b d').not_gt (natDegree_lt_natDegree (ne_zero_of_natDegree_gt d')
        (degree_mod_lt p nz))
    obtain ⟨Q,hQ⟩ := ih _ (degree_div_lt h deg) a
    refine ⟨C ((p%P).coeff 0) + X*Q,?_⟩
    rw [add_comp,C_comp,mul_comp,X_comp,←hQ,←eq_C_of_natDegree_eq_zero small,
      EuclideanDomain.mod_add_div]

lemma linearize (hy : Tendsto y atTop atTop)
    (small : ∀ᶠ i in atTop, x i ≤ y i)
    (hp : poly x y p) (d : p.natDegree = 1) :
    ∃ a b : ℚ, ∀ᶠ i in atTop, (x i:ℚ) = a*(y i:ℚ)+b := by
  obtain ⟨r,t⟩ := hp
  apply BonsaiDirections.linear hy small ((r - C (p.coeff 0))* C (p.coeff 1)⁻¹)
  have l : p.coeff 1 ≠ 0 := by
    rw [←d]
    change p.leadingCoeff ≠ 0
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < p.natDegree))
  filter_upwards [t] with i h
  conv_lhs at h => arg 2; rw [as_sum_range_C_mul_X_pow' p (by omega : p.natDegree < 2)]
  rw [eval_mul,eval_C,eval_sub,eval_C,←h]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,
    mul_one,eval_add,eval_C,eval_mul,eval_X]
  field_simp
  ring

lemma allPolys (hx : Tendsto x atTop atTop) (hy : Tendsto y atTop atTop)
    (small : ∀ᶠ i in atTop, x i ≤ y i)
    (hn : ¬ ∃ a b : ℚ, ∀ᶠ i in atTop, (x i:ℚ) = a*(y i:ℚ)+b) :
    ∃ P : ℚ[X], 2 ≤ P.natDegree ∧ ∀ p : ℚ[X], poly x y p → ∃ Q : ℚ[X], p=Q.comp P := by
  classical
  let U := {p : ℚ[X] | poly x y p ∧ 0 < p.natDegree}
  by_cases h : U.Nonempty
  · let P := degree_lt_wf.min U h
    have g : poly x y P ∧ 0 < P.natDegree := degree_lt_wf.min_mem U h
    have e : P.natDegree ≠ 1 := fun v => hn (linearize hy small g.1 v)
    refine ⟨P,by have := g.2; omega,minComp hx hy g.1 g.2 ?_⟩
    intro f a b
    exact le_of_not_gt fun t => degree_lt_wf.not_lt_min U (show f ∈ U from ⟨a,b⟩)
      (degree_lt_degree t)
  refine ⟨X^2,by simp,?_⟩
  intro p t
  have z : p.natDegree = 0 := Nat.eq_zero_of_not_pos (fun a => h ⟨p,t,a⟩)
  exact ⟨C (p.coeff 0),by rw [C_comp,←eq_C_of_natDegree_eq_zero z]⟩

end
end BonsaiCenters

open Filter Polynomial in
theorem bonsai_rational_common_parameter (x y : ℕ → ℕ)
    (hx : Tendsto x atTop atTop) (hy : Tendsto y atTop atTop)
    (small : ∀ᶠ i in atTop, x i ≤ y i)
    (hn : ¬ ∃ a b : ℚ, ∀ᶠ i in atTop, (x i:ℚ) = a*(y i:ℚ)+b) :
    ∃ P : ℚ[X], 2 ≤ P.natDegree ∧
      ∀ f g : RatFunc ℚ,
        (∀ᶠ j in atTop, RatFunc.eval (RingHom.id ℚ) (x j:ℚ) f =
          RatFunc.eval (RingHom.id ℚ) (y j:ℚ) g) →
        (∃ Q : ℚ[X], f.num = Q.comp P) ∧ ∃ R : ℚ[X], f.denom = R.comp P := by
  obtain ⟨P,d,t⟩ := BonsaiCenters.allPolys hx hy small hn
  refine ⟨P,d,?_⟩
  intro f g h
  have a : BonsaiCenters.same x y f.num f.denom g.num g.denom := by
    exact h
  obtain ⟨u,v⟩ := BonsaiCenters.both hx hy (RatFunc.denom_ne_zero f)
    (RatFunc.denom_ne_zero g) a (RatFunc.isCoprime_num_denom f)
  exact ⟨t _ u,t _ v⟩
