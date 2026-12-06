import AFTD.Prelude
import AFTD.Kb.Tcs.TransversalPoissonCoreSubsamplingDomination
import AFTD.Kb.Tcs.FiniteBernoulliRowCoverageProductBound

/-!
# transversal_sample_simultaneous_row_count

Topic: combinatorics   Node: a85db01210c0

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

A uniform-family subsample exists on which the given objective costs at most w+e and all row counts are within distance d of their common mean, under the stated second-moment margin.
-/

open Finset
namespace TransversalBernoulli
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem card_second (p c : ℝ) (E : Finset V) :
    avg p E (fun Q => ((Q.card:ℝ)+c)^2)=(p*E.card+c)^2+E.card*p*(1-p) := by
  classical
  induction E using Finset.induction_on generalizing c with
  | empty => simp [avg]
  | @insert x E hx ih =>
    rw [add_bit p E x hx,ih]
    have e : avg p E (fun Q => (((insert x Q).card:ℝ)+c)^2)=avg p E (fun Q => ((Q.card:ℝ)+(c+1))^2) := by
      apply congr_on; intro Q qe
      rw [card_insert_of_notMem (fun h => hx (qe h))]; push_cast; ring
    rw [e,ih,card_insert_of_notMem hx]; push_cast; ring
theorem row_variance (p : ℝ) (E : Finset V) :
    avg p univ (fun Q => (((Q∩E).card:ℝ)-p*E.card)^2)=E.card*p*(1-p) := by
  have eq := projection p (univ : Finset V) E (fun T => ((T.card:ℝ)+ -(p*E.card))^2)
  rw [univ_inter,card_second] at eq
  simpa [sub_eq_add_neg] using eq
theorem add_const_multiple (p : ℝ) (D : Finset V) (f g : Finset V → ℝ) (c : ℝ) :
    avg p D (fun Q => f Q+c*g Q)=avg p D f+c*avg p D g := by
  unfold avg; simp_rw [mul_add]; rw [sum_add_distrib,mul_sum]; congr 1; apply sum_congr rfl; intro Q _; ring
theorem select_good (p μ d w e : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (d0 : 0<d)
    (w0 : 0 ≤ w) (e0 : 0<e) (F : Finset (Finset V)) (s : ℕ) (sz : ∀ E∈F,E.card=s)
    (mean : p*s=μ) (g : Finset V → ℝ) (g0 : ∀ K,0 ≤ g K) (gw : avg p univ g ≤ w)
    (margin : w+(w+e)*((F.card:ℝ)*μ/d^2)<w+e) :
    ∃ K : Finset V, g K ≤ w+e ∧ ∀ E∈F,(((K∩E).card:ℝ)-μ)^2 ≤ d^2 := by
  classical
  let penalty (K : Finset V) := ∑ E∈F,(((K∩E).card:ℝ)-μ)^2
  have exactpen : avg p univ penalty = (F.card:ℝ)*μ*(1-p) := by
    dsimp only [penalty]; rw [add_sum]
    calc _ = ∑ _∈F,μ*(1-p) := by
               apply sum_congr rfl; intro E e
               have same : p*E.card=μ := by rw [sz E e,mean]
               rw [←same,row_variance,mul_comm (E.card:ℝ) p]
         _ = _ := by simp; ring
  have pen0 (K : Finset V) : 0 ≤ penalty K := sum_nonneg (fun _ _ => sq_nonneg _)
  have c0 : 0 ≤ (w+e)/d^2 := div_nonneg (by linarith) (sq_nonneg _)
  by_contra! fail
  have all (K : Finset V) (_ : K⊆univ) : w+e ≤ g K+((w+e)/d^2)*penalty K := by
    by_cases ok : g K ≤ w+e
    · obtain ⟨E,ee,too⟩ := fail K ok
      have le_ := single_le_sum (s:=F) (f:=fun E => (((K∩E).card:ℝ)-μ)^2) (fun _ _ => sq_nonneg _) ee
      have top : d^2 ≤ penalty K := too.le.trans le_
      have mul := mul_le_mul_of_nonneg_left top c0
      have z : (w+e)/d^2*d^2=w+e := by field_simp
      rw [z] at mul; linarith [g0 K]
    · linarith [mul_nonneg c0 (pen0 K)]
  have av := mono p p0 p1 univ all
  rw [const,add_const_multiple,exactpen] at av
  have μ0 : 0 ≤ μ := mean ▸ mul_nonneg p0 (Nat.cast_nonneg _)
  have trim := mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg F.card) μ0) (sub_le_self _ p0)
  have up := mul_le_mul_of_nonneg_left trim c0
  have rr : (w+e)/d^2*((F.card:ℝ)*μ)=(w+e)*((F.card:ℝ)*μ/d^2) := by ring
  rw [rr] at up
  linarith
end TransversalBernoulli

open TransversalBernoulli Finset in
open scoped Classical in
theorem transversal_sample_simultaneous_row_count {V : Type*} [Fintype V] [DecidableEq V] (p μ d w e : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (d0 : 0<d)
    (w0 : 0 ≤ w) (e0 : 0<e) (F : Finset (Finset V)) (s : ℕ) (sz : ∀ E∈F,E.card=s)
    (mean : p*s=μ) (g : Finset V → ℝ) (g0 : ∀ K,0 ≤ g K) (gw : avg p univ g ≤ w)
    (margin : w+(w+e)*((F.card:ℝ)*μ/d^2)<w+e) :
    ∃ K : Finset V, g K ≤ w+e ∧ ∀ E∈F,(((K∩E).card:ℝ)-μ)^2 ≤ d^2 := by
  exact TransversalBernoulli.select_good p μ d w e p0 p1 d0 w0 e0 F s sz mean g g0 gw margin
