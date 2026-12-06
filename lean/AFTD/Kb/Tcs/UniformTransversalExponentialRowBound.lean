import AFTD.Prelude
import AFTD.Kb.Tcs.UniformTransversalHalfActivityRowBound
import AFTD.Kb.Tcs.BernoulliDiscountedMissedRowProduct
import AFTD.Kb.Tcs.UniformTransversalActivityThinning
import AFTD.Kb.Tcs.FiniteBernoulliRowCoverageProductBound
import AFTD.Kb.Tcs.UniformTransversalIndependentMarkingDomination
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.FinsetTransversalNumber

/-!
# uniform_transversal_exponential_row_bound

Topic: combinatorics   Node: 40c649ce1f5a

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

Every positive-uniformity family of m distinct rows has weight at least [1−(1/2)(1−1/(2s))^s]^m, and hence at least (1−exp(−1/2)/2)^m. Duplicates in an indexed family can only weaken this bound.
-/

open Finset
namespace TransversalBernoulli
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem half_base (s : ℕ) (hs : 0 < s) (F : Finset (Finset V)) (hu : ∀ E∈F,E.card=s) :
    (1-(1/2:ℝ)*(1-1/(2*s:ℝ))^s)^F.card  ≤  uniform_minimal_transversal_weight s F := by
  classical
  let p : ℝ := 1/(2*s)
  have ss : (0:ℝ)<s := by exact_mod_cast hs
  have s1 : (1:ℝ)  ≤  s := by exact_mod_cast hs
  have p0 : 0 ≤ p := by dsimp [p]; positivity
  have p1 : p ≤ 1 := (div_le_one (by positivity : (0:ℝ)<2*s)).mpr (by linarith)
  have sep := soft_product (1/2) p (by norm_num) (by norm_num) p0 p1 F
  have same : (∏ E∈F,(1-(1-1/2)*(1-p)^E.card)) = (1-(1/2:ℝ)*(1-p)^s)^F.card := by
    rw [←prod_const]; apply prod_congr rfl; intro E he; rw [hu E he]; ring
  rw [same] at sep
  have step (Q : Finset V) (_ : Q⊆univ) : (1/2:ℝ)^(missed F Q).card  ≤  uniform_minimal_transversal_weight (2*s) (missed F Q) :=
    TransversalShort.uniform_half s hs _ (fun E he => hu E (mem_filter.mp he).1)
  refine sep.trans ((mono p p0 p1 univ step).trans ((thinning (2*s) p p0 p1 F).trans ?_))
  rw [weight_eq]
  apply sum_le_sum; intro Z _
  apply pow_le_pow_left₀ (add_nonneg p0 (mul_nonneg (sub_nonneg.mpr p1) (by positivity)))
  push_cast
  change p+(1-p)*p ≤ 1/(s:ℝ)
  have h : p+p=1/(s:ℝ) := by dsimp [p]; ring
  nlinarith [sq_nonneg p]
theorem exponential_base (s : ℕ) (hs : 0 < s) (F : Finset (Finset V)) (hu : ∀ E∈F,E.card=s) :
    (1-(1/2:ℝ)*Real.exp (-(1/2)))^F.card  ≤  uniform_minimal_transversal_weight s F := by
  have s1 : (1:ℝ)  ≤  s := by exact_mod_cast hs
  have ex := Real.one_sub_div_pow_le_exp_neg (n:=s) (t:=1/2) (by linarith : (1/2:ℝ)  ≤  s)
  have rearr : (1/2:ℝ)/s=1/(2*s) := by ring
  rw [rearr] at ex
  have el := Real.exp_le_one_iff.mpr (by norm_num : -(1/2:ℝ) ≤ 0)
  exact (pow_le_pow_left₀ (by linarith : 0 ≤ 1-(1/2:ℝ)*Real.exp (-(1/2))) (by linarith) _).trans (half_base s hs F hu)
theorem fifth_scalar : (1-Real.exp (-1))^4  ≤  (1-(1/2:ℝ)*Real.exp (-(1/2)))^5 := by
  have p0 : 0 ≤ 1-Real.exp (-1) := by linarith [Real.exp_neg_one_lt_half]
  have h : Real.exp (-(1/2:ℝ))^2 = Real.exp (-1) := by
    rw [pow_two,←Real.exp_add]; norm_num
  have q : Real.exp (-(1/2:ℝ))  ≤  0.607 := by nlinarith [Real.exp_neg_one_lt_d9,sq_nonneg (Real.exp (-(1/2:ℝ))-0.607)]
  have b : (0.6965:ℝ) ≤ 1-(1/2:ℝ)*Real.exp (-(1/2)) := by linarith
  calc _  ≤  (0.633:ℝ)^4 := pow_le_pow_left₀ p0 (by linarith [Real.exp_neg_one_gt_d9]) _
       _  ≤  (0.6965:ℝ)^5 := by norm_num
       _  ≤  _ := pow_le_pow_left₀ (by norm_num) b _
theorem small_transversal (m s : ℕ) (hs : 0 < s) (A : Fin m → Finset V) (hu : ∀ i,(A i).card=s)
    (small : 5*finset_transversal_number (univ.image A) ≤ m) :
    (1-Real.exp (-1))^(m-finset_transversal_number (univ.image A))  ≤  uniform_minimal_transversal_weight s (univ.image A) := by
  classical
  let p := 1-Real.exp (-1)
  let b := 1-(1/2:ℝ)*Real.exp (-(1/2))
  let F := univ.image A
  let t := finset_transversal_number F
  have cap : 5*t ≤ m := small
  have p0 : 0 ≤ p := by dsimp [p]; linarith [Real.exp_neg_one_lt_half]
  have p1 : p ≤ 1 := by dsimp [p]; linarith [Real.exp_pos (-1)]
  have b0 : 0 ≤ b := by dsimp [b]; linarith [Real.exp_le_one_iff.mpr (by norm_num : -(1/2:ℝ) ≤ 0)]
  have b1 : b ≤ 1 := by dsimp [b]; linarith [Real.exp_pos (-(1/2:ℝ))]
  have scale : (p^(m-t))^5  ≤  (b^m)^5 := by
    calc _ = p^((m-t)*5) := (pow_mul ..).symm
         _  ≤  p^(4*m) := pow_le_pow_of_le_one p0 p1 (by omega)
         _ = (p^4)^m := pow_mul .. 
         _  ≤  (b^5)^m := pow_le_pow_left₀ (pow_nonneg p0 _) fifth_scalar _
         _ = (b^m)^5 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have ord : p^(m-t)  ≤  b^m := le_of_not_gt (fun h => (not_lt_of_ge scale) (pow_lt_pow_left₀ h (pow_nonneg b0 _) (by decide)))
  have n : F.card ≤ m := by simpa [F] using (card_image_le (s:=univ) (f:=A))
  exact ord.trans ((pow_le_pow_of_le_one b0 b1 n).trans (exponential_base s hs F (by intro E e; obtain ⟨i,_,rfl⟩ := mem_image.mp e; exact hu i)))
end TransversalBernoulli

open TransversalBernoulli Finset in
open scoped Classical in
theorem uniform_transversal_exponential_row_bound {V : Type*} [Fintype V] [DecidableEq V] (s : ℕ) (hs : 0 < s) (F : Finset (Finset V)) (hu : ∀ E∈F,E.card=s) :
    (1-(1/2:ℝ)*(1-1/(2*s:ℝ))^s)^F.card  ≤  uniform_minimal_transversal_weight s F := by
  exact TransversalBernoulli.half_base s hs F hu
