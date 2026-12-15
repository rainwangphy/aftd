import AFTD.Prelude
import AFTD.Kb.Tcs.LuTraceNormIncidence
import AFTD.Kb.Tcs.LuCurvePoints
import AFTD.Kb.Tcs.G

/-!
# lu_shifted_trace_norm_incidence

Topic: graphs   Node: 92db2159db22

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Shifted version of the elementary trace bound. Compare prescribed coefficients https://arxiv.org/abs/2109.02000.

For a finite extension of finite fields of orders Q and q, and b,c in the base field, let A count the x satisfying Norm(x)(Tr(x)+c)=b. Then (Q−1)(qA−Q)²≤Q²q^4.
-/

namespace LUAffine
open LUInc
open Finset Classical
noncomputable section
variable {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    {x y : E}


def total (b c : F) (u : E) :=
  ∑ x : E, test (b-c*Algebra.norm F x) (u*phi F x)

lemma stabilizer (b c : F) (hx : x≠0) : total b c (x^(Fintype.card F-1))=total b c (1:E) := by
  have hn : Algebra.norm F (x^(Fintype.card F-1)) = 1 := by
    rw [map_pow]
    exact FiniteField.pow_card_sub_one_eq_one _ ((Algebra.norm_ne_zero_iff (R:=F)).mpr hx)
  unfold total
  refine Fintype.sum_equiv (Equiv.mulLeft₀ _ (pow_ne_zero (Fintype.card F-1) hx)) _ _ fun y => ?_
  rw [one_mul,Equiv.mulLeft₀_apply,phi_mul,map_mul,hn,one_mul]
  rw [show phi F (x^(Fintype.card F-1))=x^(Fintype.card F-1) by rw [phi,hn,map_one,one_mul]]

lemma cancel (a₀ b : F)
    (notLine : ∀ a : F, y ≠ algebraMap F E a*x) :
    ∑ u : E, test a₀ (u*x)*test b (u*y) = 0 := by
  obtain ⟨v,hx,hy⟩ := orth b notLine
  let W := fun u : E => test a₀ (u*x)*test b (u*y)
  have e (a : F) : ∑ u, W u = ∑ u, W (u+algebraMap F E a*v) :=
    (Fintype.sum_equiv (Equiv.addRight (algebraMap F E a*v)) _ _ fun _ => rfl).symm
  have es := sum_congr (s₁:=univ) rfl (fun a _ => e a)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at es
  have emp (u : E) : ∑ a : F, W (u+algebraMap F E a*v)=0 := by
    have tr (a : F) (w : E) : Algebra.trace F E ((u+algebraMap F E a*v)*w)=
        Algebra.trace F E (u*w)+a*Algebra.trace F E (v*w) := by
      rw [add_mul,mul_assoc,←Algebra.smul_def,map_add,map_smul,smul_eq_mul]
    simp only [W,test,tr,hx,hy,mul_zero,mul_one,add_zero,←Finset.mul_sum]
    have q (a : F) : Algebra.trace F E (u*y)+a=b ↔ a=b-Algebra.trace F E (u*y) :=
      by rw [eq_sub_iff_add_eq,add_comm]
    simp [q,sum_sub_distrib]
  rw [sum_eq_zero (fun u _ => emp u)] at es
  exact (mul_eq_zero.mp es).resolve_left (by positivity)

lemma pair_bound (b c : F) (x : E) :
    ∑ y : E, ∑ u : E, test (b-c*Algebra.norm F x) (u*phi F x)*test (b-c*Algebra.norm F y) (u*phi F y) ≤
    (Fintype.card E:ℝ)*(Fintype.card F:ℝ)^3 := by
  let f (y u : E) := test (b-c*Algebra.norm F x) (u*phi F x)*test (b-c*Algebra.norm F y) (u*phi F y)
  have eq : ∑ y : E, ∑ u, f y u = ∑ y ∈ line F x, ∑ u, f y u := by
    symm
    apply sum_subset (subset_univ _)
    intro y _ hy
    apply cancel
    intro a e
    exact hy (fibre (F:=F) (mem_image.mpr ⟨a,mem_univ _,e.symm⟩))
  rw [show (∑ y : E, ∑ u : E, test (b-c*Algebra.norm F x) (u*phi F x)*test (b-c*Algebra.norm F y) (u*phi F y)) =
    ∑ y : E, ∑ u, f y u from rfl,eq]
  have h (y u : E) : f y u ≤ (Fintype.card F:ℝ)^2 := by
    apply (le_abs_self (f y u)).trans
    unfold f
    rw [abs_mul,sq]
    exact mul_le_mul (test_bound ..) (test_bound ..) (abs_nonneg _) (by positivity)
  refine (sum_le_sum (s:=line F x) fun y _ => sum_le_sum (s:=univ) fun u _ => h y u).trans ?_
  simp only [sum_const,card_univ,nsmul_eq_mul]
  have c : ((line F x).card:ℝ)≤ Fintype.card F := by
    exact_mod_cast (card_image_le.trans_eq (card_univ (α:=F)) : (line F x).card ≤ _)
  apply (mul_le_mul_of_nonneg_right c (by positivity : (0:ℝ)≤(Fintype.card E:ℝ)*Fintype.card F^2)).trans
  exact le_of_eq (by ring)

lemma variance (b c : F) :
    ∑ u : E, (total b c u)^2 ≤ (Fintype.card E:ℝ)^2*(Fintype.card F:ℝ)^3 := by
  simp only [total,sq,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  refine (sum_le_sum (s:=univ) (g:=fun _ : E => (Fintype.card E:ℝ)*(Fintype.card F:ℝ)^3) (fun x _ => ?_)).trans ?_
  · rw [sum_comm]
    refine le_trans (le_of_eq (sum_congr rfl fun y _ => sum_congr rfl fun u _ => mul_comm _ _)) (pair_bound b c x)
  · rw [sum_const,card_univ,nsmul_eq_mul]
    exact le_of_eq (by ring)


lemma incoming (F : Type) [Field F] [Fintype F] (u : E) :
    (univ.filter fun x : E => x^(Fintype.card F-1)=u).card ≤ Fintype.card F := by
  have h := Fintype.one_lt_card (α:=F)
  exact (LUCount.poly_bound (s:=univ.filter fun x : E => x^(Fintype.card F-1)=u)
    (Fintype.card F-1) (by omega) u (fun _ hy => (mem_filter.mp hy).2)).trans (by omega)

lemma lower (b c : F) :
    ((Fintype.card E:ℝ)-1)*(total b c (1:E))^2 ≤
    (Fintype.card F:ℝ)*∑ u : E, (total b c u)^2 := by
  let f (u : E) := (total b c u)^2
  have h : ∑ x : E, f (x^(Fintype.card F-1)) ≤ (Fintype.card F:ℝ)*∑ u : E, f u := by
    have h (x : E) : f (x^(Fintype.card F-1)) = ∑ u : E, if x^(Fintype.card F-1)=u then f u else 0 := by simp
    conv_lhs => arg 2; ext x; rw [h x]
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun u _ => ?_
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast incoming (F:=F) u) (sq_nonneg _)
  have u : ∑ x ∈ univ.erase (0:E), f (x^(Fintype.card F-1)) = ((Fintype.card E:ℝ)-1)*f 1 := by
    rw [sum_congr rfl (g:=fun _ => f 1) (fun x hx => by
      simp only [f,stabilizer b c (mem_erase.mp hx).1]),sum_const,nsmul_eq_mul,
      card_erase_of_mem (mem_univ _),card_univ,Nat.cast_sub Fintype.card_pos,Nat.cast_one]
  rw [← show f 1=(total b c (1:E))^2 from rfl,←u]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _).trans h

end
end LUAffine

open Finset Classical LUAffine in
theorem lu_shifted_trace_norm_incidence {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] (b c : F) :
    let A := (univ.filter fun x : E => Algebra.norm F x * (Algebra.trace F E x+c) = b).card
    ((Fintype.card E:ℝ)-1)*((Fintype.card F:ℝ)*A-Fintype.card E)^2 ≤
      (Fintype.card E:ℝ)^2*(Fintype.card F:ℝ)^4 := by
  classical
  dsimp only
  have eq : total b c (1:E) =
      (Fintype.card F:ℝ)*(univ.filter fun x : E => Algebra.norm F x * (Algebra.trace F E x+c) = b).card -
      Fintype.card E := by
    have iff (x : E) : Algebra.norm F x * (Algebra.trace F E x+c) = b ↔
        Algebra.norm F x * Algebra.trace F E x=b-c*Algebra.norm F x := by
      rw [eq_sub_iff_add_eq,mul_add,mul_comm c]
    simp only [total,LUInc.test,LUInc.phi,iff,one_mul,←Algebra.smul_def,map_smul,smul_eq_mul]
    rw [sum_sub_distrib,←sum_filter,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,
      mul_one,mul_comm]
  rw [←eq]
  apply (lower b c).trans
  apply (mul_le_mul_of_nonneg_left (variance (E:=E) b c)
    (by positivity : (0:ℝ)≤Fintype.card F)).trans
  exact le_of_eq (by ring)
