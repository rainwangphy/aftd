import AFTD.Prelude
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# lu_trace_norm_incidence

Topic: graphs   Node: 28334e031c52

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Elementary second moment for the even first-pair count. Stronger classical estimates for prescribed trace and norm are related to https://arxiv.org/abs/0706.2112.

Let F have q elements and its finite extension E have Q. For b in F let A count x in E with Norm(x) Tr(x)=b. Then (Q−1)(qA−Q)²≤Q² q^4.
-/

namespace LUInc
open Finset Classical
noncomputable section
variable {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    {x y : E}

def phi (F : Type) [Field F] [Algebra F E] (x : E) := algebraMap F E (Algebra.norm F x)*x

def test (b : F) (x : E) : ℝ :=
  (if Algebra.trace F E x=b then (Fintype.card F:ℝ) else 0)-1

def total (b : F) (u : E) := ∑ x : E, test b (u*phi F x)

lemma phi_mul (F : Type) [Field F] [Algebra F E] (x y : E) :
    phi F (x*y) = phi F x*phi F y := by
  simp only [phi,map_mul]
  ring

lemma stabilizer (b : F) (hx : x≠0) : total b (phi F x)=total b (1:E) := by
  unfold total
  exact Fintype.sum_equiv (Equiv.mulLeft₀ x hx) _ _ fun y => by
    rw [one_mul,Equiv.mulLeft₀_apply,phi_mul]

lemma test_bound (b : F) (x : E) : |test b x| ≤ (Fintype.card F:ℝ) := by
  have : (1:ℝ) < Fintype.card F := by exact_mod_cast (Fintype.one_lt_card (α:=F))
  unfold test
  split <;> rw [abs_le] <;> constructor <;> linarith

lemma orth (b : F)
    (notLine : ∀ a : F, y ≠ algebraMap F E a*x) :
    ∃ u : E, Algebra.trace F E (u*x)=0 ∧ Algebra.trace F E (u*y)=1 := by
  obtain ⟨z,hz⟩ := Algebra.trace_surjective F E 1
  by_cases hx : x=0
  · have hy : y ≠ 0 := by simpa using notLine 0
    exact ⟨z/y,by rw [hx,mul_zero,map_zero],by rw [div_mul_cancel₀ _ hy,hz]⟩
  let v := z/x
  have hv : Algebra.trace F E (v*x)=1 := by rw [show v=z/x from rfl,div_mul_cancel₀ _ hx,hz]
  let a := Algebra.trace F E (v*y)
  let t := z/(y-algebraMap F E a*x)
  have ht : Algebra.trace F E (t*y) - a*Algebra.trace F E (t*x)=1 := by
    have e : t*(y-algebraMap F E a*x)=z := div_mul_cancel₀ _ (sub_ne_zero.mpr (notLine a))
    have u := congrArg (Algebra.trace F E) e
    rw [mul_sub,mul_left_comm t (algebraMap F E a),←Algebra.smul_def,
      map_sub,map_smul,smul_eq_mul,hz] at u
    exact u
  refine ⟨t-algebraMap F E (Algebra.trace F E (t*x))*v,?_,?_⟩
  · rw [sub_mul,mul_assoc,←Algebra.smul_def,map_sub,map_smul,smul_eq_mul,hv,mul_one,sub_self]
  · rw [sub_mul,mul_assoc,←Algebra.smul_def,map_sub,map_smul,smul_eq_mul,mul_comm (Algebra.trace F E (t*x))]
    exact ht

lemma cancel (b : F)
    (notLine : ∀ a : F, y ≠ algebraMap F E a*x) :
    ∑ u : E, test b (u*x)*test b (u*y) = 0 := by
  obtain ⟨v,hx,hy⟩ := orth b notLine
  let W := fun u : E => test b (u*x)*test b (u*y)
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

def line (F : Type) [Field F] [Fintype F] [Algebra F E] (x : E) :=
  univ.image fun a : F => algebraMap F E a*x

lemma fibre (h : phi F y ∈ line F (phi F x)) : y ∈ line F x := by
  obtain ⟨a,_,ha⟩ := mem_image.mp h
  by_cases e : y=0
  · exact mem_image.mpr ⟨0,mem_univ _,by rw [map_zero,zero_mul,e]⟩
  have nz := (Algebra.norm_ne_zero_iff (R:=F)).mpr e
  refine mem_image.mpr ⟨a*Algebra.norm F x/Algebra.norm F y,mem_univ _,?_⟩
  unfold phi at ha
  have nn : algebraMap F E (Algebra.norm F y)≠0 := by simpa using (algebraMap F E).injective.ne nz
  rw [map_div₀,map_mul,div_mul_eq_mul_div,div_eq_iff nn]
  rw [mul_assoc,ha,mul_comm]

lemma pair_bound (b : F) (x : E) :
    ∑ y : E, ∑ u : E, test b (u*phi F x)*test b (u*phi F y) ≤
    (Fintype.card E:ℝ)*(Fintype.card F:ℝ)^3 := by
  let f (y u : E) := test b (u*phi F x)*test b (u*phi F y)
  have eq : ∑ y : E, ∑ u, f y u = ∑ y ∈ line F x, ∑ u, f y u := by
    symm
    apply sum_subset (subset_univ _)
    intro y _ hy
    apply cancel
    intro a e
    exact hy (fibre (F:=F) (mem_image.mpr ⟨a,mem_univ _,e.symm⟩))
  rw [show (∑ y : E, ∑ u : E, test b (u*phi F x)*test b (u*phi F y)) =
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

lemma variance (b : F) :
    ∑ u : E, (total b u)^2 ≤ (Fintype.card E:ℝ)^2*(Fintype.card F:ℝ)^3 := by
  simp only [total,sq,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  refine (sum_le_sum (s:=univ) (g:=fun _ : E => (Fintype.card E:ℝ)*(Fintype.card F:ℝ)^3) (fun x _ => ?_)).trans ?_
  · rw [sum_comm]
    refine le_trans (le_of_eq (sum_congr rfl fun y _ => sum_congr rfl fun u _ => mul_comm _ _)) (pair_bound b x)
  · rw [sum_const,card_univ,nsmul_eq_mul]
    exact le_of_eq (by ring)

lemma incoming (u : E) :
    (univ.filter fun x : E => phi F x=u).card ≤ Fintype.card F := by
  have su : (univ.filter fun x : E => phi F x=u) ⊆ line F u := by
    intro x hx
    have q := (mem_filter.mp hx).2
    by_cases h : x=0
    · exact mem_image.mpr ⟨0,mem_univ _,by simp [h]⟩
    have nz := (Algebra.norm_ne_zero_iff (R:=F)).mpr h
    refine mem_image.mpr ⟨(Algebra.norm F x)⁻¹,mem_univ _,?_⟩
    rw [←q,phi,←mul_assoc,←map_mul,inv_mul_cancel₀ nz,map_one,one_mul]
  exact (card_le_card su).trans (card_image_le.trans_eq card_univ)

lemma lower (b : F) :
    ((Fintype.card E:ℝ)-1)*(total b (1:E))^2 ≤
    (Fintype.card F:ℝ)*∑ u : E, (total b u)^2 := by
  let f (u : E) := (total b u)^2
  have h : ∑ x : E, f (phi F x) ≤ (Fintype.card F:ℝ)*∑ u : E, f u := by
    have h (x : E) : f (phi F x) = ∑ u : E, if phi F x=u then f u else 0 := by simp
    conv_lhs => arg 2; ext x; rw [h x]
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun u _ => ?_
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast incoming (F:=F) u) (sq_nonneg _)
  have u : ∑ x ∈ univ.erase (0:E), f (phi F x) = ((Fintype.card E:ℝ)-1)*f 1 := by
    rw [sum_congr rfl (g:=fun _ => f 1) (fun x hx => by
      simp only [f,stabilizer b (mem_erase.mp hx).1]),sum_const,nsmul_eq_mul,
      card_erase_of_mem (mem_univ _),card_univ,Nat.cast_sub Fintype.card_pos,Nat.cast_one]
  rw [← show f 1=(total b (1:E))^2 from rfl,←u]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _).trans h

end
end LUInc

open Finset Classical LUInc in
theorem lu_trace_norm_incidence {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] (b : F) :
    let A := (univ.filter fun x : E => Algebra.norm F x * Algebra.trace F E x = b).card
    ((Fintype.card E:ℝ)-1)*((Fintype.card F:ℝ)*A-Fintype.card E)^2 ≤
      (Fintype.card E:ℝ)^2*(Fintype.card F:ℝ)^4 := by
  classical
  dsimp only
  have eq : total b (1:E) =
      (Fintype.card F:ℝ)*(univ.filter fun x : E => Algebra.norm F x * Algebra.trace F E x = b).card -
      Fintype.card E := by
    simp only [total,test,phi,one_mul,←Algebra.smul_def,map_smul,smul_eq_mul]
    rw [sum_sub_distrib,←sum_filter,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,
      mul_one,mul_comm]
  rw [←eq]
  apply (lower b).trans
  apply (mul_le_mul_of_nonneg_left (variance (E:=E) b)
    (by positivity : (0:ℝ)≤Fintype.card F)).trans
  exact le_of_eq (by ring)
