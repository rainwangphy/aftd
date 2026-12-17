import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLossStrictNearDiagonal
import AFTD.Kb.Tcs.QubitCompressionLossFlatPhaseBound
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Weight

/-!
# qubit_permuted_phase_covariance

Topic: quantum   Node: 260a7b231300

Provenance: helper lemma. Helper for OP-3544, on the objective of arXiv:2612.14414 Eq. (3). IN-2187, experiment 65706.

Take n ≥ 4 and distinct indices a,b. Let z consist of n complex units summing to zero whose squares also sum to zero. Let r be a complex vector with sum zero and r_a = r_b. For each permutation σ write w=z∘σ and T=∑_k(w_b conjugate(w_k)+conjugate(w_a) w_k) r_k. Then (n−2)(n−1) times the uniform mean of |T|² equals 2n times ((n−2) times the squared Euclidean norm of r plus 2n times |r_a|²).
-/

namespace QMoment
open Matrix Complex Finset QFlat
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2100000
variable {n : ℕ}
local notation "Vec" => Fin n → ℂ
local notation "SqM" => Matrix (Fin n) (Fin n) ℂ
local notation "Phs" => Fin n → Fin 4
local notation "Obs" => Fin (n-1) → Matrix (Fin n) (Fin n) ℂ

local notation "Perms" => Equiv.Perm (Fin n)
local notation "NP" => (Fintype.card (Equiv.Perm (Fin n)) : ℂ)
variable {a b k l : Fin n} {z : Fin n → ℂ}

lemma roots (hn : 4 ≤ n) : ∃ z : Fin n → ℂ, reg z ∧ QFlat.zero z ∧ ∑ i, (z i)^2 = 0 := by
  let x := Complex.exp (2 * Real.pi * Complex.I / (n:ℂ))
  have hr : IsPrimitiveRoot x n := Complex.isPrimitiveRoot_exp n (by omega)
  refine ⟨fun i => x^i.val, fun i => ?_, ?_, ?_⟩
  · rw [norm_pow,hr.norm'_eq_one (by omega),one_pow]
  · unfold QFlat.zero
    rw [Fin.sum_univ_eq_sum_range (fun i => x^i)]
    exact hr.geom_sum_eq_zero (by omega)
  · have g : ∀ i, (x^i)^2 = (x^2)^i := by intro i; rw [← pow_mul,← pow_mul,mul_comm]
    simp_rw [g]
    rw [Fin.sum_univ_eq_sum_range (fun i => (x^2)^i)]
    apply (mul_eq_zero.mp (show (∑ i ∈ range n, (x^2)^i)*(x^2-1) = 0 by
      rw [geom_sum_mul,g n |>.symm,hr.pow_eq_one,one_pow,sub_self])).resolve_right
    exact sub_ne_zero.mpr (hr.pow_ne_one_of_pos_of_lt (by decide) (by omega))

lemma perm_sum (f : Perms → ℂ) (k l : Fin n) :
    ∑ σ : Perms, f (σ * Equiv.swap k l) = ∑ σ, f σ :=
  Equiv.sum_comp (Equiv.mulRight (Equiv.swap k l)) f

lemma distinct_avg (hn : 4 ≤ n) (ab : a≠b) (hz : reg z) (h0 : QFlat.zero z) :
    ((n:ℂ)-1) * (∑ σ : Perms, conj (z (σ a)) * z (σ b)) = -NP := by
  let f := fun k => ∑ σ : Perms, conj (z (σ a)) * z (σ k)
  have e : ∀ k ∈ univ.erase a, f k = f b := by
    intro k hk
    have ak := Ne.symm (ne_of_mem_erase hk)
    have t := perm_sum (fun σ => conj (z (σ a)) * z (σ b)) b k
    simpa only [f,Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne ab ak,
        Equiv.swap_apply_left] using t
  have r : ∑ k, f k = 0 := by
    unfold f; rw [sum_comm]
    refine sum_eq_zero fun σ _ => ?_
    rw [← mul_sum,Equiv.sum_comp σ z,show ∑ i, z i = 0 from h0,mul_zero]
  have u : f a = NP := by simp [f,unit_c hz]
  rw [← add_sum_erase _ _ (mem_univ a),u,sum_congr rfl e,sum_const,card_erase_of_mem (mem_univ a),
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub (by omega),Nat.cast_one] at r
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact r)

def cov (a b : Fin n) (z : Vec) (i j : Fin n) :=
  ∑ σ : Perms, conj (QFlat.weight a b (z ∘ σ) i) * QFlat.weight a b (z ∘ σ) j

lemma weight_same (a b : Fin n) (z : Vec) (hz : reg z) : QFlat.weight a b z a = QFlat.weight a b z b := by
  unfold QFlat.weight; rw [mul_comm (z b) (conj (z b)),unit_c hz a,unit_c hz b]; ring

lemma cov_same (a b : Fin n) (z : Vec) (hz : reg z) (k : Fin n) :
    cov a b z b k = cov a b z a k ∧ cov a b z k b = cov a b z k a := by
  have s : ∀ σ : Perms, QFlat.weight a b (z ∘ σ) a = QFlat.weight a b (z ∘ σ) b :=
    fun σ => weight_same a b _ (fun i => hz _)
  simp only [cov,s,and_self]

lemma cov_adj (a b : Fin n) (z : Vec) (k l : Fin n) :
    conj (cov a b z k l) = cov a b z l k := by
  simp only [cov,map_sum,map_mul,starRingEnd_self_apply,mul_comm]

lemma cov_move (z : Vec) (hk : k ∈ rest a b) (hl : l ∈ rest a b) (i j : Fin n) :
    cov a b z ((Equiv.swap k l) i) ((Equiv.swap k l) j) = cov a b z i j := by
  obtain ⟨kb,ka⟩ := mem_rest.mp hk
  obtain ⟨lb,la⟩ := mem_rest.mp hl
  have t := perm_sum (fun σ => conj (QFlat.weight a b (z ∘ σ) i) * QFlat.weight a b (z ∘ σ) j) k l
  simpa only [cov,QFlat.weight,Function.comp_apply,Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (Ne.symm ka) (Ne.symm la),
    Equiv.swap_apply_of_ne_of_ne (Ne.symm kb) (Ne.symm lb)] using t

lemma cov_sum (a b i : Fin n) (h0 : QFlat.zero z) : ∑ j, cov a b z i j = 0 := by
  unfold cov
  rw [sum_comm]
  refine sum_eq_zero fun σ _ => ?_
  have e : QFlat.zero (z ∘ σ) := (Equiv.sum_comp σ z).trans h0
  rw [← mul_sum,show ∑ j, QFlat.weight a b (z ∘ σ) j = 0 from sum_weight a b _ e,mul_zero]


lemma weight_sq (a b k : Fin n) (hz : reg z) :
    conj (QFlat.weight a b z k) * QFlat.weight a b z k =
    2 + conj (z a) * conj (z b) * (z k)^2 + z a * z b * conj ((z k)^2) := by
  have g : ∀ i, conj (z i)*z i*conj (z k)*z k = 1 := by
    intro i; rw [unit_c hz i,one_mul,unit_c hz k]
  simp only [QFlat.weight,map_add,map_mul,starRingEnd_self_apply,map_pow]
  linear_combination g a + g b

lemma cov_trace (a b : Fin n) (hz : reg z) (h2 : ∑ i, (z i)^2 = 0) :
    ∑ k, cov a b z k k = 2*n*NP := by
  unfold cov
  rw [sum_comm]
  have e : ∀ σ : Perms, ∑ k, conj (QFlat.weight a b (z ∘ σ) k) * QFlat.weight a b (z ∘ σ) k =
      2*(n:ℂ) := by
    intro σ
    have h : reg (z ∘ σ) := fun i => hz _
    have t : ∑ i, ((z ∘ σ) i)^2 = 0 := (Equiv.sum_comp σ (fun j => (z j)^2)).trans h2
    simp only [weight_sq a b _ h,sum_add_distrib,← mul_sum,← map_sum,t,map_zero,mul_zero,
      add_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  simp only [e,sum_const,card_univ,nsmul_eq_mul]; ring

lemma cov_aa (hn : 4 ≤ n) (ab : a≠b) (hz : reg z) (h0 : QFlat.zero z) :
    ((n:ℂ)-1)*cov a b z a a = 2*(n-2:ℂ)*NP := by
  have e : ∀ σ : Perms, conj (QFlat.weight a b (z ∘ σ) a) * QFlat.weight a b (z ∘ σ) a =
      2 + conj (z (σ a)) * z (σ b) + conj (z (σ b)) * z (σ a) := by
    intro σ
    simp only [QFlat.weight,Function.comp_apply,map_add,map_mul,starRingEnd_self_apply,
      unit_c hz,map_one]
    linear_combination (conj (z (σ b))*z (σ b))*unit_c hz (σ a) + unit_c hz (σ b)
  simp only [cov,e,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  linear_combination distinct_avg hn ab hz h0 + distinct_avg hn ab.symm hz h0

lemma rest_card (hn : 4 ≤ n) (ab : a ≠ b) : ((rest a b).card:ℂ) = (n:ℂ) - 2 := by
  rw [QFlat.num ab (by omega),Nat.cast_sub (by omega),Nat.cast_ofNat]

lemma cov_ak (hn : 4 ≤ n) (ab : a ≠ b) (hk : k ∈ rest a b)
    (hz : reg z) (h0 : QFlat.zero z) :
    ((n:ℂ)-1)*cov a b z a k = -4*NP := by
  have e : ∀ j ∈ rest a b, cov a b z a j = cov a b z a k := by
    intro j hj
    simpa only [Equiv.swap_apply_of_ne_of_ne (Ne.symm (mem_rest.mp hk).2)
      (Ne.symm (mem_rest.mp hj).2),Equiv.swap_apply_left] using cov_move z hk hj a k
  have t := cov_sum a b a h0
  rw [separate ab,(cov_same a b z hz a).2,sum_congr rfl e,sum_const,nsmul_eq_mul,
    rest_card hn ab] at t
  have h2 : (n:ℂ)-2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n≠2 by omega))
  apply mul_left_cancel₀ h2
  linear_combination ((n:ℂ)-1)*t - 2*cov_aa hn ab hz h0

lemma cov_ka (hn : 4 ≤ n) (ab : a ≠ b) (hk : k ∈ rest a b)
    (hz : reg z) (h0 : QFlat.zero z) :
    ((n:ℂ)-1)*cov a b z k a = -4*NP := by
  simpa [cov_adj,map_ofNat] using congrArg (starRingEnd ℂ) (cov_ak hn ab hk hz h0)

lemma cov_kk (hn : 4 ≤ n) (ab : a ≠ b) (hk : k ∈ rest a b)
    (hz : reg z) (h0 : QFlat.zero z) (h2 : ∑ i, (z i)^2 = 0) :
    ((n:ℂ)-2)*(n-1)*cov a b z k k = (2*n*(n-1)-4*(n-2))*NP := by
  have e : ∀ j ∈ rest a b, cov a b z j j = cov a b z k k := by
    intro j hj
    simpa only [Equiv.swap_apply_left] using cov_move z hk hj k k
  have t := cov_trace a b hz h2
  rw [separate ab,(cov_same a b z hz b).1,(cov_same a b z hz a).2,sum_congr rfl e,sum_const,
    nsmul_eq_mul,rest_card hn ab] at t
  linear_combination ((n:ℂ)-1)*t - 2*cov_aa hn ab hz h0


lemma cov_kl (hn : 4 ≤ n) (ab : a ≠ b) (hk : k ∈ rest a b) (hl : l ∈ rest a b)
    (kl : k ≠ l) (hz : reg z) (h0 : QFlat.zero z) (h2 : ∑ i, (z i)^2 = 0) :
    ((n:ℂ)-2)*(n-1)*cov a b z k l = -2*(n-4)*NP := by
  have e : ∀ j ∈ (rest a b).erase k, cov a b z k j = cov a b z k l := by
    intro j hj
    obtain ⟨jk,hj⟩ := mem_erase.mp hj
    simpa only [Equiv.swap_apply_of_ne_of_ne kl jk.symm,Equiv.swap_apply_left]
      using cov_move z hl hj k l
  have t := cov_sum a b k h0
  rw [separate ab,(cov_same a b z hz k).2,← add_sum_erase _ _ hk,sum_congr rfl e,sum_const,
    nsmul_eq_mul,card_erase_of_mem hk,Nat.cast_sub (card_pos.mpr ⟨k,hk⟩),rest_card hn ab,
    Nat.cast_one] at t
  have h3 : (n:ℂ)-3 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n≠3 by omega))
  apply mul_left_cancel₀ h3
  linear_combination ((n:ℂ)-2)*(n-1)*t - 2*((n:ℂ)-2)*cov_ka hn ab hk hz h0 -
    cov_kk hn ab hk hz h0 h2

lemma cov_a_eval (hn : 4 ≤ n) (ab : a ≠ b) (hz : reg z) (h0 : QFlat.zero z)
    (r : Vec) (hr : QFlat.zero r) (he : r a = r b) :
    ((n:ℂ)-1)*(∑ l, cov a b z a l*r l) = 4*n*NP*r a := by
  have e : ∀ l ∈ rest a b, ((n:ℂ)-1)*(cov a b z a l*r l) = -4*NP*r l := by
    intro l hl; rw [← mul_assoc,cov_ak hn ab hl hz h0]
  rw [separate ab,(cov_same a b z hz a).2,← he,mul_add,mul_add,
    mul_sum,sum_congr rfl e,← mul_sum,rest_sum ab hr he]
  linear_combination (2*r a)*cov_aa hn ab hz h0

lemma cov_k_eval (hn : 4 ≤ n) (ab : a ≠ b) (hk : k ∈ rest a b)
    (hz : reg z) (h0 : QFlat.zero z) (h2 : ∑ i, (z i)^2 = 0)
    (r : Vec) (hr : QFlat.zero r) (he : r a = r b) :
    ((n:ℂ)-2)*(n-1)*(∑ l, cov a b z k l*r l) = 2*n*NP*((n-2)*r k-2*r a) := by
  have e : ∀ l ∈ (rest a b).erase k,
      ((n:ℂ)-2)*(n-1)*(cov a b z k l*r l) = -2*(n-4)*NP*r l := by
    intro l hl
    obtain ⟨lk,hl⟩ := mem_erase.mp hl
    rw [← mul_assoc,cov_kl hn ab hk hl lk.symm hz h0 h2]
  have sr := rest_sum ab hr he
  rw [← add_sum_erase _ _ hk] at sr
  rw [separate ab,(cov_same a b z hz k).2,← he,← add_sum_erase _ _ hk,
    mul_add,mul_add,mul_add,mul_sum,sum_congr rfl e,← mul_sum]
  linear_combination (2*r a*((n:ℂ)-2))*cov_ka hn ab hk hz h0 +
    (r k)*cov_kk hn ab hk hz h0 h2 + (-2*(n-4:ℂ)*NP)*sr
end
end QMoment
namespace QMoment
open Matrix Complex Finset QFlat
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2100000
variable {n : ℕ}
local notation "Vec" => Fin n → ℂ
local notation "SqM" => Matrix (Fin n) (Fin n) ℂ
local notation "Phs" => Fin n → Fin 4
local notation "Obs" => Fin (n-1) → Matrix (Fin n) (Fin n) ℂ

local notation "Perms" => Equiv.Perm (Fin n)
local notation "NP" => (Fintype.card (Equiv.Perm (Fin n)) : ℂ)
variable {a b k l : Fin n} {z : Fin n → ℂ}

lemma cov_energy (a b : Fin n) (z r : Vec) :
    ((∑ σ : Perms, normSq (test a b r (z ∘ σ)):ℝ):ℂ) =
    ∑ k, conj (r k)*(∑ l, cov a b z k l * r l) := by
  simp only [ofReal_sum,normSq_eq_conj_mul_self,test,map_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [cov,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun σ _ => ?_
  simp only [map_mul]; ring

lemma cov_full (hn : 4 ≤ n) (ab : a ≠ b) (hz : reg z) (h0 : zero z)
    (h2 : ∑ i, (z i)^2 = 0)
    (r : Vec) (hr : zero r) (he : r a = r b) :
    ((n:ℝ)-2)*(n-1)*(∑ σ : Perms, normSq (test a b r (z ∘ σ))) =
      2*n*(Fintype.card (Equiv.Perm (Fin n)) : ℝ)*
        ((n-2)*(∑ k, normSq (r k)) + 2*n*normSq (r a)) := by
  apply Complex.ofReal_injective
  simp only [ofReal_mul,ofReal_sub,ofReal_add,ofReal_natCast,ofReal_ofNat,ofReal_one]
  rw [cov_energy,separate ab]
  simp only [ofReal_sum,normSq_eq_conj_mul_self]
  let f := fun k => conj (r k) * (∑ l, cov a b z k l * r l)
  have fb : f b = f a := by simp only [f,← he,(cov_same a b z hz _).1]
  have fr : ∀ k ∈ rest a b,
      ((n:ℂ)-2)*(n-1)*f k =
      2*n*NP*((n-2)*(conj (r k)*r k)-conj (r k)*(2*r a)) := by
    intro k hk; unfold f
    linear_combination (conj (r k))*cov_k_eval hn ab hk hz h0 h2 r hr he
  have fa : ((n:ℂ)-1)*f a = 4*n*NP*(conj (r a)*r a) := by
    unfold f
    linear_combination (conj (r a))*cov_a_eval hn ab hz h0 r hr he
  have u : ∑ k ∈ rest a b, conj (r k) = -2 * conj (r a) := by
    simpa only [map_sum,map_mul,map_neg,map_ofNat] using congrArg (starRingEnd ℂ) (rest_sum ab hr he)
  change ((n:ℂ)-2)*(n-1)*(f a + (f b + ∑ k ∈ rest a b, f k)) = _
  rw [fb,mul_add,mul_add,mul_sum,sum_congr rfl fr,
    separate ab (fun k => conj (r k)*r k),← he]
  simp only [← mul_sum,sum_sub_distrib,← sum_mul,u]
  linear_combination (2*((n:ℂ)-2))*fa

lemma cov_lower (hn : 4 ≤ n) (ab : a ≠ b) (hz : reg z) (h0 : zero z)
    (h2 : ∑ i, (z i)^2 = 0)
    (r : Vec) (hr : zero r) (he : r a = r b) :
    2*(Fintype.card (Equiv.Perm (Fin n)) : ℝ)*(∑ k, normSq (r k)) ≤
      ∑ σ : Perms, normSq (test a b r (z ∘ σ)) := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have u := cov_full hn ab hz h0 h2 r hr he
  apply le_of_mul_le_mul_left _ (show 0<((n:ℝ)-2)*(n-1) by
    exact mul_pos (by linarith) (by linarith))
  rw [u]
  have s : 0 ≤ ∑ k, normSq (r k) := sum_nonneg fun _ _ => normSq_nonneg _
  have t := normSq_nonneg (r a)
  have w : 0 ≤ (n:ℝ)-2 := by linarith
  have v := mul_nonneg (show (0:ℝ) ≤ Fintype.card (Equiv.Perm (Fin n)) by positivity)
    (add_nonneg (mul_nonneg w s) (mul_nonneg (sq_nonneg (n:ℝ)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) t)))
  linarith
end
end QMoment

theorem qubit_permuted_phase_covariance (n : ℕ) (hn : 4 ≤ n) (a b : Fin n) (ab : a ≠ b)
    (z r : Fin n → ℂ) (hz : ∀ i, ‖z i‖ = 1) (h0 : ∑ i, z i = 0) (h2 : ∑ i, (z i)^2 = 0)
    (hr : ∑ i, r i = 0) (he : r a = r b) :
    ((n:ℝ)-2)*(n-1)*(∑ σ : Equiv.Perm (Fin n), Complex.normSq (QFlat.test a b r (z ∘ σ))) =
      2*n*(Fintype.card (Equiv.Perm (Fin n)) : ℝ)*
        ((n-2)*(∑ k, Complex.normSq (r k)) + 2*n*Complex.normSq (r a)) := by
  exact QMoment.cov_full hn ab hz h0 h2 r hr he
