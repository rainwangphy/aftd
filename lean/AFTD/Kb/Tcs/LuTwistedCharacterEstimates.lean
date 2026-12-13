import AFTD.Prelude
import AFTD.Kb.Tcs.LuCurvePoints
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.G

/-!
# lu_twisted_character_estimates

Topic: graphs   Node: 2ff01e3f5cd7

Provenance: helper lemma. OP-3535. Counting extension of the transfer, polynomial divisor, character variance and shift methods used for OP-3475 in lu_girth_linear_coprime and its dependencies.

In a finite field of odd characteristic, sum the quadratic character of x to the parity of n times the character of x^n minus 4K over nonzero x. The total has zero mean over K, second moment at most 2n times the field size and controlled correlation with the character of minus 4K. At nonzero K its square is at most 8n² times the field size.
-/

set_option maxHeartbeats 2800000

namespace LUChi
open Finset Polynomial Classical
variable {F : Type} [Field F] [Fintype F] {n : ℕ} {x y K : F}
noncomputable section


def chi (x : F) : ℝ := quadraticChar F x

theorem oddChar (h2 : (2:F) ≠ 0) : ringChar F ≠ 2 := by
  intro h
  have e := ringChar.Nat.cast_ringChar (R:=F)
  rw [h,Nat.cast_ofNat] at e
  exact h2 e

theorem mul (x y : F) : chi (x*y) = chi x * chi y := by
  simp [chi,map_mul]

theorem at_zero : chi (0:F) = 0 := by simp [chi]

theorem square (hx : x ≠ 0) : chi (x^2) = 1 := by simp [chi,quadraticChar_sq_one' hx]

theorem bound (x : F) : |chi x| ≤ 1 := by
  by_cases h : x=0
  · simp [h,at_zero]
  rcases quadraticChar_dichotomy h with e|e <;> simp [chi,e]

omit [Fintype F] in
theorem four (h2 : (2:F) ≠ 0) : (4:F) ≠ 0 := by
  rw [show (4:F)=2*2 by ring]
  exact mul_ne_zero h2 h2

theorem zero_sum (h2 : (2:F) ≠ 0) : ∑ x : F, chi x = 0 := by
  unfold chi
  exact_mod_cast quadraticChar_sum_zero (oddChar h2)

theorem centered (h2 : (2:F) ≠ 0) (u : F) : ∑ K : F, chi (u-4*K) = 0 := by
  refine (Fintype.sum_equiv ((Equiv.mulLeft₀ 4 (four h2)).trans (Equiv.subLeft u))
    (fun K => chi (u-4*K)) chi (fun _ => rfl)).trans (zero_sum h2)

theorem pair (h2 : (2:F) ≠ 0) {u v : F} (h : u ≠ v) :
    ∑ K : F, chi (u-4*K)*chi (v-4*K) = -1 := by
  have he : ∑ K : F, chi (u-4*K)*chi (v-4*K) = ∑ a : F, chi (u-a)*chi (v-a) :=
    Fintype.sum_equiv (Equiv.mulLeft₀ 4 (four h2)) _ _ fun _ => rfl
  have hsum : ∑ a ∈ univ.erase (1:F), chi a = -1 := by
    rw [sum_erase_eq_sub (mem_univ _),zero_sum h2]
    simp [chi]
  rw [he,←hsum,←sum_erase_add _ _ (mem_univ v),sub_self,at_zero,mul_zero,add_zero]
  refine sum_bij (fun a _ => (u-a)/(v-a)) ?_ ?_ ?_ ?_
  · intro a ha
    have hn : v-a ≠ 0 := sub_ne_zero.mpr (mem_erase.mp ha).1.symm
    apply mem_erase.mpr
    rw [ne_eq,div_eq_iff hn,one_mul]
    exact ⟨by intro he;apply h;linear_combination he,mem_univ _⟩
  · intro a ha b hb he
    rw [div_eq_div_iff (sub_ne_zero.mpr (mem_erase.mp ha).1.symm)
      (sub_ne_zero.mpr (mem_erase.mp hb).1.symm)] at he
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    linear_combination he
  · intro b hb
    have hn := sub_ne_zero.mpr (mem_erase.mp hb).1
    let a := (b*v-u)/(b-1)
    have ha : a*(b-1)=b*v-u := div_mul_cancel₀ _ hn
    have hne : a ≠ v := by
      intro e
      rw [e] at ha
      apply h
      linear_combination ha
    refine ⟨a,mem_erase.mpr ⟨hne,mem_univ _⟩,?_⟩
    rw [div_eq_iff (sub_ne_zero.mpr hne.symm)]
    linear_combination ha
  · intro a ha
    have hn : v-a ≠ 0 := sub_ne_zero.mpr (mem_erase.mp ha).1.symm
    rw [←mul,show (u-a)*(v-a)=(u-a)/(v-a)*(v-a)^2 by field_simp,mul,square hn,mul_one]

def weight (n : ℕ) (x : F) := if x=0 then (0:ℝ) else chi (x^(n%2))

def term (n : ℕ) (K x : F) := weight n x * chi (x^n-4*K)

def total (n : ℕ) (K : F) := ∑ x : F, term n K x

theorem weight_le (n : ℕ) (x : F) : |weight n x| ≤ 1 := by
  unfold weight
  split
  · simp
  · exact bound _

theorem term_le (n : ℕ) (K x : F) : |term n K x| ≤ 1 := by
  rw [term,abs_mul]
  exact mul_le_one₀ (weight_le n _) (abs_nonneg _) (bound _)

theorem total_le (n : ℕ) (K : F) : |total n K| ≤ Nat.card F := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa [Nat.card_eq_fintype_card] using sum_le_sum (s:=univ) (fun x _ => term_le n K x)

theorem total_zero (h2 : (2:F) ≠ 0) (n : ℕ) : ∑ K : F, total n K = 0 := by
  unfold total term
  rw [sum_comm]
  apply sum_eq_zero
  intro x _
  rw [←mul_sum,centered h2,mul_zero]

theorem total_first (h2 : (2:F) ≠ 0) (n : ℕ) :
    |∑ K : F, chi (0-4*K)*total n K| ≤ Nat.card F := by
  unfold total term
  simp_rw [mul_sum]
  rw [sum_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (b:=∑ _x : F, (1:ℝ)) (sum_le_sum ?_) (by simp [Nat.card_eq_fintype_card])
  intro x _
  by_cases h : x=0
  · simp [weight,h]
  simp_rw [mul_left_comm _ (weight n x),←mul_sum]
  rw [pair h2 (pow_ne_zero n h).symm,mul_neg_one,abs_neg]
  exact weight_le n x


theorem row (h2 : (2:F) ≠ 0) (n : ℕ) (x y : F) :
    ∑ K : F, term n K x * term n K y ≤
      1 + (if x^n=y^n then (Nat.card F:ℝ) else 0) := by
  by_cases h : x^n=y^n
  · rw [if_pos h]
    apply le_trans (b:=∑ _K : F, (1:ℝ)) (sum_le_sum ?_) (by simp [Nat.card_eq_fintype_card])
    intro K _
    exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_one₀ (term_le ..) (abs_nonneg _) (term_le ..))
  · rw [if_neg h,add_zero]
    simp only [term,mul_mul_mul_comm (weight n x) _ (weight n y),←mul_sum,pair h2 h]
    apply (le_abs_self _).trans
    rw [mul_neg_one,abs_neg,abs_mul]
    exact mul_le_one₀ (weight_le ..) (abs_nonneg _) (weight_le ..)

theorem variance (h2 : (2:F) ≠ 0) (hn : 0 < n) :
    ∑ K : F, (total n K)^2 ≤ (2*n:ℝ)*(Nat.card F:ℝ)^2 := by
  let q : ℝ := Nat.card F
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 ≤ q := by unfold q;positivity
  have hh (x : F) : (∑ y : F, ∑ K : F, term n K x * term n K y) ≤ 2*(n:ℝ)*q := by
    apply (sum_le_sum (s:=univ) (fun y _ => row h2 n x y)).trans
    have ht : #{y : F | x^n=y^n} ≤ n :=
      LUCount.poly_bound _ hn _ (fun y hy => (mem_filter.mp hy).2.symm)
    rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
      card_univ,←Nat.card_eq_fintype_card,mul_one]
    have hb : (#{y : F | x^n=y^n} : ℝ) ≤ n := by exact_mod_cast ht
    change q + _ * q ≤ _
    linarith [mul_le_mul_of_nonneg_right hb hq,mul_le_mul_of_nonneg_right hn' hq]
  unfold total
  simp only [show ∀ a : ℝ, a^2 = a*a from fun _ => pow_two _,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  refine le_trans (b := ∑ _x : F, 2*(n:ℝ)*q) (sum_le_sum ?_) ?_
  · intro x _;rw [sum_comm];simpa only [mul_comm] using hh x
  rw [sum_const,card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card]
  dsimp [q]
  exact le_of_eq (by ring)

theorem scaled (n : ℕ) (K z : F) (hz : z ≠ 0) : total n (z^(2*n)*K) = total n K := by
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft₀ (z^2) (pow_ne_zero _ hz))
  intro x
  have he : weight n (z^2*x)=weight n x := by
    by_cases hx : x=0
    · simp [hx]
    rw [weight,weight,if_neg hx,if_neg (mul_ne_zero (pow_ne_zero _ hz) hx),mul_pow,
      pow_right_comm,mul,square (pow_ne_zero _ hz),one_mul]
  simp only [Equiv.mulLeft₀_apply,term,he]
  rw [show (z^2*x)^n-4*(z^(2*n)*K)=(z^n)^2*(x^n-4*K) by
    rw [mul_pow,pow_right_comm,←pow_mul,mul_comm n]; ring,
    mul,square (pow_ne_zero _ hz),one_mul]

theorem spread (h2 : (2:F) ≠ 0) (hn : 0 < n) (hk : K ≠ 0) :
    (total n K)^2 ≤ 8*(n:ℝ)^2*(Nat.card F:ℝ) := by
  let V := (univ : Finset F).erase 0
  let f := fun z : F => z^(2*n)*K
  have hV : (V.card : ℝ) = (Nat.card F:ℝ)-1 := by
    simp only [V,card_erase_of_mem (mem_univ _),card_univ,Nat.card_eq_fintype_card]
    rw [Nat.cast_sub (by exact Fintype.card_pos)];simp
  have h (c : F) : ∑ z ∈ V.filter (fun z => f z = c), (total n (f z))^2 ≤
      (2*n:ℝ)*(total n c)^2 := by
    have ht : (V.filter (fun z => f z = c)).card ≤ 2*n := by
      apply LUCount.poly_bound _ (by omega) (c/K)
      intro z hz
      exact (eq_div_iff hk).mpr (mem_filter.mp hz).2
    have he := sum_congr (s₁:=V.filter (fun z => f z = c)) rfl
      (fun z hz => congrArg (fun b => (total n b)^2) (mem_filter.mp hz).2)
    rw [he,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (sq_nonneg _)
  have hh := sum_le_sum (s:=univ) (fun c _ => h c)
  rw [sum_fiberwise_of_maps_to (fun z (_ : z ∈ V) => mem_univ (f z)),← mul_sum] at hh
  have he : ∑ z ∈ V, (total n (f z))^2 = ∑ _z ∈ V, (total n K)^2 := by
    apply sum_congr rfl
    intro z hz
    rw [show f z=z^(2*n)*K from rfl,scaled n _ _ (mem_erase.mp hz).1]
  rw [he,sum_const,nsmul_eq_mul,hV] at hh
  have H := hh.trans (mul_le_mul_of_nonneg_left (variance h2 hn) (by positivity : (0:ℝ) ≤ 2*n))
  have hq : 2 ≤ (Nat.card F:ℝ) := by exact_mod_cast (show 2 ≤ Nat.card F from Finite.one_lt_card)
  apply le_of_mul_le_mul_left _ (show 0 < (Nat.card F:ℝ) by linarith)
  linarith only [H,mul_le_mul_of_nonneg_right hq (sq_nonneg (total n K))]

theorem norm_bound (h2 : (2:F) ≠ 0) (hn : 0 < n) (hk : K ≠ 0)
    (q : ℝ) (hq : 2 ≤ q) {j : ℕ} (hj : 2 ≤ j) (he : (Nat.card F:ℝ)=q^j) :
    |total n K| ≤ (3*(n:ℝ)/q^(j/2))*q^j := by
  have h := spread h2 hn hk
  rw [he] at h
  have h0 : 0 < q := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,div_pow,←pow_mul,←pow_mul]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right h (by positivity)).trans
  rw [mul_assoc,←pow_add]
  have g := pow_le_pow_right₀ (show 1 ≤ q by linarith) (show j+j/2*2 ≤ j*2 by omega)
  exact mul_le_mul (by nlinarith) g (by positivity) (by positivity)


end
end LUChi

theorem lu_twisted_character_estimates {F : Type} [Field F] [Fintype F] {n : ℕ}
    (h2 : (2:F) ≠ 0) (hn : 0 < n) :
    (∑ K : F, (LUChi.total n K)^2) ≤ (2*n:ℝ)*(Nat.card F:ℝ)^2 ∧
    (∀ K : F, K ≠ 0 → (LUChi.total n K)^2 ≤ 8*(n:ℝ)^2*(Nat.card F:ℝ)) ∧
    (∑ K : F, LUChi.total n K) = 0 ∧
    |∑ K : F, LUChi.chi (0-4*K)*LUChi.total n K| ≤ Nat.card F := by
  exact ⟨LUChi.variance h2 hn,fun _ hk => LUChi.spread h2 hn hk,
    LUChi.total_zero h2 n,LUChi.total_first h2 n⟩
