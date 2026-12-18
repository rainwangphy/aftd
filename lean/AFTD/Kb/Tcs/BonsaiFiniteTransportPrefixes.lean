import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.M
import AFTD.Kb.GameTheoryEconomics.Ell
import AFTD.Kb.Tcs.Monomial
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_finite_transport_prefixes

Topic: combinatorics   Node: f4c02b334c08

Provenance: helper lemma. OP-3598. Next step toward arbitrary multiplicities for a fixed finite list of branches, arXiv:2612.18870 Corollary 7.7. Experiment 66613.

Fix a finite list of polynomials F_i(t,Y) over the rationals equal to one at t=0, and a natural k. Only finitely many polynomials W(t,Y) of t degree at most k satisfy all the following conditions. The coefficient of t^0 is one, that of t^j has Y degree at most j, and W(t,1)=1. For some natural n>k and two vectors of natural exponents each at most n, the coefficients through t^k of W^(n+1) times the product of F_i(t,Y) to the first exponents equal those of (W+Y times the Y derivative of W) times the product of F_i(t,YW) to the second exponents.
-/

open Polynomial
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000
namespace BonsaiDiscrete
open Finset Polynomial
noncomputable section
private theorem clear_sum {N Z : ℕ} {a : ℤ} {s : Finset ℕ} {b : ℕ → ℤ} {d : ℕ → ℕ}
    (hn : 0 < N) (hd : ∀ i ∈ s, 0 < d i)
    (hz : ∀ i ∈ s, d i ∣ Z)
    (eq : (a:ℚ)/N + ∑ i ∈ s, (b i:ℚ)/(d i) = 0) :
    (N:ℤ) ∣ (Z:ℤ)*a := by
  let w := ∑ i ∈ s, ((Z / d i:ℕ):ℤ)*b i
  have h : (Z:ℚ)*(∑ i ∈ s, (b i:ℚ)/(d i)) = (w:ℚ) := by
    unfold w
    rw [mul_sum,Int.cast_sum]
    refine sum_congr rfl ?_
    intro i hi
    have t : (0:ℚ) < d i := by exact_mod_cast hd i hi
    have e : ((Z / d i:ℕ):ℚ) * d i = Z := by exact_mod_cast Nat.div_mul_cancel (hz i hi)
    rw [Int.cast_mul,Int.cast_natCast,← mul_div_assoc,div_eq_iff t.ne']
    rw [← e]
    ring
  have hq : (0:ℚ) < N := by exact_mod_cast hn
  have he := congrArg (fun x : ℚ => (Z:ℚ)*x) eq
  rw [mul_add,h,mul_zero,← mul_div_assoc] at he
  have e : (Z:ℚ)*a = N*(-(w:ℚ)) := by
    rw [mul_comm (N:ℚ)]
    exact (div_eq_iff hq.ne').mp (eq_neg_of_add_eq_zero_left he)
  exact ⟨-w,by exact_mod_cast e⟩

private theorem project {N L : ℕ} {a : ℤ} {s : Finset ℕ} {b : ℕ → ℤ} {d : ℕ → ℕ}
    (hn : 0 < N) (hd : ∀ i ∈ s, 0 < d i)
    (hl : ∀ i ∈ s, N.gcd (d i) ∣ L)
    (eq : (a:ℚ)/N + ∑ i ∈ s, (b i:ℚ)/(d i) = 0) :
    (N:ℤ) ∣ (L:ℤ)*a := by
  let G := N.gcd L
  let co := fun i => d i / N.gcd (d i)
  let M := ∏ i ∈ s, co i
  have ng : G ∣ N := Nat.gcd_dvd_left _ _
  have lg : G ∣ L := Nat.gcd_dvd_right _ _
  have cp : Nat.Coprime (N/G) M := by
    apply Nat.Coprime.prod_right
    intro i hi
    have e : N.gcd (d i) ∣ G := Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (hl i hi)
    have div : N/G ∣ N/N.gcd (d i) := by
      rw [Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left _ _)]
      have := Nat.mul_dvd_mul e (dvd_refl (N/G))
      rwa [Nat.mul_div_cancel' ng] at this
    exact Nat.Coprime.of_dvd_left div
      (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hn))
  have dm (i) (hi : i ∈ s) : d i ∣ L*M := by
    have h : co i ∣ M := dvd_prod_of_mem co hi
    have div := Nat.mul_dvd_mul (hl i hi) h
    unfold co at div
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)] at div
  have div := clear_sum hn hd dm eq
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast,
      mul_comm L M,mul_assoc] at div
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast]
  have dl : G ∣ L*a.natAbs := dvd_mul_of_dvd_left lg _
  have l := Nat.div_dvd_div ng div
  rw [Nat.mul_div_assoc _ dl] at l
  have t := Nat.mul_dvd_mul_left G (cp.dvd_of_dvd_mul_left l)
  rwa [Nat.mul_div_cancel' ng,Nat.mul_div_cancel' dl] at t

lemma integral (n k : ℕ) (kn : k < n) (p : ℚ[X]) (d : ℤ) (a : ℕ → ℤ)
    (s : ∑ i ∈ range (k+1), p.coeff i = 0)
    (e : ∀ i ≤ k, (a i:ℚ) = d * p.coeff i * ((n-i:ℕ):ℚ)) (i : ℕ) (hi : i ≤ k) :
    (↑(n-i:ℕ) : ℤ) ∣ (k.factorial:ℤ) * a i := by
  have m : i ∈ range (k+1) := mem_range.mpr (by omega)
  have z : (∑ j ∈ range (k+1), (a j:ℚ) / ((n-j:ℕ):ℚ)) = 0 := by
    rw [←mul_zero (d:ℚ),←s,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have t := mem_range.mp hj
    rw [e j (by omega),mul_div_cancel_right₀ _ (by exact_mod_cast (show n-j ≠ 0 by omega))]
  rw [←add_sum_erase _ _ m] at z
  apply project (d := fun j => n-j) (b := a) (by omega) _ _ z
  · intro j hj
    have := mem_range.mp (mem_erase.mp hj).2
    omega
  intro j hj
  obtain ⟨ne,h⟩ := mem_erase.mp hj
  have := mem_range.mp h
  rcases lt_or_gt_of_ne ne with t|t
  · have dv := Nat.dvd_sub (Nat.gcd_dvd_right (n-i) (n-j)) (Nat.gcd_dvd_left (n-i) (n-j))
    exact dv.trans (Nat.dvd_factorial (by omega) (by omega))
  have dv := Nat.dvd_sub (Nat.gcd_dvd_left (n-i) (n-j)) (Nat.gcd_dvd_right (n-i) (n-j))
  exact dv.trans (Nat.dvd_factorial (by omega) (by omega))

lemma small (n k : ℕ) (kn : k < n) (i : ℕ) (hi : i ≤ k) (a c w : ℤ)
    (p : 0 ≤ c) (bound : |a| ≤ (↑n+1)*c)
    (eq : (k.factorial:ℤ)*a = ↑(n-i:ℕ)*w) :
    |w| ≤ (k.factorial:ℤ)*((↑k+2)*c) := by
  have h : (0:ℤ) < ↑(n-i:ℕ) := by exact_mod_cast (show 0 < n-i by omega)
  have t : (n:ℤ)+1 ≤ ↑(n-i:ℕ)*((k:ℤ)+2) := by
    have l : (1:ℤ) ≤ ↑(n-i:ℕ) := by omega
    nlinarith [mul_le_mul_of_nonneg_right l (show (0:ℤ) ≤ k by omega),
      show (i:ℤ) ≤ k by exact_mod_cast hi,show (↑(n-i:ℕ):ℤ) = n - (i:ℤ) by omega]
  apply le_of_mul_le_mul_left _ h
  rw [←abs_of_pos h,←abs_mul,←eq,abs_mul,abs_of_nonneg (Int.natCast_nonneg _),abs_of_pos h]
  calc
    _ ≤ (k.factorial:ℤ)*(↑(n-i:ℕ)*((k:ℤ)+2)*c) :=
      mul_le_mul_of_nonneg_left (bound.trans (mul_le_mul_of_nonneg_right t p)) (by positivity)
    _ = _ := by ring

lemma grid {ι : Type} [Fintype ι] (k : ℕ) (g : ℕ → ι → ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ c : ℕ → ι → ℤ, ∀ i ≤ k, ∀ j, (c i j : ℚ) = d * g i j := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun v : Fin (k+1) × ι => g v.1.val v.2)
  have e (i : ℕ) (hi : i ≤ k) (j : ι) : ∃ w : ℤ, (w:ℚ) = (b.val:ℚ) * g i j := by
    obtain ⟨w,hw⟩ := hb (⟨i,by omega⟩,j)
    exact ⟨w,by simpa [zsmul_eq_mul] using hw⟩
  choose! c hc using e
  exact ⟨b,nonZeroDivisors.ne_zero b.property,c,hc⟩

lemma rows {ι : Type} [Fintype ι] (k : ℕ) (g : ℕ → ι → ℚ) :
    {p : ℚ[X] | p.natDegree ≤ k ∧ p.eval 1 = 0 ∧
      ∃ n : ℕ, k < n ∧ ∃ t : ι → ℕ, (∀ j, t j ≤ n+1) ∧
        ∀ i ≤ k, ((n-i:ℕ):ℚ)*p.coeff i = ∑ j, (t j:ℚ) * g i j}.Finite := by
  classical
  obtain ⟨d,nd,c,hc⟩ := grid k g
  let Cb (i : ℕ) : ℤ := ∑ j, |c i j|
  let L (i : Fin (k+1)) : ℤ := (k.factorial:ℤ)*((↑k+2)*Cb i)
  let F (i : Fin (k+1)) := (fun a : ℤ => (a:ℚ)/((k.factorial:ℚ)*d)) ''
      Set.Icc (-(L i)) (L i)
  have fin := Set.Finite.pi' (t := F) (fun i => (Set.finite_Icc _ _).image _)
  let encode := fun p : ℚ[X] => fun i : Fin (k+1) => p.coeff i
  refine Set.Finite.of_finite_image (f:=encode) (fin.subset ?_) ?_
  · rintro _ ⟨p,⟨deg,one,n,kn,t,ht,hg⟩,rfl⟩ i
    have su : ∑ j ∈ range (k+1), p.coeff j = 0 := by
      have ev := congrArg (eval 1) (p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le deg))
      simpa [one,eval_finsetSum] using ev.symm
    let a (i : ℕ) : ℤ := ∑ j, (t j:ℤ) * c i j
    have e (i : ℕ) (hi : i ≤ k) : (a i:ℚ) = d * p.coeff i * ((n-i:ℕ):ℚ) := by
      rw [mul_assoc,mul_comm (p.coeff i),hg i hi,mul_sum]
      unfold a
      rw [Int.cast_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Int.cast_mul,Int.cast_natCast,hc i hi]; ring
    have hi : i.val ≤ k := Nat.lt_succ_iff.mp i.isLt
    have bound : |a i| ≤ (↑n+1)*Cb i := by
      refine le_trans (abs_sum_le_sum_abs _ _) ?_
      unfold Cb
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht j) (abs_nonneg _)
    obtain ⟨w,hw⟩ := integral n k kn p d a su e i hi
    have v : |w| ≤ L i := small n k kn i hi _ _ _ (sum_nonneg fun _ _ => abs_nonneg _)
      bound hw
    refine ⟨w,abs_le.mp v,?_⟩
    change (w:ℚ)/((k.factorial:ℚ)*d) = p.coeff i
    have z : (n-i.val:ℕ) ≠ 0 := by omega
    rw [div_eq_iff (mul_ne_zero (by exact_mod_cast (Nat.factorial_pos k).ne') (by exact_mod_cast nd))]
    apply mul_left_cancel₀ (show ((n-i.val:ℕ):ℚ) ≠ 0 by exact_mod_cast z)
    have u := congrArg (Int.cast : ℤ → ℚ) hw
    simp only [Int.cast_mul,Int.cast_natCast,e i hi] at u
    linear_combination -u
  · intro p hp q hq t
    apply Polynomial.ext
    intro i
    by_cases h : i ≤ k
    · exact congrFun t ⟨i,by omega⟩
    rw [coeff_eq_zero_of_natDegree_lt (hp.1.trans_lt (not_le.mp h)),
      coeff_eq_zero_of_natDegree_lt (hq.1.trans_lt (not_le.mp h))]
end
end BonsaiDiscrete
namespace BonsaiJet
open Finset Polynomial
noncomputable section
local notation "R" => Polynomial ℚ
local notation "S" => Polynomial (Polynomial ℚ)
local notation "σ" => (Bivariate.swap : (Polynomial (Polynomial ℚ)) ≃ₐ[ℚ] (Polynomial (Polynomial ℚ)))

def inv (j : ℕ) (p : S) := ∑ i ∈ range (j+1), (1-p)^i
def logD (j : ℕ) (p : S) := derivative p * inv j p
def ell (j : ℕ) (p : S) := (logD j p).coeff j

lemma inv_ok (j : ℕ) (p : S) (p0 : p.eval 0 = 1) : X^(j+1) ∣ 1 - p * inv j p := by
  have h : X ∣ (1-p) := by rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,p0,eval_one,sub_self]
  have e : inv j p * p = 1-(1-p)^(j+1) := by
    simpa only [inv,sub_sub_cancel] using geom_sum_mul_neg (1-p) (j+1)
  rw [mul_comm,e,sub_sub_cancel]
  exact pow_dvd_pow_of_dvd h _

lemma approx (j : ℕ) (p : S) (p0 : p.eval 0 = 1) :
    X^(j+1) ∣ derivative p - p*logD j p := by
  rw [logD,show derivative p - p*(derivative p*inv j p) =
    derivative p*(1-p*inv j p) by ring]
  exact (inv_ok j p p0).mul_left _

lemma solve (j : ℕ) (p Z : S) (p0 : p.eval 0 = 1)
    (h : X^(j+1) ∣ derivative p - p*Z) : ell j p = Z.coeff j := by
  have a := h.mul_right (inv j p)
  have b := (inv_ok j p p0).mul_left Z
  have e := dvd_sub a b
  rw [show (derivative p - p*Z)*inv j p - Z*(1-p*inv j p) = logD j p - Z by
    unfold logD; ring] at e
  have c := X_pow_dvd_iff.mp e j (by omega)
  rw [coeff_sub,sub_eq_zero] at c
  exact c

lemma ellMul (j : ℕ) (p q : S) (a : p.eval 0 = 1) (b : q.eval 0 = 1) :
    ell j (p*q) = ell j p + ell j q := by
  change _ = (logD j p).coeff j + (logD j q).coeff j
  rw [←coeff_add]
  apply solve j _ _ (by rw [eval_mul,a,b,one_mul])
  rw [derivative_mul,show derivative p * q + p * derivative q -
    p*q*(logD j p+logD j q) =
    (derivative p-p*logD j p)*q + p*(derivative q-q*logD j q) by ring]
  exact dvd_add ((approx j p a).mul_right _) ((approx j q b).mul_left _)

lemma ellPow (j : ℕ) (p : S) (a : p.eval 0 = 1) (m : ℕ) :
    ell j (p^m) = (m:R)*ell j p := by
  induction m with
  | zero => simp [ell,logD]
  | succ m ih =>
    rw [pow_succ,ellMul _ _ _ (by rw [eval_pow,a,one_pow]) a,ih,Nat.cast_succ]
    ring

lemma ellProd {ι : Type} (j : ℕ) (f : ι → S) (hf : ∀ i, (f i).eval 0 = 1)
    (a : ι → ℕ) (s : Finset ι) :
    ell j (∏ i ∈ s, f i ^ a i) = ∑ i ∈ s, (a i:R)*ell j (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ell,logD]
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,ellMul _ _ _ (by simp [hf]) (by simp [eval_prod,hf]),
      ih,ellPow j _ (hf i)]

lemma ellSub (j : ℕ) (p q : S) (a : p.eval 0 = 1) (b : q.eval 0 = 1)
    (h : X^(j+1) ∣ p-q) : ell j p - ell j q = (p-q).coeff (j+1) * ((j:R)+1) := by
  let v := derivative (p-q)
  have dv : X^j ∣ v := by simpa only [Nat.add_sub_cancel] using pow_sub_one_dvd_derivative_of_pow_dvd h
  have m : X ∣ 1-p := by rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,a,eval_one,sub_self]
  have u : X^(j+1) ∣ v*(1-p) := by rw [pow_succ]; exact mul_dvd_mul dv m
  have e : ell j p = (logD j q + v).coeff j := by
    apply solve j _ _ a
    have z := dvd_add (dvd_sub (approx j q b) (h.mul_right (logD j q))) u
    convert z using 1
    unfold v
    rw [map_sub]
    ring
  rw [e,coeff_add, show v = derivative (p-q) from rfl,coeff_derivative]
  unfold ell
  ring

lemma transpose (p : S) (m n : ℕ) :
    ((σ p).coeff m).coeff n = (p.coeff n).coeff m := by
  induction p using Polynomial.induction_on' with
  | add p q ih ij => simp only [map_add,coeff_add,ih,ij]
  | monomial i a =>
    induction a using Polynomial.induction_on' with
    | add a b ih ij => simp only [map_add,coeff_add,ih,ij]
    | monomial j r =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hi : i = n <;> by_cases hj : j = m <;> simp [coeff_monomial,hi,hj]

lemma ev (p : S) (j : ℕ) :
    ((σ p).coeff j).eval 1 = (p.eval 1).coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q ih ij => simp only [map_add,coeff_add,eval_add,ih,ij]
  | monomial i a =>
    rw [Bivariate.swap_monomial,coeff_mul_C,coeff_map,eval_mul,eval_C,eval_pow,eval_X,
      one_pow,mul_one,eval_monomial,one_pow,mul_one]

lemma const (p : S) : (σ p).eval 0 = p.map (evalRingHom (0:ℚ)) := by
  apply Polynomial.ext
  intro i
  rw [←coeff_zero_eq_eval_zero,transpose,coeff_map,coeff_zero_eq_eval_zero]
  rfl

def jac (W : S) := W + X * derivative W
lemma jac_row (W : S) (j i : ℕ) :
    ((σ (jac W)).coeff j).coeff i = ((σ W).coeff j).coeff i * ((i:ℚ)+1) := by
  rw [transpose,transpose,jac,coeff_add,coeff_add]
  cases i with
  | zero => simp
  | succ i =>
    rw [coeff_X_mul,coeff_derivative,mul_add,mul_one,coeff_add,coeff_mul_natCast,Nat.cast_succ]
    ring

lemma jac_zero (W : S) (w0 : (σ W).eval 0 = 1) : (σ (jac W)).eval 0 = 1 := by
  rw [const,jac,Polynomial.map_add,Polynomial.map_mul,←derivative_map,map_X,←const,w0]
  simp

lemma divSwap (W : S) (j : ℕ) : X^j ∣ σ W ↔ (C X:S)^j ∣ W := by
  have e := map_dvd_iff (σ) (a := (C X:S)^j) (b := W)
  simpa [Bivariate.swap_X] using e

lemma delta (p W V : S) (j : ℕ) (hp : p.map (evalRingHom (0:ℚ)) = 1)
    (h : X^(j+1) ∣ σ W - σ V) :
    X^(j+2) ∣ σ (p.comp (X*W)) - σ (p.comp (X*V)) := by
  have dp : (C X:S) ∣ p-1 := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [X_dvd_iff,coeff_zero_eq_eval_zero]
    change evalRingHom (0:ℚ) _ = _
    rw [←coeff_map,Polynomial.map_sub,hp,Polynomial.map_one,sub_self,coeff_zero]
  obtain ⟨T,ht⟩ := dp
  have q : p = C X*T+1 := sub_eq_iff_eq_add.mp ht
  rw [←map_sub,divSwap,pow_succ,q,add_comp,add_comp,one_comp,one_comp,mul_comp,
    mul_comp,C_comp,C_comp,add_sub_add_right_eq_sub,←mul_sub,mul_comm (_^(j+1))]
  apply mul_dvd_mul dvd_rfl
  rw [←map_sub,divSwap] at h
  have dv := sub_dvd_eval_sub (X*W) (X*V) (T.map C)
  rw [←eval₂_eq_eval_map,←eval₂_eq_eval_map] at dv
  rw [←mul_sub] at dv
  exact (h.mul_left X).trans dv
variable {r : ℕ}
def sub (p W : S) := σ (p.comp (X*W))

lemma subConst (p W : S) (hp : p.map (evalRingHom (0:ℚ)) = 1) :
    (sub p W).eval 0 = 1 := by
  rw [sub,const,Polynomial.map_comp,hp,one_comp]

lemma subLog (p W V : S) (j : ℕ) (hp : p.map (evalRingHom (0:ℚ)) = 1)
    (h : X^(j+1) ∣ σ W - σ V) : ell j (sub p W) = ell j (sub p V) := by
  have dv : X^(j+2) ∣ sub p W - sub p V := delta p W V j hp h
  have d := ellSub j _ _ (subConst p W hp) (subConst p V hp)
    ((pow_dvd_pow _ (show j+1 ≤ j+2 by omega)).trans dv)
  rwa [X_pow_dvd_iff.mp dv _ (by omega),zero_mul,sub_eq_zero] at d

def agree (F : Fin r → S) (n k : ℕ) (a b : Fin r → ℕ) (W : S) :=
  ∀ j ≤ k, (σ (W^(n+1) * ∏ i, (F i)^(a i))).coeff j =
    (σ (jac W * ∏ i, ((F i).comp (X*W))^(b i))).coeff j

lemma equation (F : Fin r → S) (hF : ∀ i, (F i).map (evalRingHom (0:ℚ)) = 1)
    {n k : ℕ} {a b : Fin r → ℕ} {W : S} (e : agree F n k a b W)
    (j : ℕ) (jk : j+1 ≤ k) (o : (σ W).eval 0 = 1) (V : S)
    (dv : X^(j+1) ∣ σ W - σ V) :
    ((n+1:ℕ):R)*ell j (σ W) + ∑ i, (a i:R)*ell j (σ (F i)) =
      ell j (σ (jac W)) + ∑ i, (b i:R)*ell j (sub (F i) V) := by
  let P := σ (W^(n+1) * ∏ i, (F i)^(a i))
  let Q := σ (jac W * ∏ i, ((F i).comp (X*W))^(b i))
  have h : X^(j+2) ∣ P-Q := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_sub,sub_eq_zero]
    exact e i (by omega)
  have p : P = (σ W)^(n+1) * ∏ i, (σ (F i))^(a i) := by simp only [P,map_mul,map_pow,map_prod]
  have q : Q = σ (jac W) * ∏ i, (sub (F i) W)^(b i) := by simp only [Q,sub,map_mul,map_pow,map_prod]
  have zf (i) : (σ (F i)).eval 0 = 1 := by rw [const,hF]
  have zg (i) : (sub (F i) W).eval 0 = 1 := subConst _ _ (hF i)
  have l : (∏ i, (σ (F i))^(a i)).eval 0 = 1 := by simp [eval_prod,zf]
  have s : (∏ i, (sub (F i) W)^(b i)).eval 0 = 1 := by simp [eval_prod,zg]
  have po : ((σ W)^(n+1)).eval 0 = 1 := by simp [o]
  have jo := jac_zero _ o
  have ne := ellSub j P Q (by rw [p,eval_mul,po,l,one_mul]) (by rw [q,eval_mul,jo,s,one_mul])
    ((pow_dvd_pow _ (show j+1 ≤ j+2 by omega)).trans h)
  rw [X_pow_dvd_iff.mp h _ (by omega),zero_mul,sub_eq_zero,p,q,ellMul _ _ _ po l,
    ellMul _ _ _ jo s,ellPow _ _ o,ellProd j _ zf,ellProd j _ zg] at ne
  simp_rw [fun i => subLog (F i) W V j (hF i) dv] at ne
  exact ne

lemma shift (j i : ℕ) (p q : S) (a : p.eval 0 = 1) (b : q.eval 0 = 1)
    (d : X^(j+1) ∣ p-q) (e : q.coeff (j+1) = 0) :
    (ell j p).coeff i - (ell j q).coeff i = (p.coeff (j+1)).coeff i * ((j:ℚ)+1) := by
  rw [←coeff_sub,ellSub j p q a b d,coeff_sub,e,sub_zero,mul_add,mul_one,coeff_add,
    coeff_mul_natCast,mul_add,mul_one]

abbrev Idx (r : ℕ) := Unit ⊕ Unit ⊕ Fin r ⊕ Fin r

def vec (n : ℕ) (a b : Fin r → ℕ) : Idx r → ℕ :=
  Sum.elim (fun _ => n+1) (Sum.elim (fun _ => 1) (Sum.elim a b))

def grid (F : Fin r → S) (j : ℕ) (V : S) (i : ℕ) (u : Idx r) : ℚ :=
  (Sum.elim (fun _ : Unit => -(ell j (σ V)).coeff i)
    (Sum.elim (fun _ : Unit => (ell j (σ (jac V))).coeff i)
      (Sum.elim (fun v => -(ell j (σ (F v))).coeff i)
        (fun v => (ell j (sub (F v) V)).coeff i))) u) / ((j:ℚ)+1)

lemma linear (F : Fin r → S) (hF : ∀ i, (F i).map (evalRingHom (0:ℚ)) = 1)
    {n k : ℕ} {a b : Fin r → ℕ} {W : S} (e : agree F n k a b W)
    (j : ℕ) (jk : j+1 ≤ k) (o : (σ W).eval 0 = 1) (V : S)
    (dv : X^(j+1) ∣ σ W - σ V) (zero : (σ V).coeff (j+1) = 0) (i : ℕ) (hi : i ≤ n) :
    ((n-i:ℕ):ℚ) * ((σ W).coeff (j+1)).coeff i =
      ∑ u, (vec n a b u:ℚ) * grid F j V i u := by
  have vo : (σ V).eval 0 = 1 := by
    have t := X_pow_dvd_iff.mp dv 0 (by omega)
    rwa [coeff_zero_eq_eval_zero,eval_sub,o,sub_eq_zero,eq_comm] at t
  have jd : X^(j+1) ∣ σ (jac W) - σ (jac V) := by
    apply X_pow_dvd_iff.mpr
    intro m hm
    have t := X_pow_dvd_iff.mp dv m hm
    rw [coeff_sub,sub_eq_zero] at t ⊢
    apply Polynomial.ext
    intro l; rw [jac_row,jac_row,t]
  have jz : (σ (jac V)).coeff (j+1) = 0 := by
    apply Polynomial.ext
    intro l; rw [jac_row,zero,coeff_zero,zero_mul]
  have p := shift j i _ _ o vo dv zero
  have q := shift j i _ _ (jac_zero W o) (jac_zero V vo) jd jz
  rw [jac_row] at q
  have v := congrArg (fun f : R => f.coeff i) (equation F hF e j jk o V dv)
  simp only [coeff_add,finsetSum_coeff,coeff_natCast_mul] at v
  rw [Nat.cast_add,Nat.cast_one] at v
  rw [Nat.cast_sub hi]
  simp only [grid,←mul_div_assoc,←sum_div]
  rw [eq_div_iff (by positivity)]
  simp only [Fintype.sum_sum_type,vec,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,
    Nat.cast_add,Nat.cast_one,one_mul,mul_neg,sum_neg_distrib]
  linear_combination v - ((n:ℚ)+1) * p + q
def valid (F : Fin r → S) (k : ℕ) :=
  {W : S | (σ W).natDegree ≤ k ∧ (σ W).coeff 0 = 1 ∧
    (∀ j ≤ k, ((σ W).coeff j).natDegree ≤ j) ∧ W.eval 1 = 1 ∧
    ∃ n : ℕ, k < n ∧ ∃ a b : Fin r → ℕ, (∀ i, a i ≤ n) ∧ (∀ i, b i ≤ n) ∧
      agree F n k a b W}

def prev {j : ℕ} (q : Fin (j+1) → R) : S :=
  σ (∑ i : Fin (j+1), monomial i.val (q i))

lemma prev_val {j : ℕ} (q : Fin (j+1) → R) (i : Fin (j+1)) :
    (σ (prev q)).coeff i.val = q i := by
  rw [prev,Bivariate.swap_swap_apply,finsetSum_coeff,sum_eq_single i]
  · rw [coeff_monomial,if_pos rfl]
  · intro l _ h; rw [coeff_monomial,if_neg (fun e => h (Fin.ext e))]
  simp

lemma prev_zero {j : ℕ} (q : Fin (j+1) → R) :
    (σ (prev q)).coeff (j+1) = 0 := by
  rw [prev,Bivariate.swap_swap_apply,finsetSum_coeff]
  exact sum_eq_zero fun i _ => by rw [coeff_monomial,if_neg i.isLt.ne]

lemma level (F : Fin r → S) (hF : ∀ i, (F i).map (evalRingHom (0:ℚ)) = 1)
    (k j : ℕ) (jk : j ≤ k) :
    ((fun W => (σ W).coeff j) '' valid F k).Finite := by
  classical
  induction j using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      apply (Set.finite_singleton 1).subset
      rintro _ ⟨W,hW,rfl⟩
      exact hW.2.1
    | succ j =>
      let L := {q : Fin (j+1) → R | ∀ i, q i ∈ ((fun W => (σ W).coeff i.val) '' valid F k)}
      have fin : L.Finite := Set.Finite.pi' (fun i => ih i.val i.isLt (by omega))
      refine (fin.biUnion (fun q _ => BonsaiDiscrete.rows (j+1) (grid F j (prev q)))).subset ?_
      rintro _ ⟨W,hW,rfl⟩
      let q (i : Fin (j+1)) := (σ W).coeff i.val
      have mem : q ∈ L := fun i => ⟨W,hW,rfl⟩
      refine Set.mem_iUnion₂.mpr ⟨q,mem,?_⟩
      obtain ⟨_,w0,bd,endpt,n,hn,a,b,ha,hb,e⟩ := hW
      have dv : X^(j+1) ∣ σ W - σ (prev q) := by
        apply X_pow_dvd_iff.mpr
        intro m hm
        rw [coeff_sub,sub_eq_zero]
        exact (prev_val q ⟨m,hm⟩).symm
      refine ⟨bd _ jk,by rw [ev,endpt,coeff_one,if_neg (by omega)],n,by omega,
        vec n a b,?_,?_⟩
      · rintro (_|_|i|i)
        · exact le_rfl
        · exact Nat.succ_le_succ (Nat.zero_le _)
        · exact (ha i).trans (Nat.le_succ n)
        · exact (hb i).trans (Nat.le_succ n)
      intro i hi
      exact linear F hF e j jk (by rw [←coeff_zero_eq_eval_zero,w0]) _ dv (prev_zero q) i (by omega)

lemma finite (F : Fin r → S) (hF : ∀ i, (F i).map (evalRingHom (0:ℚ)) = 1)
    (k : ℕ) : (valid F k).Finite := by
  let L (i : Fin (k+1)) := (fun W => (σ W).coeff i.val) '' valid F k
  have fin := Set.Finite.pi' (t := L) (fun i => level F hF k i.val (by omega))
  let code (W : S) (i : Fin (k+1)) := (σ W).coeff i.val
  refine Set.Finite.of_finite_image (f := code) (fin.subset ?_) ?_
  · rintro _ ⟨W,hW,rfl⟩ i; exact ⟨W,hW,rfl⟩
  intro W hW V hV h
  apply (σ).injective
  apply Polynomial.ext
  intro i
  by_cases l : i ≤ k
  · exact congrFun h ⟨i,by omega⟩
  rw [coeff_eq_zero_of_natDegree_lt (hW.1.trans_lt (not_le.mp l)),
    coeff_eq_zero_of_natDegree_lt (hV.1.trans_lt (not_le.mp l))]
end
end BonsaiJet

theorem bonsai_finite_transport_prefixes {r : ℕ}
    (F : Fin r → Polynomial (Polynomial ℚ))
    (hF : ∀ i, (F i).map (Polynomial.evalRingHom (0:ℚ)) = 1) (k : ℕ) :
    {W : Polynomial (Polynomial ℚ) |
      (Polynomial.Bivariate.swap W).natDegree ≤ k ∧
      (Polynomial.Bivariate.swap W).coeff 0 = 1 ∧
      (∀ j ≤ k, ((Polynomial.Bivariate.swap W).coeff j).natDegree ≤ j) ∧
      W.eval 1 = 1 ∧
      ∃ n : ℕ, k < n ∧ ∃ a b : Fin r → ℕ, (∀ i, a i ≤ n) ∧ (∀ i, b i ≤ n) ∧
        ∀ j ≤ k, (Polynomial.Bivariate.swap
          (W^(n+1) * ∏ i, (F i)^(a i))).coeff j =
          (Polynomial.Bivariate.swap
            ((W + Polynomial.X * Polynomial.derivative W) *
              ∏ i, ((F i).comp (Polynomial.X * W))^(b i))).coeff j}.Finite := by
  exact BonsaiJet.finite F hF k
