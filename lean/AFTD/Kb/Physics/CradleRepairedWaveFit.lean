import AFTD.Prelude
import AFTD.Kb.Physics.CradleReflectedWaveFit
import AFTD.Kb.Physics.CradleTrigonometricCardinalDecay
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cradle_repaired_wave_fit

Topic: classical_mechanics   Node: e2e4d3adaf0a

Provenance: helper lemma. OP-3551 campaign on uniform contrast for the inverse method of arXiv:2008.01685, Sections III–V. Select the worst sample in each Fourier cell and weight it by the upper count. Telescope successive fourth roots to sum the coefficient bound. This gives a pointwise squared error of order e²√K, enough for the exceptional samples.

Use the frequency hypotheses of cradle_reflected_wave_fit, with M≥1, K=2M+1, |a|≤e≤10⁻⁸ and |bⱼ−j|≤e for |j|≤M. There are real coefficients c with the same fourth-power decay. For every finite set of L≥K² indices, suppose d is in [−1/2,1/2) with half-open interval count errors at most 1000√L, and v is in [−3/2,3/2] differing from d on at most 4004√L indices. The sum over these indices of the squared modulus of exp(2πiav) minus the sum of cⱼ exp(2πibⱼv) is at most 10²¹e²L/√K.
-/

open Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 3200
namespace CradleSample
open Real Finset CradleFit
open CradleCard hiding I card
noncomputable section

def root (x : ℝ) := Real.sqrt (Real.sqrt x)
lemma fourth {x : ℝ} (h : 0 ≤ x) : (root x)^4=x := by
  rw [show 4 = 2*2 by decide,pow_mul,root,Real.sq_sqrt (by positivity),Real.sq_sqrt h]

lemma inc {x y e u : ℝ} (px : 0 ≤ x) (hy : y = x+1) (pe : 0 ≤ e)
    (h : y^3*u^4 ≤ e^4) : |u| ≤ 4*e*(root y-root x) := by
  have py : 0 < y := by linarith
  let a := root x
  let b := root y
  have pa : 0 ≤ a := by unfold a root; positivity
  have pb : 0 < b := by unfold b root; positivity
  have le : a ≤ b := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by linarith))
  have fa : a^4=x := fourth px
  have fb : b^4=y := fourth py.le
  have he : |u| * b^3 ≤ e := by
    apply le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) pe
    rw [mul_pow,Even.pow_abs (by decide : Even 4),←pow_mul,mul_comm 3 4,pow_mul,fb,mul_comm]
    exact h
  have h₁ : b^3+b^2*a+b*a^2+a^3 ≤ 4*b^3 := by
    have h₂ := pow_le_pow_left₀ pa le 2
    linarith [pow_le_pow_left₀ pa le 3,mul_le_mul_of_nonneg_left h₂ pb.le,
      mul_le_mul_of_nonneg_left le (sq_nonneg b)]
  have h₂ : 1 ≤ (b-a)*(4*b^3) := by
    linarith only [fa,fb,hy,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr le)]
  change |u| ≤ 4*e*(b-a)
  linarith only [mul_le_mul_of_nonneg_left h₂ (abs_nonneg u),
    mul_le_mul_of_nonneg_right he (sub_nonneg.mpr le)]

lemma mass {M : ℕ} {e : ℝ} (pe : 0 ≤ e) (u : ℤ → ℝ)
    (h : ∀ m ∈ J M, (1+|(m:ℝ)|)^3*(u m)^4 ≤ e^4) :
    ∑ m ∈ J M, |u m| ≤ 8*e*root ((M:ℝ)+1) := by
  induction M with
  | zero =>
    have r := inc (x:=0) (y:=1) (u:=u 0) le_rfl (by norm_num) pe
      (by simpa using h 0 (zi 0))
    simp [J,CradleCard.I,root] at r ⊢
    linarith
  | succ n ih =>
    have he : J (n+1) = insert ((n:ℤ)+1) (insert (-((n:ℤ)+1)) (J n)) := by
      ext m
      simp only [J,CradleCard.I,mem_Icc,mem_insert,Nat.cast_add,Nat.cast_one]
      omega
    have hs : J n ⊆ J (n+1) := by rw [he]; exact fun i hi => mem_insert_of_mem (mem_insert_of_mem hi)
    specialize ih (fun m hm => h m (hs hm))
    have hp := h ((n:ℤ)+1) (by rw [he];simp)
    have hn := h (-((n:ℤ)+1)) (by rw [he];simp)
    push_cast at hp hn
    rw [abs_neg,abs_of_pos (by positivity : 0 < (n:ℝ)+1),add_comm 1] at hn
    rw [abs_of_pos (by positivity : 0 < (n:ℝ)+1),add_comm 1] at hp
    have ap := inc (by positivity : 0 ≤ (n:ℝ)+1) rfl pe hp
    have an := inc (by positivity : 0 ≤ (n:ℝ)+1) rfl pe hn
    rw [he,sum_insert (by simp only [mem_insert,J,CradleCard.I,mem_Icc];omega),
      sum_insert (by simp only [J,CradleCard.I,mem_Icc];omega)]
    push_cast
    linarith

end
end CradleSample

namespace CradleSample
open Real Finset CradleFit
open CradleCard hiding I card
noncomputable section

def energy (M : ℕ) (a : ℝ) (b c : ℤ → ℝ) (t : ℝ) :=
  ‖E (a*t) - ∑ j ∈ J M, (c j:ℂ)*E (b j*t)‖^2

lemma pointwise {M : ℕ} {e a t : ℝ} {b c : ℤ → ℝ}
    (pe : 0 ≤ e) (sa : |a| ≤ e) (sb : ∀ j ∈ J M, |b j-(j:ℝ)| ≤ e)
    (hc : ∀ j ∈ J M, (1+|(j:ℝ)|)^3*(c j - if j=0 then 1 else 0)^4 ≤ (10000*e)^4)
    (st : |t| ≤ 3/2) :
    energy M a b c t ≤ 10^12*e^2*Real.sqrt (K M) := by
  let u (j : ℤ) := c j - if j=0 then 1 else 0
  have he : ∑ j ∈ J M, (c j:ℂ)*E (b j*t) =
      E (b 0*t) + ∑ j ∈ J M, (u j:ℂ)*E (b j*t) := by
    simp only [u,Complex.ofReal_sub,sub_mul,Finset.sum_sub_distrib]
    simp [apply_ite,ite_mul,CradleFit.J,zi M]
  have b0 := sb 0 (zi M)
  simp only [Int.cast_zero,sub_zero] at b0
  have small : ‖E (a*t) - E (b 0*t)‖ ≤ 24*e := by
    have eq (x) : E x = z 0 x := by simp [z,K]
    rw [eq,eq,atom,norm_mul,norm_mul,en,mul_one,norm_mul,Complex.norm_I,Complex.norm_real,
      Real.norm_eq_abs,Complex.norm_ofNat,mul_one]
    have hu := sine 0 (a*t-b 0*t)
    norm_num [K] at hu
    rw [← sub_mul,abs_mul] at hu
    rw [← sub_mul]
    have hd := (abs_sub a (b 0)).trans (add_le_add sa b0)
    linarith [mul_le_mul hd st (abs_nonneg t) (by positivity)]
  have norm : ‖∑ j ∈ J M, (u j:ℂ)*E (b j*t)‖ ≤ 8*(10000*e)*root ((M:ℝ)+1) := by
    apply le_trans (norm_sum_le _ _)
    simp only [norm_mul,en,Complex.norm_real,Real.norm_eq_abs,mul_one]
    exact mass (by positivity) u hc
  have kr : 1 ≤ root (K M) := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr
    (by unfold K; linarith))
  have le : root ((M:ℝ)+1) ≤ root (K M) :=
    Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by unfold K; linarith))
  unfold energy
  rw [he,← sub_sub]
  have h := (norm_sub_le _ _).trans (add_le_add small norm)
  have u' := mul_le_mul_of_nonneg_left le pe
  have p' := mul_le_mul_of_nonneg_left kr pe
  have H := h.trans (show 24*e+8*(10000*e)*root ((M:ℝ)+1) ≤ 10^6*e*root (K M)
    by linarith)
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) H 2)
  rw [mul_pow,mul_pow,root,Real.sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

end
end CradleSample

namespace CradleSample
open Real Finset CradleFit
open CradleCard hiding I card
noncomputable section

lemma sample {M : ℕ} (S : Finset ℕ) (d : ℕ → ℝ)
    (ran : ∀ k ∈ S, -1/2 ≤ d k ∧ d k < 1/2) (D : ℝ) (pD : 0 ≤ D)
    (cnt : ∀ x y : ℝ, -1/2 ≤ x → x ≤ y → y ≤ 1/2 → y-x = 1/K M →
      ((S.filter (fun k => x ≤ d k ∧ d k < y)).card:ℝ) ≤ D)
    (p : ℝ → ℝ) (p₀ : ∀ t, 0 ≤ p t) (C : ℝ)
    (fit : ∀ t : ℤ → ℝ, (∀ k ∈ J M, |K M*t k-(k:ℝ)| ≤ 1/2) → ∑ k ∈ J M, p (t k) ≤ C) :
    ∑ k ∈ S, p (d k) ≤ D*C := by
  let m (k : ℕ) := ⌊K M*d k+1/2⌋
  let T (j : ℤ) := S.filter (fun k => m k=j)
  have pm := kp M
  have hr (k) : ((m k):ℝ) ≤ K M*d k + 1/2 ∧ K M*d k+1/2 < ((m k):ℝ)+1 :=
    ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
  have im (k) (hk : k ∈ S) : m k ∈ J M := by
    obtain ⟨h1,h2⟩ := ran k hk
    have lo : -(M:ℝ) ≤ K M*d k+1/2 := by
      have h := mul_le_mul_of_nonneg_left h1 pm.le
      unfold K at *
      linarith
    have hi : K M*d k+1/2 < (M:ℝ)+1 := by
      have h := mul_lt_mul_of_pos_left h2 pm
      unfold K at *
      linarith
    rw [J,CradleCard.I,mem_Icc]
    constructor
    · exact Int.le_floor.mpr (by push_cast;exact lo)
    apply Int.lt_add_one_iff.mp
    exact Int.floor_lt.mpr (by push_cast;exact hi)
  have hc (j : ℤ) (hj : j ∈ J M) : ((T j).card:ℝ) ≤ D := by
    let x := ((j:ℝ)-1/2)/K M
    let y := ((j:ℝ)+1/2)/K M
    have o := abs_le.mp (modest hj)
    have hx : -1/2 ≤ x := by rw [show x = _ by rfl,le_div_iff₀ pm]; unfold K;linarith
    have hy : y ≤ 1/2 := by unfold y; rw [div_le_iff₀ pm]; unfold K;linarith
    have eq : y-x=1/K M := by unfold x y;ring
    apply le_trans _ (cnt x y hx (by linarith [show 0 < 1/K M by positivity]) hy eq)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro k hk
    obtain ⟨h1,h2⟩ := mem_filter.mp hk
    have e := hr k
    rw [h2] at e
    refine mem_filter.mpr ⟨h1,?_⟩
    unfold x y
    rw [div_le_iff₀ pm,lt_div_iff₀ pm]
    constructor <;> linarith
  have best (j : ℤ) : ∃ x : ℝ, |K M*x-j| ≤ 1/2 ∧ ∀ k ∈ T j, p (d k) ≤ p x := by
    by_cases h : (T j).Nonempty
    · obtain ⟨k,hk,hh⟩ := exists_max_image _ (fun k => p (d k)) h
      have e := hr k
      rw [(mem_filter.mp hk).2] at e
      exact ⟨d k,abs_le.mpr (by constructor <;> linarith),hh⟩
    exact ⟨(j:ℝ)/K M,by rw [mul_div_cancel₀ _ pm.ne',sub_self,abs_zero];norm_num,
      fun k hk => (h ⟨k,hk⟩).elim⟩
  choose t ht ht' using best
  rw [← sum_fiberwise_of_maps_to im]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (fit t (fun j _ => ht j)) pD)
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  apply le_trans (sum_le_sum (ht' j))
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hc j hj) (p₀ _)

end
end CradleSample

theorem cradle_repaired_wave_fit {M : ℕ} {e a : ℝ}
    (pM : 1 ≤ M) (pe : 0 ≤ e) (se : e ≤ 1/10^8) (sa : |a| ≤ e)
    (b : ℤ → ℝ) (sb : ∀ j ∈ Finset.Icc (-(M:ℤ)) (M:ℤ), |b j-(j:ℝ)| ≤ e) :
    let K := 2*(M:ℝ)+1
    let J := Finset.Icc (-(M:ℤ)) (M:ℤ)
    let E := fun x : ℝ => Complex.exp (↑(2*Real.pi*x)*Complex.I)
    ∃ c : ℤ → ℝ,
      (∀ m ∈ J, (1+|(m:ℝ)|)^3*(c m - if m=0 then 1 else 0)^4 ≤ (10000*e)^4) ∧
      ∀ (S : Finset ℕ) (d v : ℕ → ℝ),
        let L := (S.card:ℝ)
        K^2 ≤ L → (∀ k ∈ S, -1/2 ≤ d k ∧ d k < 1/2) →
        (∀ k ∈ S, |v k| ≤ 3/2) →
        ((S.filter (fun k => v k ≠ d k)).card:ℝ) ≤ 4004*Real.sqrt L →
        (∀ x y : ℝ, -1/2 ≤ x → x ≤ y → y ≤ 1/2 →
          |((S.filter (fun k => x ≤ d k ∧ d k < y)).card:ℝ) -
            (y-x)*L| ≤ 1000*Real.sqrt L) →
        ∑ k ∈ S, ‖E (a*v k) - ∑ j ∈ J, (c j:ℂ)*E (b j*v k)‖^2 ≤
          10^21*e^2*L/Real.sqrt K := by
  intro K J E
  obtain ⟨c,hc,fit⟩ := cradle_reflected_wave_fit pM pe se sa b sb
  refine ⟨c,hc,?_⟩
  intro S d v L hl hd hv he hcnt
  have pk : 0 < K := by unfold K; positivity
  have pl : 0 < L := lt_of_lt_of_le (by positivity) hl
  have le : Real.sqrt L ≤ L/K := by
    rw [le_div_iff₀ pk]
    exact (mul_le_mul_of_nonneg_left ((Real.le_sqrt pk.le pl.le).mpr hl)
      (Real.sqrt_nonneg _)).trans (Real.mul_self_sqrt pl.le).le
  let p := CradleSample.energy M a b c
  have hp (t : ℝ) : 0 ≤ p t := sq_nonneg _
  have cnt (x y : ℝ) (hx : -1/2 ≤ x) (hy : x ≤ y) (hy' : y ≤ 1/2) (eq : y-x = 1/K) :
      ((S.filter (fun k => x ≤ d k ∧ d k < y)).card:ℝ) ≤ 1001*(L/K) := by
    have h := (abs_le.mp (hcnt x y hx hy hy')).2
    rw [eq,one_div,inv_mul_eq_div] at h
    linarith
  have hsum : ∑ k ∈ S, p (d k) ≤ 1001*(L/K)*(10^16*e^2*Real.sqrt K) :=
    CradleSample.sample (M:=M) S d hd _ (by positivity) cnt p hp _ fit
  let A := 10^12*e^2*Real.sqrt K
  have hstep (k : ℕ) (hk : k ∈ S) :
      p (v k) ≤ p (d k) + (if v k ≠ d k then (1:ℝ) else 0)*A := by
    by_cases h : v k = d k
    · simp [h]
    rw [if_pos h,one_mul]
    exact (CradleSample.pointwise (M:=M) pe sa sb hc (hv k hk)).trans
      (le_add_of_nonneg_left (hp _))
  apply le_trans (sum_le_sum hstep)
  rw [sum_add_distrib,← sum_mul,sum_boole]
  have hA : 0 ≤ A := by unfold A; positivity
  apply le_trans (add_le_add hsum (mul_le_mul_of_nonneg_right (he.trans
    (mul_le_mul_of_nonneg_left le (by norm_num))) hA))
  unfold A
  rw [le_div_iff₀ (by positivity)]
  field_simp
  have h := Real.sq_sqrt pk.le
  nlinarith [mul_nonneg (sq_nonneg e) (mul_nonneg pl.le pk.le)]
