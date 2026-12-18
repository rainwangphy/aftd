import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiGridKernelSeparation
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# bonsai_grid_pole_recovery

Topic: combinatorics   Node: 7fa374c9d9ae

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 via Corollary 7.7. Separation of rooted trees expanded by uniform paths. Experiment 66982.

For M>N(N+1), form a series in y over real polynomials in x. For 0≤k≤N, 1≤s≤N and 0≤j<N combine with real coefficients the terms y^(Mk) x^(Ms) times the difference of the (j+1)st power of (1−x)/(1−xy) and one. If for each positive y degree the sum of the positive x coefficients divided by their degrees is zero then all the multipliers vanish.
-/

namespace BonsaiSeries
open Finset
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 4000
local notation "R" => Polynomial ℝ
local notation "W" => PowerSeries (Polynomial ℝ)
local notation "X" => (Polynomial.X : Polynomial ℝ)
local notation "C" => (Polynomial.C : ℝ →+* Polynomial ℝ)
def x : W := PowerSeries.C X
def y : W := PowerSeries.X
def ratio : W := PowerSeries.C (1-X) * PowerSeries.rescale X (PowerSeries.mk 1)
def atom (M s k j : ℕ) : W := y^(M*k) * (x^(M*s) * (ratio^(j+1)-1))
def integrate : R →ₗ[ℝ] ℝ :=
  Polynomial.lsum (fun i => ((i:ℝ)⁻¹) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
def read (t : ℕ) : W →ₗ[ℝ] ℝ :=
  integrate.comp ((PowerSeries.coeff t : W →ₗ[R] R).restrictScalars ℝ)

lemma onPower (s : ℕ) : integrate (X^s) = 1/(s:ℝ) := by
  rw [←one_mul (X^s),←Polynomial.C_1,Polynomial.C_mul_X_pow_eq_monomial]
  simp [integrate]
lemma onC (a : ℝ) (p : R) : integrate (C a * p) = a * integrate p := by
  rw [←Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul]

lemma beta (s : ℕ) (hs : 0<s) (j : ℕ) :
    integrate (X^s * (1-X)^j) = (j.factorial:ℝ) / (s.ascFactorial (j+1):ℝ) := by
  induction j generalizing s with
  | zero => simp [onPower,Nat.ascFactorial_succ]
  | succ j ih =>
    have l : X^s * (1-X)^(j+1) = X^s*(1-X)^j - X^(s+1)*(1-X)^j := by ring
    have h : 0 < s.ascFactorial (j+1) := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
      exact Nat.ascFactorial_pos _ _
    have a : (s:ℝ)*((s+1).ascFactorial (j+1):ℝ) =
        ((s:ℝ)+(j+1)) * (s.ascFactorial (j+1):ℝ) := by
      exact_mod_cast Nat.succ_ascFactorial s (j+1)
    have b : ((s+1).ascFactorial (j+1):ℝ) =
        ((s:ℝ)+(j+1)) * (s.ascFactorial (j+1):ℝ) / s := by
      rw [eq_div_iff (by positivity),mul_comm]
      exact a
    rw [l,map_sub,ih s hs,ih (s+1) (by omega),b,Nat.factorial_succ,
      Nat.ascFactorial_succ (n:=s) (k:=j+1)]
    push_cast
    field_simp
    <;> ring

lemma fixed : (1-x) + x*y*ratio = ratio := by
  have h : PowerSeries.rescale X (PowerSeries.mk 1) * (1-x*y) = 1 := by
    simpa only [map_mul,map_sub,map_one,PowerSeries.rescale_X,x,y] using
      congrArg (PowerSeries.rescale X) (PowerSeries.mk_one_mul_one_sub_eq_one (S:=R))
  have a : ratio * (1-x*y) = 1-x := by
    rw [ratio,mul_assoc,h,mul_one,map_sub,map_one]; rfl
  rw [←a]
  ring

lemma series (j t : ℕ) : PowerSeries.coeff t (ratio^(j+1)) =
    (1-X)^(j+1) * (X^t * ((j+t).choose j:R)) := by
  rw [ratio,mul_pow,←map_pow,PowerSeries.coeff_C_mul,←map_pow,
    PowerSeries.mk_one_pow_eq_mk_choose_add,PowerSeries.coeff_rescale,PowerSeries.coeff_mk]

lemma row (s t j : ℕ) (ht : 0<t) (hs : 0<s) :
    read t (x^s * (ratio^(j+1)-1)) = ((j:ℝ)+1) * BonsaiKernel.row s j t := by
  change integrate (PowerSeries.coeff t _) = _
  have e : PowerSeries.coeff t (1:W) = 0 := by simp [PowerSeries.coeff_one,ht.ne']
  rw [x,←map_pow,PowerSeries.coeff_C_mul,map_sub,e,sub_zero,series]
  have p : X^s * ((1-X)^(j+1) * (X^t * ((j+t).choose j:R))) =
      C ((j+t).choose j:ℝ) * (X^(s+t) * (1-X)^(j+1)) := by rw [map_natCast]; ring
  rw [p,onC,beta _ (by omega)]
  have num : (∏ i ∈ range j, ((t:ℝ)+1+i)) =
      (j.factorial:ℝ) * ((j+t).choose j:ℝ) := by
    have q := Nat.ascFactorial_eq_factorial_mul_choose t j
    rw [Nat.ascFactorial_eq_prod_range,Nat.add_comm t j] at q
    exact_mod_cast q
  have den : (∏ i ∈ range (j+2), ((t:ℝ)+s+i)) =
      ((s+t).ascFactorial (j+2):ℝ) := by
    rw [Nat.ascFactorial_eq_prod_range,Nat.add_comm s t]
    push_cast
    rfl
  rw [BonsaiKernel.row,num,den,Nat.factorial_succ]
  push_cast
  ring

lemma atRow (M s k j t : ℕ) (hm : 0<M) (hs : 0<s) (ht : 0<t) :
    read (M*k+t) (atom M s k j) = ((j:ℝ)+1)*BonsaiKernel.row (M*s) j t := by
  rw [←row _ _ _ ht (Nat.mul_pos hm hs)]
  change integrate (PowerSeries.coeff (M*k+t) _) = integrate (PowerSeries.coeff t _)
  rw [atom,y,add_comm (M*k),PowerSeries.coeff_X_pow_mul]
lemma before (M s k j t : ℕ) (h : t<M*k) : read t (atom M s k j) = 0 := by
  change integrate (PowerSeries.coeff t _) = _
  rw [atom,y,PowerSeries.coeff_X_pow_mul',if_neg h.not_ge,map_zero]
end
end BonsaiSeries


namespace BonsaiBoxes
open Finset BonsaiSeries
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 4000
local notation "W" => PowerSeries (Polynomial ℝ)
variable {N M : ℕ}
def pack (M N : ℕ) (c : ℕ → ℕ → ℕ → ℝ) : W :=
  ∑ k ∈ range (N+1), ∑ s ∈ Icc 1 N, ∑ j ∈ range N, c k s j • atom M s k j

lemma sampled (hm : N*(N+1) < M) (c : ℕ → ℕ → ℝ)
    (h : ∀ t : ℕ, 0<t → t<M →
      ∑ s ∈ Icc 1 N, ∑ j ∈ range N,
        c s j * (((j:ℝ)+1)*BonsaiKernel.row (M*s) j t) = 0) :
    ∀ s ∈ Icc 1 N, ∀ j < N, c s j = 0 := by
  let A := (Icc 1 N).image (fun s => M*s)
  have p : 0<M := lt_of_le_of_lt (Nat.zero_le _) hm
  have u : N<M := by nlinarith
  have pos : ∀ a ∈ A, 0<a := by
    intro a ha
    obtain ⟨s,l,rfl⟩ := mem_image.mp ha
    exact Nat.mul_pos p (mem_Icc.mp l).1
  have gap : ∀ a ∈ A, ∀ b ∈ A, a<b → a+N<b := by
    intro a ha b hb ab
    obtain ⟨s,l,rfl⟩ := mem_image.mp ha
    obtain ⟨r,q,rfl⟩ := mem_image.mp hb
    have t := Nat.mul_le_mul_left M (Nat.succ_le_of_lt (lt_of_mul_lt_mul_left ab p.le))
    rw [Nat.mul_succ] at t
    omega
  have t : A.card ≤ N := by
    refine card_image_le.trans ?_
    rw [Nat.card_Icc]; omega
  have h' := BonsaiKernel.extract pos gap (fun a j => c (a/M) j * ((j:ℝ)+1))
  intro s hs j hj
  have i : M*s ∈ A := mem_image_of_mem _ hs
  suffices c ((M*s)/M) j * ((j:ℝ)+1) = 0 by
    rw [Nat.mul_div_cancel_left _ p] at this
    exact (mul_eq_zero.mp this).resolve_right (by positivity)
  refine h' ?_ _ i j hj
  intro r lr b
  have rm := (b.trans (Nat.mul_le_mul_right _ t)).trans_lt hm
  unfold A
  rw [sum_image (fun a _ d _ e => Nat.eq_of_mul_eq_mul_left p e)]
  simpa only [Nat.mul_div_cancel_left _ p,mul_assoc] using h r lr rm

lemma unique (hm : N*(N+1) < M) (c : ℕ → ℕ → ℕ → ℝ)
    (eq : ∀ i, 0< i → read i (pack M N c) = 0) :
    ∀ k ≤ N, ∀ s ∈ Icc 1 N, ∀ j < N, c k s j=0 := by
  have p : 0<M := lt_of_le_of_lt (Nat.zero_le _) hm
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    apply sampled hm
    intro t ht tm
    have u := eq (M*k+t) (by omega)
    rw [pack,map_sum,sum_eq_single_of_mem k (mem_range.mpr (by omega))] at u
    · rw [←u,map_sum]
      refine sum_congr rfl fun s hs => ?_
      rw [map_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [map_smul,smul_eq_mul,atRow _ _ _ _ _ p (mem_Icc.mp hs).1 ht]
    intro a ha ne
    rw [map_sum]
    refine sum_eq_zero fun s hs => ?_
    rw [map_sum]
    refine sum_eq_zero fun j hj => ?_
    rw [map_smul,smul_eq_mul]
    rcases lt_or_gt_of_ne ne with l|l
    · rw [ih a l (by omega) s hs j (mem_range.mp hj),zero_mul]
    have b := Nat.mul_le_mul_left M (Nat.succ_le_of_lt l)
    rw [Nat.mul_succ] at b
    rw [before _ _ _ _ _ (by omega),mul_zero]

inductive Built (M N : ℕ) (G : ℕ → ℕ → Prop) : W → Prop
  | zero : Built M N G 0
  | single {s k j : ℕ} (sm : s ≤ N) (km : k ≤ s) (jm : j<N) (g : G s k) :
      Built M N G (atom M s k j)
  | add {p q : W} (hp : Built M N G p) (hq : Built M N G q) : Built M N G (p+q)
  | scale (a : ℝ) {p : W} (hp : Built M N G p) : Built M N G (a • p)

lemma represent {G : ℕ → ℕ → Prop} {p : W} (hp : Built M N G p)
    (pos : ∀ s k, G s k → 0<s) :
    ∃ c : ℕ → ℕ → ℕ → ℝ, p=pack M N c ∧ ∀ k s j, ¬ G s k → c k s j=0 := by
  classical
  induction hp with
  | zero => exact ⟨fun _ _ _ => 0,by simp [pack],by simp⟩
  | @single s k j sm km jm g =>
    refine ⟨fun a b i => if a=k then if b=s then if i=j then 1 else 0 else 0 else 0,?_,?_⟩
    · have u : k ∈ range (N+1) := mem_range.mpr (by omega)
      have v : s ∈ Icc 1 N := mem_Icc.mpr ⟨pos _ _ g,sm⟩
      have z := mem_range.mpr jm
      simp [pack,ite_smul,u,v,z]
    intro a b i h
    dsimp only
    split <;> try rfl
    split <;> try rfl
    subst a; subst b; contradiction
  | add _ _ l r =>
    obtain ⟨c,p,a⟩ := l
    obtain ⟨d,q,b⟩ := r
    refine ⟨fun i j k => c i j k+d i j k,?_,fun i j k h => by simp [a i j k h,b i j k h]⟩
    rw [p,q]
    simp only [pack,add_smul,sum_add_distrib]
  | scale z _ l =>
    obtain ⟨c,p,a⟩ := l
    refine ⟨fun i j k => z*c i j k,?_,fun i j k h => by simp [a i j k h]⟩
    rw [p]
    simp only [pack,smul_sum,smul_smul]


lemma recover (hm : N*(N+1)<M) {p q : W}
    (hp : Built M N (fun s k => s=k ∧ 0<s) p)
    (hq : Built M N (fun s k => k<s) q)
    (eq : ∀ i, 0< i → read i (p+q)=0) : p=0 := by
  obtain ⟨c,rfl,hc⟩ := represent hp fun _ _ h => h.2
  obtain ⟨d,rfl,hd⟩ := represent hq fun _ _ h => Nat.zero_lt_of_lt h
  have z := unique hm (fun k s j => c k s j+d k s j) (by
    simp only [pack,add_smul,sum_add_distrib] at eq ⊢
    exact eq)
  unfold pack
  refine sum_eq_zero fun k hk => sum_eq_zero fun s hs => sum_eq_zero fun j hj => ?_
  by_cases a : k<s
  · rw [hc _ _ _ (fun b => a.ne b.1.symm),zero_smul]
  have g := z k (Nat.lt_succ_iff.mp (mem_range.mp hk)) s hs j (mem_range.mp hj)
  rw [hd _ _ _ a,add_zero] at g
  rw [g,zero_smul]

end
end BonsaiBoxes

theorem bonsai_grid_pole_recovery (M N : ℕ) (hm : N*(N+1)<M) (c : ℕ → ℕ → ℕ → ℝ)
    (h : ∀ i : ℕ, 0< i →
      let x : PowerSeries (Polynomial ℝ) := PowerSeries.C Polynomial.X
      let y : PowerSeries (Polynomial ℝ) := PowerSeries.X
      let r := PowerSeries.C (1-Polynomial.X : Polynomial ℝ) *
        PowerSeries.rescale Polynomial.X (PowerSeries.mk 1)
      let f := ∑ k ∈ Finset.range (N+1), ∑ s ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range N,
        c k s j • (y^(M*k) * (x^(M*s) * (r^(j+1)-1)))
      (PowerSeries.coeff i f).sum (fun a b => (a:ℝ)⁻¹ * b) = 0) :
    ∀ k ≤ N, ∀ s ∈ Finset.Icc 1 N, ∀ j < N, c k s j=0 := by
  exact BonsaiBoxes.unique hm c h
