import AFTD.Prelude
import AFTD.Kb.Tcs.CycleTwoGroupSpliceLowerEnvelope
import AFTD.Kb.Tcs.HittingSpliceShiftedDiagonalMomentClosedLower
import AFTD.Kb.Tcs.HittingSpliceSparseCycleShortArmCredit
import AFTD.Kb.Tcs.HittingSpliceDenseCycleMeanRowCredit
import AFTD.Kb.Tcs.SimpleWalkCycleRootedSplicePositionFormula
import AFTD.Kb.Tcs.SimpleWalkRootedSpliceAsymptoticProfile
import AFTD.Kb.Tcs.HittingSplicePathPairGain
import AFTD.Kb.Tcs.HittingSpliceBalancedMixedQuadraticLimit
import AFTD.Kb.Tcs.SimpleWalkRootedSpliceGain
import AFTD.Kb.Tcs.HittingSpliceMixedFiniteLowerBound
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.M

/-!
# simple_walk_cycle_rooted_splice_envelope_lower

Topic: graphs   Node: a4e4f24a2375

Provenance: helper lemma. AFTD fixed-order unicyclic hitting-time-index question OP-3056, following the all-pairs index in arXiv:2611.34295, Section 3.

The explicit lower envelope from the switching diagonals and the short-arm and long-arm row estimates is a lower bound on the full co-located two-arm splice gain on a cycle.
-/

open Finset CycleGroupPoly
namespace CycleGroupRows

def z (g a b j : ℕ) : ℚ := ((a:ℚ)+b)*(((j:ℚ)+1)*((g:ℚ)-(j+1))/g)

theorem total (m a b : ℕ) :
    (∑ i ∈ range m, z (m+1) a b i)=((a:ℚ)+b)*(((m:ℚ)+1)^2-1)/6 := by
  have he (i : ℕ) : z (m+1) a b i = (((a:ℚ)+b)/((m:ℚ)+1))*
      (((m:ℚ)+1)*((i:ℚ)+1)-((i:ℚ)+1)^2) := by unfold z; push_cast; ring
  simp_rw [he]
  rw [←mul_sum,sum_sub_distrib,←mul_sum,(SpliceBalanced.depth_moments m).1,(SpliceBalanced.depth_moments m).2]
  field_simp [show (m:ℚ)+1≠0 by positivity]; ring

theorem bounded (g a b i : ℕ) (hg : 0<g) (hi : i<g-1) :
    0 ≤ z g a b i ∧ z g a b i ≤ ((a:ℚ)+b)*g/4 := by
  have hr : 0<(g:ℚ) := by exact_mod_cast hg
  have h₁ : (i:ℚ)+1≤g := by exact_mod_cast (show i+1≤g by omega)
  unfold z
  constructor
  · exact mul_nonneg (by positivity) (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h₁)) hr.le)
  · have h₂ : ((i:ℚ)+1)*(g-(i+1))/g ≤ (g:ℚ)/4 := by
      apply (div_le_iff₀ hr).2
      nlinarith only [sq_nonneg (2*((i:ℚ)+1)-g)]
    linarith only [mul_le_mul_of_nonneg_left h₂ (by positivity : 0≤(a:ℚ)+b)]

theorem affine (m : ℕ) (Z R : ℕ → ℚ) (base slope : ℚ)
    (h : ∀ i ∈ range m, base+slope*Z i ≤ R i) :
    (m:ℚ)*base+slope*(∑ i ∈ range m,Z i) ≤ ∑ i ∈ range m,R i := by
  have e := sum_le_sum h
  simpa only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum] using e

def crossing (g a b : ℕ) (u : ℚ) : ℚ := (u+1)*min 1 (4*u*((g:ℚ)+b-a)/(((a:ℚ)+b)*g))

theorem sparse (m a b : ℕ) (hg : 3 ≤ m+1) (ha : 1≤a) (hab : a≤b) (hs : m+1≤b) :
    mixed3 true false (m+1:ℕ) a b 1 (b-a-(m+1):ℕ) +
      3*crossing (m+1) a b a*((a:ℚ)+b)*(((m:ℚ)+1)^2-1)/6 ≤
      3*(∑ i ∈ range m, SpliceLine.mixed (m+1) (a+b) a (z (m+1) a b i)) := by
  let g := m+1
  have hrow (i : ℕ) (hi : i∈range m) : SpliceFinite.mixedFloor g a b +crossing g a b a*z g a b i ≤
      SpliceLine.mixed g (a+b) a (z g a b i) := by
    have e := bounded g a b i (by dsimp [g];omega) (by have := mem_range.mp hi; dsimp [g];omega)
    have h := hitting_splice_sparse_cycle_short_arm_credit g a b hg ha hab hs (z g a b i) e.1 e.2
    dsimp only [crossing]
    linarith only [h]
  have e := affine m _ _ _ _ hrow
  dsimp only [g] at e
  rw [total] at e
  unfold mixed3 cube
  simp only [if_true,SpliceFinite.mixedFloor,if_pos hs,SpliceFinite.w,Nat.cast_add,Nat.cast_one,
    Nat.cast_sub (by omega : m+1 ≤ a+b)] at e ⊢
  linarith only [e]

theorem dense (m a b : ℕ) (hg : 3 ≤ m+1) (ha : 1≤a) (hab : a≤b) (hs : b ≤ m+1) :
    let h := ((m:ℚ)+1)+a-b
    let u : ℚ := (a+b-(m+1):ℕ)
    max (mixed3 false false (m+1:ℕ) a b h 0) (mixed3 false true (m+1:ℕ) a b h 0) +
      3*h*crossing (m+1) a b u*((a:ℚ)+b)*(((m:ℚ)+1)^2-1)/6 ≤
      3*h*(∑ i ∈ range m, SpliceLine.mixed (m+1) (a+b) a (z (m+1) a b i)) := by
  let g := m+1
  let h := ((m:ℚ)+1)+a-b
  let u : ℚ := (a+b-g:ℕ)
  let base := (a:ℚ)*b*(2*(g:ℚ)-1)
  let δ := 2*(a:ℚ)*((g:ℚ)-b)
  let c := crossing g a b u
  let V (i : ℕ) := z g a b i
  let M (i : ℕ) := SpliceLine.mixed g (a+b) a (V i)
  have hgb : (b:ℚ) ≤ g := by exact_mod_cast hs
  have ha' : 0<(a:ℚ) := by exact_mod_cast (show 0<a by omega)
  have hh : 0<h := by dsimp [h,g] at *; push_cast at *; linarith only [hgb,ha']
  have hd : 0≤δ := mul_nonneg (by positivity) (sub_nonneg.mpr hgb)
  have raw (i : ℕ) (hi : i∈range m) : base-δ*min ((b:ℚ)/2) (V i/h)+c*V i ≤ M i := by
    have e := bounded g a b i (by dsimp [g];omega) (by have := mem_range.mp hi;dsimp [g];omega)
    have hr := hitting_splice_dense_cycle_mean_row_credit g a b hg ha hab hs (V i) e.1 e.2
    dsimp only at hr
    rw [min_eq_right (by dsimp [g];omega : a+b-g≤a)] at hr
    dsimp only [base,δ,h,c,crossing,M,u,g] at hr ⊢
    push_cast at hr ⊢
    linarith only [hr]
  have h₁ (i : ℕ) (hi : i∈range m) : (base-δ*((b:ℚ)/2))+c*V i ≤ M i := by
    linarith only [raw i hi,mul_le_mul_of_nonneg_left (min_le_left ((b:ℚ)/2) (V i/h)) hd]
  have h₂ (i : ℕ) (hi : i∈range m) : base+(c-δ/h)*V i ≤ M i := by
    have e := mul_le_mul_of_nonneg_left (min_le_right ((b:ℚ)/2) (V i/h)) hd
    have eqn : (δ/h)*V i=δ*(V i/h) := by ring
    linarith only [raw i hi,e,eqn]
  have e₁ := affine m V M _ _ h₁
  have e₂ := affine m V M _ _ h₂
  have ee : (∑ i ∈ range m,V i)=((a:ℚ)+b)*(((m:ℚ)+1)^2-1)/6 := total m a b
  rw [ee] at e₁ e₂
  have e₁' := mul_le_mul_of_nonneg_left e₁ hh.le
  have e₂' := mul_le_mul_of_nonneg_left e₂ hh.le
  have est : h*((m:ℚ)*base)+(h*c-δ)*(((a:ℚ)+b)*(((m:ℚ)+1)^2-1)/6) ≤ h*(∑ i ∈ range m,M i) := by
    calc
      _ = h*((m:ℚ)*base+(c-δ/h)*(((a:ℚ)+b)*(((m:ℚ)+1)^2-1)/6)) := by field_simp [hh.ne'] <;> ring
      _ ≤ _ := e₂'
  dsimp only
  rw [←max_add_add_right]
  apply max_le
  all_goals
    simp only [mixed3,Bool.false_eq_true,if_false,if_true,Nat.cast_add,Nat.cast_one]
    dsimp only [g,base,δ,c,h,u,M,V] at e₁' est ⊢
    push_cast at e₁' est ⊢
  · linarith only [e₁']
  · linarith only [est]
end CycleGroupRows
open Finset CycleGroupPoly CycleGain
namespace CycleGroupRows

theorem credit_id (g a b : ℕ) (u h : ℚ) (hg : 0<g) (ha : 0<a) :
    6*(g:ℚ)*(3*h*crossing g a b u*((a:ℚ)+b)*((g:ℚ)^2-1)/6) =
      3*h*(u+1)*((g:ℚ)^2-1)*min (((a:ℚ)+b)*g) (4*u*((g:ℚ)+b-a)) := by
  let Z := ((a:ℚ)+b)*g
  let D := 4*u*((g:ℚ)+b-a)
  have h₁ : 0<(a:ℚ) := by exact_mod_cast ha
  have h₂ : 0<(g:ℚ) := by exact_mod_cast hg
  have hZ : 0<Z := by dsimp [Z]; positivity
  have e : min 1 (D/Z)*Z=min Z D := by
    rcases le_total Z D with h|h
    · rw [min_eq_left ((le_div_iff₀ hZ).2 (by simpa using h)),min_eq_left h,one_mul]
    · rw [min_eq_right ((div_le_iff₀ hZ).2 (by simpa using h)),min_eq_right h,div_mul_cancel₀ _ hZ.ne']
  unfold crossing
  dsimp [Z,D] at e
  linear_combination (3*h*(u+1)*((g:ℚ)^2-1))*e

theorem envelope (g a b : ℕ) (hg : 3≤g) (ha : 1≤a) (hab : a≤b) :
    lower g a b ≤ model g a b := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g≠0)
  let h : ℚ := if g≤b then 1 else (g:ℚ)+a-b
  let u : ℚ := if g≤b then a else (a+b-g:ℕ)
  let d : ℚ := (b-a-g:ℕ)
  let M := max (mixed3 (decide (g≤b)) false g a b h d) (mixed3 (decide (g≤b)) true g a b h d)
  let R := ∑ i ∈ range m, SpliceLine.mixed g (a+b) a (z g a b i)
  have hh : 0<h := by
    dsimp [h];split_ifs with hs
    · norm_num
    · have e : (b:ℚ)<g := by exact_mod_cast (show b<g by omega)
      linarith only [e,Nat.cast_nonneg (α:=ℚ) a]
  have Hrow : M+3*h*crossing g a b u*((a:ℚ)+b)*((g:ℚ)^2-1)/6 ≤ 3*h*R := by
    by_cases hs : g≤b
    · have e := sparse m a b (by omega) ha hab (by omega)
      dsimp only [M,h,u,d,R]
      simp only [if_pos hs,decide_eq_true hs,one_mul,mul_one]
      subst g
      simpa only [mixed3,if_true,max_self,Nat.cast_succ] using e
    · have heq : b-a-g=0 := by omega
      have e := dense m a b (by omega) ha hab (by omega)
      dsimp only [M,h,u,d,R]
      simp only [if_neg hs,decide_eq_false hs,heq,Nat.cast_zero]
      subst g
      simpa only [Nat.cast_succ] using e
  have Hpath := hitting_splice_shifted_diagonal_moment_closed_lower g a b hg ha hab
  have hmod : model g a b=hitting_splice_path_pair_gain g (a+b) a+R := by
    unfold model; congr 1; dsimp only [R];rw [hm,sum_range_succ']
    simp only [term,Nat.add_one_ne_zero,if_false,if_true,add_zero,z,Nat.cast_add,Nat.cast_one]
  rw [hmod]
  have hg' : 0<(g:ℚ) := by exact_mod_cast (show 0<g by omega)
  have e := credit_id g a b u h (by omega) (by omega)
  change (_+_)/(6*(g:ℚ)*h) ≤ _
  apply (div_le_iff₀ (by positivity)).2
  have hp := mul_le_mul_of_nonneg_left Hpath (mul_nonneg (show 0≤2*(g:ℚ) by positivity) hh.le)
  have hr := mul_le_mul_of_nonneg_left Hrow (show 0≤2*(g:ℚ) by positivity)
  change 2*(g:ℚ)*(h*path3 g a b (min g (b-a):ℕ) (min g b:ℕ)+M) +
    h*(u+1)*((g:ℚ)^2-1)*min (((a:ℚ)+b)*g) (4*u*((g:ℚ)+b-a)) ≤ _
  linarith only [hp,hr,e]
end CycleGroupRows

open SimpleGraph

theorem simple_walk_cycle_rooted_splice_envelope_lower (g a b : ℕ) (hg : 3 ≤ g)
    (ha : 1 ≤ a) (hab : a ≤ b) (r : Fin g) :
    CycleGroupPoly.lower g a b ≤ simple_walk_rooted_splice_gain (cycleGraph g) r a b := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hg
  have he : g=k+3 := by omega
  clear hk; subst g
  rw [simple_walk_cycle_rooted_splice_position_formula k a b r ha (by omega)]
  exact CycleGroupRows.envelope _ _ _ (by omega) ha hab
