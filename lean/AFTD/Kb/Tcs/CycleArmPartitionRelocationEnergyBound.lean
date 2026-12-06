import AFTD.Prelude
import AFTD.Kb.Tcs.CycleResistanceEqualNormEmbedding
import AFTD.Kb.Tcs.SphericalSquaredDistancePotentialDispersionBound
import AFTD.Kb.Tcs.CycleResistanceTriangleAndDiscreteRadius
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cycle_arm_partition_relocation_energy_bound

Topic: graphs   Node: 00152040e983

Provenance: helper lemma. AFTD fixed-order unicyclic hitting-time-index question OP-3056, following the all-pairs index in arXiv:2611.34295, Section 3.

The total resistance and potential-dispersion cost of arbitrary cycle arms is bounded by the two-group energy cap. If a single arm is more than twice the remaining length, the elementary bound from the number of pairs gives a second cap.
-/

open Finset

theorem spherical_squared_distance_mass_dispersion_bound {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : V → E) (w : V → ℝ) (T c k : ℝ) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=T)
    (hT : 0<T) (hk : 0<k) (hc : ∀ i, ‖x i‖^2=c) :
    let P := fun i => ∑ j,w j*‖x i-x j‖^2
    let S := (∑ i,w i*P i)/2
    let A := (∑ i,w i*∑ j,w j*|P i-P j|)/2
    k*S+A ≤ T^2*c*(k+T^2/(2*k)) := by
  let u (i : V) := w i/T
  let P (i : V) := ∑ j,w j*‖x i-x j‖^2
  have hu (i) : 0≤u i := div_nonneg (hw i) hT.le
  have huW : ∑ i,u i=1 := by dsimp [u]; rw [←sum_div,hW,div_self hT.ne']
  have e := spherical_squared_distance_potential_dispersion_bound x u c k T hu huW hc hk hT.le
  dsimp only at e
  have factor (f : V → ℝ) : (∑ i,u i*f i)=(∑ i,w i*f i)/T := by
    rw [sum_div]; apply sum_congr rfl;intro i _;dsimp [u];ring
  have factor2 (f : V → ℝ) (t : ℝ) : (∑ i,w i*(f i/t))=(∑ i,w i*f i)/t := by
    rw [sum_div];apply sum_congr rfl;intro i _;ring
  have point (i) : (∑ j,u j*‖x i-x j‖^2)=P i/T := factor _
  have dif (i j) : |P i/T-P j/T|=|P i-P j|/T := by rw [←sub_div,abs_div,abs_of_pos hT]
  simp_rw [point,dif] at e
  simp_rw [factor,factor2] at e
  change k*((∑ i,w i*P i)/2)+(∑ i,w i*∑ j,w j*|P i-P j|)/2 ≤ _
  calc
    _ = T^2*(k*((((∑ i,w i*P i)/T)/T)/2)+T*(((((∑ i,w i*∑ j,w j*|P i-P j|)/T)/T)/T)/2)) := by
      field_simp [hT.ne'] <;> ring
    _ ≤ T^2*((k+T^2/(2*k))*c) := mul_le_mul_of_nonneg_left e (sq_nonneg _)
    _ = _ := by ring

namespace CycleMass

theorem elementary {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℕ) (R : I → I → ℚ)
    (hdiag : ∀ i,R i i=0) (hs : ∀ i j,R i j=R j i) (ht : ∀ i j l,R i l≤R i j+R j l)
    (ρ K : ℚ) (hr : ∀ i j,R i j≤ρ) (hρ : 0≤ρ) (hK : 0≤K)
    (v : I) (a b : ℕ) (hw : ∑ i,w i=a+b) (hb : w v=b) :
    let T : ℚ := (a:ℚ)+b
    let P := fun i => ∑ j, (w j:ℚ)*R i j
    let S := (∑ i,(w i:ℚ)*P i)/2
    let A := (∑ i,(w i:ℚ)*∑ j,(w j:ℚ)*|P i-P j|)/2
    K*S+A ≤ (K+T)*((a:ℚ)*b+(a:ℚ)*(a-1)/2)*ρ := by
  let W (i : I) : ℚ := w i
  let T : ℚ := (a:ℚ)+b
  let P (i : I) := ∑ j,W j*R i j
  have hW (i) : 0≤W i := Nat.cast_nonneg _
  have hT : ∑ i,W i=T := by dsimp [W,T]; exact_mod_cast hw
  have hT' : 0≤T := by dsimp [T];positivity
  have hP (i j) : P i≤T*R i j+P j := by
    have e := sum_le_sum (s:=univ) (fun l _ => mul_le_mul_of_nonneg_left (ht i j l) (hW l))
    simpa only [mul_add,sum_add_distrib,←sum_mul,hT] using e
  have hd (i j) : |P i-P j| ≤ T*R i j := by
    have e := hP j i
    rw [hs j i] at e
    exact abs_le.mpr ⟨by linarith only [e],by linarith only [hP i j]⟩
  have dispersion (i) : (∑ j,W j*|P i-P j|) ≤ T*P i := by
    have e := sum_le_sum (s:=univ) (fun j _ => mul_le_mul_of_nonneg_left (hd i j) (hW j))
    apply e.trans (le_of_eq ?_)
    unfold P; rw [mul_sum];apply sum_congr rfl;intro j _;ring
  have A := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (dispersion i) (hW i))
  have scale (X : ℚ) (f : I → ℚ) : (∑ i,W i*(X*f i))=X*∑ i,W i*f i := by
    rw [mul_sum]; apply sum_congr rfl;intro i _;ring
  rw [scale] at A
  have eraseW (i) : ∑ j ∈ univ.erase i,W j=T-W i := by
    have e := univ.sum_erase_add W (mem_univ i)
    rw [hT] at e;linarith only [e]
  have cap (i) : P i≤(T-W i)*ρ := by
    have he := univ.sum_erase_add (fun j => W j*R i j) (mem_univ i)
    simp only [hdiag,mul_zero,add_zero] at he
    unfold P;rw [←he,←eraseW,sum_mul]
    exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hr i j) (hW j))
  have S := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (cap i) (hW i))
  have quad : (∑ i,W i*((T-W i)*ρ))=(T^2-∑ i,W i^2)*ρ := by
    have point i : W i*((T-W i)*ρ)=((W i*T)-W i^2)*ρ := by ring
    simp_rw [point];rw [←sum_mul,sum_sub_distrib,←sum_mul,hT];ring
  rw [quad] at S
  have wv : W v=b := by dsimp [W];rw [hb]
  have hsq (i) : W i≤W i^2 := by
    have h : w i≤(w i)^2 := by rcases Nat.eq_zero_or_pos (w i) with h|h <;> nlinarith
    dsimp [W];exact_mod_cast h
  have tot := univ.sum_erase_add (fun j => W j^2) (mem_univ v)
  have other := sum_le_sum (s:=univ.erase v) (fun j _ => hsq j)
  rw [eraseW,wv] at other
  rw [wv] at tot
  have hq : T^2-(∑ i,W i^2) ≤ 2*((a:ℚ)*b+(a:ℚ)*(a-1)/2) := by
    dsimp [T] at other ⊢;linarith only [tot,other]
  have cut := S.trans (mul_le_mul_of_nonneg_right hq hρ)
  have final := mul_le_mul_of_nonneg_left cut (add_nonneg hK hT')
  change K*((∑ i,W i*P i)/2)+(∑ i,W i*∑ j,W j*|P i-P j|)/2 ≤ _
  linarith only [final,A]
end CycleMass

open Finset

open Finset in
theorem cycle_arm_partition_relocation_energy_bound (g k : ℕ) (hg : 3≤g)
    (L : Fin k → ℕ) (r : Fin k → Fin g) (hL : ∀ i, 0<L i)
    (I : Finset (Fin k)) (a b : ℕ) (ha : a=∑ i ∈ I, L i)
    (hb : b=∑ i ∈ univ \ I,L i) (hap : 1≤a) (hab : a≤b)
    (hgroup : b≤2*a ∨ ∃ i, univ \ I = {i}) :
    let T : ℚ := (a:ℚ)+b
    let K := 3*(g:ℚ)+T
    let R := fun i j : Fin k =>
      let d : ℚ := (r i-r j).val
      d*((g:ℚ)-d)/g
    let P := fun i => ∑ j,(L j:ℚ)*R i j
    let S := (∑ i, ∑ j, (L i:ℚ)*L j*R i j)/2
    let A := (∑ i, ∑ j, (L i:ℚ)*L j*|P i-P j|)/2
    let E := T^2*(((g:ℚ)^2-1)/(12*g))*(K+T^2/(2*K))
    let D := (K+T)*((a:ℚ)*b+(a:ℚ)*(a-1)/2)*((g*g/4 : ℕ):ℚ)/g
    K*S+A ≤ if b≤2*a then E else min E D := by
  classical
  let T : ℚ := (a:ℚ)+b
  let K := 3*(g:ℚ)+T
  let R := fun i j => CycleMetric.R g (r i) (r j)
  let P (i : Fin k) := ∑ j,(L j:ℚ)*R i j
  let S := (∑ i, (L i:ℚ)*P i)/2
  let A := (∑ i, (L i:ℚ)*∑ j,(L j:ℚ)*|P i-P j|)/2
  let c := ((g:ℚ)^2-1)/(12*g)
  let ρ := ((g*g/4:ℕ):ℚ)/g
  have wt : ∑ i,L i=a+b := by
    rw [ha,hb,add_comm]; exact (sum_sdiff (subset_univ I)).symm
  have hT : 0<T := by
    have h : 0<(a:ℚ) := by exact_mod_cast (show 0<a by omega)
    dsimp [T];positivity
  have hg' : 0<(g:ℚ) := by exact_mod_cast (show 0<g by omega)
  have hK : 0<K := by dsimp [K];positivity
  have hρ : 0≤ρ := by dsimp [ρ];positivity
  have sEq : (∑ i,∑ j,(L i:ℚ)*L j*R i j)/2=S := by
    dsimp [S,P];simp_rw [mul_sum,mul_assoc]
  have aEq : (∑ i,∑ j,(L i:ℚ)*L j*|P i-P j|)/2=A := by
    dsimp only [A];simp_rw [mul_sum,mul_assoc]
  have dEq : (K+T)*((a:ℚ)*b+(a:ℚ)*(a-1)/2)*((g*g/4:ℕ):ℚ)/g=
      (K+T)*((a:ℚ)*b+(a:ℚ)*(a-1)/2)*ρ := by dsimp [ρ];ring
  change K*((∑ i,∑ j,(L i:ℚ)*L j*R i j)/2)+(∑ i,∑ j,(L i:ℚ)*L j*|P i-P j|)/2 ≤
    if b≤2*a then T^2*c*(K+T^2/(2*K)) else min (T^2*c*(K+T^2/(2*K))) _
  rw [sEq,aEq,dEq]
  have hE : K*S+A ≤ T^2*c*(K+T^2/(2*K)) := by
    obtain ⟨X,hn,hd⟩ := cycle_resistance_equal_norm_embedding g hg
    let F (i : Fin k) := X (r i)
    have hr (i j : Fin k) : ‖F i-F j‖^2=((R i j:ℚ):ℝ) := by
      dsimp [F,R,CycleMetric.R]
      push_cast
      exact hd (r i) (r j)
    have hW : (∑ i,(L i:ℝ))=((T:ℚ):ℝ) := by dsimp [T]; exact_mod_cast wt
    have hc (i : Fin k) : ‖F i‖^2=((c:ℚ):ℝ) := by dsimp [F,c];push_cast;exact hn (r i)
    have h := spherical_squared_distance_mass_dispersion_bound F (fun i => (L i:ℝ)) T c K
      (fun _ => Nat.cast_nonneg _) hW (by exact_mod_cast hT) (by exact_mod_cast hK) hc
    dsimp only at h
    simp_rw [hr] at h
    dsimp only [S,A,P]
    exact_mod_cast h
  by_cases h : b≤2*a
  · rw [if_pos h];exact hE
  rw [if_neg h]
  refine le_min hE ?_
  obtain ⟨i,hi⟩ := hgroup.resolve_left h
  have hw : L i=b := by simpa only [hi,sum_singleton] using hb.symm
  apply CycleMass.elementary L R _ _ _ ρ K _ hρ hK.le i a b wt hw
  · intro j
    letI : NeZero g := ⟨by omega⟩
    simp [R,CycleMetric.R]
  · intro i j;exact CycleMetric.symm g (by omega) _ _
  · intro i j l;exact CycleMetric.tri g (by omega) _ _ _
  · intro i j;exact (CycleMetric.radius g (by omega) _ _).2
