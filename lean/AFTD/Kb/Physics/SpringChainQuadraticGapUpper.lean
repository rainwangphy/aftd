import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.SpringChainBandEdgeConcentration

/-!
# spring_chain_quadratic_gap_upper

Topic: classical_mechanics   Node: 58defbabb0a1

Provenance: helper lemma. AFTD helper for the construction of a separated reference in OP-3551 on arXiv:2008.01685, Sections III–V.

On 0,…,2n take the zero-diagonal matrix A with squared bonds (nB)²−(i−n)(i−n−1), B≥1. If x≥0, y≤2nB and the form of (A−xI)(A−yI) is nonnegative then y−x≤200000B.
-/

namespace CradleSegment
open Finset
noncomputable section
variable {n H : ℕ} {h B a : ℝ} {b : Seq}

theorem total_error (c : Patch n H B a h) (g : Flat n B b) :
    ∃ u v : Seq,
      (H:ℝ)/4 ≤ ∑ i ∈ range (2*n+1), (u i^2+v i^2) ∧
      (∑ i ∈ range (2*n+1), (diff b a u i^2+diff b a v i^2)) ≤
        40000000*B^2*H := by
  obtain ⟨u,v,e,r⟩ := spring_chain_segment_wave_residual c g
  have m := c.left
  have ph := c.ph
  have pp : 0 < (H:ℝ) := by exact_mod_cast ph
  let U := range (2*n+1)
  refine ⟨u,v,?_,?_⟩
  · let T := Ico n (n+H)
    have z : T ⊆ U := by intro i; simp [U,T];omega
    have k : T.card = H := by simp [T]
    calc
      _ = ∑ _i ∈ T, (1:ℝ)/4 := by simp [k,nsmul_eq_mul];ring
      _ ≤ ∑ i ∈ T, (u i^2+v i^2) := by
        refine sum_le_sum fun i l => ?_
        obtain ⟨s,t⟩ := mem_Ico.mp l
        have s1 : (n:ℝ) ≤ i := by exact_mod_cast s
        have t1 : (i:ℝ) < n+H := by exact_mod_cast t
        have y : 1/2 ≤ win n H i := CradleBand.middle pp (by linarith) (by linarith)
        rw [e];nlinarith
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg z (fun i _ _ => by positivity)
  let T := Icc (n-2*H) (n+2*H)
  have z : T ⊆ U := by intro i; simp [U,T];omega
  have k : (T.card:ℝ) ≤ 5*H := by
    exact_mod_cast (show T.card ≤ 5*H by simp [T];omega)
  have o (i) (hi : i+2*H ≤ n ∨ n+2*H ≤ i) : u i = 0 ∧ v i = 0 := by
    have w : win n H i = 0 := by
      apply CradleBand.out pp
      rcases hi with l|l
      · have y : (i:ℝ)+2*H ≤ n := by exact_mod_cast l
        right;linarith
      · have y : (n:ℝ)+2*H ≤ i := by exact_mod_cast l
        left;linarith
    have p := e i
    rw [w] at p
    constructor <;> nlinarith [sq_nonneg (u i),sq_nonneg (v i)]
  change (∑ i ∈ U, (diff b a u i^2+diff b a v i^2)) ≤ _
  rw [←sum_subset z (fun i _ hi => by
    rw [mem_Icc] at hi
    obtain ⟨f,g⟩ := o i (by omega)
    obtain ⟨d,l⟩ := o (i-1) (by omega)
    obtain ⟨a1,a2⟩ := o (i+1) (by omega)
    simp [diff,act,f,g,d,l,a1,a2])]
  calc
    _ ≤ ∑ _i ∈ T, (8000000*B^2) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨s,t⟩ := mem_Icc.mp hi
      obtain ⟨p,q⟩ := r i (by omega) t
      nlinarith [sq_le_sq.mpr (p.trans (le_abs_self _)),sq_le_sq.mpr (q.trans (le_abs_self _))]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right k (sq_nonneg B)]

theorem combo (n : ℕ) (b w : Seq) (x y a r : ℝ)
    (e : 2*a=(x+y)/2) (f : r=(y-x)/2) :
    form (2*n) b x y w = ∑ i ∈ range (2*n+1), (diff b a w i^2-r^2*w i^2) := by
  refine sum_congr rfl fun i _ => ?_
  unfold diff
  rw [e,f];ring
end
end CradleSegment

theorem spring_chain_quadratic_gap_upper {n : ℕ} {B x y : ℝ} {b : ℕ → ℝ}
    (pb : 1 ≤ B) (x0 : 0 ≤ x) (y0 : y ≤ 2*n*B)
    (g : CradleSegment.Flat n B b) (sq : ∀ w, 0 ≤ CradleSegment.form (2*n) b x y w) :
    y-x ≤ 200000*B := by
  by_contra! l
  let a := (x+y)/4
  let r := (y-x)/2
  obtain ⟨H,h,c⟩ := CradleSegment.choose_patch (n:=n) (a:=a) pb (by unfold a;linarith) (by unfold a;linarith)
  obtain ⟨u,v,hu,hv⟩ := CradleSegment.total_error c g
  have eq : 2*a=(x+y)/2 := by unfold a;ring
  have z := add_nonneg (sq u) (sq v)
  rw [CradleSegment.combo _ _ _ _ _ a r eq rfl,CradleSegment.combo _ _ v _ _ a r eq rfl,
    ←Finset.sum_add_distrib] at z
  have e (i) : (CradleSegment.diff b a u i^2-r^2*u i^2)+
      (CradleSegment.diff b a v i^2-r^2*v i^2) =
      CradleSegment.diff b a u i^2+CradleSegment.diff b a v i^2-r^2*(u i^2+v i^2) := by ring
  simp_rw [e,Finset.sum_sub_distrib,←Finset.mul_sum] at z
  have m : 100000*B < r := by unfold r;linarith
  have k : 0 < (H:ℝ) := by exact_mod_cast c.ph
  have v' : 160000000*B^2 < r^2 := by nlinarith
  linarith only [z,hv,mul_le_mul_of_nonneg_left hu (sq_nonneg r),
    mul_lt_mul_of_pos_right v' k]
