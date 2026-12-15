import AFTD.Prelude
import AFTD.Kb.Physics.CradleQuarterKernelIdentity
import AFTD.Kb.Physics.CradleOddWeightLogarithmicInstability
import AFTD.Kb.Physics.CradleQuarticRounding
import AFTD.Kb.Physics.SpringChainLowResponseRows
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C

/-!
# cradle_resonant_balanced_weights

Topic: classical_mechanics   Node: 96b8f61412b6

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

For n+1=8·2^m+2 take V of type CradleResonance.Uni n on the uniform free-chain grid and spring index i=2·2^m. Write w=V.p, v=V.v and Fₗⱼ=∑_{a≤l}vₐⱼ. For every e≥0 there exist z with |z−w|≤e w differing from w only at j of form 4r+1 with 2j≤n+1. All l from 0 to n−1 satisfy |∑ⱼ(zⱼ−wⱼ)vₗⱼ Fₗⱼ|≤5400e. At the same time ∑ⱼ(zⱼ−wⱼ)²vᵢⱼ(2Fᵢⱼ−vᵢⱼ)/wⱼ is at least e²m/64.
-/

namespace CradleTone
open Finset CradleScale CradleResonance CradleMetric
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 2000000
variable {n m L : ℕ} (V : Uni n) {i : Fin n} {j : Fin (n+1)} {e : ℝ}

theorem disp (hj : active j) (l : Fin (n+1)) :
    n*V.p j*1*(V.v l j)^2 ≤ 64 := by
  have g := Real.cos_sq_le_one (((2*(l.val:ℝ)+1)*theta j))
  rw [←(pair V l j).1,mul_pow] at g
  linarith only [g,mul_nonneg (V.pp j).le (sq_nonneg (V.v l j)),
    congrArg (fun u => u*(V.v l j)^2) (weight V hj)]

theorem wave (hj : active j) (l : Fin n) :
    n*V.p j*grid j*(CradleScale.F V l j)^2 ≤ 64*springs l := by
  let s := Real.sin (theta j)
  let c := Real.cos (theta j)
  let b := partialRow V l.castSucc j
  let u := V.v l.castSucc j
  let N := (n:ℝ)+1
  have ps := (pos hj).1
  have pb := Real.sin_sq_le_one ((2*(l.castSucc.val:ℝ)+1)*theta j)
  rw [←(pair V l.castSucc j).2,mul_pow] at pb
  have bp : ((n:ℝ)+1)*V.p j*b^2*s^2 ≤ 2 := by
    rw [weight V hj]
    have pp : b^2*s^2 ≤ 1 := pb
    have a : c^2 ≤ 1 := Real.cos_sq_le_one _
    change 2*c^2*b^2*s^2 ≤ _
    linarith only [pp,mul_le_mul_of_nonneg_right a (show 0 ≤ b^2*s^2 by positivity)]
  have q : (n:ℝ)*V.p j*b^2*s^2 ≤ 2 := by
    linarith only [bp,mul_nonneg (V.pp j).le (show 0 ≤ b^2*s^2 by positivity)]
  have pu : (n:ℝ)*V.p j*u^2*s^2 ≤ 2 := by
    have t := Real.cos_sq_le_one ((2*(l.castSucc.val:ℝ)+1)*theta j)
    rw [←(pair V l.castSucc j).1,mul_pow] at t
    have t' : (n:ℝ)*V.p j*u^2 ≤ 2 := by
      unfold u
      linarith only [t,mul_nonneg (V.pp j).le (sq_nonneg (V.v l.castSucc j)),
        congrArg (fun v => v*(V.v l.castSucc j)^2) (weight V hj)]
    exact (mul_le_of_le_one_right (by have := V.pp j;positivity)
      (Real.sin_sq_le_one _)).trans t'
  have y : CradleScale.F V l j=(b+u)/2 := by
    simp only [CradleScale.F,b,u,partialRow,one_mul];ring
  rw [y,formula]
  change (n:ℝ)*V.p j*(2*N*s)^2*((b+u)/2)^2 ≤ 64*N^2
  have t : 0 ≤ (n:ℝ)*V.p j*s^2*N^2 := by have := V.pp j;positivity
  linarith only [mul_le_mul_of_nonneg_right q (sq_nonneg N),
    mul_le_mul_of_nonneg_right pu (sq_nonneg N),mul_nonneg t (sq_nonneg (b-u)),sq_nonneg N]

theorem signs (hn : n+1=8*2^m+2) (S : Finset (Fin (n+1)))
    (ok : ∀ j ∈ S, active j) :
    ∃ y : Vec n, (∀ j, |y j|=1) ∧
      ∀ i : Fin n, |∑ j ∈ S, y j*response V i j| ≤ 5400 := by
  let L := m+4
  have lo : n+1 ≤ 2^L := by
    unfold L;rw [pow_add]
    have : 0 < (2:ℕ)^m := by positivity
    omega
  have hi : 2^L ≤ 4*n := by unfold L;rw [pow_add];omega
  let idx : ℕ → Fin n := fun i => ⟨min i (n-1),by omega⟩
  let A := fun (i : ℕ) j => if j∈S then response V (idx i) j/100 else 0
  have z : grid (n:=n) 0=0 := by simp [grid,theta]
  have nz (j : Fin (n+1)) (h : grid j=0) := (mb n).1.injective (h.trans z.symm)
  have px (j : Fin (n+1)) : 0 ≤ grid j := by rw [formula];positivity
  have base : ∑ j, (A 0 j)^2 ≤ 1 := by
    let i := idx 0
    have z : i.castSucc=0 := Fin.ext (by simp [i,idx])
    have f (j) : CradleScale.F V i j = 1 := by
      have e : CradleScale.pre (0:Fin (n+1)) = {0} := by ext;simp [CradleScale.mem]
      simp [CradleScale.F,z,e,V.init]
    have s : ∑ j, V.p j = 1 := by simpa [V.init] using V.orth 0 0
    refine (sum_le_sum (g:=V.p) ?_).trans_eq s
    intro j _
    have h : V.p j ≤ 1 := (single_le_sum (fun k _ => (V.pp k).le) (mem_univ j)).trans_eq s
    change (if j∈S then response V i j/100 else 0)^2 ≤ _
    split
    · rw [CradleMetric.response,f,z,V.init]
      nlinarith only [h,V.pp j]
    simpa using (V.pp j).le
  have step (i l : ℕ) (il : i ≤ l) (_hl : l < 2^L) :
      ∑ j, (A l j-A i j)^2 ≤ ((l:ℝ)-i)/2^L := by
    have ul : idx i ≤ idx l := min_le_min il le_rfl
    have d : ((idx l).val:ℝ)-(idx i).val ≤ (l:ℝ)-i := by
      have y : (idx l).val + i ≤ l + (idx i).val := by simp [idx];omega
      have z : ((idx l).val:ℝ)+i ≤ l+((idx i).val:ℝ) := by exact_mod_cast y
      linarith only [z]
    have kk (i j : Fin n) : springs i ≤ 2*springs j := by unfold springs;linarith [sq_nonneg ((n:ℝ)+1)]
    have h := CradleMetric.metric V nz px (by intros;norm_num) kk S
      (fun j hj => disp V (ok j hj)) (fun j hj => wave V (ok j hj)) (idx i) (idx l) ul
    have eq : (∑ j, (A l j-A i j)^2) =
        (∑ j ∈ S, (response V (idx l) j-response V (idx i) j)^2)/10000 := by
      rw [sum_div]
      conv_lhs => rw [←sum_subset (subset_univ S) (by
        intro j _ a;simp [A,a])]
      refine sum_congr rfl fun j hj => ?_
      unfold A;rw [if_pos hj,if_pos hj];ring
    rw [eq,le_div_iff₀ (by positivity)]
    have bound : (2:ℝ)^L ≤ 4*n := by exact_mod_cast hi
    have r := mul_le_mul_of_nonneg_left bound (show 0 ≤
      ∑ j ∈ S, (response V (idx l) j-response V (idx i) j)^2
      from sum_nonneg fun _ _ => sq_nonneg _)
    have e : (i:ℝ) ≤ l := by exact_mod_cast il
    linarith only [h,d,r,e]
  obtain ⟨y,yy,h⟩ := cradle_quartic_rounding (L:=L) A (fun _ => 1/2) (by intros;norm_num) base step
  refine ⟨fun j => 2*y j-1,fun j => ?_,fun i => ?_⟩
  · rcases yy j with t|t <;> norm_num [t]
  have r := h _ (show i.val<2^L by omega)
  have eq : (∑ j ∈ S, (2*y j-1)*response V i j) =
      200*(∑ j, (y j-1/2)*A i.val j) := by
    have u : idx i.val=i := Fin.ext (by simp [idx];omega)
    rw [mul_sum]
    conv_rhs => rw [←sum_subset (subset_univ S) (by
      intro j _ hj;simp [A,hj])]
    refine sum_congr rfl fun j hj => ?_
    unfold A;rw [u,if_pos hj];ring
  rw [eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<200)]
  linarith only [r]
end
end CradleTone

open CradleScale CradleTone CradleResonance Finset
set_option maxHeartbeats 2000000

theorem cradle_resonant_balanced_weights {n m : ℕ} (hn : n+1=8*2^m+2)
    (V : CradleResonance.Uni n) (i : Fin n) (hi : i.val=2*2^m) {e : ℝ} (pe : 0 ≤ e) :
    ∃ z : Fin (n+1) → ℝ, CradleScale.near e V.p z ∧
      (∀ j, z j ≠ V.p j → (∃ r, j.val=4*r+1) ∧ 2*j.val ≤ n+1) ∧
      (∀ l : Fin n, |∑ j, (z j-V.p j)*V.v l.castSucc j*CradleScale.F V l j| ≤ 5400*e) ∧
      e^2*m/64 ≤ ∑ j, (z j-V.p j)^2*
        (V.v i.castSucc j*CradleResonance.partialRow V i.castSucc j/V.p j) := by
  let J : Fin (2^m) → Fin (n+1) := fun r => ⟨4*r.val+1,by omega⟩
  let S := univ.image J
  have ij : Function.Injective J := by
    intro r s h
    have t := congrArg Fin.val h
    simp only [J] at t
    exact Fin.ext (by omega)
  have ok (j) (hj : j∈S) : active j := by
    obtain ⟨r,_,rfl⟩ := mem_image.mp hj
    exact ⟨⟨r.val,rfl⟩,by simp only [J];omega⟩
  obtain ⟨y,u,t⟩ := CradleTone.signs V hn S ok
  let z := fun j => if j∈S then V.p j + e*y j*V.p j else V.p j
  have off (j) (hj : j∉S) : z j=V.p j := if_neg hj
  have onS (j) (hj : j∈S) : z j-V.p j=e*y j*V.p j := by unfold z;rw [if_pos hj];ring
  refine ⟨z,?_,?_,?_,?_⟩
  · intro j
    by_cases h : j ∈ S
    · rw [abs_sub_comm,onS j h,abs_mul,abs_mul,u,abs_of_nonneg pe,abs_of_pos (V.pp j),mul_one]
    rw [off j h,sub_self,abs_zero]
    exact mul_nonneg pe (V.pp j).le
  · intro j ne
    exact ok j (by by_contra h;exact ne (off j h))
  · intro l
    have a : (∑ j, (z j-V.p j)*V.v l.castSucc j*CradleScale.F V l j) =
        e*∑ j ∈ S, y j*CradleMetric.response V l j := by
      rw [mul_sum]
      conv_lhs => rw [←sum_subset (subset_univ S) (by
        intro j _ hj;rw [off j hj];ring)]
      exact sum_congr rfl fun j hj => by rw [onS _ hj,CradleMetric.response];ring
    rw [a,abs_mul,abs_of_nonneg pe,mul_comm]
    exact mul_le_mul_of_nonneg_right (t l) pe
  let g := fun j => (z j-V.p j)^2*(V.v i.castSucc j*partialRow V i.castSucc j/V.p j)
  have a : ∑ j, g j = ∑ r, g (J r) := by
    rw [←sum_image ij.injOn]
    apply (sum_subset (subset_univ S) ?_).symm
    intro j _ hj
    simp [g,off j hj]
  change _ ≤ ∑ j, g j
  rw [a]
  have b := mul_le_mul_of_nonneg_left (harm m) (sq_nonneg e)
  rw [←Fin.sum_univ_eq_sum_range,mul_sum] at b
  refine le_trans (by linarith only [b] : e^2*m/64 ≤ ∑ r : Fin (2^m), e^2*(1/(32*((r.val:ℝ)+1)))) ?_
  refine sum_le_sum fun r _ => ?_
  have v := freq V (i:=i.castSucc) (j:=J r) (r:=r.val)
    (by rw [Fin.val_castSucc];omega) rfl (by simp only [J];omega)
  have k : J r ∈ S := mem_image_of_mem _ (mem_univ r)
  have eq : (y (J r))^2=1 := by rw [←sq_abs,u,one_pow]
  refine (mul_le_mul_of_nonneg_left v (sq_nonneg e)).trans_eq ?_
  unfold g
  rw [onS _ k,mul_pow,mul_pow,eq]
  field_simp [(V.pp (J r)).ne']
