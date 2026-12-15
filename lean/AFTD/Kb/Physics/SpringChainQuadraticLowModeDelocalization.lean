import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.Physics.SpringChainQuadraticSegmentSpectrum
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainArithmeticGeometricComparison
import AFTD.Kb.Physics.SpringChainQuadraticGapLower
import AFTD.Kb.Physics.SpringChainUniformModeSandwich
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt
import AFTD.Kb.Tcs.F

/-!
# spring_chain_quadratic_low_mode_delocalization

Topic: classical_mechanics   Node: 7c0a86597c44

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

Consider the quadratic segment reference with B≥16, s>0 and n≥1, masses dᵢ² and springs (s·edgeᵢ)² formed from a positive symmetric segment profile. In its spectral data V, each positive squared frequency xⱼ≤(nsB)² has at most 64/n of the modal mass at each site and at most 64/n of the modal elastic energy at each spring. Equivalently mᵢV.pⱼ V.vᵢⱼ² ≤64/n and xⱼV.pⱼFᵢⱼ²/kᵢ≤64/n for each admissible index.
-/

namespace CradlePoint
open CradleSegment CradleScale Finset
noncomputable section
set_option maxHeartbeats 2000000
variable {n : ℕ} {b d : Seq} {B s : ℝ}

def E (a u r t : ℝ) := a^2*(r^2+t^2)-a*u*r*t

theorem jump {a b c r t R T u : ℝ} (f : b*R = a*r-u*t) (g : c*T = b*t+u*R) :
    E c u R T - E a u r t = (b^2-a^2)*t^2+(c^2-b^2)*R^2 := by
  unfold E
  linear_combination (a*r+b*R)*f + (b*t+c*T)*g

theorem compare {a Q u : ℝ} (l : 3*Q ≤ 4*a^2) (h : a^2 ≤ 2*Q) (q : u^2 ≤ Q) (r t : ℝ) :
    Q/4*(r^2+t^2) ≤ E a u r t ∧ E a u r t ≤ 4*Q*(r^2+t^2) := by
  unfold E
  constructor
  · linarith only [mul_le_mul_of_nonneg_right l (sq_nonneg r),
      mul_le_mul_of_nonneg_right l (sq_nonneg t),mul_le_mul_of_nonneg_right q (sq_nonneg t),
      sq_nonneg (a*r-u*t),mul_nonneg (show 0 ≤ Q by nlinarith) (sq_nonneg r)]
  · linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg r),
      mul_le_mul_of_nonneg_right h (sq_nonneg t),mul_le_mul_of_nonneg_right q (sq_nonneg t),
      sq_nonneg (a*r+u*t),mul_nonneg (show 0 ≤ Q by nlinarith) (sq_nonneg r),
      mul_nonneg (show 0 ≤ Q by nlinarith) (sq_nonneg t)]

theorem flat_bounds (pn : 1 ≤ n) (pb : 16 ≤ B) (g : Flat n B b)
    (i : ℕ) (p : 1 ≤ i) (h : i ≤ 2*n) :
    3*((n:ℝ)*B)^2 ≤ 4*b i^2 ∧ b i^2 ≤ 2*((n:ℝ)*B)^2 := by
  have np : (1:ℝ) ≤ n := by exact_mod_cast pn
  have ip : (1:ℝ) ≤ i := by exact_mod_cast p
  have ih : (i:ℝ) ≤ 2*n := by exact_mod_cast h
  have t := pow_le_pow_left₀ (by positivity : 0 ≤ 16*(n:ℝ))
    (show 16*(n:ℝ) ≤ n*B by nlinarith) 2
  rw [g _ p h]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ip) (sub_nonneg.mpr ih)]
  nlinarith [sq_nonneg (2*(i:ℝ)-2*n-1)]

theorem diff (g : Flat n B b) (i : ℕ) (p : 1 ≤ i) (h : i < 2*n) :
    |b (i+1)^2-b i^2| ≤ 2*(n:ℝ) := by
  have ip : (1:ℝ) ≤ i := by exact_mod_cast p
  have ih : (i:ℝ) ≤ 2*n := by exact_mod_cast h.le
  rw [g _ (by omega) h,g _ p h.le,abs_le]
  push_cast
  constructor <;> linarith

theorem across (pn : 1 ≤ n) (P : Fin n → ℝ) {a : ℝ} (pa : 0 ≤ a)
    (adj : ∀ i j : Fin n, i.val+1=j.val → |P j-P i| ≤ a) (i j : Fin n) :
    P i ≤ P j + 2*(n:ℝ)*a := by
  let z : Fin n := ⟨0,pn⟩
  have e (k : ℕ) (h : k<n) : |P ⟨k,h⟩-P z| ≤ (k:ℝ)*a := by
    induction k with
    | zero => simp [z]
    | succ k ih =>
      have t : k < n := by omega
      rw [abs_le]
      have v := abs_le.mp (adj ⟨k,t⟩ ⟨k+1,h⟩ rfl)
      push_cast
      constructor <;> linarith only [v,abs_le.mp (ih t)]
  have t (k : Fin n) : |P k-P z| ≤ (n:ℝ)*a :=
    (e k.val k.isLt).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast k.isLt.le) pa)
  linarith only [abs_le.mp (t i),abs_le.mp (t j)]

theorem wave_bound (pn : 1 ≤ n) (pb : 16 ≤ B) (g : Flat n B b)
    (r t : Fin n → ℝ) (u : ℝ) (q : u^2 ≤ ((n:ℝ)*B)^2)
    (h : ∑ i, (r i^2+t i^2) ≤ 2)
    (e : ∀ i j : Fin n, i.val+1=j.val → b (2*i.val+2)*r j = b (2*i.val+1)*r i-u*t i)
    (v : ∀ i j : Fin n, i.val+1=j.val → b (2*j.val+1)*t j = b (2*i.val+2)*t i+u*r j)
    (l : Fin n) : (n:ℝ)*(r l^2+t l^2) ≤ 64 := by
  let Q := ((n:ℝ)*B)^2
  let W := fun i => r i^2+t i^2
  let P := fun i : Fin n => E (b (2*i.val+1)) u (r i) (t i)
  obtain ⟨k,_,mx⟩ := exists_max_image univ W ⟨l,mem_univ _⟩
  have np : (1:ℝ) ≤ n := by exact_mod_cast pn
  have wp : 0 ≤ W k := by unfold W;positivity
  have qp : 0 < Q := by unfold Q;positivity
  have adj (i j : Fin n) (ij : i.val+1=j.val) : |P j-P i| ≤ 4*(n:ℝ)*W k := by
    unfold P
    rw [jump (e i j ij) (v i j ij)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (t i)),abs_of_nonneg (sq_nonneg (r j))]
    have a : |b (2*i.val+2)^2-b (2*i.val+1)^2| ≤ 2*(n:ℝ) :=
      diff g (2*i.val+1) (by omega) (by omega)
    have c : |b (2*j.val+1)^2-b (2*i.val+2)^2| ≤ 2*(n:ℝ) := by
      rw [show 2*j.val+1=2*i.val+2+1 by omega]
      exact diff g _ (by omega) (by omega)
    have ti : t i^2 ≤ W k := (le_add_of_nonneg_left (sq_nonneg (r i))).trans (mx i (mem_univ _))
    have rj : r j^2 ≤ W k := (le_add_of_nonneg_right (sq_nonneg (t j))).trans (mx j (mem_univ _))
    linarith only [mul_le_mul a ti (sq_nonneg _) (by positivity),mul_le_mul c rj (sq_nonneg _) (by positivity)]
  have comp (i : Fin n) : Q/4*W i ≤ P i ∧ P i ≤ 4*Q*W i := by
    obtain ⟨a,c⟩ := flat_bounds pn pb g (2*i.val+1) (by omega) (by omega)
    exact compare a c q _ _
  have low (i : Fin n) : Q/8 * W k ≤ 4*Q*W i := by
    have big : 64*(n:ℝ)^2 ≤ Q := by
      unfold Q
      nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 16*(n:ℝ)) (show 16*(n:ℝ) ≤ n*B by nlinarith) 2]
    have eq := across pn P (by positivity) adj k i
    linarith only [eq,(comp k).1,(comp i).2,mul_le_mul_of_nonneg_right big wp]
  have sm := sum_le_sum (s:=univ) fun i _ => low i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum] at sm
  refine (mul_le_mul_of_nonneg_left (mx l (mem_univ _)) (Nat.cast_nonneg (α:=ℝ) n)).trans ?_
  apply le_of_mul_le_mul_left _ qp
  change ∑ i, W i ≤ 2 at h
  linarith only [sm,mul_le_mul_of_nonneg_left h qp.le]
end
end CradlePoint

namespace CradlePoint
open CradleSegment CradleScale Finset
noncomputable section
set_option maxHeartbeats 2000000
variable {n : ℕ} {x m : Fin (n+1) → ℝ} {k : Fin n → ℝ}

theorem step (V : CradleCuts.Spectral x m k) (j) (i l : Fin n) (h : i.val+1=l.val) :
    CradleScale.F V l j = CradleScale.F V i j + m l.castSucc*V.v l.castSucc j := by
  have e : l.castSucc = i.succ := Fin.ext h.symm
  have eq : pre i.succ = insert i.succ (pre i.castSucc) := by
    ext a
    rw [CradleScale.mem,mem_insert,CradleScale.mem]
    change a.val ≤ i.val+1 ↔ a=i.succ ∨ a.val ≤ i.val
    constructor
    · intro y
      by_cases w : a.val=i.val+1
      · left;exact Fin.ext w
      right;omega
    rintro (rfl|y)
    · exact le_rfl
    omega
  unfold CradleScale.F
  rw [e,eq,sum_insert (by rw [CradleScale.mem];exact Fin.castSucc_lt_succ.not_ge)]
  ring

theorem conserve (V : CradleCuts.Spectral x m k) (j) (pj : 0 < x j) :
    ∑ i, V.p j*x j*(CradleScale.F V i j)^2/k i = 1 := by
  let u := fun i => V.v i j
  have a : V.p j * CradleModes.E k u u = x j := by
    rw [CradleMean.energy,dotProduct]
    have c := V.complete j j
    rw [if_pos rfl] at c
    calc
      _ = x j * ((∑ i, V.v i j*m i*V.v i j)*V.p j) := by
        rw [sum_mul,mul_sum,mul_sum]
        refine sum_congr rfl fun i _ => ?_
        change V.p j*(V.v i j*(∑ l, spring_chain_stiffness k i l*V.v l j)) = _
        rw [V.col j i];ring
      _ = x j := by rw [c,mul_one]
  apply mul_left_cancel₀ pj.ne'
  rw [mul_one]
  refine Eq.trans ?_ a
  rw [CradleModes.E,mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have p := V.hk i
  have w := V.pp j
  have r := congrArg (fun z : ℝ => z^2) (flux V i j)
  unfold u
  field_simp
  <;> nlinarith only [r,congrArg (fun z : ℝ => V.p j*z) r]

end
end CradlePoint

open Finset CradleSegment CradleScale

theorem spring_chain_quadratic_low_mode_delocalization {n : ℕ}
    {B s : ℝ} {b d : ℕ → ℝ} (pn : 1 ≤ n) (pb : 16 ≤ B) (ps : 0 < s)
    (c : CradleSegment.Chain (2*n) b) (g : CradleSegment.Flat n B b)
    (f : CradleSegment.Profile n b d)
    {x : Fin (n+1) → ℝ}
    (V : CradleCuts.Spectral x (fun i => d i.val^2)
      (fun i => (s*CradleSegment.edge b d i.val)^2))
    (j : Fin (n+1)) (pj : 0 < x j) (low : x j ≤ ((n:ℝ)*s*B)^2) :
    (∀ i : Fin (n+1), (n:ℝ)*V.p j*d i.val^2*(V.v i j)^2 ≤ 64) ∧
    (∀ i : Fin n, (n:ℝ)*V.p j*x j*(CradleScale.F V i j)^2 ≤
      64*(s*CradleSegment.edge b d i.val)^2) := by
  let a := Real.sqrt (V.p j)
  let y := Real.sqrt (x j)
  let r := fun i : Fin n => a*d i.val*V.v i.castSucc j
  let t := fun i : Fin n => a*y*CradleScale.F V i j/(s*edge b d i.val)
  have wa : a^2 = V.p j := Real.sq_sqrt (V.pp j).le
  have wy : y^2 = x j := Real.sq_sqrt pj.le
  have pe (i : Fin n) : 0 < edge b d i.val :=
    mul_pos (f.pos _ i.isLt.le) (c.p _ (by omega) (by omega))
  have q : (y/s)^2 ≤ ((n:ℝ)*B)^2 := by
    rw [div_pow,wy,div_le_iff₀ (by positivity)]
    linarith only [low]
  have nr : ∑ i, r i^2 ≤ 1 := by
    have u := V.complete j j
    rw [if_pos rfl,Fin.sum_univ_castSucc,add_mul,sum_mul] at u
    have h : ∑ i, r i^2 = ∑ i : Fin n,
        V.v i.castSucc j*d i.castSucc.val^2*V.v i.castSucc j*V.p j := by
      refine sum_congr rfl fun i _ => ?_
      unfold r;rw [mul_pow,mul_pow,wa,Fin.val_castSucc];ring
    rw [h]
    linarith only [u,mul_nonneg (mul_nonneg (sq_nonneg (V.v (Fin.last n) j))
      (sq_nonneg (d (Fin.last n).val))) (V.pp j).le]
  have et (i : Fin n) : t i^2=V.p j*x j*(CradleScale.F V i j)^2/(s*edge b d i.val)^2 := by
    unfold t;rw [div_pow,mul_pow,mul_pow,wa,wy]
  have norm : ∑ i, (r i^2 + t i^2) ≤ 2 := by
    simp only [sum_add_distrib,et]
    linarith only [nr,CradlePoint.conserve V j pj]
  have e (i l : Fin n) (h : i.val+1=l.val) :
      b (2*i.val+2)*r l=b (2*i.val+1)*r i-y/s*t i := by
    have d1 : d l.val*b (2*i.val+2)=edge b d i.val := by rw [←h,←f.adj _ i.isLt];rfl
    have d2 : d i.val*b (2*i.val+1)=edge b d i.val := rfl
    have a1 : l.castSucc = i.succ := Fin.ext h.symm
    have b1 : b (2*i.val+2)*r l = a*edge b d i.val*V.v i.succ j := by
      unfold r;rw [a1];linear_combination a*V.v i.succ j*d1
    have b2 : b (2*i.val+1)*r i = a*edge b d i.val*V.v i.castSucc j := by
      unfold r;linear_combination a*V.v i.castSucc j*d2
    rw [b1,b2]
    have ff := flux V i j
    rw [←wy] at ff
    refine Eq.trans (show a*edge b d i.val*V.v i.succ j =
       a*edge b d i.val*V.v i.castSucc j -
       a*((s*edge b d i.val)^2*(V.v i.castSucc j-V.v i.succ j))/(s^2*edge b d i.val) from ?_) ?_
    · have := pe i
      field_simp;ring
    rw [←ff]
    unfold t
    have := pe i
    field_simp <;> ring
  have v (i l : Fin n) (h : i.val+1=l.val) :
      b (2*l.val+1)*t l=b (2*i.val+2)*t i+y/s*r l := by
    have d1 : edge b d i.val = d l.val*b (2*i.val+2) := by
      unfold edge;rw [←h, f.adj _ i.isLt]
    have b1 := c.p (2*l.val+1) (by omega) (by omega)
    have b2 := c.p (2*i.val+2) (by omega) (by omega)
    have d2 := f.pos _ l.isLt.le
    unfold t r
    rw [CradlePoint.step V j i l h,d1,edge,Fin.val_castSucc]
    field_simp <;> ring
  have h := CradlePoint.wave_bound pn pb g r t (y/s) q norm e v
  have a1 (i : Fin n) : (n:ℝ)*V.p j*d i.val^2*(V.v i.castSucc j)^2 ≤ 64 := by
    have z := h i
    rw [show r i^2=V.p j*d i.val^2*(V.v i.castSucc j)^2 by unfold r;rw [mul_pow,mul_pow,wa]] at z
    linarith only [z,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg (t i))]
  constructor
  · intro i
    by_cases hi : i.val<n
    · exact a1 ⟨i.val,hi⟩
    have hn : i=Fin.last n := Fin.ext (by simp;omega)
    have f0 : d n = d 0 := by simpa using f.rev 0 (by omega)
    have v0 : (V.v (Fin.last n) j)^2=1 := by rw [←sq_abs,V.last];norm_num
    rw [hn,v0,Fin.val_last,f0]
    have u := a1 ⟨0,pn⟩
    change (n:ℝ)*V.p j*d 0^2*(V.v 0 j)^2 ≤ 64 at u
    simpa [V.init] using u
  intro i
  have b0 : (n:ℝ)*t i^2 ≤ 64 := by
    linarith only [h i,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg (r i))]
  have hi := pe i
  rw [et,←mul_div_assoc,div_le_iff₀ (by positivity)] at b0
  linarith only [b0]
