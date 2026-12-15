import AFTD.Prelude
import AFTD.Kb.Physics.CradleOddWeightLogarithmicInstability
import AFTD.Kb.Physics.CradleCosineSquarePrefix
import AFTD.Kb.Physics.CradleResonantProjectionCross
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G

/-!
# cradle_quarter_kernel_identity

Topic: classical_mechanics   Node: b71fa3bbfe08

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

Take uniform free chain data V of type CradleResonance.Uni n, on N=n+1 sites with squared frequencies (2N sin(jπ/(2N)))², and a spring index i with N=2(2i+1). Put aⱼ=V.vᵢⱼ, bⱼ=2∑_{l≤i}V.vₗⱼ−aⱼ, Mⱼₖ=∑_{l≤i}V.vₗⱼ V.vₗₖ−aⱼaₖ/2. For j,k both of form 4r+1, each at most N/2, one has 2Mⱼₖ(aⱼbₖ+bⱼaₖ)=(bⱼbₖ−aⱼaₖ)aⱼaₖ plus aⱼbⱼ/V.pⱼ when j=k and plus zero otherwise.
-/

namespace CradleTone
open Finset CradleScale CradleResonance
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 2000000
variable {n : ℕ} (V : Uni n) {i : Fin n} {j k : Fin (n+1)}

def localSum (V : Uni n) (i j k : Fin (n+1)) :=
  ∑ l ∈ pre i, V.v l j*V.v l k
def half (V : Uni n) (i j k : Fin (n+1)) :=
  localSum V i j k - V.v i j*V.v i k/2
def tone (j : Fin (n+1)) := Real.cos (theta j)/Real.sin (theta j)
def active (j : Fin (n+1)) := (∃ r, j.val=4*r+1) ∧ 2*j.val ≤ n+1

theorem full (i j : Fin (n+1)) :
    localSum V i j j*Real.cos (theta j)^2 =
      ∑ l ∈ range (i.val+1), Real.cos ((2*(l:ℝ)+1)*theta j)^2 := by
  induction i using Fin.induction with
  | zero =>
    have eq : pre (0 : Fin (n+1)) = {0} := by
      ext l
      rw [CradleScale.mem,mem_singleton]
      exact ⟨fun l => le_antisymm l (Fin.zero_le _),fun e => e.le⟩
    simp [localSum,eq,V.init]
  | succ i ih =>
    have eq : pre i.succ = insert i.succ (pre i.castSucc) := by
      ext l
      rw [CradleScale.mem,mem_insert,CradleScale.mem,Fin.le_def,Fin.ext_iff,Fin.le_def,
        Fin.val_succ,Fin.val_castSucc]
      omega
    rw [localSum,eq,sum_insert (by rw [CradleScale.mem];exact Fin.castSucc_lt_succ.not_ge),
      add_mul,←localSum,ih,Fin.val_succ,Fin.val_castSucc,sum_range_succ _ (i.val+1),
      ←sq,←mul_pow,(pair V i.succ j).1,Fin.val_succ,add_comm]

theorem pos (hj : active j) :
    0 < Real.sin (theta j) ∧ 0 < Real.cos (theta j) := by
  obtain ⟨⟨r,h⟩,_⟩ := hj
  have p : 0 < theta j := by unfold theta;rw [h];positivity
  exact ⟨Real.sin_pos_of_pos_of_lt_pi p (by linarith [(ang j).2,Real.pi_pos]),
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],(ang j).2⟩⟩

theorem weight (hj : active j) :
    ((n:ℝ)+1)*V.p j=2*Real.cos (theta j)^2 := by
  have z : 2*Real.sin (2*theta j) ≠ 0 := by
    rw [Real.sin_two_mul]
    have ⟨s,c⟩ := pos hj
    positivity
  have a := cradle_cosine_square_prefix (n+1) (theta j)
  have per : 4*((n+1:ℕ):ℝ)*theta j = (j.val:ℝ)*(2*Real.pi) := by
    unfold theta;push_cast;field_simp;ring
  have sn : Real.sin ((j.val:ℝ)*(2*Real.pi))=0 := by
    simpa only [zero_add,Real.sin_zero] using Real.sin_add_nat_mul_two_pi 0 j.val
  rw [per,sn,zero_div,add_zero] at a
  have eq : pre (Fin.last n) = univ := by
    ext l;rw [CradleScale.mem];simp [Fin.le_last]
  have h := full V (Fin.last n) j
  rw [localSum,eq,Fin.val_last] at h
  rw [←h] at a
  have p : (∑ l, V.v l j*V.v l j)*V.p j=1 := by simpa using V.complete j j
  apply mul_left_cancel₀ z
  push_cast at a
  linear_combination -2*V.p j*a + 4*Real.sin (2*theta j)*Real.cos (theta j)^2*p

theorem phase (size : n+1=2*(2*i.val+1)) (hj : active j) :
    partialRow V i.castSucc j = tone j*V.v i.castSucc j ∧
    (V.v i.castSucc j)^2*Real.cos (theta j)^2 = 1/2 ∧
    Real.sin (4*i.val*theta j) = Real.cos (2*theta j) := by
  let a := (2*(i.val:ℝ)+1)*theta j
  obtain ⟨s,c⟩ := pos hj
  obtain ⟨r,h⟩ := hj.1
  have size' : (n:ℝ)+1=2*(2*(i.val:ℝ)+1) := by exact_mod_cast size
  have f : 2*a=Real.pi/2+(r:ℝ)*(2*Real.pi) := by
    unfold a theta
    rw [h,size'];push_cast;field_simp;ring
  have u : 2*Real.sin a*Real.cos a=1 := by
    rw [←Real.sin_two_mul,f,Real.sin_add_nat_mul_two_pi,Real.sin_pi_div_two]
  have e : Real.sin a=Real.cos a := by nlinarith [Real.sin_sq_add_cos_sq a]
  have w : Real.cos a = V.v i.castSucc j*Real.cos (theta j) := (pair V i.castSucc j).1.symm
  have t : partialRow V i.castSucc j*Real.sin (theta j)=Real.sin a := (pair V i.castSucc j).2
  refine ⟨?_,?_,?_⟩
  · unfold tone
    rw [div_mul_eq_mul_div,eq_div_iff s.ne',t,e,w,mul_comm]
  · rw [←mul_pow,←w]
    rw [e] at u
    linarith only [u]
  rw [show 4*(i.val:ℝ)*theta j=2*a-2*theta j by unfold a;ring,Real.sin_sub,f,
    Real.sin_add_nat_mul_two_pi,Real.cos_add_nat_mul_two_pi,Real.sin_pi_div_two,Real.cos_pi_div_two]
  ring

theorem wronskian (i j k : Fin (n+1)) :
    (grid j-grid k)*localSum V i j k =
      grid j*(∑ l ∈ pre i, V.v l j)*V.v i k - grid k*(∑ l ∈ pre i, V.v l k)*V.v i j := by
  induction i using Fin.induction with
  | zero =>
    have eq : pre (0 : Fin (n+1)) = {0} := by
      ext l;rw [CradleScale.mem,mem_singleton];exact ⟨fun l => le_antisymm l (Fin.zero_le _),fun e => e.le⟩
    simp [localSum,eq,V.init]
  | succ i ih =>
    have eq : pre i.succ = insert i.succ (pre i.castSucc) := by
      ext l
      rw [CradleScale.mem,mem_insert,CradleScale.mem,Fin.le_def,Fin.ext_iff,Fin.le_def,
        Fin.val_succ,Fin.val_castSucc]
      omega
    have u := flux V i j
    have v := flux V i k
    simp only [CradleScale.F,one_mul] at u v
    have ne : i.succ ∉ pre i.castSucc := by rw [CradleScale.mem];exact Fin.castSucc_lt_succ.not_ge
    rw [localSum,eq,sum_insert ne,sum_insert ne,sum_insert ne]
    unfold localSum at ih
    linear_combination ih+(V.v i.castSucc k-V.v i.succ k)*u-(V.v i.castSucc j-V.v i.succ j)*v

theorem common (hj : active j) :
    grid j*(1+tone j^2)=4*((n:ℝ)+1)^2 := by
  have ⟨s,c⟩ := pos hj
  rw [formula,tone]
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq (theta j)]

theorem diag (size : n+1=2*(2*i.val+1)) (hj : active j) :
    4*tone j*half V i.castSucc j j =
      (tone j^2-1)*(V.v i.castSucc j)^2 + tone j/V.p j := by
  obtain ⟨s,c⟩ := pos hj
  have ⟨_,u,_⟩ := phase V size hj
  have p := weight V hj
  have pn := V.pp j
  have y : (n:ℝ)+1=2*(2*(i.val:ℝ)+1) := by exact_mod_cast size
  have h := cradle_cosine_square_prefix (i.val+1) (theta j)
  rw [←show localSum V i.castSucc j j*Real.cos (theta j)^2 =
      ∑ l ∈ range (i.val+1), Real.cos ((2*(l:ℝ)+1)*theta j)^2 from full V i.castSucc j] at h
  push_cast at h
  have id : Real.sin (4*((i.val:ℝ)+1)*theta j)=Real.cos (2*theta j) := by
    obtain ⟨l,g⟩ := hj.1
    have v : 2*((2*(i.val:ℝ)+1)*theta j)=Real.pi/2+(l:ℝ)*(2*Real.pi) := by
      unfold theta
      rw [g,y];push_cast;field_simp;ring
    rw [show 4*((i.val:ℝ)+1)*theta j=
        2*((2*(i.val:ℝ)+1)*theta j)+2*theta j by ring,
      Real.sin_add,v,Real.sin_add_nat_mul_two_pi,Real.cos_add_nat_mul_two_pi,
      Real.sin_pi_div_two,Real.cos_pi_div_two]
    ring
  rw [id,Real.sin_two_mul,Real.cos_two_mul'] at h
  have g : 8*Real.sin (theta j)*Real.cos (theta j)*Real.cos (theta j)^2 *
      half V i.castSucc j j =
      ((n:ℝ)+1)*Real.sin (theta j)*Real.cos (theta j) + Real.cos (theta j)^2-Real.sin (theta j)^2 := by
    unfold half
    linear_combination 2*h - 4*Real.sin (theta j)*Real.cos (theta j)*u -
      Real.sin (theta j)*Real.cos (theta j)*y
  let t := Real.sin (theta j)
  let z := Real.cos (theta j)
  have e : 4*(z/t)*half V i.castSucc j j =
      ((z/t)^2-1)*(V.v i.castSucc j)^2 + z/t/V.p j := by
    apply mul_left_cancel₀ (show 2*t^2*z^2*V.p j ≠ 0 from by unfold t z;positivity)
    have pt : 0 < t := s
    have pz : 0 < z := c
    rw [show 2*t^2*z^2*V.p j*(4*(z/t)*half V i.castSucc j j) =
        8*t*z*z^2*V.p j*half V i.castSucc j j from by field_simp;ring,
      show 2*t^2*z^2*V.p j*(((z/t)^2-1)*(V.v i.castSucc j)^2+z/t/V.p j) =
        2*z^2*V.p j*(z^2-t^2)*(V.v i.castSucc j)^2+2*z^2*z*t from by field_simp]
    unfold z t
    linear_combination V.p j*g -
      2*V.p j*(Real.cos (theta j)^2-Real.sin (theta j)^2)*u +
      Real.sin (theta j)*Real.cos (theta j)*p
  exact e

theorem off (size : n+1=2*(2*i.val+1)) (hj : active j) (hk : active k) (ne : j≠k) :
    2*(tone j+tone k)*half V i.castSucc j k =
      (tone j*tone k-1)*V.v i.castSucc j*V.v i.castSucc k := by
  apply cradle_resonant_projection_cross ((mb n).1.injective.ne ne)
    ((common hj).trans (common hk).symm)
  have p := (phase V size hj).1
  have q := (phase V size hk).1
  unfold half
  unfold partialRow at p q
  linear_combination 2*wronskian V i.castSucc j k +
    grid j*V.v i.castSucc k*p - grid k*V.v i.castSucc j*q

end
end CradleTone

open CradleResonance CradleTone
set_option maxHeartbeats 2000000

theorem cradle_quarter_kernel_identity {n : ℕ} (V : CradleResonance.Uni n)
    (i : Fin n) (size : n+1=2*(2*i.val+1)) (j k : Fin (n+1))
    (hj : (∃ r, j.val=4*r+1) ∧ 2*j.val ≤ n+1)
    (hk : (∃ r, k.val=4*r+1) ∧ 2*k.val ≤ n+1) :
    let a := V.v i.castSucc
    let b := CradleResonance.partialRow V i.castSucc
    let M := (∑ l ∈ CradleScale.pre i.castSucc, V.v l j*V.v l k) - a j*a k/2
    2*M*(a j*b k+b j*a k) = (b j*b k-a j*a k)*a j*a k +
      (if j=k then a j*b j/V.p j else 0) := by
  dsimp only
  change 2*CradleTone.half V i.castSucc j k*_ = _
  rw [(phase V size hj).1,(phase V size hk).1]
  by_cases ne : j=k
  · subst k
    rw [if_pos rfl]
    linear_combination (V.v i.castSucc j)^2*diag V size hj
  rw [if_neg ne]
  linear_combination V.v i.castSucc j*V.v i.castSucc k*off V size hj hk ne
