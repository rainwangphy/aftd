import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainQuadraticLowEnergyEquidistribution
import AFTD.Kb.Physics.SpringChainQuadraticLowModeDelocalization
import AFTD.Kb.Physics.SpringChainUpperEdgeDualEstimates
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.SpringChainQuadraticGapLower
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Tcs.F
import AFTD.Kb.GameTheoryEconomics.Profile
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt

/-!
# spring_chain_quadratic_prefix_energy

Topic: classical_mechanics   Node: b537f29bfc88

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

Take n≥1, B≥16, s>0 and quadratic segment data b,d satisfying CradleSegment.Chain (2n) b, Flat n B b and Profile n b d. For the free spectral system V with masses mᵢ=dᵢ² and springs kᵢ=(s edge(b,d,i))² and any 0<xⱼ≤(nsB)², the mass energy V.pⱼ ∑_{r<i} mᵣ vᵣⱼ² differs from i/n by at most 500(1/B²+√xⱼ/(nsB)+1/n)+64sB/√xⱼ at every site i.
-/

namespace CradlePartial
open CradleSegment CradleScale CradleDual Finset
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 2200000
variable {n : ℕ} {m x : Vec n} {k : Fin n → ℝ} (V : Spectral x m k)

def front (m u : Vec n) (i : Fin (n+1)) := H m u i-m i*u i

theorem initial (m u : Vec n) : front m u 0=0 := first u

theorem advance' (m u : Vec n) (i : Fin n) :
    front m u i.succ=front m u i.castSucc+m i.castSucc*u i.castSucc := by
  rw [front,advance,front,sub_add_cancel]

theorem value (m u : Vec n) (i : Fin (n+1)) :
    front m u i = ∑ a ∈ univ.filter (fun a => a < i), m a*u a := by
  unfold front H
  have e : (univ.filter (fun a => a < i))=(pre i).erase i := by
    ext j
    simp [CradleScale.mem,lt_iff_le_and_ne,and_comm]
  rw [e,←sum_erase_add _ _ ((CradleScale.mem i i).mpr le_rfl),add_sub_cancel_right]

def D (V : Spectral x m k) (j i : Fin (n+1)) :=
    2*(n:ℝ)*V.p j*front m (fun a => (V.v a j)^2) i - 2*i.val -
    n*V.p j*V.v i j*front m (fun a => V.v a j) i

theorem step (i : Fin n) (j) :
    D V j i.succ-D V j i.castSucc =
      (n:ℝ)*(V.p j*m i.castSucc*(V.v i.castSucc j)^2+
        V.p j*x j*(CradleScale.F V i j)^2/k i)-2 := by
  have xF : V.p j*x j*(CradleScale.F V i j)^2/k i =
      V.p j*(V.v i.castSucc j-V.v i.succ j)*CradleScale.F V i j := by
    rw [div_eq_iff (V.hk i).ne']
    linear_combination V.p j*CradleScale.F V i j*flux V i j
  have z : front m (fun a => V.v a j) i.castSucc =
      CradleScale.F V i j - m i.castSucc*V.v i.castSucc j := rfl
  rw [D,D,xF,advance',advance',z,Fin.val_succ,Fin.val_castSucc]
  push_cast
  ring

theorem control (j) {C : ℝ}
    (good : ∀ i : Fin n, |(n:ℝ)*(V.p j*m i.castSucc*(V.v i.castSucc j)^2+
        V.p j*x j*(CradleScale.F V i j)^2/k i)-2| ≤ C) (i) :
    |D V j i| ≤ (i.val:ℝ)*C := by
  induction i using Fin.induction with
  | zero => simp [D,initial]
  | succ i ih =>
    have h := good i
    rw [←step] at h
    rw [Fin.val_succ]
    rw [Fin.val_castSucc] at ih
    push_cast
    rw [abs_le];constructor <;> linarith only [abs_le.mp h,abs_le.mp ih]

theorem bound {B s : ℝ} {b d : Seq} (pn : 1 ≤ n) (pb : 16 ≤ B) (ps : 0 < s)
    (f : Profile n b d) (g : Flat n B b) (i : Fin n) :
    (s*edge b d i.val)^2 ≤ 4*((n:ℝ)*s*B)^2*d i.succ.val^2 := by
  have h := (CradlePoint.flat_bounds pn pb g (2*i.val+2) (by omega) (by omega)).2
  rw [edge,f.adj _ i.isLt,Fin.val_succ]
  linarith only [mul_le_mul_of_nonneg_left h
      (show 0 ≤ s^2*d (i.val+1)^2 by positivity),
    sq_nonneg ((n:ℝ)*s*B*d (i.val+1))]

theorem boundary (j : Fin (n+1)) (pj : 0<x j) {L : ℝ} (pl : 0 < L)
    (mc : ∀ i, (n:ℝ)*V.p j*m i*(V.v i j)^2 ≤ 64)
    (fc : ∀ i : Fin n, (n:ℝ)*V.p j*x j*(CradleScale.F V i j)^2 ≤ 64*k i)
    (bd : ∀ i : Fin n, k i ≤ 4*L^2*m i.succ) (i : Fin (n+1)) :
    |(n:ℝ)*V.p j*V.v i j*front m (fun a => V.v a j) i| ≤ 128*L/Real.sqrt (x j) := by
  cases i using Fin.cases with
  | zero => rw [initial,mul_zero,abs_zero];positivity
  | succ i =>
    have y : front m (fun a => V.v a j) i.succ = CradleScale.F V i j :=
      advance (fun a => V.v a j) i
    rw [y,le_div_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_abs,Real.sq_sqrt pj.le]
    apply le_of_mul_le_mul_right _ (V.hm i.succ)
    have a := mul_le_mul (mc i.succ) (fc i)
      (by have := V.pp j;positivity) (by norm_num)
    linarith only [a,bd i]

end
end CradlePartial

open CradlePartial CradleScale CradleSegment Finset
set_option maxHeartbeats 2200000

theorem spring_chain_quadratic_prefix_energy {n : ℕ}
    {B s : ℝ} {b d : ℕ → ℝ} (pn : 1 ≤ n) (pb : 16 ≤ B) (ps : 0 < s)
    (c : CradleSegment.Chain (2*n) b) (g : CradleSegment.Flat n B b)
    (f : CradleSegment.Profile n b d)
    {x : Fin (n+1) → ℝ}
    (V : CradleCuts.Spectral x (fun i => d i.val^2)
      (fun i => (s*CradleSegment.edge b d i.val)^2))
    (j : Fin (n+1)) (pj : 0 < x j) (low : x j ≤ ((n:ℝ)*s*B)^2)
    (i : Fin (n+1)) :
    |V.p j*(∑ r ∈ univ.filter (fun r => r < i), d r.val^2*(V.v r j)^2) -
      (i.val:ℝ)/n| ≤ 500*(1/B^2+Real.sqrt (x j)/((n:ℝ)*s*B)+1/n)+
      64*s*B/Real.sqrt (x j) := by
  have np : (0:ℝ)<n := by exact_mod_cast pn
  obtain ⟨a,t⟩ := spring_chain_quadratic_low_mode_delocalization pn pb ps c g f V j pj low
  have bnd := boundary V j pj (L:=(n:ℝ)*s*B) (by positivity)
    a t (CradlePartial.bound pn pb ps f g) i
  have h := control V j (spring_chain_quadratic_low_energy_equidistribution pn pb ps c g f V j pj low) i
  have y : (i.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have z := h.trans (mul_le_mul_of_nonneg_right y (by positivity))
  rw [D] at z
  rw [←value (fun r => d r.val^2) (fun r => (V.v r j)^2)]
  have eq : 128*((n:ℝ)*s*B)/Real.sqrt (x j) = 2*n*(64*s*B/Real.sqrt (x j)) := by ring
  rw [eq] at bnd
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ np <;>
    simp only [mul_neg,mul_sub,mul_div_cancel₀ _ np.ne'] <;>
    linarith only [abs_le.mp z,abs_le.mp bnd]
