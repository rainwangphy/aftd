import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.Physics.SpringChainQuadraticSegmentSpectrum
import AFTD.Kb.Physics.SpringChainArithmeticGeometricComparison
import AFTD.Kb.Physics.SpringChainUniformModeSandwich
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.GameTheoryEconomics.Profile
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.G
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt

/-!
# spring_chain_spaced_reference

Topic: classical_mechanics   Node: 91c9f78bd21b

Provenance: original. Related work: AFTD partial result for OP-3551, proposed by AFTD on arXiv:2008.01685, Sections III–V. Provides an arbitrarily long reference chain with simultaneous spacing and component controls, prior to imposing odd integrality. The family of tridiagonal segments is motivated by experiments 61593 and 61648. It is an intermediate result toward quantitative odd-gap synthesis.

For every integer n≥1 and real B≥2, s>0 there exist real lists u,m of length n+1 and k of length n with spectral data of type CradleCuts.Spectral (fun i => u i ^ 2) m k. The masses m and spring constants k are invariant under reversal. The starting frequency u₀ is zero and every successive difference uᵢ₊₁−uᵢ lies in [2s,200000Bs]. The contrast spring_chain_contrast m k is at most 1+2/B².
-/

namespace CradleSegment
open Finset
noncomputable section
variable {n : ℕ} {b d : Seq} {B : ℝ}

theorem convert_mode (c : Chain (2*n) b) (f : Profile n b d) {w : Seq} {x : ℝ}
    (r : mode (2*n) b x w) (s : ℝ) :
    (spring_chain_stiffness (n:=n) (fun i => (s*edge b d i.val)^2) -
      (s*x)^2 • Matrix.diagonal (fun i : Fin (n+1) => d i.val^2)).det = 0 := by
  let v := fun i : Fin (n+1) => (-1:ℝ)^i.val*w (2*i.val)/d i.val
  let k := fun i : Fin n => (s*edge b d i.val)^2
  let m := fun i : Fin (n+1) => d i.val^2
  let F := fun i : Fin (n+1) => s^2*x*(-1:ℝ)^i.val*d i.val*b (2*i.val)*w (2*i.val-1)
  let G := fun i : Fin (n+1) => s^2*x*(-1:ℝ)^i.val*d i.val*b (2*i.val+1)*w (2*i.val+1)
  have p (i : Fin (n+1)) := f.pos i.val (by omega)
  have a (i : Fin (n+1)) : F i+G i = (s*x)^2*m i*v i := by
    have z := r.2 (2*i.val) (by omega)
    unfold act at z
    unfold F G m v
    field_simp [(p i).ne']
    <;> linear_combination s^2*x*z
  have M (i : Fin n) : edge b d i.val * (v i.castSucc-v i.succ) =
      (-1:ℝ)^i.val*x*w (2*i.val+1) := by
    have z := r.2 (2*i.val+1) (by omega)
    rw [act,Nat.add_sub_cancel] at z
    rw [mul_sub]
    unfold edge v
    rw [Fin.val_castSucc,Fin.val_succ,pow_succ,
      show 2*(i.val+1)=2*i.val+2 by omega]
    conv_lhs => rhs;rw [f.adj _ i.isLt]
    have z1 := (f.pos i.val i.isLt.le).ne'
    have z2 := (f.pos (i.val+1) i.isLt).ne'
    field_simp
    <;> linear_combination z
  have e (i : Fin n) : k i*(v i.castSucc-v i.succ) = G i.castSucc := by
    unfold k G
    rw [Fin.val_castSucc]
    have t := congrArg (fun z : ℝ => s^2*edge b d i.val*z) (M i)
    dsimp only [edge] at t ⊢
    linarith only [t]
  have y (i : Fin n) : F i.succ = -G i.castSucc := by
    unfold F G
    rw [Fin.val_succ,Fin.val_castSucc,pow_succ,show 2*(i.val+1)-1=2*i.val+1 by omega,
      show 2*(i.val+1)=2*i.val+2 by omega]
    linear_combination s^2*x*(-1:ℝ)^i.val*w (2*i.val+1)*(f.adj i.val i.isLt)
  have h (u : Fin (n+1) → ℝ) : CradleModes.E k v u=(s*x)^2*CradleModes.M m v u := by
    have z (i : Fin n) : k i*(v i.succ-v i.castSucc)*(u i.succ-u i.castSucc) =
        F i.succ*u i.succ + G i.castSucc*u i.castSucc := by
      rw [←neg_sub (v i.castSucc),mul_neg,e,y]
      ring
    have t (i : Fin (n+1)) : (s*x)^2*(m i*v i*u i) = F i*u i+G i*u i := by
      rw [←add_mul,a];ring
    have f0 : F 0=0 := by simp [F,c.z]
    have gn : G (Fin.last n)=0 := by simp [G,c.e]
    rw [CradleModes.E,CradleModes.M,mul_sum]
    simp_rw [z,t,sum_add_distrib]
    rw [Fin.sum_univ_succ (fun i => F i*u i),Fin.sum_univ_castSucc (fun i => G i*u i),
      f0,gn,zero_mul,zero_mul,zero_add,add_zero]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v,?_,?_⟩
  · intro g
    have z := congrFun g 0
    simp [v,r.1,(f.pos 0 (by omega)).ne'] at z
  rw [Matrix.sub_mulVec,sub_eq_zero,Matrix.smul_mulVec]
  ext i
  have t := h (fun l => if l=i then 1 else 0)
  rw [CradleMean.energy] at t
  simpa [dotProduct,CradleModes.M,Matrix.mulVec_diagonal,k,m] using t

theorem generate (pn : 1 ≤ n) (pb : 2 ≤ B) : ∃ b, Chain (2*n) b ∧ Flat n B b := by
  let D := fun i : ℕ => ((n:ℝ)*B)^2-((i:ℝ)-n)*((i:ℝ)-n-1)
  let b := fun i : ℕ => if 0 < i ∧ i ≤ 2*n then Real.sqrt (D i) else 0
  have z (i : ℕ) (p : 0 < i) (l : i ≤ 2*n) : 0 < D i := by
    have m : 1 ≤ (n:ℝ) := by exact_mod_cast pn
    have r : 1 ≤ (i:ℝ) := by exact_mod_cast p
    have q : (i:ℝ) ≤ 2*n := by exact_mod_cast l
    have y : (n:ℝ)*2 ≤ (n:ℝ)*B := by nlinarith
    unfold D
    nlinarith [mul_nonneg (show 0 ≤ (i:ℝ)-1 by linarith) (show 0 ≤ 2*(n:ℝ)-i by linarith)]
  refine ⟨b,⟨by simp [b],by simp [b],?_⟩,?_⟩
  · intro i p l;unfold b;rw [if_pos ⟨p,l⟩];exact Real.sqrt_pos.2 (z i p l)
  · intro i p l;unfold b;rw [if_pos ⟨p,l⟩];exact Real.sq_sqrt (z i p l).le

end
end CradleSegment

theorem spring_chain_spaced_reference {n : ℕ} {B s : ℝ} (pn : 1 ≤ n) (pb : 2 ≤ B) (ps : 0 < s) :
    ∃ (u m : Fin (n+1) → ℝ) (k : Fin n → ℝ),
      Nonempty (CradleCuts.Spectral (fun i => u i^2) m k) ∧
      u 0=0 ∧ (∀ i, m i.rev=m i) ∧ (∀ i, k i.rev=k i) ∧
      (∀ i : Fin n, 2*s ≤ u i.succ-u i.castSucc ∧ u i.succ-u i.castSucc ≤ 200000*B*s) ∧
      spring_chain_contrast m k ≤ 1+2/B^2 := by
  obtain ⟨b,c,g⟩ := CradleSegment.generate pn pb
  obtain ⟨v,z,w,r⟩ := spring_chain_quadratic_segment_spectrum pn pb c g
  obtain ⟨d,f,t⟩ := spring_chain_quadratic_segment_ratios pn pb ps c g
  let u := fun i => s*v i
  let m := fun i : Fin (n+1) => d i.val^2
  let k := fun i : Fin n => (s*CradleSegment.edge b d i.val)^2
  have mm (i) : m i.rev = m i := by
    unfold m;rw [show i.rev.val = n-i.val by simp [Fin.val_rev],f.rev _ (by omega)]
  have km (i) : k i.rev = k i := by
    unfold k;rw [Fin.val_rev,show n-(i.val+1)=n-1-i.val by omega,CradleSegment.rev_edge c g f _ i.isLt]
  have g0 : u 0=0 := by simp [u,z]
  have a (i : Fin n) : 2*s ≤ u i.succ-u i.castSucc ∧ u i.succ-u i.castSucc ≤ 200000*B*s := by
    obtain ⟨l,h⟩ := r i
    unfold u
    rw [←mul_sub,mul_comm 2,mul_comm (200000*B)]
    exact ⟨mul_le_mul_of_nonneg_left l ps.le,mul_le_mul_of_nonneg_left h ps.le⟩
  refine ⟨u,m,k,?_,g0,mm,km,a,t⟩
  have mono : StrictMono u := by
    rw [Fin.strictMono_iff_lt_succ];intro i;linarith [(a i).1]
  have p (i) : 0 ≤ u i := g0 ▸ mono.monotone (Fin.zero_le _)
  have h : StrictMono (fun i => u i^2) := fun i j l => (sq_lt_sq₀ (p i) (p j)).mpr (mono l)
  refine CradleCuts.makeSpectral (by simp [g0]) h.injective ?_ ?_ mm km ?_
  · intro i;exact pow_pos (f.pos _ (by omega)) _
  · intro i
    have y := c.p (2*i.val+1) (by omega) (by omega)
    exact pow_pos (mul_pos ps (mul_pos (f.pos i.val i.isLt.le) y)) _
  intro j
  obtain ⟨u',e⟩ := w j
  exact CradleSegment.convert_mode c f e s
