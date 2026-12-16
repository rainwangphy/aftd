import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainLowBandRounding
import AFTD.Kb.Physics.CradleParityWeightSelection
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.SpringChainMomentStability
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# spring_chain_parity_moment_update

Topic: classical_mechanics   Node: 5710f0ddf554

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Realize the symmetric spectrum on the new grid and apply the exact fixed-parity moment identity with endpoint product normalization. A common dilation leaves the signed weight corrections invariant. Use the same identity for the mixed and squared norms.

Let Y,Z be strictly increasing frequencies starting at zero, with n≥1 and spectral data V at Y². Suppose they agree off S, disjoint from the full parity class P of sign σ with σ²=1. Suppose the parity product weight adjustment on P, computed after common dilation R>0, has magnitude ≤e. For old multiplier c>0 there exist symmetric spectral data W on Z² and multiplier d>0 matching the scaled endpoint products. Through half degree, squared norms with weights d W.p differ from those with c V.p by at most e times the old value. For products of total degree ≤n, the new pairing minus the old equals the old pairing with the parity adjustment inserted.
-/

open Finset Polynomial CradleScale CradleSelect
set_option maxHeartbeats 1900000

theorem spring_chain_parity_moment_update {n : ℕ} (pn : 1 ≤ n)
    {Y Z m : Fin (n+1) → ℝ} {k : Fin n → ℝ}
    {P S : Finset (Fin (n+1))} {σ c R e : ℝ}
    (V : CradleCuts.Spectral (fun j => Y j^2) m k)
    (pc : 0 < c) (pr : 0 < R)
    (y0 : Y 0=0) (z0 : Z 0=0) (my : StrictMono Y) (mz : StrictMono Z)
    (ss : σ^2=1) (fixed : ∀ j, j ∈ P ↔ (-1:ℝ)^j.val=σ)
    (dis : Disjoint P S) (stop : ∀ i ∉ S, Z i=Y i)
    (small : ∀ i, |CradleSelect.adjust P S (fun j => R*Y j) (fun j => R*Z j) i| ≤ e) :
    ∃ (M : Fin (n+1) → ℝ) (K : Fin n → ℝ) (W : CradleCuts.Spectral (fun i => Z i^2) M K)
      (d : ℝ), 0 < d ∧ (∀ i, M i.rev=M i) ∧ (∀ i, K i.rev=K i) ∧
      d*(W.p 0*CradleWave.P (fun j => Z j^2))=c*(V.p 0*CradleWave.P (fun j => Y j^2)) ∧
      (∀ f : Polynomial ℝ, 2*f.natDegree ≤ n →
        |d*CradleScale.E W.p (CradleScale.ev (fun j => Z j^2) f)-
          c*CradleScale.E V.p (CradleScale.ev (fun j => Y j^2) f)| ≤
          e*(c*CradleScale.E V.p (CradleScale.ev (fun j => Y j^2) f))) ∧
      ∀ f g : Polynomial ℝ, f.natDegree+g.natDegree ≤ n →
        CradleScale.proj (fun j => Z j^2) (fun j => d*W.p j) f g -
          CradleScale.proj (fun j => Y j^2) (fun j => c*V.p j) f g =
        ∑ j, (c*V.p j*f.eval (Y j^2)*g.eval (Y j^2))*
          CradleSelect.adjust P S (fun j => R*Y j) (fun j => R*Z j) j := by
  let a := adjust P S (fun j => R*Y j) (fun j => R*Z j)
  have eq : adjust P S Y Z = a := by
    funext j
    unfold a adjust
    split
    · congr 2
      refine prod_congr rfl fun i _ => ?_
      simp only [mul_pow,←mul_sub,abs_mul]
      rw [mul_div_mul_left _ _ (abs_ne_zero.mpr (pow_ne_zero 2 pr.ne'))]
    rfl
  obtain ⟨M,K,⟨W⟩,mm,kk,_⟩ := CradleLowPick.realize z0 mz
  obtain ⟨r,hr,scale,mom⟩ := CradleSelect.scale pn V W y0 z0 my mz ss fixed dis stop
  rw [eq] at mom
  have projDiff (f g : ℝ[X]) (deg : f.natDegree+g.natDegree ≤ n) :
      proj (fun j => Z j^2) (fun j => c*r*W.p j) f g -
          proj (fun j => Y j^2) (fun j => c*V.p j) f g =
        ∑ j, (c*V.p j*f.eval (Y j^2)*g.eval (Y j^2))*a j := by
    have h := mom (f*g) (natDegree_mul_le.trans deg)
    simp only [eval_mul,wf] at h
    have z : proj (fun j => Z j^2) (fun j => c*r*W.p j) f g =
        c*(∑ j, V.p j*(1+a j)*(f.eval (Y j^2)*g.eval (Y j^2))) := by
      rw [h]
      simp only [proj,mul_sum,mul_assoc]
    rw [z,proj,mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  refine ⟨M,K,W,c*r,mul_pos pc hr,mm,kk,by rw [mul_assoc,scale],?_,projDiff⟩
  intro f hf
  have h := projDiff f f (by omega)
  have id : c*r*E W.p (ev (fun j => Z j^2) f)-c*E V.p (ev (fun j => Y j^2) f) =
      ∑ j, (c*V.p j*f.eval (Y j^2)^2)*a j := by
    simpa only [E,ev,proj,pow_two,mul_assoc,mul_sum] using h
  rw [id,E,mul_sum,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  unfold ev
  have q := V.pp j
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ c*V.p j*f.eval (Y j^2)^2)]
  exact (mul_le_mul_of_nonneg_left (small j) (by positivity : 0 ≤ c*V.p j*f.eval (Y j^2)^2)).trans_eq
    (by ring)
