import AFTD.Prelude
import AFTD.Kb.Physics.CradleQuadraticWavePhase
import AFTD.Kb.Physics.SpringChainQuadraticOffGridResponse
import AFTD.Kb.Physics.SpringChainQuadraticLowModeDelocalization
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.Physics.SpringChainContrastLeIff
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique

/-!
# spring_chain_quadratic_low_weight_bounds

Topic: classical_mechanics   Node: f10faaabc08c

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Apply CradlePhase.rough to the displacement and flux normalized by d₀. The complete column identity gives a lower weight bound, including the last row by endpoint symmetry. For the reverse inequality use the first row of low-mode delocalization and the mass ratio for the zero mode.

For a quadratic chain with n≥1 and B≥16, positive profile d, frequencies u increasing from zero and spectral system V, one has 1/1000 ≤ n d₀² V.pⱼ ≤ 64 at every frequency uⱼ≤nB, including zero.
-/

open Finset
open CradleSegment CradleOff
set_option maxHeartbeats 1800000

theorem spring_chain_quadratic_low_weight_bounds {n : ℕ} {B : ℝ} {b d : ℕ → ℝ}
    (pn : 1 ≤ n) (pb : 16 ≤ B) (c : CradleSegment.Chain (2*n) b)
    (g : CradleSegment.Flat n B b) (f : CradleSegment.Profile n b d)
    {u : Fin (n+1) → ℝ} (mono : StrictMono u) (u0 : u 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2))
    (j : Fin (n+1)) (low : u j ≤ (n:ℝ)*B) :
    1/1000 ≤ (n:ℝ)*(d 0^2*V.p j) ∧ (n:ℝ)*(d 0^2*V.p j) ≤ 64 := by
  have pu (i) : 0 ≤ u i := by simpa [u0] using mono.monotone (Fin.zero_le i)
  have hx : StrictMono (fun i => u i^2) :=
    fun i l h => (sq_lt_sq₀ (pu i) (pu l)).mpr (mono h)
  have hp := V.pp j
  have pd := f.pos 0 (by omega)
  have np : (1:ℝ) ≤ n := by exact_mod_cast pn
  have norm := V.complete j j
  rw [if_pos rfl] at norm
  have dz : d n=d 0 := by simpa using f.rev 0 (by omega)
  constructor
  · obtain ⟨p,dp,vp⟩ := CradleScale.rows V
    obtain ⟨p0,fl⟩ := CradleOff.exact_row V hx.injective dp vp
    let r := CradleOff.R d p (1/d 0) (u j)
    let t := CradleOff.T 1 b d p (1/d 0) (u j)
    have r0 : r ⟨0,pn⟩=1 := by
      unfold r CradleOff.R
      rw [show (⟨0,pn⟩ : Fin n).castSucc=0 by rfl,p0]
      simp [pd.ne']
    have h := CradleOff.solve pn (by norm_num : (0:ℝ)<1) c f (p:=p)
      (fun i z => by rw [one_mul]; exact fl i z) (1/d 0) (u j)
    change b 1*t ⟨0,pn⟩=u j/1*r ⟨0,pn⟩ ∧
      (∀ i l : Fin n, i.val+1=l.val → b (2*i.val+2)*r l=b (2*i.val+1)*r i-u j/1*t i) ∧
      (∀ i l : Fin n, i.val+1=l.val → b (2*l.val+1)*t l=b (2*i.val+2)*t i+u j/1*r l) at h
    simp only [div_one,r0,mul_one] at h
    have each (i : Fin (n+1)) :
        V.v i j*d i.val^2*V.v i j ≤ 256*d 0^2 := by
      refine Fin.lastCases ?_ (fun l => ?_) i
      · have sq : V.v (Fin.last n) j ^2 = 1 := by rw [←sq_abs,V.last,one_pow]
        rw [Fin.val_last,dz]
        nlinarith only [congrArg (fun x => x*d 0^2) sq,sq_nonneg (d 0)]
      have z := (CradlePhase.rough pn pb g r t (pu j) low r0 h.1 h.2.1 h.2.2 l).1
      have s := pow_le_pow_left₀ (abs_nonneg _) z 2
      unfold r CradleOff.R at s
      rw [sq_abs,vp,mul_pow,mul_pow,div_pow,one_pow,div_mul_eq_mul_div,
        div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at s
      rw [Fin.val_castSucc]
      linarith only [s]
    have tot := sum_le_sum (s:=univ) (fun i _ => each i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at tot
    have bound := mul_le_mul_of_nonneg_right tot hp.le
    rw [norm] at bound
    linarith only [bound,mul_le_mul_of_nonneg_right np (show 0 ≤ d 0^2*V.p j by positivity)]
  by_cases jz : j=0
  · subst j
    have sq (i : Fin (n+1)) : d 0^2 ≤ 2*d i.val^2 := by
      have ratio := CradleSegment.ratios pn (by linarith : 2 ≤ B) c g f 1 one_pos
      simp only [one_mul] at ratio
      have cmp := ((spring_chain_contrast_le_iff _ _ V.hm V.hk _).mp ratio).1
      apply (cmp 0 i).trans
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have h : 2/B^2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
      linarith
    have z := sum_le_sum (s:=univ) (fun i _ => sq i)
    simp only [V.dc,one_mul,mul_one] at norm
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
      ←mul_sum] at z
    linarith only [norm,mul_le_mul_of_nonneg_right z hp.le,mul_nonneg (sq_nonneg (d 0)) hp.le]
  have pos : 0 < u j := by simpa only [u0] using mono (Fin.pos_of_ne_zero jz)
  have aux := spring_chain_quadratic_low_mode_delocalization pn pb one_pos c g f
    (x:=fun l => u l^2)
  rw [show (fun i : Fin n => (1*edge b d i.val)^2) = (fun i => edge b d i.val^2) by funext h;simp] at aux
  have h := aux V j (pow_pos pos 2) (by rw [mul_one]; exact pow_le_pow_left₀ (pu _) low 2)
  simpa [V.init,mul_comm,mul_assoc,mul_left_comm] using h.1 0
