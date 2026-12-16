import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainQuadraticLowWeightBounds
import AFTD.Kb.Physics.SpringChainQuadraticOffGridResponse
import AFTD.Kb.Physics.CradleQuadraticWavePhase
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.Physics.SpringChainQuadraticLowModeDelocalization
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.Physics.SpringChainContrastLeIff
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# spring_chain_quadratic_band_polynomials

Topic: classical_mechanics   Node: 12dfe0852381

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Use the quadratic profile and component ratio bounds in dimensionless units. Apply CradlePhase.rough to both responses of CradleOff.solve at arbitrary low frequencies, then use the flux recurrence for the final row.

For n≥1, B≥16 let b,d satisfy the quadratic segment chain and profile conditions, with s>0 and snB=1. Given a spectral system for masses dᵢ² and stiffnesses (s edgeᵢ)² on injective grid x with row polynomials pᵢ of degree ≤i, all masses and stiffnesses lie in [H/4,H] for H=d₀². For every y in [0,1] one has |pᵢ(y²)|≤128 at every site and |yFᵢ(y²)|≤128H at every spring, with Fᵢ the mass-weighted prefix.
-/

open Finset CradleSegment CradleOff
set_option maxHeartbeats 2600000
namespace CradleBand
variable {n : ℕ} {B s : ℝ} {b d : ℕ → ℝ}

lemma component (pn : 1 ≤ n) (pb : 16 ≤ B) (c : Chain (2*n) b)
    (g : Flat n B b) (f : Profile n b d) (ps : 0 < s) (ns : s*((n:ℝ)*B)=1)
    (hm : ∀ i : Fin (n+1), 0 < d i.val^2) (hk : ∀ i : Fin n, 0 < (s*CradleSegment.edge b d i.val)^2) :
    (∀ i : Fin (n+1), d 0 ≤ 2*d i.val ∧ d i.val ≤ d 0) ∧
    (∀ i : Fin n, d 0^2/4 ≤ (s*CradleSegment.edge b d i.val)^2 ∧ s*CradleSegment.edge b d i.val ≤ d 0) := by
  have pd := f.pos 0 (by omega)
  have np : 0 < (n:ℝ) := by exact_mod_cast pn
  have lb : 0 < (n:ℝ)*B := by positivity
  have up (i : Fin (n+1)) : d i.val ≤ d 0 := by
    by_cases l : 2*i.val ≤ n
    · exact (left pn c g f _ l).1
    rw [←f.rev i.val (by omega)]
    exact (left pn c g f _ (by omega)).1
  have rat := CradleSegment.ratios pn (by linarith : 2 ≤ B) c g f s ps
  have two : 1+2/B^2 ≤ 2 := by
    have r : 2/B^2 ≤ 1 := by rw [div_le_iff₀ (by positivity : 0 < B^2)]; nlinarith
    linarith
  have cmp := ((spring_chain_contrast_le_iff _ _ hm hk _).mp (rat.trans two)).1
  have dn (i : Fin (n+1)) : d 0^2 ≤ 2*d i.val^2 := cmp 0 _
  refine ⟨fun i => ⟨?_,up i⟩,fun i => ?_⟩
  · apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (f.pos _ (by omega)).le)
    linarith only [dn i,sq_nonneg (d i.val)]
  let j := 2*i.val+1
  have q : b j ≤ (n:ℝ)*B := by
    apply le_of_sq_le_sq _ lb.le
    rw [g j (by unfold j;omega) (by unfold j;omega)]
    rcases le_or_gt j n with l|l
    · have u : (j:ℝ) ≤ n := by exact_mod_cast l
      exact sub_le_self _ (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
    have u : (n:ℝ)+1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt l)
    exact sub_le_self _ (mul_nonneg (by linarith) (by linarith))
  have t := (CradlePoint.flat_bounds pn pb g j (by unfold j;omega) (by unfold j;omega)).1
  have r : 3 ≤ 4*(s*b j)^2 := by
    have z := mul_le_mul_of_nonneg_left t (sq_nonneg s)
    have e : s^2*((n:ℝ)*B)^2=1 := by rw [←mul_pow,ns,one_pow]
    linarith only [z,e]
  rw [CradleSegment.edge,show s*(d i.val*b (2*i.val+1))=d i.val*(s*b j) by unfold j;ring,mul_pow]
  have di := f.pos i.val i.isLt.le
  constructor
  · have l : d 0^2 ≤ 2*d i.val^2 := dn i.castSucc
    linarith only [l,mul_le_mul_of_nonneg_left r (sq_nonneg (d i.val)),sq_nonneg (d i.val)]
  have h : s*b j ≤ 1 := (mul_le_mul_of_nonneg_left q ps.le).trans_eq ns
  exact (mul_le_of_le_one_right di.le h).trans (up i.castSucc)
end CradleBand

theorem spring_chain_quadratic_band_polynomials {n : ℕ} {B s : ℝ} {b d : ℕ → ℝ}
    (pn : 1 ≤ n) (pb : 16 ≤ B) (c : CradleSegment.Chain (2*n) b)
    (g : CradleSegment.Flat n B b) (f : CradleSegment.Profile n b d) (ps : 0 < s)
    (ns : s*((n:ℝ)*B)=1) {x : Fin (n+1) → ℝ} (hx : Function.Injective x)
    (V : CradleCuts.Spectral x (fun i => d i.val^2)
      (fun i => (s*CradleSegment.edge b d i.val)^2))
    {p : Fin (n+1) → Polynomial ℝ}
    (dp : ∀ i, (p i).natDegree ≤ i.val) (vp : ∀ i j, (p i).eval (x j)=V.v i j) :
    (∀ i : Fin (n+1), d 0^2/4 ≤ d i.val^2 ∧ d i.val^2 ≤ d 0^2) ∧
    (∀ i : Fin n, d 0^2/4 ≤ (s*CradleSegment.edge b d i.val)^2 ∧
      (s*CradleSegment.edge b d i.val)^2 ≤ d 0^2) ∧
    ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      (∀ i, |(p i).eval (y^2)| ≤ 128) ∧
      (∀ i, |y*CradleOff.total (fun l => d l.val^2) p i (y^2)| ≤ 128*d 0^2) := by
  have pd := f.pos 0 (by omega)
  have pp (i : Fin n) : 0 < s*CradleSegment.edge b d i.val :=
    mul_pos ps (mul_pos (f.pos _ i.isLt.le) (c.p _ (by omega) (by omega)))
  obtain ⟨mm,kk⟩ := CradleBand.component pn pb c g f ps ns V.hm V.hk
  refine ⟨fun i => ⟨?_,pow_le_pow_left₀ (f.pos _ (by omega)).le (mm i).2 2⟩,
    fun i => ⟨(kk i).1,pow_le_pow_left₀ (pp i).le (kk i).2 2⟩,fun y py sy => ?_⟩
  · linarith only [pow_le_pow_left₀ pd.le (mm i).1 2]
  obtain ⟨p0,fl⟩ := CradleOff.exact_row V hx dp vp
  let r := CradleOff.R d p (1/d 0) y
  let t := CradleOff.T s b d p (1/d 0) y
  have r0 : r ⟨0,pn⟩=1 := by
    unfold r CradleOff.R
    rw [show (⟨0,pn⟩ : Fin n).castSucc=0 by rfl,p0]
    simp [pd.ne']
  have h := CradleOff.solve pn ps c f fl (1/d 0) y
  change b 1*t ⟨0,pn⟩=y/s*r ⟨0,pn⟩ ∧
    (∀ j k : Fin n, j.val+1=k.val → b (2*j.val+2)*r k=b (2*j.val+1)*r j-y/s*t j) ∧
    (∀ j k : Fin n, j.val+1=k.val → b (2*k.val+1)*t k=b (2*j.val+2)*t j+y/s*r k) at h
  rw [r0,mul_one] at h
  have rough := CradlePhase.rough pn pb g r t (div_nonneg py ps.le)
    ((div_le_iff₀ ps).mpr (by rw [mul_comm,ns];exact sy)) r0 h.1 h.2.1 h.2.2
  have uu (i : Fin n) : |(p i.castSucc).eval (y^2)| ≤ 32 := by
    have e : d i.val*(p i.castSucc).eval (y^2) = d 0*r i := by
      unfold r CradleOff.R;field_simp
    have l := congrArg abs e
    have di := f.pos i.val i.isLt.le
    rw [abs_mul,abs_mul,abs_of_pos pd,abs_of_pos di] at l
    have a : d 0 ≤ 2*d i.val := (mm i.castSucc).1
    apply le_of_mul_le_mul_left _ di
    linarith only [l,mul_le_mul_of_nonneg_left (rough i).1 pd.le,a]
  have vv (i : Fin n) : |y*total (fun l => d l.val^2) p i (y^2)| ≤ 16*d 0^2 := by
    have a := pp i
    have e : y*total (fun l => d l.val^2) p i (y^2) = d 0*(s*CradleSegment.edge b d i.val)*t i := by
      have ne := (pos_of_mul_pos_right a ps.le).ne'
      unfold t CradleOff.T;field_simp
    rw [e,abs_mul,abs_of_pos (mul_pos pd a)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (kk i).2 pd.le) (rough i).2
      (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  refine ⟨fun i => ?_, fun i => (vv i).trans (by linarith only [sq_nonneg (d 0)])⟩
  cases i using Fin.cases with
  | zero => rw [p0];norm_num
  | succ i =>
    let k := (s*CradleSegment.edge b d i.val)^2
    have pk : 0 < k := pow_pos (pp i) _
    have h : k*|(p i.castSucc).eval (y^2)-(p i.succ).eval (y^2)| ≤ 16*d 0^2 := by
      rw [←abs_of_pos pk,←abs_mul,show k = (s*CradleSegment.edge b d i.val)^2 from rfl,←fl i (y^2),sq y,mul_assoc,abs_mul,
        abs_of_nonneg py]
      exact (mul_le_of_le_one_left (abs_nonneg _) sy).trans (by simpa only [sq] using vv i)
    have z : |(p i.castSucc).eval (y^2)-(p i.succ).eval (y^2)| ≤ 64 := by
      apply le_of_mul_le_mul_left _ pk
      have l : d 0^2/4 ≤ k := (kk i).1
      linarith only [l,h]
    rw [abs_le] at z ⊢
    constructor <;> linarith only [z.1,z.2,(abs_le.mp (uu i)).1,(abs_le.mp (uu i)).2]
