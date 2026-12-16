import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainDilatedSpectralData
import AFTD.Kb.Physics.SpringChainTwoParityIntervalNorm
import AFTD.Kb.Physics.SpringChainShiftedWeightBounds
import AFTD.Kb.Physics.SpringChainLowBandRounding
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_repaired_weight_comparison

Topic: classical_mechanics   Node: 41c7b3c9ffd7

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Dilate both spectral systems into target units. Apply the two parity norm comparison there and use the half degree bound to compare the individual weights at unchanged and low shifted nodes.

For n≥1, B≥16, s≥10¹⁰, take a quadratic chain with physical frequencies u increasing from zero with spacing at least one per index. Let W be a symmetric system with dimensionless frequencies Y increasing from zero. Assume either nB Yⱼ=uⱼ or uⱼ≤nB and Yⱼ≤1 at each label. The shifts nsB Yⱼ−suⱼ have magnitude ≤4 and on either parity in each interval of length L have sum bounded by 10⁵√L in absolute value. A single positive rescaling puts each weight of W between 1/16 and 16 times the corresponding weight of the quadratic chain.
-/

open Finset
set_option maxHeartbeats 2400000
namespace CradleDouble
lemma join {n : ℕ} (pn : 1 ≤ n) {u v m M : Fin (n+1) → ℝ} {k K : Fin n → ℝ}
    (V : CradleCuts.Spectral (fun j => u j^2) m k)
    (W : CradleCuts.Spectral (fun j => v j^2) M K)
    (u0 : u 0=0) (v0 : v 0=0) (mv : StrictMono v)
    (sep : ∀ i j : Fin (n+1), i ≤ j → 10^10*((j.val:ℝ)-i.val) ≤ u j-u i)
    (short : ∀ j, |v j-u j| ≤ 4)
    (cost : ∀ σ : ℝ, σ^2=1 → ∀ i j : Fin (n+1), i ≤ j →
      |∑ l ∈ Finset.Icc i j, (if (-1:ℝ)^l.val=σ then v l-u l else 0)| ≤
        10^5*Real.sqrt ((j.val:ℝ)+1-i.val)) :
    ∃ z : ℝ, 0 < z ∧ ∀ p : Polynomial ℝ, 2*p.natDegree ≤ n →
      (∑ j, V.p j*(p.eval (u j^2))^2) ≤ 2*z*(∑ j, W.p j*(p.eval (v j^2))^2) ∧
      z*(∑ j, W.p j*(p.eval (v j^2))^2) ≤ 2*(∑ j, V.p j*(p.eval (u j^2))^2) := by
  obtain ⟨z,pz,hz⟩ := spring_chain_two_parity_interval_norm pn V W u0 v0 mv
    (by norm_num : (1:ℝ) ≤ 10^5) (by norm_num : (12800:ℝ)*10^5 ≤ 10^10) sep short cost
  refine ⟨z,pz,?_⟩
  intro p dp
  have h := hz p dp
  dsimp only at h
  obtain ⟨l,r⟩ := abs_le.mp h
  constructor <;> linarith only [l,r]
end CradleDouble

theorem spring_chain_repaired_weight_comparison {n : ℕ} {B s : ℝ} {b d : ℕ → ℝ}
    (pn : 1 ≤ n) (pb : 16 ≤ B) (ps : 10^10 ≤ s)
    (c : CradleSegment.Chain (2*n) b) (g : CradleSegment.Flat n B b)
    (f : CradleSegment.Profile n b d)
    {u Y M : Fin (n+1) → ℝ} {K : Fin n → ℝ}
    (mu : StrictMono u) (u0 : u 0=0) (my : StrictMono Y) (y0 : Y 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2))
    (W : CradleCuts.Spectral (fun j => Y j^2) M K)
    (hm : ∀ a, M a.rev=M a) (hk : ∀ a, K a.rev=K a)
    (sep : ∀ i j : Fin (n+1), i ≤ j → (j.val:ℝ)-i.val ≤ u j-u i)
    (band : ∀ j, (n:ℝ)*B*Y j = u j ∨ (u j ≤ (n:ℝ)*B ∧ Y j ≤ 1)) :
    let v := fun j => ((n:ℝ)*s*B)*Y j
    (∀ j, |v j-s*u j| ≤ 4) →
    (∀ σ : ℝ, σ^2=1 → ∀ i j : Fin (n+1), i ≤ j →
      |∑ l ∈ Finset.Icc i j, (if (-1:ℝ)^l.val=σ then v l-s*u l else 0)| ≤
        10^5*Real.sqrt ((j.val:ℝ)+1-i.val)) →
    ∃ z : ℝ, 0 < z ∧ ∀ j, V.p j/16 ≤ z*W.p j ∧ z*W.p j ≤ 16*V.p j := by
  intro v short cost
  have np : 0 < (n:ℝ) := by exact_mod_cast pn
  have sp : 0 < s := by linarith
  let L := (n:ℝ)*s*B
  have lp : 0 < L := by unfold L; positivity
  have re : (fun i : Fin n => s^2*(CradleSegment.edge b d i.val)^2) =
      (fun i => (s*CradleSegment.edge b d i.val)^2) := by funext i;rw [mul_pow]
  have vv : ∃ V' : CradleCuts.Spectral (fun i => (s*u i)^2) (fun i => d i.val^2)
      (fun i => (s*CradleSegment.edge b d i.val)^2), V'.p=V.p := by
    rw [←re]
    obtain ⟨V',ev,_⟩ := spring_chain_dilated_spectral_data V s sp
    exact ⟨V',ev⟩
  obtain ⟨V',ev⟩ := vv
  obtain ⟨W',ew,_⟩ := spring_chain_dilated_spectral_data W L lp
  let x := fun i => s*u i
  have x0 : x 0=0 := by simp [x,u0]
  have v0 : v 0=0 := by simp [v,y0]
  have mx : StrictMono x := fun _ _ h => mul_lt_mul_of_pos_left (mu h) sp
  have mv : StrictMono v := fun _ _ h => mul_lt_mul_of_pos_left (my h) lp
  have space (i j : Fin (n+1)) (h : i ≤ j) :
      10^10*((j.val:ℝ)-i.val) ≤ x j-x i := by
    unfold x
    rw [←mul_sub]
    exact mul_le_mul ps (sep i j h) (sub_nonneg.mpr (by exact_mod_cast (show i.val ≤ j.val from h))) sp.le
  obtain ⟨z,pz,mom⟩ := CradleDouble.join pn V' W' x0 v0 mv space short cost
  refine ⟨z,pz,?_⟩
  intro j
  have h := spring_chain_shifted_weight_bounds pn pb sp c g f
    (CradleLowPick.square x0 mx) (CradleLowPick.square v0 mv) V' W' hm
    (fun a => by rw [hk]) pz mom j
  rw [←ev,←ew]
  apply h
  have xp : 0 ≤ x j := by simpa [x0] using mx.monotone (Fin.zero_le j)
  have vp : 0 ≤ v j := by simpa [v0] using mv.monotone (Fin.zero_le j)
  by_cases jz : j=0
  · left; subst j; rw [x0,v0]
  rcases band j with eq|⟨lo,hi⟩
  · left
    have e : v j=x j := by unfold v x; rw [←eq];ring
    rw [e]
  right
  have xp' : 0 < x j := by simpa only [x0] using mx (Fin.pos_of_ne_zero jz)
  have bound : x j ≤ L := by unfold x L; linarith only [mul_le_mul_of_nonneg_left lo sp.le]
  refine ⟨pow_pos xp' _,pow_le_pow_left₀ xp bound _,sq_nonneg _,
    pow_le_pow_left₀ vp (mul_le_of_le_one_right lp.le hi) _,?_⟩
  rw [Real.sqrt_sq vp,Real.sqrt_sq xp]
  exact (short j).trans (by nlinarith only [mul_le_mul ps pb (by norm_num) sp.le])
