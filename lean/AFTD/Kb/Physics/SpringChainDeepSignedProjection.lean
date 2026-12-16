import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainShiftedTrialEnergy
import AFTD.Kb.Physics.SpringChainQuadraticLowWeightBounds
import AFTD.Kb.Physics.SpringChainReflectedTrialDoubling
import AFTD.Kb.Physics.SpringChainReflectedDisplacement
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# spring_chain_deep_signed_projection

Topic: classical_mechanics   Node: 2f6af875bd39

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Reflect the old displacement pair on the new spectral system. Only changed labels survive. The off-grid estimate and signed reflection give a residual of size ≤2·10¹²e. Multiply by the bound on D and count at most 10²⁰nt labels.

For a quadratic chain with B≥16, n≥1, u increasing from zero, write X=u/(nB), and p for polynomial rows on X² with their degree bounds. Let W be a second spectral system on Y² with Y increasing from zero, z>0 and z W.p≤16 V.p. Fix t>0 and e≥0. At every changed label assume X,Y≤1, |Y−X|≤100e/n and j≤10²⁰nt. For 1≤i≤n/2 and D of degree below i satisfying (t+y)|D(y²)|≤512d₀² for y in [0,1], the absolute pairing of pᵢ and D on Y² with weights z W.p is ≤10⁴⁰e.
-/

open Finset Polynomial CradleScale
set_option maxHeartbeats 2400000
namespace CradleInner
lemma count {n : ℕ} {J : ℝ} (pj : 0 ≤ J) (I : Finset (Fin (n+1)))
    (u : ∀ j ∈ I, 0 < j.val ∧ (j.val:ℝ) ≤ J) : (I.card:ℝ) ≤ J := by
  have s : I.image Fin.val ⊆ Icc 1 ⌊J⌋₊ := fun j hj => by
    obtain ⟨l,h,rfl⟩ := mem_image.mp hj
    exact mem_Icc.mpr ⟨(u l h).1,Nat.le_floor (u l h).2⟩
  have z : I.card ≤ ⌊J⌋₊ := by
    have h := card_le_card s
    rwa [card_image_of_injective _ Fin.val_injective,Nat.card_Icc,Nat.add_sub_cancel] at h
  exact (Nat.cast_le.mpr z).trans (Nat.floor_le pj)

lemma entry {n H t w d r e : ℝ} (pn : 0 < n) (ph : 0 < H)
    (pw : 0 ≤ w) (sw : n*(H*w) ≤ 1024) (pt : 0 < t)
    (sd : t*|d| ≤ 512*H) (pe : 0 ≤ e) (sr : |r| ≤ 2*10^12*e) :
    |w*r*d| ≤ 10^20*e/(n*t) := by
  rw [le_div_iff₀ (by positivity),abs_mul,abs_mul,abs_of_nonneg pw]
  calc
    _ = (n*w)*(t*|d|)*|r| := by ring
    _ ≤ (n*w)*(512*H)*(2*10^12*e) := mul_le_mul
      (mul_le_mul_of_nonneg_left sd (by positivity)) sr (abs_nonneg _) (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right sw pe,pe]
end CradleInner

theorem spring_chain_deep_signed_projection {n : ℕ} {B : ℝ} {b d : ℕ → ℝ}
    (pn : 1 ≤ n) (pb : 16 ≤ B) (c : CradleSegment.Chain (2*n) b)
    (g : CradleSegment.Flat n B b) (f : CradleSegment.Profile n b d)
    {u Y m : Fin (n+1) → ℝ} {k : Fin n → ℝ}
    (mono : StrictMono u) (u0 : u 0=0) (my : StrictMono Y) (y0 : Y 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2))
    (W : CradleCuts.Spectral (fun j => Y j^2) m k)
    (i : Fin (n+1)) (pi : 1 ≤ i.val) (si : 2*i.val ≤ n)
    {p : Fin (n+1) → Polynomial ℝ} (dp : ∀ i, (p i).natDegree ≤ i.val)
    {D : Polynomial ℝ} (dd : D.natDegree < i.val) {t z e : ℝ}
    (pt : 0 < t) (pe : 0 ≤ e) (pz : 0 < z)
    (sz : ∀ j, z*W.p j ≤ 16*V.p j)
    (sd : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → (t+y)*|D.eval (y^2)| ≤ 512*d 0^2) :
    let X := fun j => u j/((n:ℝ)*B)
    (∀ h j, (p h).eval (X j^2)=V.v h j) →
    (∀ j, Y j ≠ X j → X j ≤ 1 ∧ Y j ≤ 1 ∧ |Y j-X j| ≤ 100*e/n ∧
      (j.val:ℝ) ≤ 10^20*n*t) →
    |CradleScale.proj (fun j => Y j^2) (fun j => z*W.p j) (p i) D| ≤ 10^40*e := by
  intro X vp shift
  have np : 0 < (n:ℝ) := by exact_mod_cast pn
  have ph : 0 < d 0^2 := pow_pos (f.pos 0 (by omega)) _
  have py (j) : 0 ≤ Y j := by simpa [y0] using my.monotone (Fin.zero_le j)
  have pu (j) : 0 ≤ u j := by simpa [u0] using mono.monotone (Fin.zero_le j)
  have hx : StrictMono (fun j => u j^2) := fun i j h => (sq_lt_sq₀ (pu i) (pu j)).mpr (mono h)
  have hy : StrictMono (fun j => Y j^2) := fun i j h => (sq_lt_sq₀ (py i) (py j)).mpr (my h)
  have rev := spring_chain_reflected_displacement V hx
    (fun a => by rw [Fin.val_rev,show n+1-(a.val+1)=n-a.val by omega,f.rev a.val (by omega)])
    (fun a => by rw [Fin.val_rev,show n-(a.val+1)=n-1-a.val by omega,CradleSegment.rev_edge c g f a.val a.isLt]) i.rev
  simp only [Fin.rev_rev] at rev
  let P := fun a j => (p a).eval (Y j^2)
  let r := fun j => P i j-(-1:ℝ)^j.val*P i.rev j
  let I := univ.filter (fun j => Y j ≠ X j)
  have cnt : (I.card:ℝ) ≤ 10^20*n*t := by
    apply CradleInner.count (by positivity)
    intro j hj
    have ne := (mem_filter.mp hj).2
    exact ⟨Fin.pos_of_ne_zero (fun h => ne (by simp [h,X,y0,u0])),(shift _ ne).2.2.2⟩
  have de : (p i.rev).natDegree+i.val ≤ n := by
    have h := dp i.rev
    rw [Fin.val_rev] at h
    omega
  have id : proj (fun j => Y j^2) (fun j => z*W.p j) (p i) D =
      ∑ j ∈ I, z*W.p j*r j*D.eval (Y j^2) := by
    calc
      _ = z*proj (fun j => Y j^2) W.p (p i) D := by simp only [proj,mul_sum,mul_assoc]
      _ = ∑ j, z*W.p j*r j*D.eval (Y j^2) := by
        rw [CradleMirror.reflect W hy de D (.inr dd),mul_sum]
        exact sum_congr rfl fun j _ => by simp only [P,r,mul_assoc]
      _ = _ := by
        symm
        apply sum_subset (subset_univ _)
        intro j _ hj
        have eq : Y j=X j := by simpa [I] using hj
        simp only [r,P,eq,vp,rev j,sub_self,mul_zero,zero_mul]
  rw [id]
  calc
    _ ≤ ∑ j ∈ I, |z*W.p j*r j*D.eval (Y j^2)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ I, 10^20*e/((n:ℝ)*t) := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨lx,ly,mv,_⟩ := shift j (mem_filter.mp hj).2
      have low := spring_chain_quadratic_low_weight_bounds pn pb c g f mono u0 V j
        ((div_le_one (by positivity : 0 < (n:ℝ)*B)).mp lx)
      have wz : (n:ℝ)*(d 0^2*(z*W.p j)) ≤ 1024 := by
        linarith only [low.2,mul_le_mul_of_nonneg_left (sz j) (mul_pos np ph).le]
      have cd : t*|D.eval (Y j^2)| ≤ 512*d 0^2 := (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (py j)) (abs_nonneg _)).trans (sd _ (py j) ly)
      apply CradleInner.entry np ph (mul_pos pz (W.pp _)).le wz pt cd pe
      have off := CradleE.off pn pb c g f mono u0 V p dp Y y0 pe vp j lx (py j) ly mv
        (by linarith only [low.1])
      have h := off i (by omega)
      have q := off i.rev (by rw [Fin.val_rev];omega)
      have s := abs_sub (P i j - V.v i j) ((-1:ℝ)^j.val*(P i.rev j - V.v i.rev j))
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at s
      rw [show r j = P i j - V.v i j - (-1:ℝ)^j.val*(P i.rev j - V.v i.rev j) by
        unfold r;rw [rev j];ring]
      unfold P at *
      linarith only [s,h,q]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,←mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right cnt pe]
