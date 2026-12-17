import AFTD.Prelude
import AFTD.Kb.Physics.CradleThreeGapCarrierSelection
import AFTD.Kb.Physics.SpringChainTightReflectedPhase
import AFTD.Kb.Physics.CradleTightPhasePolynomial
import AFTD.Kb.Physics.CradlePlateauCutoff
import AFTD.Kb.Physics.SpringChainQuadraticCarrierSystem
import AFTD.Kb.Physics.CradleArcsineSlopeControl
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.CradleThreeGapCarrierGrid
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.CradleTightArcsineSlopes
import AFTD.Kb.Tcs.G

/-!
# spring_chain_tight_carrier_system

Topic: classical_mechanics   Node: eae2c609b7d4

Provenance: helper lemma. OP-3551, uniform component contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Cap three and the central quadratic segment.

For the tight quadratic profile with n≥10²¹ construct a common dyadic cutoff schedule of total 2⁻ᵏ cost at most 10⁷ and a plateau function for each active scale. For each nonzero harmonic through M choose direct degree i or complementary degree n−i for the shifted phase, using the upper parity lift or its predecessor and the threshold rule to within M⁻⁴. Either the reflected phase matches the complementary prefix within M⁻⁴⁰+640000x on [0,MX], or there is a polynomial of that degree bound with two prescribed negative zeros, the stated cutoff approximation and tail bounds on |x|≤800 in terms of the input row errors and sizes.
-/

open Finset
set_option maxHeartbeats 5300000
set_option maxRecDepth 4500
namespace CradleTightSystem
open Real CradleSlope

lemma modulus {n : ℕ} (a : ℕ → ℝ) (ha : ∀ j < n, 1/400 ≤ a j ∧ a j ≤ 1)
    (i : ℕ) (hi : i ≤ n) (β l : ℝ) (z : ℝ) (pz : 0 ≤ z) (sz : z ≤ 1/2) :
    let S := slope a n 0
    let g := fun x => slope a i x+β-l*slope a n x
    HasDerivAt (fun x => wave a i x+β*x-l*wave a n x) (g z) z ∧
      ∀ y : ℝ, 0 ≤ y → y ≤ 1/2 → |g z-g y| ≤ 4*S*(1+|l|)*|z^2-y^2| := by
  intro S g
  have e (j) (hj : j ≤ n) := ((cradle_tight_arcsine_slopes a ha j hj).2.2 z pz sz)
  have di : HasDerivAt (wave a i) (slope a i z) z := (e i hi).1
  have dn : HasDerivAt (wave a n) (slope a n z) z := (e n le_rfl).1
  constructor
  · have h := (di.add ((hasDerivAt_id' z).const_mul β)).sub (dn.const_mul l)
    rw [mul_one] at h
    exact h
  intro y py sy
  have si : slope a i 0 ≤ S := by
    unfold S
    rw [zero,zero]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hi) fun j hj _ =>
      by linarith [(ha j (mem_range.mp hj)).1]
  have h (j) (hj : j ≤ n) : |slope a j z-slope a j y| ≤ slope a j 0*(4*|z^2-y^2|) :=
    (e j hj).2.2.2 y py sy
  rw [show g z-g y=(slope a i z-slope a i y)-l*(slope a n z-slope a n y) by unfold g;ring]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  unfold S
  linarith only [h i hi,mul_le_mul_of_nonneg_left (h n le_rfl) (abs_nonneg l),
    mul_le_mul_of_nonneg_right si (abs_nonneg (z^2-y^2))]

lemma cost {X S K U l h : ℝ} (ps : 0 < S) (lk : 1 ≤ |K|) (d : |K-l| ≤ 1)
    (sh : h ≤ 200*S) (hu : S*(|K| *X^2) ≤ U) :
    (4*S*(1+|l|)+8*h)*X^2 ≤ 10000*U := by
  have hl : |l| ≤ |K-l|+|K| := by simpa [abs_sub_comm l K] using abs_sub_le l K 0
  have h' : 4*S*(1+|l|)+8*h ≤ 10000*S*|K| := by
    linarith only [sh,mul_le_mul_of_nonneg_left (show 1+|l| ≤ |K|+2 by linarith) ps.le,
      mul_le_mul_of_nonneg_left lk ps.le,ps]
  linarith only [hu,mul_le_mul_of_nonneg_right h' (sq_nonneg X)]

end CradleTightSystem

theorem spring_chain_tight_carrier_system {n : ℕ} {B : ℝ} {b : ℕ → ℝ}
    (pn : 10^21 ≤ n) (pb : 20001/20000 ≤ B) (sb : B ≤ 20003/20000) (c : CradleSegment.Chain (2*n) b)
    (g : CradleSegment.Flat n B b) (i : ℕ) (pi : 1 ≤ i) (si : 2*i ≤ n)
    (L : ℕ) :
    let a := fun j => (n:ℝ)/100/(2*b (2*j+1))
    let P := fun (h : ℕ) (x : ℝ) => ∑ j ∈ Finset.range h, 2*Real.arcsin (a j*x)
    let D := fun h => ∑ j ∈ Finset.range h, 2*a j
    let S := D n
    let A := 1+(Real.sqrt 2-1)/8
    32*2^L ≤ S^2 →
    ∃ k : ℕ → ℕ, (∑ l ∈ Finset.range (L+1), (1:ℝ)/2^(k l)) ≤ 10^7 ∧
      ∀ l ≤ L, 1024*k l ≤ l ∧ 1024*k l ≤ L-l ∧
      ∀ J : ℝ, 0 < J → J^2=2^l → 0 < k l →
        let M := (2:ℝ)^(4*k l)
        let X := J/S
        1024 ≤ M ∧ M*X ≤ 1/2 ∧ ∃ χ : ℝ → ℝ,
        (∀ y, χ y ≠ 0 → 2*(X/M) ≤ y ∧ y ≤ (M*X)/2) ∧
        (∀ y, |χ y| ≤ 1) ∧ (∀ y, 4*(X/M) ≤ y → y ≤ (M*X)/4 → χ y=1) ∧
        ∀ E u : ℝ, 0 ≤ E → X^2 ≤ u →
        ∀ R T : ℕ → Polynomial ℝ,
        (∀ h < n, (R h).natDegree ≤ 2*h+1 ∧ (T h).natDegree ≤ 2*h+1) →
        (∀ h < n, ∀ x : ℝ, |x| ∈ Set.Icc (X/M) (M*X) →
          |(R h).eval x-Real.cos (P h x)| + |(T h).eval x-Real.sin (P h x)| ≤ E) →
        ∀ m : ℤ, m ≠ 0 → |m| ≤ (2:ℤ)^(4*k l) →
          ∃ (r : ℕ) (z : ℤ),
            let V := fun x => P i x+(m:ℝ)*A*S*x-(z:ℝ)*P n x
            let H := if r=0 then i else n-i
            (r=0 ∨ r=1) ∧ Even (m-z+(r:ℤ)) ∧ 1+|(z:ℝ)| ≤ 6*M ∧
            z=CradleSmallTurn.k m-(r:ℤ) ∧
            (if r=0 then CradleSmallTurn.h m-2*(D i/S) else 2*(D i/S)-CradleSmallTurn.h m) ≤ 1/M^4 ∧
            |D i/S+(m:ℝ)*A-z| ≤ 1 ∧
            ((r=1 ∧ ∀ x : ℝ, 0 ≤ x → x ≤ M*X → |V x-P (n-i) x| ≤ 1/M^40+640000*x) ∨
            ∃ (p : Polynomial ℝ) (N : ℕ) (w : ℤ → ℕ),
              p.natDegree ≤ H ∧ p.eval (-u)=0 ∧ p.eval (-(2*u))=0 ∧
              (∀ j, w j < H) ∧ M^56 ≤ N*X ∧
              ∀ x : ℝ, |x| ≤ 800 → ∀ C : ℝ, 1 ≤ C →
              (∀ y : ℝ, |y|=|x| → ∀ j ∈ Finset.Icc (-(N:ℤ)) (N:ℤ),
                |(R (w j)).eval y|+|(T (w j)).eval y| ≤ C) →
              |p.eval (x^2)-χ |x| *Real.cos (V |x|)| ≤ 4*E+130000000*C/M^12 ∧
              ∀ d : ℝ, 0 < d → (∀ y : ℝ, |(|x|)-(|y|)| ≤ 800*d → χ |y|=0) →
                |p.eval (x^2)| ≤ 192*C/((N:ℝ)*d)^2) := by
  intro a P D S A top
  have hi : i ≤ n := by omega
  let F := CradleSlope.slope a
  have d0 (j) : F j 0=D j := CradleSlope.zero a j
  obtain ⟨ha,mirror⟩ := spring_chain_tight_reflected_phase pn pb sb c g
  have dn : (n:ℝ)/200 ≤ S := ((cradle_tight_arcsine_slopes a ha n le_rfl).1).trans (d0 n).le
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have ps : 0 < S := lt_of_lt_of_le (by positivity) dn
  let j := CradleSmallTurn.k
  obtain ⟨k,hk,sel⟩ := cradle_three_gap_carrier_selection (by omega) a ha i hi L top
  refine ⟨k,hk,?_⟩
  intro l hl
  obtain ⟨l1,l2,active⟩ := sel l hl
  refine ⟨l1,l2,?_⟩
  intro J pj ej pk M X
  have pm : 16 ≤ M := by
    exact (show (16:ℝ) ≤ 2^4 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have mp : 0 < M := by linarith
  have px : 0 < X := div_pos pj ps
  obtain ⟨bigM,hx,act⟩ := active J pj ej pk
  have sx : M*X ≤ 1/2 := by
    change M*(J/F n 0) ≤ _ at hx
    rw [d0] at hx
    exact hx
  obtain ⟨χ,band,sc,lc,one⟩ := cradle_plateau_cutoff pm px
  refine ⟨bigM,sx,χ,band,sc,one,?_⟩
  intro E u pe lu R T deg wave m mz sm
  have lm : 1 ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs mz
  have sm' : |(m:ℝ)| ≤ M := by unfold M;exact_mod_cast sm
  let K := (j m:ℝ)
  let w := |2*D i/S+((m:ℝ)*A-K)|+|K| *X^2
  let U := S*w
  let V := fun (z : ℤ) (x : ℝ) => P i x+(m:ℝ)*A*S*x-(z:ℝ)*P n x
  let G := fun (z : ℤ) (x : ℝ) => F i x+(m:ℝ)*A*S-(z:ℝ)*F n x
  let κ := D i/S+(m:ℝ)*A-K
  obtain ⟨par,sp,lp,choice⟩ := act m mz sm
  change
    (2*F i 0/F n 0-(K-m*A) ≤ 1/M^4 ∧ |F i 0/F n 0+(m:ℝ)*A-K+1| ≤ 1 ∧ ∀ x : ℝ, 0 ≤ x → x ≤ M*(J/F n 0) →
      |P i x+(m:ℝ)*A*F n 0*x-K*P n x+P i x| ≤ 1/M^40) ∨
    (10^6*M^64 ≤ J*(|2*F i 0/F n 0+((m:ℝ)*A-K)|+|K| *(J/F n 0)^2) ∧
      ((K-m*A-2*F i 0/F n 0 ≤ 1/M^4 ∧ |F i 0/F n 0+(m:ℝ)*A-K| ≤ 1 ∧ ∀ x : ℝ, J/F n 0/M ≤ x → x ≤ M*(J/F n 0) →
        |F i x+(m:ℝ)*A*F n 0-K*F n x|+F n 0*(|2*F i 0/F n 0+((m:ℝ)*A-K)|+
          |K| *(J/F n 0)^2)/(64*M^4) ≤ F i x) ∨
       (2*F i 0/F n 0-(K-m*A) ≤ 1/M^4 ∧ |F i 0/F n 0+(m:ℝ)*A-K+1| ≤ 1 ∧ ∀ x : ℝ, J/F n 0/M ≤ x → x ≤ M*(J/F n 0) →
        |F i x+(m:ℝ)*A*F n 0-K*F n x+F n x|+F n 0*(|2*F i 0/F n 0+((m:ℝ)*A-K)|+
          |K| *(J/F n 0)^2)/(64*M^4) ≤ F n x-F i x))) at choice
  rw [d0,d0] at choice
  change (2*D i/S-(K-m*A) ≤ 1/M^4 ∧ |κ+1| ≤ 1 ∧ ∀ x : ℝ, 0 ≤ x → x ≤ M*X → |V (j m) x+P i x| ≤ 1/M^40) ∨
    (10^6*M^64 ≤ J*w ∧ ((K-m*A-2*D i/S ≤ 1/M^4 ∧ |κ| ≤ 1 ∧ ∀ x : ℝ, X/M ≤ x → x ≤ M*X →
      |G (j m) x|+U/(64*M^4) ≤ F i x) ∨
     (2*D i/S-(K-m*A) ≤ 1/M^4 ∧ |κ+1| ≤ 1 ∧ ∀ x : ℝ, X/M ≤ x → x ≤ M*X →
      |G (j m) x+F n x|+U/(64*M^4) ≤ F n x-F i x))) at choice
  change 1 ≤ |K| at lp
  change |K| ≤ 4*M at sp
  change Even (j m-m) at par
  have freq {l : ℝ} (d : |K-l| ≤ 1) (_ : |D i/S+(m:ℝ)*A-l| ≤ 1) :
      1 ≤ |K| ∧ 1+|l| ≤ 6*M := by
    have u := abs_sub_abs_le_abs_sub l K
    rw [abs_sub_comm] at u
    exact ⟨lp,by linarith only [u,d,sp,pm]⟩
  have delta : |K-((j m-1:ℤ):ℝ)| ≤ 1 := by unfold K;push_cast;norm_num
  have rp : Even (m-(j m-1)+((1:ℕ):ℤ)) := by
    obtain ⟨d,h⟩ := par
    exact ⟨1-d,by omega⟩
  have re (h : |κ+1| ≤ 1) : |D i/S+(m:ℝ)*A-((j m-1:ℤ):ℝ)| ≤ 1 := by
    push_cast
    rw [show D i/S+(m:ℝ)*A-((j m:ℝ)-1)=κ+1 by unfold κ K;ring]
    exact h
  rcases choice with ⟨cut,small,near⟩|⟨large,side⟩
  · refine ⟨1,j m-1,Or.inr rfl,rp,(freq delta (re small)).2,by simp [j],
      by rw [mul_div_assoc] at cut;rw [if_neg (by decide)];exact cut,re small,Or.inl ⟨rfl,?_⟩⟩
    intro x xx ux
    rw [show P i x+(m:ℝ)*A*S*x-((j m-1:ℤ):ℝ)*P n x-P (n-i) x =
      V (j m) x+P i x+(P n x-P i x-P (n-i) x) by unfold V;push_cast;ring]
    exact (abs_add_le _ _).trans (add_le_add (near x xx ux) (mirror i hi x xx (ux.trans sx)).2)
  have big : M^64 ≤ U*X := by
    rw [show U*X=J*w by unfold U X;field_simp]
    linarith only [large,show 0 ≤ M^64 by positivity]
  have make (z : ℤ) (dz : |K-(z:ℝ)| ≤ 1) (lk : 1 ≤ |K|) (h : ℕ) (ph : 1 ≤ h)
      (sh : h ≤ n) (slack : ∀ x : ℝ, X/M ≤ x → x ≤ M*X →
        |G z x|+U/(64*M^4) ≤ 1000000+F h x) :
      ∃ (p : Polynomial ℝ) (N : ℕ) (w : ℤ → ℕ),
        p.natDegree ≤ h ∧ p.eval (-u)=0 ∧ p.eval (-(2*u))=0 ∧
        (∀ j, w j < h) ∧ M^56 ≤ N*X ∧
        ∀ x : ℝ, |x| ≤ 800 → ∀ C : ℝ, 1 ≤ C →
        (∀ y : ℝ, |y|=|x| → ∀ j ∈ Finset.Icc (-(N:ℤ)) (N:ℤ),
          |(R (w j)).eval y|+|(T (w j)).eval y| ≤ C) →
        |p.eval (x^2)-χ |x| *Real.cos (V z |x|)| ≤ 4*E+130000000*C/M^12 ∧
        ∀ d : ℝ, 0 < d → (∀ y : ℝ, |(|x|)-(|y|)| ≤ 800*d → χ |y|=0) →
          |p.eval (x^2)| ≤ 192*C/((N:ℝ)*d)^2 := by
    let W := 4*S*(1+|(z:ℝ)|)
    have cost : (W+8*h)*X^2 ≤ 10000*U := by
      have h' : (h:ℝ) ≤ n := by exact_mod_cast sh
      apply CradleTightSystem.cost ps lk dz (by linarith)
      unfold U w
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) ps.le
    have pos : 0 ≤ X/M := by positivity
    have md (x : ℝ) (hx : x ∈ Set.Icc (X/M) (M*X)) :=
      CradleTightSystem.modulus a ha i hi ((m:ℝ)*A*S) (z:ℝ) x (pos.trans hx.1) (hx.2.trans sx)
    refine cradle_tight_phase_polynomial (i:=h) a (fun j hj => ha j (hj.trans_le sh))
      pm px sx big (by unfold W;positivity) cost pe lu χ (V z) (G z) band sc lc
      (fun x hx => (md x hx).1) ?_ (fun x hx => slack x hx.1 hx.2) R T
      (fun j hj => deg j (hj.trans_le sh)) (fun j hj => wave j (hj.trans_le sh)) ph
    intro x hx y hy
    have r := (md x hx).2 y (pos.trans hy.1) (hy.2.trans sx)
    change |G z x-G z y| ≤ 4*F n 0*(1+|(z:ℝ)|)*|x^2-y^2| at r
    rw [d0] at r
    exact r
  rcases side with ⟨cut,small,slack⟩|⟨cut,small,slack⟩
  · have h := freq (l:=K) (by simp) small
    have ev : Even (m-j m+((0:ℕ):ℤ)) := by
      obtain ⟨d,h⟩ := par
      exact ⟨-d,by omega⟩
    refine ⟨0,j m,Or.inl rfl,ev,h.2,by simp [j],
      by rw [mul_div_assoc] at cut;rw [if_pos rfl];exact cut,small,Or.inr (make (j m) (by unfold K;simp)
      h.1 i pi hi ?_)⟩
    intro x lx ux
    linarith only [slack x lx ux]
  · have h := freq delta (re small)
    refine ⟨1,j m-1,Or.inr rfl,rp,h.2,by simp [j],
      by rw [mul_div_assoc] at cut;rw [if_neg (by decide)];exact cut,re small,Or.inr
      (make _ delta h.1 (n-i) (by omega) (by omega) ?_)⟩
    intro x lx ux
    rw [show G (j m-1) x=G (j m) x+F n x by unfold G;push_cast;ring]
    have r : |F n x-F i x-F (n-i) x| ≤ 640000 :=
      (mirror i hi x ((by positivity : 0 ≤ X/M).trans lx) (ux.trans sx)).1
    linarith only [slack x lx ux,(abs_le.mp r).2]
