import AFTD.Prelude
import AFTD.Kb.Physics.CradleResonantCarrierSelection
import AFTD.Kb.Physics.CradleLocalizedPhasePolynomial
import AFTD.Kb.Physics.CradleArcsineIntervalBounds
import AFTD.Kb.Physics.CradlePlateauCutoff
import AFTD.Kb.Physics.SpringChainQuadraticReflectedPhase
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.CradleArcsineSlopeControl
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Tcs.G

/-!
# spring_chain_quadratic_carrier_system

Topic: classical_mechanics   Node: 7202e2e6ee88

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Lift each nonzero frequency with a fixed parity. Use the reflected prefix estimate to absorb the bond mismatch on the complementary side. The slope margin controls the modulus at the tracking radius and gives the required polynomial degree on either side.

Use the quadratic segment phases Pₕ, total initial slope S, A=q+√2 with q integral ≥10, 1≤i≤n/2 and (q+4)2ᴸ≤S². Choose levels k with ∑_{l≤L}2^(−k(l))≤1024000 and 1024k(l)≤min(l,L−l). At every positive level set J²=2ˡ, X=J/S, M=2^(4k(l)). A common cutoff on [2X/M,MX/2] equals one on [4X/M,MX/4]. Given displacement and flux polynomials of degree ≤2h+1 approximating cos Pₕ and sin Pₕ to combined error E for X/M≤|x|≤MX, and u≥X², each 0<|m|≤M admits r in {0,1} and z integral with m−z+r even, 1+|z|≤M(q+6), |Pᵢ′(0)/S+mA−z|≤1. Put V=Pᵢ+mASx−zPₙ. Either r=1 and |V−Pₙ₋ᵢ|≤M⁻⁴⁰+64x up to MX, or there is a polynomial in x² of degree ≤i for r=0 and ≤n−i for r=1, vanishing at −u,−2u. It approximates the cutoff times cos V with error ≤4E+13000C/M¹² on |x|≤8 and has leakage ≤192C/(Nd)² when the cutoff vanishes within 8d of |x| on the nonnegative axis. Here NX≥M⁵⁶ and C≥1 bounds the combined absolute values of the 2N+1 selected row pairs at ±x.
-/

open Finset
set_option maxHeartbeats 5600000
set_option maxRecDepth 4400
namespace CradleSystem
open CradleSlope

lemma freq {τ A M q K m l : ℝ} (lo : 0 ≤ τ) (hi : τ ≤ 1)
    (la : 10 ≤ A) (ua : A ≤ q+2) (lm : 1 ≤ |m|) (sm : |m| ≤ M)
    (diff : |K-l| ≤ 1) (v : |τ+m*A-l| ≤ 1) :
    4 ≤ |K| ∧ 1+|l| ≤ M*(q+6) := by
  have em : |m*A|=|m| *A := by rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ A)]
  have e1 : |m*A-l| ≤ 2 := by
    rw [show m*A-l=(τ+m*A-l)-τ by ring]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg lo];linarith)
  have ll : |m*A| ≤ |m*A-l|+|l| := by simpa using abs_sub_le (m*A) l 0
  have lk : |l| ≤ |K-l|+|K| := by simpa [abs_sub_comm l K] using abs_sub_le l K 0
  have ul : |l| ≤ |m*A-l|+|m*A| := by simpa [abs_sub_comm l (m*A)] using abs_sub_le l (m*A) 0
  rw [em] at ll ul
  have p : 0 ≤ A := by linarith
  have x := mul_le_mul sm ua p (by linarith)
  have y := le_mul_of_one_le_left p lm
  constructor <;> linarith

lemma modulus {n : ℕ} (a : ℕ → ℝ) (ha : ∀ j < n, 1/4 ≤ a j ∧ a j ≤ 1)
    (i : ℕ) (hi : i ≤ n) (β l : ℝ) (z : ℝ) (pz : 0 ≤ z) (sz : z ≤ 1/2) :
    let S := slope a n 0
    let g := fun x => slope a i x+β-l*slope a n x
    HasDerivAt (fun x => wave a i x+β*x-l*wave a n x) (g z) z ∧
      ∀ y : ℝ, 0 ≤ y → y ≤ 1/2 → |g z-g y| ≤ 4*S*(1+|l|)*|z^2-y^2| := by
  intro S g
  have e (j) (hj : j ≤ n) := ((cradle_arcsine_slope_control a ha j hj).2.2 z pz sz)
  have di : HasDerivAt (wave a i) (slope a i z) z := (e i hi).1
  have dn : HasDerivAt (wave a n) (slope a n z) z := (e n le_rfl).1
  constructor
  · have h := (di.add ((hasDerivAt_id' z).const_mul β)).sub (dn.const_mul l)
    rw [mul_one] at h
    exact h
  intro y py sy
  have si : slope a i 0 ≤ S := by
    have x := (cradle_arcsine_interval_bounds a ha i hi).2.1
    unfold S
    rw [zero,zero]
    have q : (i:ℝ) ≤ n := by exact_mod_cast hi
    linarith
  have h (j) (hj : j ≤ n) : |slope a j z-slope a j y| ≤ slope a j 0*(4*|z^2-y^2|) :=
    (e j hj).2.2.2 y py sy
  rw [show g z-g y=(slope a i z-slope a i y)-l*(slope a n z-slope a n y) by unfold g;ring]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  unfold S
  linarith only [h i hi,mul_le_mul_of_nonneg_left (h n le_rfl) (abs_nonneg l),
    mul_le_mul_of_nonneg_right si (abs_nonneg (z^2-y^2))]

lemma cost {X S K U l h : ℝ} (ps : 0 < S) (lk : 4 ≤ |K|) (d : |K-l| ≤ 1)
    (sh : h ≤ 2*S) (hu : S*(|K| *X^2) ≤ U) :
    (4*S*(1+|l|)+8*h)*X^2 ≤ 16*U := by
  have hl : |l| ≤ |K-l|+|K| := by simpa [abs_sub_comm l K] using abs_sub_le l K 0
  have h' : 4*S*(1+|l|)+8*h ≤ 16*S*|K| := by
    linarith only [sh,mul_le_mul_of_nonneg_left (show 1+|l| ≤ |K|+2 by linarith) ps.le,
      mul_le_mul_of_nonneg_left lk ps.le,ps]
  linarith only [hu,mul_le_mul_of_nonneg_right h' (sq_nonneg X)]

end CradleSystem

theorem spring_chain_quadratic_carrier_system {n : ℕ} {B : ℝ} {b : ℕ → ℝ}
    (pn : 1 ≤ n) (pb : 16 ≤ B) (c : CradleSegment.Chain (2*n) b)
    (g : CradleSegment.Flat n B b) (i : ℕ) (pi : 1 ≤ i) (si : 2*i ≤ n)
    (q : ℤ) (pq : 10 ≤ q) (L : ℕ) :
    let a := fun j => (n:ℝ)*B/(2*b (2*j+1))
    let P := fun (h : ℕ) (x : ℝ) => ∑ j ∈ Finset.range h, 2*Real.arcsin (a j*x)
    let D := fun h => ∑ j ∈ Finset.range h, 2*a j
    let S := D n
    let A := (q:ℝ)+Real.sqrt 2
    ((q:ℝ)+4)*2^L ≤ S^2 →
    ∃ k : ℕ → ℕ, (∑ l ∈ Finset.range (L+1), (1:ℝ)/2^(k l)) ≤ 1024000 ∧
      ∀ l ≤ L, 1024*k l ≤ l ∧ 1024*k l ≤ L-l ∧
      ∀ J : ℝ, 0 < J → J^2=2^l → 0 < k l →
        let M := (2:ℝ)^(4*k l)
        let X := J/S
        M*X ≤ 1/2 ∧ ∃ χ : ℝ → ℝ,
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
            (r=0 ∨ r=1) ∧ Even (m-z+(r:ℤ)) ∧ 1+|(z:ℝ)| ≤ M*((q:ℝ)+6) ∧
            |D i/S+(m:ℝ)*A-z| ≤ 1 ∧
            ((r=1 ∧ ∀ x : ℝ, 0 ≤ x → x ≤ M*X → |V x-P (n-i) x| ≤ 1/M^40+64*x) ∨
            ∃ (p : Polynomial ℝ) (N : ℕ) (w : ℤ → ℕ),
              p.natDegree ≤ H ∧ p.eval (-u)=0 ∧ p.eval (-(2*u))=0 ∧
              (∀ j, w j < H) ∧ M^56 ≤ N*X ∧
              ∀ x : ℝ, |x| ≤ 8 → ∀ C : ℝ, 1 ≤ C →
              (∀ y : ℝ, |y|=|x| → ∀ j ∈ Finset.Icc (-(N:ℤ)) (N:ℤ),
                |(R (w j)).eval y|+|(T (w j)).eval y| ≤ C) →
              |p.eval (x^2)-χ |x| *Real.cos (V |x|)| ≤ 4*E+13000*C/M^12 ∧
              ∀ d : ℝ, 0 < d → (∀ y : ℝ, |(|x|)-(|y|)| ≤ 8*d → χ |y|=0) →
                |p.eval (x^2)| ≤ 192*C/((N:ℝ)*d)^2) := by
  intro a P D S A top
  have hi : i ≤ n := by omega
  let F := CradleSlope.slope a
  have d0 (j) : F j 0=D j := CradleSlope.zero a j
  obtain ⟨ha,mirror⟩ := spring_chain_quadratic_reflected_phase pn pb c g
  have dn : (n:ℝ)/2 ≤ S := ((cradle_arcsine_slope_control a ha n le_rfl).1).trans (d0 n).le
  have ps : 0 < S := lt_of_lt_of_le (by positivity) dn
  have ih := cradle_arcsine_interval_bounds a ha i hi
  have pt : 0 ≤ D i/S := div_nonneg ih.1 ps.le
  have st : D i/S ≤ 1 := (div_le_one ps).mpr (by
    have e : 5*D i ≤ 4*S := ih.2.2.1 si
    linarith)
  have ql : 10 ≤ (q:ℝ) := by exact_mod_cast pq
  have la : 10 ≤ A := by unfold A;linarith [Real.sqrt_nonneg 2]
  have ua : A ≤ (q:ℝ)+2 := by unfold A;nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  obtain ⟨k,j,hk,sel⟩ := cradle_resonant_carrier_selection pn a ha i hi q pq L top
  refine ⟨k,hk,?_⟩
  intro l hl
  obtain ⟨l1,l2,active⟩ := sel l hl
  refine ⟨l1,l2,?_⟩
  intro J pj ej pk M X
  have pm : 16 ≤ M := by
    exact (show (16:ℝ) ≤ 2^4 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have mp : 0 < M := by linarith
  have px : 0 < X := div_pos pj ps
  have sx : M*X ≤ 1/2 := by
    have h := (active J pj ej pk 1 (by norm_num) (by
      rw [abs_one]
      exact one_le_pow₀ (by norm_num))).2.1
    change M*(J/F n 0) ≤ _ at h
    rw [d0] at h
    exact h
  obtain ⟨χ,band,sc,lc,one⟩ := cradle_plateau_cutoff pm px
  refine ⟨sx,χ,band,sc,one,?_⟩
  intro E u pe lu R T deg wave m mz sm
  have lm : 1 ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs mz
  have sm' : |(m:ℝ)| ≤ M := by unfold M;exact_mod_cast sm
  let K := (j m:ℝ)
  let w := |2*D i/S+((m:ℝ)*A-K)|+|K| *X^2
  let U := S*w
  let V := fun (z : ℤ) (x : ℝ) => P i x+(m:ℝ)*A*S*x-(z:ℝ)*P n x
  let G := fun (z : ℤ) (x : ℝ) => F i x+(m:ℝ)*A*S-(z:ℝ)*F n x
  let κ := D i/S+(m:ℝ)*A-K
  obtain ⟨par,_,choice⟩ := active J pj ej pk m mz sm
  change
    (|F i 0/F n 0+(m:ℝ)*A-K+1| ≤ 1 ∧ ∀ x : ℝ, 0 ≤ x → x ≤ M*(J/F n 0) →
      |P i x+(m:ℝ)*A*F n 0*x-K*P n x+P i x| ≤ 1/M^40) ∨
    (M^64 ≤ J*(|2*F i 0/F n 0+((m:ℝ)*A-K)|+|K| *(J/F n 0)^2) ∧
      ((|F i 0/F n 0+(m:ℝ)*A-K| ≤ 1 ∧ ∀ x : ℝ, J/F n 0/M ≤ x → x ≤ M*(J/F n 0) →
        |F i x+(m:ℝ)*A*F n 0-K*F n x|+F n 0*(|2*F i 0/F n 0+((m:ℝ)*A-K)|+
          |K| *(J/F n 0)^2)/(64*M^4) ≤ F i x) ∨
       (|F i 0/F n 0+(m:ℝ)*A-K+1| ≤ 1 ∧ ∀ x : ℝ, J/F n 0/M ≤ x → x ≤ M*(J/F n 0) →
        |F i x+(m:ℝ)*A*F n 0-K*F n x+F n x|+F n 0*(|2*F i 0/F n 0+((m:ℝ)*A-K)|+
          |K| *(J/F n 0)^2)/(64*M^4) ≤ F n x-F i x))) at choice
  rw [d0,d0] at choice
  change (|κ+1| ≤ 1 ∧ ∀ x : ℝ, 0 ≤ x → x ≤ M*X → |V (j m) x+P i x| ≤ 1/M^40) ∨
    (M^64 ≤ J*w ∧ ((|κ| ≤ 1 ∧ ∀ x : ℝ, X/M ≤ x → x ≤ M*X →
      |G (j m) x|+U/(64*M^4) ≤ F i x) ∨
     (|κ+1| ≤ 1 ∧ ∀ x : ℝ, X/M ≤ x → x ≤ M*X →
      |G (j m) x+F n x|+U/(64*M^4) ≤ F n x-F i x))) at choice
  have freq {l : ℝ} := CradleSystem.freq (K:=K) (l:=l) pt st la ua lm sm'
  have delta : |K-((j m-1:ℤ):ℝ)| ≤ 1 := by unfold K;push_cast;norm_num
  have rp : Even (m-(j m-1)+((1:ℕ):ℤ)) := by
    obtain ⟨d,h⟩ := par
    exact ⟨1-d,by omega⟩
  have re (h : |κ+1| ≤ 1) : |D i/S+(m:ℝ)*A-((j m-1:ℤ):ℝ)| ≤ 1 := by
    push_cast
    rw [show D i/S+(m:ℝ)*A-((j m:ℝ)-1)=κ+1 by unfold κ K;ring]
    exact h
  rcases choice with ⟨small,near⟩|⟨large,side⟩
  · refine ⟨1,j m-1,Or.inr rfl,rp,(freq delta (re small)).2,re small,Or.inl ⟨rfl,?_⟩⟩
    intro x xx ux
    rw [show P i x+(m:ℝ)*A*S*x-((j m-1:ℤ):ℝ)*P n x-P (n-i) x =
      V (j m) x+P i x+(P n x-P i x-P (n-i) x) by unfold V;push_cast;ring]
    exact (abs_add_le _ _).trans (add_le_add (near x xx ux) (mirror i hi x xx (ux.trans sx)).2)
  have big : M^64 ≤ U*X := by
    rw [show U*X=J*w by unfold U X;field_simp]
    exact large
  have make (z : ℤ) (dz : |K-(z:ℝ)| ≤ 1) (lk : 4 ≤ |K|) (h : ℕ) (ph : 1 ≤ h)
      (sh : h ≤ n) (slack : ∀ x : ℝ, X/M ≤ x → x ≤ M*X →
        |G z x|+U/(64*M^4) ≤ 1000+F h x) :
      ∃ (p : Polynomial ℝ) (N : ℕ) (w : ℤ → ℕ),
        p.natDegree ≤ h ∧ p.eval (-u)=0 ∧ p.eval (-(2*u))=0 ∧
        (∀ j, w j < h) ∧ M^56 ≤ N*X ∧
        ∀ x : ℝ, |x| ≤ 8 → ∀ C : ℝ, 1 ≤ C →
        (∀ y : ℝ, |y|=|x| → ∀ j ∈ Finset.Icc (-(N:ℤ)) (N:ℤ),
          |(R (w j)).eval y|+|(T (w j)).eval y| ≤ C) →
        |p.eval (x^2)-χ |x| *Real.cos (V z |x|)| ≤ 4*E+13000*C/M^12 ∧
        ∀ d : ℝ, 0 < d → (∀ y : ℝ, |(|x|)-(|y|)| ≤ 8*d → χ |y|=0) →
          |p.eval (x^2)| ≤ 192*C/((N:ℝ)*d)^2 := by
    let W := 4*S*(1+|(z:ℝ)|)
    have cost : (W+8*h)*X^2 ≤ 16*U := by
      have h' : (h:ℝ) ≤ n := by exact_mod_cast sh
      apply CradleSystem.cost ps lk dz (by linarith)
      unfold U w
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) ps.le
    have pos : 0 ≤ X/M := by positivity
    have md (x : ℝ) (hx : x ∈ Set.Icc (X/M) (M*X)) :=
      CradleSystem.modulus a ha i hi ((m:ℝ)*A*S) (z:ℝ) x (pos.trans hx.1) (hx.2.trans sx)
    refine cradle_localized_phase_polynomial (i:=h) a (fun j hj => ha j (hj.trans_le sh))
      pm px sx big (by unfold W;positivity) cost pe lu χ (V z) (G z) band sc lc
      (fun x hx => (md x hx).1) ?_ (fun x hx => slack x hx.1 hx.2) R T
      (fun j hj => deg j (hj.trans_le sh)) (fun j hj => wave j (hj.trans_le sh)) ph
    intro x hx y hy
    have r := (md x hx).2 y (pos.trans hy.1) (hy.2.trans sx)
    change |G z x-G z y| ≤ 4*F n 0*(1+|(z:ℝ)|)*|x^2-y^2| at r
    rw [d0] at r
    exact r
  rcases side with ⟨small,slack⟩|⟨small,slack⟩
  · have h := freq (l:=K) (by simp) small
    have ev : Even (m-j m+((0:ℕ):ℤ)) := by
      obtain ⟨d,h⟩ := par
      exact ⟨-d,by omega⟩
    refine ⟨0,j m,Or.inl rfl,ev,h.2,small,Or.inr (make (j m) (by unfold K;simp)
      h.1 i pi hi ?_)⟩
    intro x lx ux
    linarith only [slack x lx ux]
  · have h := freq delta (re small)
    refine ⟨1,j m-1,Or.inr rfl,rp,h.2,re small,Or.inr
      (make _ delta h.1 (n-i) (by omega) (by omega) ?_)⟩
    intro x lx ux
    rw [show G (j m-1) x=G (j m) x+F n x by unfold G;push_cast;ring]
    have r : |F n x-F i x-F (n-i) x| ≤ 64 :=
      (mirror i hi x ((by positivity : 0 ≤ X/M).trans lx) (ux.trans sx)).1
    linarith only [slack x lx ux,(abs_le.mp r).2]
