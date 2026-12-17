import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainTightCarrierSystem
import AFTD.Kb.Physics.SpringChainTightCarrierRows
import AFTD.Kb.Physics.CradleTightArcsineSlopes
import AFTD.Kb.Physics.CradleRoundedCarrierPhase
import AFTD.Kb.Physics.SpringChainRoundedTrialCarriers
import AFTD.Kb.Physics.CradleSelectedRowLeakage
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.Physics.CradleArcsineSlopeControl
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.CradleLocalPhaseTracking
import AFTD.Kb.Physics.SpringChainTightReflectedPhase
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Physics.CradleThreeGapCarrierGrid
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_tight_rounded_carriers

Topic: classical_mechanics   Node: ad64eebea6bc

Provenance: helper lemma. OP-3551, uniform component contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Cap three and the central quadratic segment.

In the tight quadratic setting use A=1+(√2−1)/8, e=1/A and τ the fraction of initial slope in prefix i, 1≤i≤n/2. When 32·2ᴸ≤S² there are mode rows and cutoffs k with total 2⁻ᵏ cost at most 10⁷. At positive cutoffs M=2⁴ᵏ≥1024, X=2^(l/2)/S and E=10¹⁶(1/n+MX). When 10⁶M²E≤e, realize the direct and reflected carriers for all |m|≤M, for each U≥X². They obey the upper parity lift threshold to within M⁻⁴ at nonzero m. The central carrier is the complementary row. Direct carriers vanish at −U and −2U. Each has the stated degree bound, size at most 10¹² for |y|≤10⁻¹⁹ and squared energy at most 10¹²⁰ on samples with 10⁻¹⁹≤|y|≤800. Under the listed grid and shift relations with |S(y−x)|≤4, the signed carrier phases at the rounded point and original displacement fit within 1/(2M+1), improved by e at the center and for the displacement.
-/

open Finset
set_option maxHeartbeats 7000000
set_option maxRecDepth 5000
namespace CradleTightApply

theorem intervals {n : ℕ} (a : ℕ → ℝ)
    (ha : ∀ j < n, 1/400 ≤ a j ∧ a j ≤ 1) :
    let P := fun (i : ℕ) (x : ℝ) => ∑ j ∈ Finset.range i, 2*Real.arcsin (a j*x)
    let D := fun i => ∑ j ∈ Finset.range i, 2*a j
    ∀ i ≤ n, 0 ≤ D i ∧ D i + ((n:ℝ)-i)/200 ≤ D n ∧ (2*i ≤ n → 401*D i ≤ 400*D n) ∧
      ∀ t x y : ℝ, t ≤ 1/2 → 0 ≤ x → x ≤ t → 0 ≤ y → y ≤ t →
        |P i y-P i x-D i*(y-x)| ≤ D i*(2*t^2)*|y-x| ∧
        D i*|y-x| ≤ |P i y-P i x| := by
  intro P D i hi
  have ci := cradle_tight_arcsine_slopes a ha i hi
  have e : CradleSlope.slope a i 0 = D i := CradleSlope.zero a i
  have di : (i:ℝ)/200 ≤ D i := ci.1.trans e.le
  have pi : 0 ≤ D i := (by positivity : (0:ℝ) ≤ i/200).trans di
  have tail : D i + ((n:ℝ)-i)/200 ≤ D n := by
    have h := sum_le_sum (s:=range (n-i)) (f:=fun _ => (1:ℝ)/200)
      (g:=fun j => 2*a (i+j)) (fun j hj => by
        have := mem_range.mp hj
        linarith [(ha (i+j) (by omega)).1])
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hi] at h
    have eq := sum_range_add (fun j => 2*a j) i (n-i)
    rw [Nat.add_sub_of_le hi] at eq
    unfold D
    linarith
  refine ⟨pi,tail,?_,?_⟩
  · intro h
    have h' : 2*(i:ℝ) ≤ n := by exact_mod_cast h
    linarith [e.ge.trans ci.2.1]
  intro t x y st px sx py sy
  have df (z : ℝ) (hz : z ∈ Set.Icc 0 t) :
      HasDerivAt (P i) (CradleSlope.slope a i z) z :=
    (ci.2.2 z hz.1 (hz.2.trans st)).1
  obtain ⟨z,hz,_,eq⟩ := CradleTrack.mv py sy df x ⟨px,sx⟩
  let u := CradleSlope.slope a i z
  have lb : D i*(z^2/320000) ≤ u-D i := by rw [←e];exact (ci.2.2 z hz.1 (hz.2.trans st)).2.1
  have ub : u-D i ≤ D i*(2*z^2) := by rw [←e];exact (ci.2.2 z hz.1 (hz.2.trans st)).2.2.1
  have pos : 0 ≤ u-D i := (by positivity : 0 ≤ D i*(z^2/320000)).trans lb
  change P i y-P i x = u*(y-x) at eq
  rw [eq,←sub_mul,abs_mul,abs_of_nonneg pos,abs_mul,abs_of_nonneg (by linarith : 0 ≤ u)]
  have ts : z^2 ≤ t^2 := pow_le_pow_left₀ hz.1 hz.2 2
  exact ⟨mul_le_mul_of_nonneg_right (ub.trans (by gcongr)) (abs_nonneg _),
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)⟩

theorem rounded {n : ℕ} (a : ℕ → ℝ)
    (ha : ∀ j < n, 1/400 ≤ a j ∧ a j ≤ 1) (i : ℕ) (hi : i ≤ n)
    (m l : ℤ) (r j : ℕ) (par : Even (m-l+(r:ℤ)))
    {t x y ε A e v : ℝ} (st : t ≤ 1/2) (px : 0 ≤ x) (sx : x ≤ t)
    (py : 0 ≤ y) (sy : y ≤ t) :
    let P := fun (h : ℕ) (w : ℝ) => ∑ k ∈ Finset.range h, 2*Real.arcsin (a k*w)
    let D := fun h => ∑ k ∈ Finset.range h, 2*a k
    let S := D n
    let κ := D i/S + (m:ℝ)*A - l
    0 < S → |P n x-Real.pi*j| ≤ ε →
    (∃ z : ℤ, A*S*x = Real.pi*((j:ℝ)+2*z+2*v)) → S*(y-x) = -(2*Real.pi*e*v) →
      |(-1:ℝ)^(r*j)*Real.cos (P i y+(m:ℝ)*A*S*y-(l:ℝ)*P n y) -
        Real.cos (P i x + 2*Real.pi*((m:ℝ)-e*κ)*v)| ≤
          (1+|(l:ℝ)|)*(ε+2*t^2*|S*(y-x)|) := by
  intro P D S κ ps hq grid shift
  obtain ⟨z,hz⟩ := grid
  have idn := CradleShift.identity m l r j z par (D:=D i) ps hz shift
    (P i x) (P i y) (P n x) (P n y)
  dsimp only at idn
  rw [idn]
  apply (Real.abs_cos_sub_cos_le _ _).trans
  let d := fun k => P k y-P k x-D k*(y-x)
  change |P i x + 2*Real.pi*((m:ℝ)-e*κ)*v +
    (d i-(l:ℝ)*(d n+(P n x-Real.pi*j))) - (P i x + 2*Real.pi*((m:ℝ)-e*κ)*v)| ≤ _
  rw [add_sub_cancel_left]
  have h (k) (hk : k ≤ n) : |d k| ≤ 2*t^2*|S*(y-x)| := by
    obtain ⟨_,sk,_,row⟩ := intervals a ha k hk
    have k' : (k:ℝ) ≤ n := by exact_mod_cast hk
    have h' : D k ≤ S := by
      change D k + ((n:ℝ)-k)/200 ≤ S at sk
      linarith
    apply (row t x y st px sx py sy).1.trans
    rw [abs_mul,abs_of_pos ps,←mul_assoc (2*t^2) S,mul_comm (2*t^2) S]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h' (by positivity)) (abs_nonneg _)
  apply (abs_sub _ _).trans
  rw [abs_mul]
  have pe := (abs_nonneg _).trans hq
  have hn : |d n+(P n x-Real.pi*j)| ≤ ε+2*t^2*|S*(y-x)| :=
    (abs_add_le _ _).trans (by linarith [h n le_rfl])
  linarith only [h i hi,pe,mul_le_mul_of_nonneg_left hn (abs_nonneg (l:ℝ))]

lemma costs {E M e : ℝ} (pm : 1024 ≤ M) (pe : 0 ≤ E) (se : e ≤ 1)
    (small : 10^6*M^2*E ≤ e) :
    300*E ≤ e/(2*M+1) ∧
    6*E+1/(100*M)+6*M*(102*E) ≤ 1/(2*M+1) ∧
    130000000*3000000/M^12 ≤ 1/(100*M) ∧ 1/M^40 ≤ 1/(100*M) := by
  have mp : 0 < M := by linarith
  have a : 10^6*(M*E) ≤ e := by
    linarith only [small,mul_le_mul_of_nonneg_right (show M ≤ M^2 by nlinarith) pe]
  have b : 10^6*M^2*E ≤ 1 := small.trans se
  have s : 100*130000000*3000000 ≤ M^11 := by
    apply le_trans _ (pow_le_pow_left₀ (by norm_num) pm 11)
    norm_num
  have t : 100 ≤ M^39 := by
    apply le_trans _ (pow_le_pow_left₀ (by norm_num) pm 39)
    norm_num
  refine ⟨?_,?_,?_,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith only [a,pe,mul_le_mul_of_nonneg_right pm pe]
  · have h : 6*E+1/(100*M)+6*M*(102*E) ≤ 1/(3*M) := by
      apply le_of_mul_le_mul_right _ mp
      rw [add_mul,add_mul,div_mul_eq_mul_div,div_mul_eq_mul_div]
      field_simp
      linarith only [a,b,se]
    exact h.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right s mp.le]
  exact one_div_le_one_div_of_le (by positivity)
    (by linarith only [mul_le_mul_of_nonneg_right t mp.le])

lemma tail {n N : ℕ} (Y w : Fin (n+1) → ℝ) (pw : ∀ j, 0 ≤ w j)
    (sw : (∑ j, w j)=1) (H : Finset (Fin (n+1)))
    (hi : ∀ j ∈ H, 1/10^19 ≤ |Y j| ∧ |Y j| ≤ 800) (p : Polynomial ℝ)
    (R T : ℕ → Polynomial ℝ) (r : ℤ → ℕ) (sr : ∀ j, r j < n)
    (en : ∀ i < n, (∀ x : ℝ, (R i).eval (-x)=(R i).eval x ∧ (T i).eval (-x) = -(T i).eval x) ∧
      (∑ j, w j*(((R i).eval (Y j))^2+((T i).eval (Y j))^2)) ≤ 400)
    (pN : 1 ≤ N)
    (leak : ∀ x : ℝ, 1/10^19 ≤ |x| → |x| ≤ 800 → ∀ C : ℝ, 1 ≤ C →
      (∀ y : ℝ, |y|=|x| → ∀ j ∈ Finset.Icc (-(N:ℤ)) (N:ℤ),
        |(R (r j)).eval y|+|(T (r j)).eval y| ≤ C) → |p.eval (x^2)| ≤ 192*C/((N:ℝ)*(1/10^24))^2) :
    (∑ j ∈ H, w j*(p.eval (Y j^2))^2) ≤ 10^120 := by
  have hs : (∑ j ∈ H, w j) ≤ 1 := (sum_le_sum_of_subset_of_nonneg (subset_univ H)
    (fun j _ _ => pw j)).trans sw.le
  let u := fun j => (1/50)*w j
  have us : (∑ j ∈ H, u j) ≤ 1 := by
    unfold u;rw [←mul_sum];linarith only [hs]
  have h : (∑ j ∈ H, u j*(p.eval (Y j^2))^2) ≤ 10^7/((N:ℝ)^3*(1/10^24)^4) := by
    refine cradle_selected_row_leakage pN (by norm_num : (0:ℝ) < 1/10^24) H u
      (fun j => p.eval (Y j^2)) (fun j _ => mul_nonneg (by norm_num) (pw j)) us (fun k j => (R (r k)).eval (Y j))
      (fun k j => (T (r k)).eval (Y j)) ?_ ?_
    · intro k _
      unfold u
      simp_rw [mul_assoc (1/50:ℝ)]
      rw [←mul_sum]
      have z := (en _ (sr k)).2
      apply le_trans _ (show (1/50:ℝ)*400 ≤ 8 by norm_num)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply le_trans _ z
      exact sum_le_sum_of_subset_of_nonneg (subset_univ H) (fun j _ _ =>
        mul_nonneg (pw j) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    intro j hj C pc hc
    refine leak _ (hi j hj).1 (hi j hj).2 C pc ?_
    intro y hy k hk
    rcases abs_eq_abs.mp hy with hp|hp
    · rw [hp]; exact hc k hk
    obtain ⟨u,v⟩ := (en _ (sr k)).1 (Y j)
    rw [hp,u,v,abs_neg]
    exact hc k hk
  have m : (1:ℝ) ≤ N := by exact_mod_cast pN
  unfold u at h
  simp_rw [mul_assoc (1/50:ℝ)] at h
  rw [←mul_sum] at h
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 1/50)
  apply h.trans
  rw [div_le_iff₀ (by positivity)]
  linarith only [one_le_pow₀ (n:=3) m]

end CradleTightApply

theorem spring_chain_tight_rounded_carriers {n : ℕ} {B : ℝ} {b d : ℕ → ℝ}
    (pn : 10^21 ≤ n) (pb : 20001/20000 ≤ B) (sb : B ≤ 20003/20000) (c : CradleSegment.Chain (2*n) b)
    (g : CradleSegment.Flat n B b) (f : CradleSegment.Profile n b d)
    {u : Fin (n+1) → ℝ} (inj : Function.Injective (fun j => u j^2)) (u0 : u 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2))
    (i : ℕ) (pi : 1 ≤ i) (si : 2*i ≤ n) (L : ℕ) :
    let a := fun j => (n:ℝ)/100/(2*b (2*j+1))
    let P := fun (h : ℕ) (x : ℝ) => ∑ j ∈ Finset.range h, 2*Real.arcsin (a j*x)
    let D := fun h => ∑ j ∈ Finset.range h, 2*a j
    let S := D n
    let A := 1+(Real.sqrt 2-1)/8
    let e := 1/A
    let τ := D i/S
    let Y := fun j => u j/((n:ℝ)/100)
    let w := fun j => d 0^2*V.p j
    32*2^L ≤ S^2 →
    ∃ (p : Fin (n+1) → Polynomial ℝ) (k : ℕ → ℕ),
      (∀ h, (p h).natDegree ≤ h.val) ∧ (∀ h j, (p h).eval (Y j^2)=V.v h j) ∧
      |-e*τ| ≤ e ∧ (∑ l ∈ Finset.range (L+1), (1:ℝ)/2^(k l)) ≤ 10^7 ∧
      ∀ l ≤ L, 1024*k l ≤ l ∧ 1024*k l ≤ L-l ∧
      ∀ J : ℝ, 0 < J → J^2=2^l → 0 < k l →
        let M := (2:ℝ)^(4*k l)
        let K := 2*M+1
        let X := J/S
        let E := 10^16*(1/(n:ℝ)+M*X)
        let I := Finset.Icc (-((2:ℤ)^(4*k l))) ((2:ℤ)^(4*k l))
        let h : Fin (n+1) := ⟨i,by omega⟩
        let t : Fin (n+1) := ⟨n-i,by omega⟩
        1024 ≤ M ∧ (10^6*M^2*E ≤ e → ∀ U : ℝ, X^2 ≤ U →
        ∃ (r : ℤ → ℕ) (β : ℤ → ℝ) (Q : ℤ → Polynomial ℝ),
          r 0=1 ∧ Q 0=p t ∧ β 0=(1-τ)/A ∧
          (∀ m ∈ I, m ≠ 0 →
            β m=((CradleSmallTurn.k m:ℝ)-(r m:ℝ)-τ)/A ∧
            (if r m=0 then CradleSmallTurn.h m-2*τ else 2*τ-CradleSmallTurn.h m) ≤ 1/M^4) ∧
          (∀ m ∈ I, |β m-(m:ℝ)| ≤ e ∧
            ((r m=0 ∧ (Q m).natDegree ≤ i ∧ (Q m).eval (-U)=0 ∧ (Q m).eval (-(2*U))=0) ∨
             (r m=1 ∧ (Q m).natDegree ≤ n-i)) ∧
            (∀ y : ℝ, |y| ≤ 1/10^19 → |(Q m).eval (y^2)| ≤ 10^12) ∧
            ∀ H : Finset (Fin (n+1)), (∀ j ∈ H, 1/10^19 ≤ |Y j| ∧ |Y j| ≤ 800) →
              (∑ j ∈ H, w j*((Q m).eval (Y j^2))^2) ≤ 10^120) ∧
          ∀ (j : ℕ) (x y v : ℝ), 0 ≤ x → x ≤ M*X → 4*(X/M) ≤ y → y ≤ M*X/4 →
            |P n x-Real.pi*j| ≤ 100*E → |S*(y-x)| ≤ 4 →
            (∃ z : ℤ, A*S*x = Real.pi*((j:ℝ)+2*z+2*v)) → S*(y-x) = -(2*Real.pi*e*v) →
            |(p h).eval (y^2)-Real.cos (P i x + 2*Real.pi*(-e*τ)*v)| ≤ e/K ∧
            ∀ m ∈ I, |(-1:ℝ)^(r m*j)*(Q m).eval (y^2)-
              Real.cos (P i x+2*Real.pi*β m*v)| ≤ (if m=0 then e else 1)/K) := by
  intro a P D S A e τ Y w top
  have n1 : 1 ≤ n := by omega
  have pin : i < n := by omega
  have tin : n-i < n := by omega
  have la : 21/20 ≤ A := CradleSmallTurn.ap.1
  have pa : 0 < A := by linarith
  have pe : 0 < e := by unfold e;positivity
  have se : e ≤ 1 := (div_le_one pa).mpr (by linarith)
  have ha := (spring_chain_tight_reflected_phase pn pb sb c g).1
  have ps : 0 < S := by
    have hh := (cradle_tight_arcsine_slopes a ha n le_rfl).1
    change (n:ℝ)/200 ≤ CradleSlope.slope a n 0 at hh
    rw [CradleSlope.zero] at hh
    exact lt_of_lt_of_le (by positivity) hh
  have ih := CradleTightApply.intervals a ha i pin.le
  have pt : 0 ≤ τ := div_nonneg ih.1 ps.le
  have st : τ ≤ 1 := (div_le_one ps).mpr (by
    have e' : 401*D i ≤ 400*S := ih.2.2.1 si
    linarith)
  have at' : |-e*τ| ≤ e := by
    rw [abs_mul,abs_neg,abs_of_pos pe,abs_of_nonneg pt]
    exact mul_le_of_le_one_right pe.le st
  have pw (j) : 0 ≤ w j := mul_nonneg (sq_nonneg _) (V.pp j).le
  obtain ⟨sw,p,R,T,dp,vp,row⟩ := spring_chain_tight_carrier_rows pn pb sb c g f inj u0 V
  obtain ⟨k,hk,system⟩ := spring_chain_tight_carrier_system pn pb sb c g i pi si L top
  refine ⟨p,k,dp,vp,at',hk,?_⟩
  intro l hl
  obtain ⟨lb,ub,active⟩ := system l hl
  refine ⟨lb,ub,?_⟩
  intro J pj ej pk M K X E I h t
  obtain ⟨pm,sx,χ,band,sc,one,fam⟩ := active J pj ej pk
  change 1024 ≤ M at pm
  refine ⟨pm,?_⟩
  intro small U lu
  have mp : 0 < M := by linarith
  have px : 0 < X := div_pos pj ps
  have ep : 0 ≤ E := by unfold E;positivity
  obtain ⟨cz,cm,ct,cn⟩ := CradleTightApply.costs pm ep se small
  have tight : M*X ≤ 1/10^19 := by
    have w : E ≤ 1/10^6 := by
      linarith only [small,se,mul_le_mul_of_nonneg_right (show 1≤M^2 by nlinarith) ep]
    unfold E at w
    linarith only [w,show 0 ≤ 1/(n:ℝ) by positivity]
  change M*X ≤ 1/2 at sx
  have base (j) (hj : j < n) (x : ℝ) (hx : |x| ≤ M*X) :
      |(p (⟨j,hj⟩ : Fin n).castSucc).eval (x^2)-Real.cos (P j x)| ≤ 4*E := by
    have hw := ((row ⟨j,hj⟩).2.2.2.1 x (hx.trans (by linarith))).2.1
    exact hw.trans (by dsimp only [E];linarith only [hx])
  have bj (x : ℝ) (hx : |x| ≤ M*X) :
      |(p t).eval (x^2)-Real.cos (P (n-i) x)| ≤ 4*E := base _ tin x hx
  have bl (x : ℝ) (hx : |x| ≤ 1/10^19) : |(p t).eval (x^2)| ≤ 10^12 :=
    (((row ⟨n-i,tin⟩).2.2.2.1 x hx).2.2.2).trans (by norm_num)
  have bh (H : Finset (Fin (n+1))) (_ : ∀ j ∈ H, 1/10^19 ≤ |Y j| ∧ |Y j| ≤ 800) :
      (∑ j ∈ H, w j*((p t).eval (Y j^2))^2) ≤ 10^120 := by
    apply le_trans _ (show (1600:ℝ) ≤ 10^120 by norm_num)
    apply le_trans _ (row ⟨n-i,tin⟩).2.2.2.2.2
    exact sum_le_sum_of_subset_of_nonneg (subset_univ H) fun j _ _ => mul_nonneg (pw j) (sq_nonneg _)
  have wave (j) (hj : j < n) (x : ℝ) (hx : |x| ∈ Set.Icc (X/M) (M*X)) :
      |(R j).eval x-Real.cos (P j x)|+|(T j).eval x-Real.sin (P j x)| ≤ E := by
    have hw := ((row ⟨j,hj⟩).2.2.2.1 x (hx.2.trans (by linarith))).1
    exact hw.trans (by dsimp only [E];linarith only [hx.2])
  have chosen := fam E U ep lu R T (fun j hj => ⟨(row ⟨j,hj⟩).1,(row ⟨j,hj⟩).2.1⟩) wave
  let W := fun (m z : ℤ) (y : ℝ) => P i y+(m:ℝ)*A*S*y-(z:ℝ)*P n y
  let κ := fun (m z : ℤ) => τ+(m:ℝ)*A-z
  have pick (m : ℤ) : ∃ (r : ℕ) (z : ℤ) (Q : Polynomial ℝ), m ∈ I →
      (m=0 → r=1 ∧ z=1 ∧ Q=p t) ∧
      Even (m-z+(r:ℤ)) ∧ |κ m z| ≤ 1 ∧ 1+|(z:ℝ)| ≤ 6*M ∧
      (m ≠ 0 → z=CradleSmallTurn.k m-(r:ℤ) ∧
        (if r=0 then CradleSmallTurn.h m-2*τ else 2*τ-CradleSmallTurn.h m) ≤ 1/M^4) ∧
      ((r=0 ∧ Q.natDegree ≤ i ∧ Q.eval (-U)=0 ∧ Q.eval (-(2*U))=0) ∨
       (r=1 ∧ Q.natDegree ≤ n-i)) ∧
      (∀ y : ℝ, |y| ≤ 1/10^19 → |Q.eval (y^2)| ≤ 10^12) ∧
      (∀ H : Finset (Fin (n+1)), (∀ j ∈ H, 1/10^19 ≤ |Y j| ∧ |Y j| ≤ 800) →
        (∑ j ∈ H, w j*(Q.eval (Y j^2))^2) ≤ 10^120) ∧
      ∀ y : ℝ, 4*(X/M) ≤ y → y ≤ M*X/4 →
      |Q.eval (y^2)-Real.cos (W m z y)| ≤ 6*E+(if m=0 then 0 else 1/(100*M)) := by
    by_cases hm : m ∈ I
    swap
    · exact ⟨0,0,0,fun h => (hm h).elim⟩
    by_cases mz : m=0
    · subst m
      refine ⟨1,1,p t,fun _ => ⟨fun _ => ⟨rfl,rfl,rfl⟩,by simp,?_,?_,fun h => (h rfl).elim,
        Or.inr ⟨rfl,dp t⟩,bl,bh,?_⟩⟩
      · simp only [κ,Int.cast_zero,zero_mul,add_zero,Int.cast_one,abs_le]
        constructor <;> linarith
      · norm_num
        nlinarith
      intro y ly uy
      have py : 0 ≤ y := le_trans (by positivity) ly
      have sy : y ≤ M*X := by linarith [mul_pos mp px]
      rw [show W 0 1 y= -(P n y-P i y) by simp [W],Real.cos_neg,if_pos rfl]
      have hm : |P n y-P i y-P (n-i) y| ≤ 640000*y :=
        ((spring_chain_tight_reflected_phase pn pb sb c g).2 i pin.le y py (sy.trans sx)).2
      apply (abs_sub_le _ (Real.cos (P (n-i) y)) _).trans
      have h := Real.abs_cos_sub_cos_le (P (n-i) y) (P n y-P i y)
      rw [abs_sub_comm (P (n-i) y)] at h
      have e64 : 640000*y ≤ E := by unfold E;linarith [show 0 ≤ 1/(n:ℝ) by positivity]
      linarith only [h,hm,e64,bj y (by rw [abs_of_nonneg py];exact sy),ep]
    have sm : |m| ≤ (2:ℤ)^(4*k l) := abs_le.mpr (mem_Icc.mp hm)
    obtain ⟨r,z,rr,par,fz,ze,cut,sz,option⟩ := chosen m mz sm
    rcases option with ⟨rr',near⟩|⟨Q,N,v,dQ,d1,d2,sv,dx,fit⟩
    · refine ⟨r,z,p t,fun _ => ⟨fun h => (mz h).elim,par,sz,fz,fun _ => ⟨ze,cut⟩,Or.inr ⟨rr',dp t⟩,bl,bh,?_⟩⟩
      intro y ly uy
      have py : 0 ≤ y := le_trans (by positivity) ly
      have sy : y ≤ M*X := by linarith [mul_pos mp px]
      have ne : |W m z y-P (n-i) y| ≤ 1/M^40+640000*y := near y py sy
      rw [if_neg mz]
      apply (abs_sub_le _ (Real.cos (P (n-i) y)) _).trans
      have hh := Real.abs_cos_sub_cos_le (P (n-i) y) (W m z y)
      rw [abs_sub_comm (P (n-i) y)] at hh
      have e64 : 640000*y ≤ E := by unfold E;linarith [show 0 ≤ 1/(n:ℝ) by positivity]
      linarith only [hh,ne,e64,cn,bj y (by rw [abs_of_nonneg py];exact sy),ep]
    have sn (j : ℤ) : v j < n := by
      apply (sv j).trans_le
      split <;> omega
    have low (y : ℝ) (hy : |y| ≤ 1/10^19) :
        |Q.eval (y^2)-χ |y| *Real.cos (W m z |y|)| ≤ 4*E+1/(100*M) := by
      apply le_trans _ (add_le_add (le_refl _) ct)
      refine (fit y (by linarith) 3000000 (by norm_num) ?_).1
      intro x hx j _
      exact ((row ⟨v j,sn j⟩).2.2.2.1 x (hx.le.trans hy)).2.2.1
    refine ⟨r,z,Q,fun _ => ⟨fun h => (mz h).elim,par,sz,fz,fun _ => ⟨ze,cut⟩,?_,?_,?_,?_⟩⟩
    · rcases rr with rfl|rfl
      · exact Or.inl ⟨rfl,dQ,d1,d2⟩
      exact Or.inr ⟨rfl,dQ⟩
    · intro y hy
      have v1 : |χ |y| *Real.cos (W m z |y|)| ≤ 1 := by
        rw [abs_mul]
        exact mul_le_one₀ (sc _) (abs_nonneg _) (Real.abs_cos_le_one _)
      have e1 : E ≤ 1 := by
        linarith only [cz,(div_le_one (by linarith : 0 < 2*M+1)).mpr (by linarith : e ≤ 2*M+1)]
      have z1 : 1/(100*M) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith only [abs_sub_abs_le_abs_sub (Q.eval (y^2)) (χ |y| *Real.cos (W m z |y|)),
        v1,low y hy,e1,z1]
    · intro H hi
      have pn' : 1 ≤ N := by
        by_contra! hN
        rw [show N=0 by omega,Nat.cast_zero,zero_mul] at dx
        exact (not_lt.mpr dx) (by positivity)
      apply CradleTightApply.tail Y w pw sw H hi Q R T v sn (fun j hj =>
        ⟨(row ⟨j,hj⟩).2.2.1,(row ⟨j,hj⟩).2.2.2.2.1⟩) pn'
      intro x lx ux C pc cc
      apply (fit x ux C pc cc).2 _ (by norm_num)
      intro y hy
      by_contra yn
      have sy : |y| ≤ M*X/2 := (band _ yn).2
      linarith [(abs_le.mp hy).2]
    intro y ly uy
    have py : 0 ≤ y := le_trans (by positivity) ly
    have sy : |y| ≤ 1/10^19 := by rw [abs_of_nonneg py];linarith
    have err := low y sy
    rw [abs_of_nonneg py,one y ly uy,one_mul] at err
    rw [if_neg mz]
    linarith
  choose r z Q spec using pick
  let β := fun m => (m:ℤ) - e*κ m (z m)
  have hz : (0:ℤ) ∈ I := mem_Icc.mpr ⟨neg_nonpos.mpr (by positivity),by positivity⟩
  obtain ⟨r0,z0,q0⟩ := (spec 0 hz).1 rfl
  refine ⟨r,β,Q,r0,q0,?_,?_,?_,?_⟩
  · unfold β κ e
    rw [z0];push_cast;field_simp;ring
  · intro m hm mz
    obtain ⟨eq,cut⟩ := (spec m hm).2.2.2.2.1 mz
    refine ⟨?_,cut⟩
    unfold β κ e
    rw [eq];push_cast;field_simp;ring
  · intro m hm
    obtain ⟨_,_,sk,_,_,opts,su,sh,_⟩ := spec m hm
    refine ⟨?_,opts,su,sh⟩
    unfold β
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_of_pos pe]
    exact mul_le_of_le_one_right pe.le sk
  intro j x y v lx ux ly uy quant jump grid shift
  have py : 0 ≤ y := le_trans (by positivity) ly
  have sy : y ≤ M*X := by linarith [mul_pos mp px]
  have extra : 100*E+2*(M*X)^2*|S*(y-x)| ≤ 102*E := by
    have h : 4*(M*X)^2 ≤ E := by
      have np : 0 ≤ 1/(n:ℝ) := by positivity
      unfold E
      nlinarith [mul_pos mp px]
    linarith only [h,mul_le_mul_of_nonneg_left jump (by positivity : 0 ≤ 2*(M*X)^2)]
  have phase (m l : ℤ) (s : ℕ) (par : Even (m-l+(s:ℤ))) :
      |(-1:ℝ)^(s*j)*Real.cos (W m l y) -
        Real.cos (P i x+2*Real.pi*((m:ℝ)-e*κ m l)*v)| ≤ (1+|(l:ℝ)|)*(102*E) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left extra (by positivity))
    exact CradleTightApply.rounded a ha i pin.le m l s j par sx lx ux py sy ps quant grid shift
  constructor
  · have h0 := phase 0 0 0 (by simp)
    simp only [W,κ,Int.cast_zero,zero_mul,add_zero,sub_zero,pow_zero,one_mul,
      zero_sub,abs_zero] at h0
    apply (abs_sub_le _ (Real.cos (P i y)) _).trans
    apply le_trans _ cz
    have v0 : |(p h).eval (y^2)-Real.cos (P i y)| ≤ 4*E :=
      base i pin y (by rw [abs_of_nonneg py];exact sy)
    rw [neg_mul e τ]
    linarith only [v0,h0,ep]
  intro m hm
  obtain ⟨center,par,_,fz,_,_,_,_,waves⟩ := spec m hm
  apply (abs_sub_le _ ((-1:ℝ)^(r m*j)*Real.cos (W m (z m) y)) _).trans
  rw [CradleApply.sign]
  apply (add_le_add (waves y ly uy) (phase m (z m) (r m) par)).trans
  by_cases h0 : m=0
  · rw [if_pos h0,if_pos h0,(center h0).2.1,Int.cast_one,abs_one]
    apply le_trans _ cz
    linarith
  rw [if_neg h0,if_neg h0]
  exact (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right fz (by positivity))).trans cm
