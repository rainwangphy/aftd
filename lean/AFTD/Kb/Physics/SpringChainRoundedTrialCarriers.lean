import AFTD.Prelude
import AFTD.Kb.Physics.CradleRoundedCarrierPhase
import AFTD.Kb.Physics.SpringChainQuadraticCarrierSystem
import AFTD.Kb.Physics.SpringChainNormalizedCarrierRows
import AFTD.Kb.Physics.CradleSelectedRowLeakage
import AFTD.Kb.Physics.SpringChainQuadraticReflectedPhase
import AFTD.Kb.Physics.CradleArcsineIntervalBounds
import AFTD.Kb.Physics.CradleArcsineSlopeControl
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_rounded_trial_carriers

Topic: classical_mechanics   Node: b9a623c283b2

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Realize all harmonics on a common band by the quadratic carrier system, using the original reflected polynomial in the near-resonant case. Transfer to shifted quantized nodes by the parity identity. Control high frequencies by summing over the selected quadrature rows with their exact old-grid energies.

For a quadratic segment of length n≥10¹¹ with B≥16, site 1≤i≤n/2, A=q+√2 for integer q≥10, set e=1/A, S=Pₙ′(0), τ=Pᵢ′(0)/S for its dimensionless arcsine phases. Suppose (q+4)2ᴸ≤S². There are normalized displacement polynomials and levels k on 0 through L with ∑2^(−k)≤1024000 and 1024k≤min(l,L−l). At k>0 put M=2^(4k), K=2M+1, X=2^(l/2)/S, E=10⁶(1/n+MX). Whenever 10⁶M²E≤e, for any U≥X² there are signed carriers Qₘ for |m|≤M with |βₘ−m|≤e. The central one is the original reflected polynomial. Direct ones have degree ≤i and vanish at −U and −2U, reflected ones have degree ≤n−i. Each is bounded by 10¹² at y² for |y|≤1 with old weighted squared norm ≤10¹⁶ on any set where 1/2≤|y|≤8. For 0≤x≤MX, 4X/M≤y≤MX/4, |Pₙ(x)−πj|≤100E, ASx=π(j+2z+2v) with z integral and S(y−x)=−2πev of magnitude ≤1, at y² the original row and signed central carrier fit the cosines at phase Pᵢ(x) shifted by 2πv times −eτ and β₀ respectively to e/K, and all other signed carriers fit their corresponding shifted cosines to 1/K.
-/

open Finset
set_option maxHeartbeats 7000000
set_option maxRecDepth 5000
namespace CradleApply

lemma costs {E M e q : ℝ} (pm : 16 ≤ M) (pe : 0 ≤ E) (se : e ≤ 1)
    (pq : 10 ≤ q) (eq : e*(q+6) ≤ 2) (small : 10^6*M^2*E ≤ e) :
    300*E ≤ e/(2*M+1) ∧
    6*E+1/(100*M)+M*(q+6)*(102*E) ≤ 1/(2*M+1) ∧
    13000*3000000/M^12 ≤ 1/(100*M) ∧ 1/M^40 ≤ 1/(100*M) := by
  have mp : 0 < M := by linarith
  have a : 10^6*(M*E) ≤ e := by
    linarith only [small,mul_le_mul_of_nonneg_right (show M ≤ M^2 by nlinarith) pe]
  have b : 10^6*M^2*E*(q+6) ≤ 2 :=
    (mul_le_mul_of_nonneg_right small (by linarith : 0 ≤ q+6)).trans eq
  have s : 100*13000*3000000 ≤ M^11 := by
    apply le_trans _ (pow_le_pow_left₀ (by norm_num) pm 11)
    norm_num
  have t : 100 ≤ M^39 := by
    apply le_trans _ (pow_le_pow_left₀ (by norm_num) pm 39)
    norm_num
  refine ⟨?_,?_,?_,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith only [a,pe,mul_le_mul_of_nonneg_right pm pe]
  · have h : 6*E+1/(100*M)+M*(q+6)*(102*E) ≤ 1/(3*M) := by
      apply le_of_mul_le_mul_right _ mp
      rw [add_mul,add_mul,div_mul_eq_mul_div,div_mul_eq_mul_div]
      field_simp
      linarith only [a,b,se]
    exact h.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right s mp.le]
  exact one_div_le_one_div_of_le (by positivity)
    (by linarith only [mul_le_mul_of_nonneg_right t mp.le])

lemma sign {a b : ℝ} (k : ℕ) :
    |(-1:ℝ)^k*a-(-1:ℝ)^k*b|=|a-b| := by
  rw [←mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]

lemma tail {n N : ℕ} (Y w : Fin (n+1) → ℝ) (pw : ∀ j, 0 ≤ w j)
    (sw : (∑ j, w j)=1) (H : Finset (Fin (n+1)))
    (hi : ∀ j ∈ H, 1/2 ≤ |Y j| ∧ |Y j| ≤ 8) (p : Polynomial ℝ)
    (R T : ℕ → Polynomial ℝ) (r : ℤ → ℕ) (sr : ∀ j, r j < n)
    (en : ∀ i < n, (∀ x : ℝ, (R i).eval (-x)=(R i).eval x ∧ (T i).eval (-x) = -(T i).eval x) ∧
      (∑ j, w j*(((R i).eval (Y j))^2+((T i).eval (Y j))^2)) ≤ 8)
    (pN : 1 ≤ N)
    (leak : ∀ x : ℝ, 1/2 ≤ |x| → |x| ≤ 8 → ∀ C : ℝ, 1 ≤ C →
      (∀ y : ℝ, |y|=|x| → ∀ j ∈ Finset.Icc (-(N:ℤ)) (N:ℤ),
        |(R (r j)).eval y|+|(T (r j)).eval y| ≤ C) → |p.eval (x^2)| ≤ 192*C/((N:ℝ)*(1/64))^2) :
    (∑ j ∈ H, w j*(p.eval (Y j^2))^2) ≤ 10^16 := by
  have hs : (∑ j ∈ H, w j) ≤ 1 := (sum_le_sum_of_subset_of_nonneg (subset_univ H)
    (fun j _ _ => pw j)).trans sw.le
  have h : (∑ j ∈ H, w j*(p.eval (Y j^2))^2) ≤ 10^7/((N:ℝ)^3*(1/64)^4) := by
    refine cradle_selected_row_leakage pN (by norm_num : (0:ℝ) < 1/64) H w
      (fun j => p.eval (Y j^2)) (fun j _ => pw j) hs (fun k j => (R (r k)).eval (Y j))
      (fun k j => (T (r k)).eval (Y j)) ?_ ?_
    · intro k _
      apply le_trans _ (en _ (sr k)).2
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
  apply h.trans
  rw [div_le_iff₀ (by positivity)]
  linarith only [one_le_pow₀ (n:=3) m]

end CradleApply

theorem spring_chain_rounded_trial_carriers {n : ℕ} {B : ℝ} {b d : ℕ → ℝ}
    (pn : 10^11 ≤ n) (pb : 16 ≤ B) (c : CradleSegment.Chain (2*n) b)
    (g : CradleSegment.Flat n B b) (f : CradleSegment.Profile n b d)
    {u : Fin (n+1) → ℝ} (inj : Function.Injective (fun j => u j^2)) (u0 : u 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2))
    (i : ℕ) (pi : 1 ≤ i) (si : 2*i ≤ n) (q : ℤ) (pq : 10 ≤ q) (L : ℕ) :
    let a := fun j => (n:ℝ)*B/(2*b (2*j+1))
    let P := fun (h : ℕ) (x : ℝ) => ∑ j ∈ Finset.range h, 2*Real.arcsin (a j*x)
    let D := fun h => ∑ j ∈ Finset.range h, 2*a j
    let S := D n
    let A := (q:ℝ)+Real.sqrt 2
    let e := 1/A
    let τ := D i/S
    let Y := fun j => u j/((n:ℝ)*B)
    let w := fun j => d 0^2*V.p j
    ((q:ℝ)+4)*2^L ≤ S^2 →
    ∃ (p : Fin (n+1) → Polynomial ℝ) (k : ℕ → ℕ),
      (∀ h, (p h).natDegree ≤ h.val) ∧ (∀ h j, (p h).eval (Y j^2)=V.v h j) ∧
      |-e*τ| ≤ e ∧ (∑ l ∈ Finset.range (L+1), (1:ℝ)/2^(k l)) ≤ 1024000 ∧
      ∀ l ≤ L, 1024*k l ≤ l ∧ 1024*k l ≤ L-l ∧
      ∀ J : ℝ, 0 < J → J^2=2^l → 0 < k l →
        let M := (2:ℝ)^(4*k l)
        let K := 2*M+1
        let X := J/S
        let E := 1000000*(1/(n:ℝ)+M*X)
        let I := Finset.Icc (-((2:ℤ)^(4*k l))) ((2:ℤ)^(4*k l))
        let h : Fin (n+1) := ⟨i,by omega⟩
        let t : Fin (n+1) := ⟨n-i,by omega⟩
        10^6*M^2*E ≤ e → ∀ U : ℝ, X^2 ≤ U →
        ∃ (r : ℤ → ℕ) (β : ℤ → ℝ) (Q : ℤ → Polynomial ℝ),
          r 0=1 ∧ Q 0=p t ∧
          (∀ m ∈ I, |β m-(m:ℝ)| ≤ e ∧
            ((r m=0 ∧ (Q m).natDegree ≤ i ∧ (Q m).eval (-U)=0 ∧ (Q m).eval (-(2*U))=0) ∨
             (r m=1 ∧ (Q m).natDegree ≤ n-i)) ∧
            (∀ y : ℝ, |y| ≤ 1 → |(Q m).eval (y^2)| ≤ 10^12) ∧
            ∀ H : Finset (Fin (n+1)), (∀ j ∈ H, 1/2 ≤ |Y j| ∧ |Y j| ≤ 8) →
              (∑ j ∈ H, w j*((Q m).eval (Y j^2))^2) ≤ 10^16) ∧
          ∀ (j : ℕ) (x y v : ℝ), 0 ≤ x → x ≤ M*X → 4*(X/M) ≤ y → y ≤ M*X/4 →
            |P n x-Real.pi*j| ≤ 100*E → |S*(y-x)| ≤ 1 →
            (∃ z : ℤ, A*S*x = Real.pi*((j:ℝ)+2*z+2*v)) → S*(y-x) = -(2*Real.pi*e*v) →
            |(p h).eval (y^2)-Real.cos (P i x + 2*Real.pi*(-e*τ)*v)| ≤ e/K ∧
            ∀ m ∈ I, |(-1:ℝ)^(r m*j)*(Q m).eval (y^2)-
              Real.cos (P i x+2*Real.pi*β m*v)| ≤ (if m=0 then e else 1)/K := by
  intro a P D S A e τ Y w top
  have n1 : 1 ≤ n := by omega
  have pin : i < n := by omega
  have tin : n-i < n := by omega
  have ql : 10 ≤ (q:ℝ) := by exact_mod_cast pq
  have la : 10 ≤ A := by unfold A;linarith [Real.sqrt_nonneg 2]
  have pa : 0 < A := by linarith
  have pe : 0 < e := by unfold e;positivity
  have se : e ≤ 1 := (div_le_one pa).mpr (by linarith)
  have eq : e*((q:ℝ)+6) ≤ 2 := by
    unfold e
    rw [div_mul_eq_mul_div,div_le_iff₀ pa]
    unfold A
    linarith [Real.sqrt_nonneg 2]
  have ha := (spring_chain_quadratic_reflected_phase n1 pb c g).1
  have ps : 0 < S := by
    have hh := (cradle_arcsine_slope_control a ha n le_rfl).1
    change (n:ℝ)/2 ≤ CradleSlope.slope a n 0 at hh
    rw [CradleSlope.zero] at hh
    exact lt_of_lt_of_le (by positivity) hh
  have ih := cradle_arcsine_interval_bounds a ha i pin.le
  have pt : 0 ≤ τ := div_nonneg ih.1 ps.le
  have st : τ ≤ 1 := (div_le_one ps).mpr (by
    have e' : 5*D i ≤ 4*S := ih.2.2.1 si
    linarith)
  have at' : |-e*τ| ≤ e := by
    rw [abs_mul,abs_neg,abs_of_pos pe,abs_of_nonneg pt]
    exact mul_le_of_le_one_right pe.le st
  have pw (j) : 0 ≤ w j := mul_nonneg (sq_nonneg _) (V.pp j).le
  obtain ⟨sw,p,R,T,dp,vp,row⟩ := spring_chain_normalized_carrier_rows pn pb c g f inj u0 V
  obtain ⟨k,hk,system⟩ := spring_chain_quadratic_carrier_system n1 pb c g i pi si q pq L top
  refine ⟨p,k,dp,vp,at',hk,?_⟩
  intro l hl
  obtain ⟨lb,ub,active⟩ := system l hl
  refine ⟨lb,ub,?_⟩
  intro J pj ej pk M K X E I h t small U lu
  have pm : 16 ≤ M := (show (16:ℝ) ≤ 2^4 by norm_num).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
  have mp : 0 < M := by linarith
  have px : 0 < X := div_pos pj ps
  have ep : 0 ≤ E := by unfold E;positivity
  obtain ⟨cz,cm,ct,cn⟩ := CradleApply.costs pm ep se ql eq small
  obtain ⟨sx,χ,band,sc,one,fam⟩ := active J pj ej pk
  change M*X ≤ 1/2 at sx
  have base (j) (hj : j < n) (x : ℝ) (hx : |x| ≤ M*X) :
      |(p (⟨j,hj⟩ : Fin n).castSucc).eval (x^2)-Real.cos (P j x)| ≤ 4*E := by
    have hw := ((row ⟨j,hj⟩).2.2.2.1 x (hx.trans (by linarith))).2.1
    exact hw.trans (by dsimp only [E];linarith only [hx])
  have bj (x : ℝ) (hx : |x| ≤ M*X) :
      |(p t).eval (x^2)-Real.cos (P (n-i) x)| ≤ 4*E := base _ tin x hx
  have bl (x : ℝ) (hx : |x| ≤ 1) : |(p t).eval (x^2)| ≤ 10^12 :=
    (((row ⟨n-i,tin⟩).2.2.2.1 x hx).2.2.2).trans (by norm_num)
  have bh (H : Finset (Fin (n+1))) (_ : ∀ j ∈ H, 1/2 ≤ |Y j| ∧ |Y j| ≤ 8) :
      (∑ j ∈ H, w j*((p t).eval (Y j^2))^2) ≤ 10^16 := by
    apply le_trans _ (show (32:ℝ) ≤ 10^16 by norm_num)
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
      Even (m-z+(r:ℤ)) ∧ |κ m z| ≤ 1 ∧ 1+|(z:ℝ)| ≤ M*((q:ℝ)+6) ∧
      ((r=0 ∧ Q.natDegree ≤ i ∧ Q.eval (-U)=0 ∧ Q.eval (-(2*U))=0) ∨
       (r=1 ∧ Q.natDegree ≤ n-i)) ∧
      (∀ y : ℝ, |y| ≤ 1 → |Q.eval (y^2)| ≤ 10^12) ∧
      (∀ H : Finset (Fin (n+1)), (∀ j ∈ H, 1/2 ≤ |Y j| ∧ |Y j| ≤ 8) →
        (∑ j ∈ H, w j*(Q.eval (Y j^2))^2) ≤ 10^16) ∧
      ∀ y : ℝ, 4*(X/M) ≤ y → y ≤ M*X/4 →
      |Q.eval (y^2)-Real.cos (W m z y)| ≤ 6*E+(if m=0 then 0 else 1/(100*M)) := by
    by_cases hm : m ∈ I
    swap
    · exact ⟨0,0,0,fun h => (hm h).elim⟩
    by_cases mz : m=0
    · subst m
      refine ⟨1,1,p t,fun _ => ⟨fun _ => ⟨rfl,rfl,rfl⟩,by simp,?_,?_,
        Or.inr ⟨rfl,dp t⟩,bl,bh,?_⟩⟩
      · simp only [κ,Int.cast_zero,zero_mul,add_zero,Int.cast_one,abs_le]
        constructor <;> linarith
      · norm_num
        nlinarith
      intro y ly uy
      have py : 0 ≤ y := le_trans (by positivity) ly
      have sy : y ≤ M*X := by linarith [mul_pos mp px]
      rw [show W 0 1 y= -(P n y-P i y) by simp [W],Real.cos_neg,if_pos rfl]
      have hm : |P n y-P i y-P (n-i) y| ≤ 64*y :=
        ((spring_chain_quadratic_reflected_phase n1 pb c g).2 i pin.le y py (sy.trans sx)).2
      apply (abs_sub_le _ (Real.cos (P (n-i) y)) _).trans
      have h := Real.abs_cos_sub_cos_le (P (n-i) y) (P n y-P i y)
      rw [abs_sub_comm (P (n-i) y)] at h
      have e64 : 64*y ≤ E := by unfold E;linarith [show 0 ≤ 1/(n:ℝ) by positivity]
      linarith only [h,hm,e64,bj y (by rw [abs_of_nonneg py];exact sy),ep]
    have sm : |m| ≤ (2:ℤ)^(4*k l) := abs_le.mpr (mem_Icc.mp hm)
    obtain ⟨r,z,rr,par,fz,sz,option⟩ := chosen m mz sm
    rcases option with ⟨rr',near⟩|⟨Q,N,v,dQ,d1,d2,sv,dx,fit⟩
    · refine ⟨r,z,p t,fun _ => ⟨fun h => (mz h).elim,par,sz,fz,Or.inr ⟨rr',dp t⟩,bl,bh,?_⟩⟩
      intro y ly uy
      have py : 0 ≤ y := le_trans (by positivity) ly
      have sy : y ≤ M*X := by linarith [mul_pos mp px]
      have ne : |W m z y-P (n-i) y| ≤ 1/M^40+64*y := near y py sy
      rw [if_neg mz]
      apply (abs_sub_le _ (Real.cos (P (n-i) y)) _).trans
      have hh := Real.abs_cos_sub_cos_le (P (n-i) y) (W m z y)
      rw [abs_sub_comm (P (n-i) y)] at hh
      have e64 : 64*y ≤ E := by unfold E;linarith [show 0 ≤ 1/(n:ℝ) by positivity]
      linarith only [hh,ne,e64,cn,bj y (by rw [abs_of_nonneg py];exact sy),ep]
    have sn (j : ℤ) : v j < n := by
      apply (sv j).trans_le
      split <;> omega
    have low (y : ℝ) (hy : |y| ≤ 1) :
        |Q.eval (y^2)-χ |y| *Real.cos (W m z |y|)| ≤ 4*E+1/(100*M) := by
      apply le_trans _ (add_le_add (le_refl _) ct)
      refine (fit y (by linarith) 3000000 (by norm_num) ?_).1
      intro x hx j _
      exact ((row ⟨v j,sn j⟩).2.2.2.1 x (hx.le.trans hy)).2.2.1
    refine ⟨r,z,Q,fun _ => ⟨fun h => (mz h).elim,par,sz,fz,?_,?_,?_,?_⟩⟩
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
      apply CradleApply.tail Y w pw sw H hi Q R T v sn (fun j hj =>
        ⟨(row ⟨j,hj⟩).2.2.1,(row ⟨j,hj⟩).2.2.2.2.1⟩) pn'
      intro x lx ux C pc cc
      apply (fit x ux C pc cc).2 _ (by norm_num)
      intro y hy
      by_contra yn
      have sy : |y| ≤ M*X/2 := (band _ yn).2
      linarith [(abs_le.mp hy).2]
    intro y ly uy
    have py : 0 ≤ y := le_trans (by positivity) ly
    have sy : |y| ≤ 1 := by rw [abs_of_nonneg py];linarith
    have err := low y sy
    rw [abs_of_nonneg py,one y ly uy,one_mul] at err
    rw [if_neg mz]
    linarith
  choose r z Q spec using pick
  let β := fun m => (m:ℤ) - e*κ m (z m)
  have hz : (0:ℤ) ∈ I := mem_Icc.mpr ⟨neg_nonpos.mpr (by positivity),by positivity⟩
  obtain ⟨r0,_,q0⟩ := (spec 0 hz).1 rfl
  refine ⟨r,β,Q,r0,q0,?_,?_⟩
  · intro m hm
    obtain ⟨_,_,sk,_,opts,su,sh,_⟩ := spec m hm
    refine ⟨?_,opts,su,sh⟩
    unfold β
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_of_pos pe]
    exact mul_le_of_le_one_right pe.le sk
  intro j x y v lx ux ly uy quant jump grid shift
  have py : 0 ≤ y := le_trans (by positivity) ly
  have sy : y ≤ M*X := by linarith [mul_pos mp px]
  have extra : 100*E+2*(M*X)^2*|S*(y-x)| ≤ 102*E := by
    have h : (M*X)^2 ≤ E := by
      have np : 0 ≤ 1/(n:ℝ) := by positivity
      unfold E
      nlinarith [mul_pos mp px]
    linarith only [h,mul_le_of_le_one_right (by positivity : 0 ≤ 2*(M*X)^2) jump]
  have phase (m l : ℤ) (s : ℕ) (par : Even (m-l+(s:ℤ))) :
      |(-1:ℝ)^(s*j)*Real.cos (W m l y) -
        Real.cos (P i x+2*Real.pi*((m:ℝ)-e*κ m l)*v)| ≤ (1+|(l:ℝ)|)*(102*E) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left extra (by positivity))
    exact cradle_rounded_carrier_phase a ha i pin.le m l s j par sx lx ux py sy ps quant grid shift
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
  obtain ⟨center,par,_,fz,_,_,_,waves⟩ := spec m hm
  apply (abs_sub_le _ ((-1:ℝ)^(r m*j)*Real.cos (W m (z m) y)) _).trans
  rw [CradleApply.sign]
  apply (add_le_add (waves y ly uy) (phase m (z m) (r m) par)).trans
  by_cases h0 : m=0
  · rw [if_pos h0,if_pos h0,(center h0).2.1,Int.cast_one,abs_one]
    apply le_trans _ cz
    linarith
  rw [if_neg h0,if_neg h0]
  exact (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right fz (by positivity))).trans cm
