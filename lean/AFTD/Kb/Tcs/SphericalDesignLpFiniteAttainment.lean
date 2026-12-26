import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalTailEnergy
import AFTD.Kb.Tcs.SphericalDesignLpBounded
import AFTD.Kb.Tcs.Op4040FixedCutoffOptimum
import AFTD.Kb.Tcs.Op4040OptimizerLowBand
import AFTD.Kb.Tcs.Op4040OddOrderLift
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.Op4040ZonalLowering
import AFTD.Kb.Tcs.Op4040ZonalVariation
import AFTD.Kb.Tcs.SphericalDesignLpValues
import AFTD.Kb.Tcs.Op4040ZonalZeroMean
import AFTD.Kb.GameTheoryEconomics.LoomisLamBAuxContinuous
import AFTD.Kb.GameTheoryEconomics.LoomisMuBAuxContinuous
import AFTD.Kb.GameTheoryEconomics.MinimaxLoomisLamAuxContinuous
import AFTD.Kb.GameTheoryEconomics.MinimaxLoomisMuAuxContinuous

/-!
# spherical_design_lp_finite_attainment

Topic: combinatorics   Node: be340cf62986

Provenance: original. Related work: OP-4040, IN-2720. The ordinary spherical design program used in arXiv:2612.00830, for the extension of arXiv:2612.17520. Addresses polynomial existence in the conjecture before (16) of https://doi.org/10.22405/2226-8383-2024-25-4-53-73 in the spherical equal-parameter case, where that paper's Theorem 1 requires strict parameter inequality. Reuses spherical_zonal_tail_energy from OP-4252 and the parity lift and fixed-degree optimizer from OP-4040.

For every integer dimension d at least three and every natural strength p (including zero), there is a cutoff m at least p and a real zonal polynomial g through m, with constant coefficient one, coefficients in degrees p+1 through m nonpositive and values nonnegative on the closed interval from minus one to one, with the following property. Every absolutely summable real coefficient sequence f with constant coefficient one, nonpositive coefficients above p and nonnegative zonal sum everywhere on that interval has sum of coefficients at most g(1). In case of equality f vanishes in every degree j above m for which p is even or j is even. The zonal terms are normalized to one at one.
-/

open Finset Filter ZonalShift
namespace DesignCut
set_option maxHeartbeats 2400000
set_option maxRecDepth 4600

lemma absMode (d : ℕ) (hd : 2 ≤ d) (z : ℝ) (hz : |z| ≤ 1) (j : ℕ) :
    |spherical_zonal_term d j z| ≤ 1 := by
  rcases hz.eq_or_lt with h|h
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with h|h
    · rw [h,(spherical_zonal_term_one d j hd).1,abs_one]
    rw [h,parity d j hd 1,(spherical_zonal_term_one d j hd).1]
    split <;> norm_num
  rcases DesignMass.energy d hd z hz j with v|e
  · have hx : 0 < 1-z^2 := by nlinarith [(abs_lt.mp h).1,(abs_lt.mp h).2]
    have m : (spherical_zonal_term d j z)^2 ≤ (1:ℝ)^2 := by
      apply le_of_mul_le_mul_left _ hx
      linarith only [v,sq_nonneg (spherical_zonal_term d (j-1) z-z*spherical_zonal_term d j z)]
    simpa using sq_le_sq.mp m
  rw [e,(spherical_zonal_term_one d 0 hd).2,abs_one]

lemma cover (d : ℕ) (hd : 3 ≤ d) (Q : ℝ → ℝ) (hc : Continuous Q)
    (hq : ∀ x : ℝ, |x| ≤ 1 → 0 < Q x) (lo : 1 < Q (-1)) (hi : 1 < Q 1) :
    ∃ n : ℕ, ∀ j : ℕ, n < j → ∀ x : ℝ, |x| ≤ 1 → 0 ≤ spherical_zonal_term d j x + Q x := by
  let S := Set.Icc (-1:ℝ) 1 ∩ {x | Q x ≤ 1}
  have compact : IsCompact S := isCompact_Icc.inter_right (isClosed_le hc continuous_const)
  have inside (x : ℝ) (h : x ∈ S) : |x| < 1 := by
    refine (abs_le.mpr h.1).lt_of_ne ?_
    have aux : |x| = 1 → x=1 ∨ x= -1 := (abs_eq (by norm_num)).mp
    intro he
    rcases aux he with rfl|rfl
    · exact hi.not_ge h.2
    exact lo.not_ge h.2
  let U (k : ℕ) := {x | DesignTail.E d x k < (1-x^2)*Q x^2}
  have op (k) : IsOpen (U k) := by
    have z (j) := (ZonalShift.smooth d j).continuous
    unfold U DesignTail.E
    apply isOpen_lt <;> fun_prop
  have cov : S ⊆ ⋃ k, U k := by
    intro x hx
    have h := inside x hx
    have a : 0 < 1-x^2 := by nlinarith [(abs_lt.mp h).1,(abs_lt.mp h).2]
    have b := hq x h.le
    have c : 0 < (1-x^2)*Q x^2 := mul_pos a (sq_pos_of_pos b)
    obtain ⟨k,hk⟩ := (DesignTail.tends d hd x a _ (half_pos c)).exists
    exact Set.mem_iUnion.mpr ⟨k,hk.trans_lt (half_lt_self c)⟩
  obtain ⟨s,hs⟩ := compact.elim_finite_subcover U op cov
  refine ⟨s.sup id,?_⟩
  intro j hj x hx
  rcases le_total (Q x) 1 with l|l
  · have hx' : x ∈ S := ⟨abs_le.mp hx,l⟩
    obtain ⟨k,hk,hu⟩ := Set.mem_iUnion₂.mp (hs hx')
    have test : DesignTail.E d x k < (1-x^2)*Q x^2 := hu
    have kj : k < j := lt_of_le_of_lt (le_sup (f:=id) hk) hj
    have val := (spherical_zonal_tail_energy d hd x (inside x hx') _ (hq x hx)).2 k test.le j kj
    linarith only [(abs_le.mp val).1]
  linarith only [(abs_le.mp (absMode d (by omega) x hx j)).1,l]

lemma restrictEven (d m : ℕ) (hd : 2 ≤ d) (f : ℕ → ℝ) (z : ℝ) :
    spherical_zonal_series d m (fun k => if k%2=0 then f k else 0) z =
      (spherical_zonal_series d m f z+spherical_zonal_series d m f (-z))/2 := by
  simp only [spherical_zonal_series_eq_sum_term,←sum_add_distrib,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun k hk => ?_
  rw [parity d k hd z]
  by_cases b : k%2=0 <;> simp [b] <;> ring

noncomputable def factor (p : ℕ) : ℝ := if p%2=0 then 1 else 2

lemma price (d p : ℕ) (hd : 2 ≤ d) :
    let L := sSup (spherical_design_lp_values d p)
    ∃ (n : ℕ) (q : ℕ → ℝ), 0 < q 0 ∧
      (∀ j : ℕ, j%2 ≠ 0 → q j = 0) ∧
      (∀ j : ℕ, p < j → j ≤ n → q j ≤ 0) ∧
      (∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d n q z) ∧
      0 < spherical_zonal_series d n q 1 ∧
      q 0 * L < 2 * factor p * spherical_zonal_series d n q 1 := by
  intro L
  obtain ⟨one,bdd⟩ := spherical_design_lp_bounded d p hd
  have lo : 1 ≤ L := le_csSup bdd one
  let a := ((d:ℝ)-1)/(((p+1:ℕ):ℝ)*(((p+1:ℕ):ℝ)+d-2))
  have dr : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have pr : 1 ≤ ((p+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ p+1 by omega)
  have den : 0 < ((p+1:ℕ):ℝ)*(((p+1:ℕ):ℝ)+d-2) := mul_pos (by linarith) (by linarith)
  have ap : 0 < a := div_pos (by linarith) den
  have lp : 0 < L := by linarith
  have gap : max (L/2) ((2-a)*L/2) < L :=
    max_lt (by linarith) (by nlinarith [mul_pos ap lp])
  obtain ⟨y,⟨m,f,hf,ht,hF,ey⟩,hy⟩ := exists_lt_of_lt_csSup (Set.nonempty_of_mem one) gap
  obtain ⟨yl,ya⟩ := max_lt_iff.mp hy
  by_cases he : p%2=0
  · let M := m+p+1
    let g (k : ℕ) := if k ≤ m then f k else 0
    have eg : spherical_zonal_series d M g = spherical_zonal_series d m f :=
      funext (DesignMass.extend d m M (by unfold M;omega) f)
    have gt (k : ℕ) (hk : p < k) : g k ≤ 0 := by
      unfold g
      split
      · exact ht _ hk (by assumption)
      exact le_rfl
    have g0 : g 0=1 := by simp [g,hf]
    have gF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d M g z := by rwa [eg]
    have ub : g 1/d ≤ 1-a := by
      have h := DesignMass.compare d M (p+1) hd (by unfold M;omega) (by unfold M;omega) g g0 gF
      have nh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (d:ℝ)-1 by linarith)
        (mul_nonpos_of_nonneg_of_nonpos (DesignMass.positiveScale d hd (p+1)).le (gt (p+1) (by omega)))
      have v : a ≤ 1-g 1/d := (div_le_iff₀ den).mpr (by linarith only [h,nh])
      linarith
    let q := fun k => if k%2=0 then ZonalShift.lift d g k else 0
    have gcut (k : ℕ) (hk : M < k) : g k=0 := if_neg (by unfold M at hk;omega)
    have eq (z : ℝ) : spherical_zonal_series d (M+1) q z =
        ((1+z)*spherical_zonal_series d m f z+(1+ -z)*spherical_zonal_series d m f (-z))/2 := by
      rw [restrictEven d _ hd,twice _ _ hd _ gcut,twice _ _ hd _ gcut,eg]
    have q1 : spherical_zonal_series d (M+1) q 1 = y := by rw [eq,ey];ring
    have qpos (z : ℝ) (hz : |z| ≤ 1) : 0 ≤ spherical_zonal_series d (M+1) q z := by
      rw [eq]
      exact div_nonneg (add_nonneg (mul_nonneg (by linarith [(abs_le.mp hz).1]) (hF z hz))
        (mul_nonneg (by linarith [(abs_le.mp hz).2]) (hF _ (by simpa using hz)))) (by norm_num)
    have q0 : q 0 = 1 + g 1/d := by
      have sc := DesignMass.first d hd
      rw [DesignMass.scale,DesignMass.scale,show up d 0=1 by simp [up],one_mul,div_one] at sc
      simp [q,ZonalShift.lift,g0,sc,div_eq_mul_inv,mul_comm]
    have pos : 0 < q 0 := by
      have r := DesignMass.positive d hd (show DesignMass.Rep d (spherical_zonal_series d (M+1) q) (q 0)
        from ⟨_,q,rfl,fun _ => rfl⟩) qpos
      refine r.lt_of_ne fun e => ?_
      have h := op4040_zonal_zero_mean d (M+1) hd q e.symm qpos
      rw [spherical_zonal_series_eq_sum_term] at q1
      have : (∑ k ∈ range (M+1+1),q k*spherical_zonal_term d k 1)=0 :=
        sum_eq_zero fun k hk => by rw [h k (Nat.le_of_lt_succ (mem_range.mp hk)),zero_mul]
      linarith only [yl,lp,q1,this]
    refine ⟨M+1,q,pos,fun j hj => if_neg hj,?_,qpos,by rw [q1];linarith,?_⟩
    · intro j hj _
      unfold q
      split
      · rename_i h
        rw [ZonalShift.lift,if_neg (by omega)]
        exact add_nonpos (add_nonpos (gt _ hj)
          (mul_nonpos_of_nonneg_of_nonpos (ups d _ hd).1.le (gt _ (by omega))))
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (ups d _ hd).2) (gt _ (by omega)))
      exact le_rfl
    rw [q0,q1,factor,if_pos he]
    linarith only [mul_le_mul_of_nonneg_right ub lp.le,ya]
  let q := fun k => if k%2=0 then f k else 0
  have q1 : y/2 ≤ spherical_zonal_series d m q 1 := by
    rw [restrictEven d m hd,ey]
    linarith [hF (-1) (by simp)]
  refine ⟨m,q,by simp [q,hf],fun j hj => if_neg hj,?_,?_,by linarith,?_⟩
  · intro j hj jm
    unfold q
    split
    · exact ht _ hj jm
    exact le_rfl
  · intro z hz
    rw [restrictEven d _ hd]
    exact div_nonneg (add_nonneg (hF z hz) (hF _ (by simpa using hz))) (by norm_num)
  simp only [q,show 0%2=0 by decide,if_pos,hf,factor,if_neg he] at q1 ⊢
  linarith only [q1,yl]
end DesignCut

open Finset Filter ZonalShift
namespace DesignCut
set_option maxHeartbeats 2600000
set_option maxRecDepth 4500

lemma guardExists (d p : ℕ) (hd : 3 ≤ d) :
    let L := sSup (spherical_design_lp_values d p)
    ∃ (K : ℕ) (r : ℕ → ℝ), p ≤ K ∧ 0 < r 0 ∧ r 0 * L < 2 * factor p ∧
      (∀ j : ℕ, j%2 ≠ 0 → r j = 0) ∧
      (∀ j : ℕ, p < j → j ≤ K → r j ≤ 0) ∧
      1 < spherical_zonal_series d K r 1 ∧
      ∀ j : ℕ, K < j → ∀ x : ℝ, |x| ≤ 1 →
        0 ≤ spherical_zonal_term d j x + spherical_zonal_series d K r x := by
  intro L
  have two : 2 ≤ d := by omega
  obtain ⟨n,q,q0,qe,qt,qn,q1,gap⟩ := price d p two
  let Q := spherical_zonal_series d n q
  have eq : Q (-1) = Q 1 := by
    simp only [Q,spherical_zonal_series_eq_sum_term]
    refine sum_congr rfl fun k hk => ?_
    rw [parity d k two 1]
    split
    · rw [one_mul]
    · rename_i h
      rw [qe k h,zero_mul,zero_mul]
  obtain ⟨one,bdd⟩ := spherical_design_lp_bounded d p two
  have lp : 0 < L := lt_of_lt_of_le zero_lt_one (le_csSup bdd one)
  let a := (2 * factor p * Q 1 - q 0 * L)/(2*L)
  have ap : 0 < a := div_pos (sub_pos.mpr gap) (by positivity)
  have qa : 0 < Q 1 := q1
  let b (k : ℕ) := (q k + if k=0 then a else 0)/Q 1
  have bv (x : ℝ) : spherical_zonal_series d n b x = (Q x+a)/Q 1 := by
    simpa only [zero_mul,zero_add] using liftSeries d n two q q 0 a (Q 1) x
  have hi : 1 < spherical_zonal_series d n b 1 := by
    rw [bv,lt_div_iff₀ qa];linarith
  obtain ⟨N,safe⟩ := cover d hd _ (cont d n b) (by
    intro x hx
    rw [bv]
    exact div_pos (add_pos_of_nonneg_of_pos (qn x hx) ap) qa)
    (by rw [bv,eq,lt_div_iff₀ qa];linarith) hi
  let K := N+n+p
  let r (j : ℕ) := if j ≤ n then b j else 0
  have rv : spherical_zonal_series d K r = spherical_zonal_series d n b :=
    funext (DesignMass.extend d n K (by unfold K;omega) b)
  have r0 : r 0=(q 0+a)/Q 1 := by simp [r,b]
  refine ⟨K,r,by unfold K;omega,by rw [r0];exact div_pos (add_pos q0 ap) qa,?_,?_,?_,
    by rw [rv];exact hi,?_⟩
  · rw [r0,div_mul_eq_mul_div,div_lt_iff₀ qa]
    have e : a*(2*L) = 2*factor p*Q 1-q 0*L := div_mul_cancel₀ _ (by positivity)
    change q 0 * L < 2*factor p*Q 1 at gap
    linarith only [gap,e]
  · intro j hj
    simp [r,b,qe j hj,show j≠0 by omega]
  · intro j hj _
    unfold r
    split
    · rename_i h
      rw [show b j = q j / Q 1 by simp [b,show j ≠ 0 by omega]]
      exact div_nonpos_of_nonpos_of_nonneg (qt j hj h) qa.le
    exact le_rfl
  intro j hj x hx
  rw [rv]
  exact safe j (by unfold K at hj;omega) x hx
end DesignCut

open Finset Filter ZonalShift
namespace DesignCut
set_option maxHeartbeats 2600000
set_option maxRecDepth 4500

lemma conv (d : ℕ) (hd : 2 ≤ d) (f : ℕ → ℝ) (hs : Summable f) (x : ℝ) (hx : |x| ≤ 1) :
    Summable (fun k => f k*spherical_zonal_term d k x) := by
  refine Summable.of_norm_bounded hs.norm fun k => ?_
  rw [norm_mul,Real.norm_eq_abs (spherical_zonal_term d k x)]
  exact mul_le_of_le_one_right (norm_nonneg _) (absMode d hd x hx k)

lemma fold (d p : ℕ) (hd : 2 ≤ d) (f : ℕ → ℝ) (hs : Summable f) (f0 : f 0 = 1)
    (ft : ∀ j : ℕ, p < j → f j ≤ 0)
    (fn : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ ∑' k, f k * spherical_zonal_term d k z) :
    ∃ e : ℕ → ℝ, Summable e ∧ e 0 = 1 ∧ (∀ j : ℕ, p < j → e j ≤ 0) ∧
      (∀ z : ℝ, |z| ≤ 1 → 0 ≤ ∑' k, e k * spherical_zonal_term d k z) ∧
      (∀ k, e k = if p%2=0 ∨ k%2=0 then f k else 0) ∧
      (∑' k, f k) ≤ factor p * ∑' k, e k := by
  by_cases hp : p%2=0
  · exact ⟨f,hs,f0,ft,fn,by simp [hp],by simp [factor,hp]⟩
  let e := fun k => if k%2=0 then f k else 0
  have ev (z : ℝ) (hz : |z| ≤ 1) :
      2*(∑' k,e k*spherical_zonal_term d k z) =
      (∑' k, f k*spherical_zonal_term d k z)+(∑' k, f k*spherical_zonal_term d k (-z)) := by
    rw [←tsum_mul_left,←(conv d hd f hs z hz).tsum_add (conv d hd f hs (-z) (by simpa using hz))]
    apply tsum_congr
    intro k
    rw [parity d k hd z]
    by_cases b : k%2=0 <;> simp [b,e] <;> ring
  refine ⟨e,?_,by simp [e,f0],?_,?_,by simp [e,hp],?_⟩
  · exact Summable.of_norm_bounded hs.norm fun k => by
      unfold e
      split
      · exact le_rfl
      simp
  · intro j hj
    unfold e
    split
    · exact ft j hj
    exact le_rfl
  · intro z hz
    linarith only [ev z hz,fn z hz,fn _ (show |-z| ≤ 1 by simpa using hz)]
  have h := ev 1 (by simp)
  simp only [(spherical_zonal_term_one d _ hd).1,mul_one] at h
  rw [factor,if_neg hp]
  linarith only [h,fn (-1) (by simp)]

lemma unfoldBound (d p K : ℕ) (hd : 2 ≤ d)
    (g : ℕ → ℝ) (g0 : g 0 = 1)
    (gt : ∀ j : ℕ, p < j → j ≤ K → g j ≤ 0)
    (gn : ∀ x : ℝ, |x| ≤ 1 → 0 ≤ spherical_zonal_series d K g x)
    (ge : ∀ j : ℕ, p%2≠0 → j%2≠0 → g j=0)
    (B : ℝ) (best : ∀ h : ℕ → ℝ, h 0 = 1 → (∀ j, p < j → j ≤ K+1 → h j ≤ 0) →
      (∀ x : ℝ, |x| ≤ 1 → 0 ≤ spherical_zonal_series d (K+1) h x) →
      spherical_zonal_series d (K+1) h 1 ≤ B) :
    factor p * spherical_zonal_series d K g 1 ≤ B := by
  let b := fun k => if k ≤ K then g k else 0
  have b0 : b 0=1 := by simp [b,g0]
  have hb (j : ℕ) (hj : p < j) : b j ≤ 0 := by
    unfold b
    split
    · exact gt _ hj (by assumption)
    exact le_rfl
  by_cases hp : p%2=0
  · rw [factor,if_pos hp,one_mul,←DesignMass.extend d K (K+1) (by omega) g]
    apply best b b0 (fun j hj _ => hb j hj)
    intro x hx
    rw [show spherical_zonal_series d (K+1) b x = spherical_zonal_series d K g x from DesignMass.extend d K (K+1) (by omega) g x]
    exact gn x hx
  have bg (j : ℕ) (hj : p ≤ j) : b j ≤ 0 := by
    rcases hj.eq_or_lt with rfl|l
    · simp [b,ge _ hp hp]
    exact hb _ l
  have eb (x : ℝ) : spherical_zonal_series d (K+1) (ZonalShift.lift d b) x =
      (1+x)*spherical_zonal_series d K g x := by
    rw [twice _ _ hd _ (fun i hi => if_neg (by omega : ¬i ≤ K))]
    exact congrArg ((1+x)*·) (DesignMass.extend d K K le_rfl g x)
  have out : spherical_zonal_series d (K+1) (ZonalShift.lift d b) 1 ≤ B := by
    apply best
    · simp [ZonalShift.lift,b,g0,ge 1 hp (by decide)]
    · intro j hj _
      rw [ZonalShift.lift,if_neg (by omega)]
      exact add_nonpos (add_nonpos (bg _ (by omega))
        (mul_nonpos_of_nonneg_of_nonpos (ups d _ hd).1.le (bg _ (by omega))))
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (ups d _ hd).2) (bg _ (by omega)))
    intro x hx
    rw [eb]
    exact mul_nonneg (by linarith [(abs_le.mp hx).1]) (gn x hx)
  rw [eb] at out
  rw [factor,if_neg hp]
  linarith only [out]
end DesignCut

open Finset Filter ZonalShift
namespace DesignCut
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600

lemma cap (d p K : ℕ) (hd : 2 ≤ d) (r : ℕ → ℝ)
    (rp : 0 < r 0) (re : ∀ j : ℕ, j%2 ≠ 0 → r j=0)
    (rt : ∀ j : ℕ, p < j → j ≤ K → r j ≤ 0)
    (rh : 1 < spherical_zonal_series d K r 1)
    (safe : ∀ j : ℕ, K < j → ∀ x : ℝ, |x| ≤ 1 →
        0 ≤ spherical_zonal_term d j x + spherical_zonal_series d K r x)
    (kp : p ≤ K)
    (B : ℝ) (best : ∀ h : ℕ → ℝ, h 0 = 1 → (∀ j, p < j → j ≤ K+1 → h j ≤ 0) →
      (∀ x : ℝ, |x| ≤ 1 → 0 ≤ spherical_zonal_series d (K+1) h x) →
      spherical_zonal_series d (K+1) h 1 ≤ B)
    (cost : r 0 * B < 2 * factor p) (f : ℕ → ℝ) (hs : Summable f) (f0 : f 0=1) (ft : ∀ j : ℕ, p < j → f j ≤ 0)
    (fn : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ ∑' k, f k * spherical_zonal_term d k z) :
    (∑' k, f k) ≤ B ∧ ((∑' k, f k) = B →
      ∀ j : ℕ, K < j → (p%2=0 ∨ j%2=0) → f j=0)
      := by
    obtain ⟨e,es,e0,et,en,ev,ep⟩ := fold d p hd f hs f0 ft fn
    let u (j : ℕ) := -e (j+(K+1))
    have un (j : ℕ) : 0 ≤ u j := neg_nonneg.mpr (et _ (by omega))
    have us : Summable u := ((summable_nat_add_iff (K+1)).mpr es).neg
    let C := ∑' j, u j
    have cp : 0 ≤ C := tsum_nonneg un
    let a := C*r 0+1
    have ap : 0 < a := add_pos_of_nonneg_of_pos (mul_nonneg cp rp.le) one_pos
    let g (j : ℕ) := (C*r j + e j)/a
    have g0 : g 0=1 := by rw [show g 0 = (C*r 0+e 0)/a by rfl,e0];exact div_self ap.ne'
    have gt (j : ℕ) (hj : p < j) (jk : j ≤ K) : g j ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (add_nonpos (mul_nonpos_of_nonneg_of_nonpos cp (rt j hj jk)) (et j hj)) ap.le
    have ge (j : ℕ) (h : p%2≠0) (j1 : j%2≠0) : g j=0 := by
      simp [g,re j j1,ev j,h,j1]
    have gv (x : ℝ) : spherical_zonal_series d K g x =
        (C*spherical_zonal_series d K r x+spherical_zonal_series d K e x)/a := by
      simpa only [ite_self,add_zero] using liftSeries d K hd r e C 0 a x
    have extra (x : ℝ) (hx : |x| ≤ 1) :
        (∑' k, e k * spherical_zonal_term d k x) ≤
          C*spherical_zonal_series d K r x+spherical_zonal_series d K e x := by
      let t := fun k => e k * spherical_zonal_term d k x
      have st : Summable t := conv d hd e es x hx
      rw [←st.sum_add_tsum_nat_add (K+1),add_comm _ (spherical_zonal_series d K e x),
        spherical_zonal_series_eq_sum_term d K e]
      apply add_le_add_right
      unfold C
      rw [←tsum_mul_right]
      refine ((summable_nat_add_iff (K+1)).mpr st).tsum_le_tsum ?_ (us.mul_right _)
      intro j
      have h := mul_nonneg (un j) (safe (j+(K+1)) (by omega) x hx)
      unfold u at h
      unfold t u
      linarith only [h]
    have gn (x : ℝ) (hx : |x| ≤ 1) : 0 ≤ spherical_zonal_series d K g x := by
      rw [gv]
      exact div_nonneg ((en x hx).trans (extra x hx)) ap.le
    have h := unfoldBound d p K hd g g0 gt gn ge B best
    have v : spherical_zonal_series d K e 1 = (∑' k,e k) + C := by
      rw [spherical_zonal_series_eq_sum_term,←es.sum_add_tsum_nat_add (K+1)]
      simp only [(spherical_zonal_term_one d _ hd).1,mul_one,C,u,tsum_neg]
      ring
    rw [gv,v,←mul_div_assoc,div_le_iff₀ ap] at h
    have fp : 0 < factor p := by unfold factor;split <;> norm_num
    have gain := mul_nonneg (mul_nonneg fp.le cp) (sub_nonneg.mpr rh.le)
    unfold a at h
    have hx : (∑' k,f k) + C*(2*factor p-r 0*B) ≤ B := by linarith only [h,ep,gain]
    constructor
    · linarith only [hx,mul_nonneg cp (sub_nonneg.mpr cost.le)]
    intro eq j hj hpar
    by_contra bad
    have uj : 0 < u (j-(K+1)) := by
      rw [show u (j-(K+1))= -e j by unfold u;rw [Nat.sub_add_cancel (by omega)]]
      rw [ev,if_pos hpar]
      exact neg_pos.mpr ((ft _ (by omega)).lt_of_ne bad)
    have pos : 0 < C := us.tsum_pos un _ uj
    linarith only [hx,eq,mul_pos pos (sub_pos.mpr cost)]
end DesignCut

open Finset Filter ZonalShift
set_option maxHeartbeats 2400000

theorem spherical_design_lp_finite_attainment (d p : ℕ) (hd : 3 ≤ d) :
    ∃ (m : ℕ) (g : ℕ → ℝ), p ≤ m ∧ g 0 = 1 ∧
      (∀ j, p < j → j ≤ m → g j ≤ 0) ∧
      (∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m g z) ∧
      ∀ f : ℕ → ℝ, Summable f → f 0 = 1 → (∀ j, p < j → f j ≤ 0) →
        (∀ z : ℝ, |z| ≤ 1 → 0 ≤ ∑' k, f k * spherical_zonal_term d k z) →
        (∑' k, f k) ≤ spherical_zonal_series d m g 1 ∧
        ((∑' k, f k) = spherical_zonal_series d m g 1 →
          ∀ j, m < j → (p%2=0 ∨ j%2=0) → f j = 0) := by
  have two : 2 ≤ d := by omega
  obtain ⟨K,r,kp,rp,cost,re,rt,rh,safe⟩ := DesignCut.guardExists d p hd
  obtain ⟨g,g0,gt,gn,best⟩ := op4040_fixed_cutoff_optimum d p (K+1) two
  have bound := le_csSup (spherical_design_lp_bounded d p two).2
    (show spherical_zonal_series d (K+1) g 1 ∈ spherical_design_lp_values d p from
      ⟨K+1,g,g0,gt,gn,rfl⟩)
  refine ⟨K+1,g,by omega,g0,gt,gn,?_⟩
  intro f hs f0 ft fn
  obtain ⟨ub,top⟩ := DesignCut.cap d p K two r rp re rt rh safe kp _ best
    ((mul_le_mul_of_nonneg_left bound rp.le).trans_lt cost) f hs f0 ft fn
  exact ⟨ub,fun eq j hj h => top eq j (by omega) h⟩
