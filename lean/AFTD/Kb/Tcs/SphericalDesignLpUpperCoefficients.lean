import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.Op4040OddOrderLift
import AFTD.Kb.Tcs.SphericalDesignLpValues
import AFTD.Kb.Tcs.Op4040OptimizerLowBand
import AFTD.Kb.Tcs.Op4040ZonalLowering
import AFTD.Kb.Tcs.SphericalDesignLpContactIff
import AFTD.Kb.Tcs.SphericalDesignLpBounded

/-!
# spherical_design_lp_upper_coefficients

Topic: combinatorics   Node: e526e2cfe94b

Provenance: original. Related work: OP-4040, IN-2720. Ordinary spherical design linear program as in arXiv:2612.00830, for the unrestricted radial question extending arXiv:2612.17520. See the spherical case of the conjecture before (16) in https://doi.org/10.22405/2226-8383-2024-25-4-53-73.

For natural numbers d, p and m with d ≥ 2, p ≥ 2 and m ≥ p, let f be a sequence of real coefficients with f(0) = 1 and f(k) ≤ 0 for every p < k ≤ m. Assume the normalized zonal expansion F through degree m in dimension d is nonnegative on the closed interval [−1,1]. Assume F(1) is the greatest element (IsGreatest, including membership) of spherical_design_lp_values d p, the design LP objective values over all finite cutoffs. Then f(p)>0, f(p−1)≥0, and if p+1≤m then f(p+1)=0.
-/

open Finset ZonalShift
namespace DesignBorder
set_option maxHeartbeats 2400000
set_option maxRecDepth 4600
noncomputable section

def sh (d : ℕ) (a : ℝ) (g : ℕ → ℝ) (j : ℕ) :=
  a*g j + (if j=0 then 0 else up d (j-1)*g (j-1)) + (1-up d (j+1))*g (j+1)

lemma raise (d m : ℕ) (hd : 2 ≤ d) (a : ℝ) (g : ℕ → ℝ) (h : ∀ j, m < j → g j=0) :
    (∀ j, m+1 < j → sh d a g j=0) ∧
    ∀ z, spherical_zonal_series d (m+1) (sh d a g) z = (a+z)*spherical_zonal_series d m g z := by
  constructor
  · intro j hj
    simp [sh,h j (by omega),h (j-1) (by omega),h (j+1) (by omega)]
  intro z
  have ext : spherical_zonal_series d (m+1) g z = spherical_zonal_series d m g z := by
    rw [spherical_zonal_series_eq_sum_term,sum_range_succ,h (m+1) (by omega),zero_mul,add_zero,
      spherical_zonal_series_eq_sum_term]
  calc
    _ = spherical_zonal_series d (m+1) (ZonalShift.lift d g) z +
        (a-1)*spherical_zonal_series d (m+1) g z := by
      simp only [spherical_zonal_series_eq_sum_term,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      unfold sh ZonalShift.lift
      ring
    _ = _ := by rw [twice _ _ hd _ h,ext];ring

lemma neg (d j : ℕ) (hd : 2 ≤ d) (j1 : 0 < j) (a : ℝ) (ha : 0 ≤ a) (g : ℕ → ℝ)
    (hj : g j ≤ 0) (hk : g (j+1) ≤ 0) :
    sh d a g j ≤ up d (j-1)*g (j-1) := by
  rw [sh,if_neg j1.ne']
  have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (ups d (j+1) hd).2) hk
  linarith only [h,mul_nonpos_of_nonneg_of_nonpos ha hj]

lemma rotate (d p n : ℕ) (hd : 2 ≤ d) (U g : ℕ → ℝ) (u0 : U 0=1)
    (hu : ∀ k, 1 ≤ k → 0 ≤ U k ∧ (k ≤ p → U k=0))
    (hg : ∀ k, p < k → g k ≤ 0) (np : p < n) :
    ∑ k ∈ range (n+1), g k*U k ≤ g 0 + g (p+1)*U (p+1) := by
  let t := ({0,p+1} : Finset ℕ)
  have sub : t ⊆ range (n+1) := by
    intro i hi
    simp [t] at hi
    simp only [mem_range];omega
  rw [← sum_sdiff sub]
  have ne : (0:ℕ) ≠ p+1 := by omega
  rw [show (∑ k ∈ t, g k*U k) = g 0 + g (p+1)*U (p+1) by simp [t,ne,u0]]
  apply add_le_of_nonpos_left
  refine sum_nonpos fun i hi => ?_
  have h := (mem_sdiff.mp hi).2
  simp [t] at h
  have m := hu i (by omega)
  rcases le_or_gt i p with le|gt
  · simp [m.2 le]
  exact mul_nonpos_of_nonpos_of_nonneg (hg _ gt) m.1

lemma swap (d n : ℕ) {ι : Type} (s : Finset ι) (w z : ι → ℝ) (g : ℕ → ℝ) :
    (∑ i ∈ s, w i*spherical_zonal_series d n g (z i)) =
      ∑ k ∈ range (n+1), g k*(∑ i ∈ s,w i*spherical_zonal_term d k (z i)) := by
  simp only [spherical_zonal_series_eq_sum_term,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring

lemma lead (d p m : ℕ) (hd : 2 ≤ d) (hp : 2 ≤ p) (hm : p ≤ m)
    (f U : ℕ → ℝ) (hf : f 0=1) (ht : ∀ j, p < j → f j ≤ 0)
    (hc : ∀ j, m < j → f j=0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (u0 : U 0=1) (hu : ∀ k, 1 ≤ k → 0 ≤ U k ∧ (k ≤ p → U k=0))
    (h1 : (∑ k ∈ range (m+1+1), sh d 0 f k*U k)=1) :
    0 < f p ∧ 0 < U (p+1) := by
  have lo : sh d 0 f 0 < 1 := by
    have sc := DesignMass.first d hd
    rw [DesignMass.scale,DesignMass.scale,show up d 0=1 by simp [up],one_mul,div_one] at sc
    have e : sh d 0 f 0 = f 1/d := by simp [sh,sc,div_eq_mul_inv,mul_comm]
    rw [e]
    by_contra! bad
    have he : spherical_zonal_series d (m+1) f = spherical_zonal_series d m f := by
      ext z
      rw [spherical_zonal_series_eq_sum_term,sum_range_succ,hc (m+1) (by omega),zero_mul,
        add_zero,spherical_zonal_series_eq_sum_term]
    have t := DesignMass.compare d (m+1) (p+1) hd (by omega) (by omega) f hf (by rwa [he])
    have dr : (2:ℝ) ≤ d := by exact_mod_cast hd
    have pp : 0 < ((p+1:ℕ):ℝ) := by positivity
    have a := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (d:ℝ)-1 by linarith)
        (mul_nonpos_of_nonneg_of_nonpos (DesignMass.positiveScale d hd (p+1)).le (ht (p+1) (by omega)))
    have b := mul_nonpos_of_nonneg_of_nonpos
      (mul_pos pp (show 0 < ((p+1:ℕ):ℝ)+d-2 by linarith)).le (sub_nonpos.mpr bad)
    linarith only [a,b,t,dr]
  by_cases ok : 0 < f p ∧ 0 < U (p+1)
  · exact ok
  have x : ∀ k, p < k → sh d 0 f k * U k ≤ 0 := by
    intro k hk
    have s := neg d k hd (by omega) 0 le_rfl f (ht k hk) (ht _ (by omega))
    have u := (hu k (by omega)).1
    rcases eq_or_lt_of_le (show p+1 ≤ k by omega) with rfl|l
    · by_cases y : 0 < f p
      · have eq : U (p+1) = 0 := le_antisymm (not_lt.mp (fun b => ok ⟨y,b⟩)) u
        simp [eq]
      exact mul_nonpos_of_nonpos_of_nonneg
        (s.trans (mul_nonpos_of_nonneg_of_nonpos (ups d _ hd).1.le (not_lt.mp y))) u
    exact mul_nonpos_of_nonpos_of_nonneg
      (s.trans (mul_nonpos_of_nonneg_of_nonpos (ups d _ hd).1.le (ht _ (by omega)))) u
  rw [sum_range_succ',u0,mul_one] at h1
  have h : (∑ k ∈ range (m+1),sh d 0 f (k+1)*U (k+1)) ≤ 0 := by
    refine sum_nonpos fun k _ => ?_
    rcases le_or_gt (k+1) p with le|gt
    · simp [(hu (k+1) (by omega)).2 le]
    exact x _ gt
  exfalso
  linarith only [h,h1,lo]

lemma beside (d p m : ℕ) (hd : 2 ≤ d) (hp : 2 ≤ p) (hm : p ≤ m)
    (f U : ℕ → ℝ) (hf : f 0=1) (ht : ∀ j, p < j → f j ≤ 0)
    (hc : ∀ j, m < j → f j=0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (u0 : U 0=1) (hu : ∀ k, 1 ≤ k → 0 ≤ U k ∧ (k ≤ p → U k=0))
    (cp : ∀ k, 1 ≤ k → f k ≠ 0 → U k=0) (pu : 0 < U (p+1))
    {ι : Type} (s : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ |z i| ≤ 1 ∧ (z i = 1 ∨ spherical_zonal_series d m f (z i)=0))
    (us : ∀ k, U k=∑ i ∈ s,w i*spherical_zonal_term d k (z i)) :
    0 ≤ f (p-1) := by
  by_contra! bad
  let a : ℝ := if p%2=0 then 0 else 1
  have ha : 0 ≤ a := by unfold a;split <;> norm_num
  let e (k : ℕ) := if k%2=p%2 then 0 else f k
  have ec : ∀ j, m < j → e j=0 := by intro j hj;simp [e,hc j hj]
  let E := spherical_zonal_series d m e
  let F := spherical_zonal_series d m f
  have e0 : e 0 = a := by simp [e,a,hf,eq_comm]
  have val (x : ℝ) : E x = (F x+(2*a-1)*F (-x))/2 := by
    simp only [E,F,spherical_zonal_series_eq_sum_term,mul_sum,← sum_add_distrib,
      div_eq_mul_inv,sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [parity d k hd]
    unfold e a
    split_ifs <;> first | omega | ring
  have test (g : ℕ → ℝ) (h : ∀ k, f k=0 → g k=0) :
      (∑ i ∈ s,w i*spherical_zonal_series d m g (z i))=g 0 := by
    rw [swap,sum_range_succ']
    simp only [← us,u0,mul_one]
    have zero (k : ℕ) : g (k+1)*U (k+1)=0 := by
      by_cases x : f (k+1)=0
      · rw [h _ x,zero_mul]
      rw [cp _ (by omega) x,mul_zero]
    simp [zero]
  let b := sh d a e
  let c := sh d a b
  obtain ⟨bc,bv⟩ := raise d m hd a e ec
  have cv := (raise d (m+1) hd a b bc).2
  have ev : ∀ x, spherical_zonal_series d (m+1+1) c x = (a+x)^2*E x := by
    intro x
    rw [cv,bv]
    unfold E
    ring
  have high (k : ℕ) (hk : p-1 ≤ k) : e k ≤ 0 := by
    unfold e
    split
    · exact le_rfl
    rcases eq_or_lt_of_le hk with rfl|l
    · exact bad.le
    exact ht k (by omega)
  have bh (k : ℕ) (hk : p ≤ k) : b k ≤ 0 := by
    exact (neg d k hd (by omega) a ha e (high _ (by omega)) (high _ (by omega))).trans
      (mul_nonpos_of_nonneg_of_nonpos (ups d _ hd).1.le (high _ (by omega)))
  have ch (k : ℕ) (hk : p < k) : c k ≤ 0 := by
    exact (neg d k hd (by omega) a ha b (bh _ (by omega)) (bh _ (by omega))).trans
      (mul_nonpos_of_nonneg_of_nonpos (ups d _ hd).1.le (bh _ (by omega)))
  have bp : b p < 0 := by
    refine lt_of_le_of_lt (neg d p hd (by omega) a ha e (high _ (by omega)) (high _ (by omega)))
      (mul_neg_of_pos_of_neg (ups d _ hd).1 ?_)
    rwa [show e (p-1) = f (p-1) by unfold e;rw [if_neg (by omega)]]
  have cn : c (p+1) < 0 :=
    lt_of_le_of_lt (neg d (p+1) hd (by omega) a ha b (bh _ (by omega)) (bh _ (by omega)))
      (mul_neg_of_pos_of_neg (ups d _ hd).1 bp)
  have lt : (∑ i ∈ s,w i*((a+z i)^2*E (z i))) < c 0 := by
    simp only [←ev,swap,←us]
    exact lt_of_le_of_lt (rotate d p (m+1+1) hd U c u0 hu ch (by omega))
      (add_lt_of_neg_right _ (mul_neg_of_neg_of_pos cn pu))
  have ee : (∑ i ∈ s,w i*E (z i))=a := (test e (by intro k h;simp [e,h])).trans e0
  by_cases ep : p%2=0
  · have a0 : a=0 := if_pos ep
    have cz : c 0=0 := by
      have e2 : e 2=0 := by simp [e,ep]
      simp [c,b,sh,a0,e0,e2]
    have le : (∑ i ∈ s,w i*E (z i)) ≤ ∑ i ∈ s,w i*((a+z i)^2*E (z i)) := by
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi).1
      rw [a0,zero_add]
      rcases (hw i hi).2.2 with h|h
      · simp [h]
      have x : F (z i)=0 := h
      have n := hF (-z i) (by simpa using (hw i hi).2.1)
      have ez : E (z i) ≤ 0 := by rw [val,a0,x];unfold F;linarith
      have u := abs_le.mp (hw i hi).2.1
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1-(z i)^2 by nlinarith [u.1,u.2]) ez]
    linarith only [ee,le,lt,cz,a0]
  have a1 : a=1 := if_neg ep
  have le : (∑ i ∈ s,w i*(2*F (z i))) ≤ ∑ i ∈ s,w i*((a+z i)^2*E (z i)) := by
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi).1
    have n : 0 ≤ F (-z i) := hF (-z i) (by simpa using (hw i hi).2.1)
    rw [val,a1]
    rcases (hw i hi).2.2 with h|h
    · rw [h] at n ⊢
      linarith
    have x : F (z i)=0 := h
    rw [x,mul_zero]
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have ff : (∑ i ∈ s,w i*(2*F (z i)))=2 := by
    simp only [mul_left_comm _ (2:ℝ),←mul_sum]
    rw [show (∑ i ∈ s,w i*F (z i))=1 from (test f (fun _ h => h)).trans hf];ring
  have c0 : c 0 ≤ 2 := by
    have b0 : b 0=1 := by
      have e1 : e 1=0 := by unfold e;rw [if_pos (by omega)]
      simp [b,sh,a1,e0,e1]
    have hb : DesignMass.Rep d (fun z => (a+z)*E z) 1 := ⟨m+1,b,b0,bv⟩
    have hh : DesignMass.Rep d (fun z => (a+z)^2*E z) (c 0) := ⟨m+1+1,c,rfl,ev⟩
    have v := DesignMass.positive d hd (DesignMass.add d hb hh 2 (-1)) (by
      intro x hx
      have n : 0 ≤ E x := by
        rw [val,a1]
        unfold F
        linarith only [hF x hx,hF (-x) (by simpa using hx)]
      rw [a1]
      have u := abs_le.mp hx
      nlinarith only [mul_nonneg (show 0 ≤ 1-x^2 by nlinarith [u.1,u.2]) n])
    linarith only [v]
  linarith only [c0,ff,le,lt]
end
end DesignBorder

open Finset DesignBorder
set_option maxHeartbeats 2400000

theorem spherical_design_lp_upper_coefficients (d p m : ℕ) (hd : 2 ≤ d) (hp : 2 ≤ p)
    (hm : p ≤ m) (f : ℕ → ℝ) (hf : f 0=1)
    (ht : ∀ j, p < j → j ≤ m → f j ≤ 0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (best : IsGreatest (spherical_design_lp_values d p) (spherical_zonal_series d m f 1)) :
    0 < f p ∧ 0 ≤ f (p-1) ∧ (p+1 ≤ m → f (p+1)=0) := by
  obtain ⟨ι,s,w,z,hw,hw1,_,hu⟩ :=
    (spherical_design_lp_contact_iff d p m hd f hf ht hF).mp best
  let U (k : ℕ) := ∑ i ∈ s,w i*spherical_zonal_term d k (z i)
  have u0 : U 0=1 := by simp [U,(spherical_zonal_term_one d 0 hd).2,hw1]
  have un (k) (hk : 1 ≤ k) : 0 ≤ U k ∧ (k ≤ p → U k=0) :=
    ⟨(hu k hk).1,fun h => (hu k hk).2 (.inl h)⟩
  let g (k : ℕ) := if k ≤ m then f k else 0
  have g0 : g 0=1 := by simp [g,hf]
  have eg : spherical_zonal_series d m g = spherical_zonal_series d m f :=
    funext (DesignMass.extend d m m le_rfl f)
  have gc (k) (hk : m < k) : g k=0 := if_neg (by omega)
  have gt (k) (hk : p < k) : g k ≤ 0 := by
    unfold g
    split
    · exact ht _ hk (by assumption)
    exact le_rfl
  have cp (k) (hk : 1 ≤ k) (h : g k ≠ 0) : U k=0 := by
    have km : k ≤ m := le_of_not_gt (fun b => h (gc k b))
    exact (hu k hk).2 (.inr ⟨km,by rwa [show f k=g k from (if_pos km).symm]⟩)
  have wg : ∀ i ∈ s, 0 ≤ w i ∧ |z i| ≤ 1 ∧ (z i = 1 ∨ spherical_zonal_series d m g (z i)=0) := by
    rwa [eg]
  have hG : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m g z := by rwa [eg]
  have h1 : (∑ k ∈ range (m+1+1), sh d 0 g k*U k)=1 := by
    unfold U
    rw [←DesignBorder.swap]
    have e : (∑ i ∈ s,w i*spherical_zonal_series d (m+1) (sh d 0 g) (z i)) =
        ∑ i ∈ s,w i*spherical_zonal_series d m g (z i) := by
      refine sum_congr rfl fun i hi => ?_
      rw [(DesignBorder.raise d m hd 0 g gc).2]
      rcases (wg i hi).2.2 with h|h <;> simp [h]
    rw [e,DesignBorder.swap,sum_range_succ']
    change (∑ k ∈ range m,g (k+1)*U (k+1))+g 0*U 0=1
    have v (k : ℕ) : g (k+1)*U (k+1)=0 := by
      by_cases h : g (k+1)=0
      · simp [h]
      rw [cp _ (by omega) h,mul_zero]
    simp [v,g0,u0]
  obtain ⟨top,pu⟩ := lead d p m hd hp hm g U g0 gt gc hG u0 un h1
  have second := beside d p m hd hp hm g U g0 gt gc hG u0 un cp pu s w z wg (fun _ => rfl)
  rw [show g p=f p by exact if_pos hm] at top
  rw [show g (p-1)=f (p-1) by exact if_pos (by omega)] at second
  refine ⟨top,second,fun h => ?_⟩
  by_contra hne
  exact pu.ne' ((hu (p+1) (by omega)).2 (.inr ⟨h,hne⟩))
