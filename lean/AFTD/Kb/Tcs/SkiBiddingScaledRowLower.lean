import AFTD.Prelude
import AFTD.Kb.Tcs.SkiBiddingDisjointBandBudget
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# ski_bidding_scaled_row_lower

Topic: online_algorithms   Node: 9a42bdd25138

Provenance: helper lemma. Related work for OP-3623, arXiv:2612.13287, Definitions 6.1 and 6.4, Theorem 6.7 and Section 7. The continuum lower estimate for the two recurrences, using the disjoint band theorem.

For either model put c=1 for ski and 2 for bidding, r=c+2−t², (α,β)=(1+1/r,1/r) for ski or (1,1) for bidding. For each M less than 8π log(2) times 1/3 for ski or 1 for bidding, all sufficiently small positive t and all SharpSki.Rows with these r,α,β satisfy M<n t³, where n is the number of transitions.
-/

namespace SharpSki
open Real Filter Topology Finset intervalIntegral
noncomputable section
set_option maxHeartbeats 1600000

def wt (x y : ℝ) := 1 + max (x^2) (y^2)
lemma wp (x y : ℝ) : 0 < wt x y := by
  have : 0 ≤ max (x^2) (y^2) := le_trans (sq_nonneg _) (le_max_left ..)
  unfold wt
  linarith

def kernel (x : ℝ) := 1/(1+x^2)^2
lemma kc : Continuous kernel := by
  unfold kernel
  fun_prop (disch := intro x; positivity)

lemma primitive (a : ℝ) :
    (∫ x in -a..a, kernel x) = arctan a + a/(1+a^2) := by
  let f := fun x : ℝ => (arctan x + x/(1+x^2))/2
  have der (x : ℝ) : HasDerivAt f (kernel x) x := by
    have y : 1+x^2 ≠ 0 := by positivity
    refine HasDerivAt.congr_deriv (((hasDerivAt_arctan x).add ((hasDerivAt_id' x).div
      (((hasDerivAt_id' x).pow 2).const_add (1:ℝ)) y)).div_const 2) ?_
    unfold kernel
    simp only [Pi.pow_apply]
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => der x) (kc.intervalIntegrable _ _)]
  unfold f
  rw [arctan_neg, neg_sq]
  ring

lemma grid {M : ℝ} (hm : M < π/2) :
    ∃ (n : ℕ) (u : ℕ → ℝ), StrictMono u ∧
      M < ∑ i ∈ range n, (u (i+1) - u i)/(wt (u i) (u (i+1)))^2 := by
  have z : Tendsto arctan atTop (𝓝 (π/2)) := tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  obtain ⟨a,ha,h⟩ := ((eventually_gt_atTop (0:ℝ)).and (z.eventually (lt_mem_nhds hm))).exists
  change M < arctan a at h
  let e := (arctan a - M)/(4*a)
  have pe : 0 < e := div_pos (sub_pos.mpr h) (by positivity)
  have uc := isCompact_Icc.uniformContinuousOn_of_continuous
    (kc.continuousOn (s:=Set.Icc (-a) a))
  obtain ⟨δ,pδ,un⟩ := Metric.uniformContinuousOn_iff.mp uc e pe
  obtain ⟨n,hn⟩ := exists_nat_gt (2*a/δ)
  have pn : (0:ℝ) < n := (show 0 < 2*a/δ by positivity).trans hn
  let b := 2*a/n
  have pb : 0 < b := by unfold b; positivity
  have bd : b < δ := (div_lt_iff₀ pn).mpr (by linarith [(div_lt_iff₀ pδ).mp hn])
  let u := fun i : ℕ => -a+i*b
  have us : StrictMono u := by
    intro i j ij
    unfold u
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast ij) pb) _
  have uz : u 0 = -a := by simp [u]
  have ua : u n = a := by unfold u b; field_simp; ring
  refine ⟨n,u,us,?_⟩
  have st (i : ℕ) : u (i+1)-u i=b := by unfold u;push_cast;ring
  have bound (i : ℕ) (hi : i ∈ range n) :
      (∫ x in u i..u (i+1), kernel x) ≤ (u (i+1)-u i)/(wt (u i) (u (i+1)))^2 + b*e := by
    have h1 := mem_range.mp hi
    have h2 : u i ≤ u (i+1) := (us (Nat.lt_succ_self i)).le
    have h3 : -a ≤ u i := uz ▸ us.monotone (Nat.zero_le i)
    have h4 : u (i+1) ≤ a := ua ▸ us.monotone (show i+1 ≤ n from h1)
    let v := if (u i)^2 ≤ (u (i+1))^2 then u (i+1) else u i
    have vi : v ∈ Set.Icc (u i) (u (i+1)) := by
      unfold v
      split
      · exact ⟨h2,le_rfl⟩
      exact ⟨le_rfl,h2⟩
    have vk : kernel v = 1/(wt (u i) (u (i+1)))^2 := by
      unfold v kernel wt
      split_ifs with hv
      · rw [max_eq_right hv]
      rw [max_eq_left (not_le.mp hv).le]
    have w : (∫ x in u i..u (i+1), kernel x) ≤
        ∫ _ in u i..u (i+1), kernel v + e := by
      apply integral_mono_on h2 (kc.intervalIntegrable _ _) intervalIntegrable_const
      intro x hx
      have xv : dist x v < δ := by
        rw [Real.dist_eq,abs_lt]
        constructor <;> linarith [st i,hx.1,hx.2,vi.1,vi.2]
      have g := un x (show x ∈ Set.Icc (-a) a from ⟨h3.trans hx.1,hx.2.trans h4⟩)
        v (show v ∈ Set.Icc (-a) a from ⟨h3.trans vi.1,vi.2.trans h4⟩) xv
      rw [Real.dist_eq,abs_lt] at g
      linarith
    apply w.trans_eq
    rw [integral_const,smul_eq_mul,st i,vk]
    ring
  have f := sum_le_sum bound
  rw [sum_integral_adjacent_intervals (f:=kernel) (a:=u) (fun _ _ => kc.intervalIntegrable _ _),
    uz,ua,primitive,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at f
  have e1 : (n:ℝ)*(b*e)=(arctan a-M)/2 := by unfold b e; field_simp;ring
  have y : 0 < a/(1+a^2) := by positivity
  linarith
end
end SharpSki

namespace SharpSki
open Real Filter Topology Finset
noncomputable section
set_option maxHeartbeats 1600000

def c (ski : Bool) : ℝ := if ski then 1 else 2
def radius (ski : Bool) (t : ℝ) := c ski + 2 - t^2
def α (ski : Bool) (t : ℝ) := if ski then 1 + 1/radius ski t else 1
def β (ski : Bool) (t : ℝ) := if ski then 1/radius ski t else 1

lemma cp (ski : Bool) : 0 < c ski := by cases ski <;> norm_num [c]
lemma ca (ski : Bool) : ContinuousAt (α ski) 0 := by
  cases ski <;> unfold α radius c <;> simp <;> fun_prop (disch := norm_num)
lemma cb (ski : Bool) : ContinuousAt (β ski) 0 := by
  cases ski <;> unfold β radius c <;> simp <;> fun_prop (disch := norm_num)
lemma rp (ski : Bool) : 0 < radius ski 0 := by cases ski <;> norm_num [radius,c]
lemma cr (ski : Bool) : ContinuousAt (radius ski) 0 := by unfold radius;fun_prop

lemma identity {ski : Bool} {t : ℝ} (r : 0 < radius ski t) (q : ℝ) :
    α ski t*q - (radius ski t-q)*(q-β ski t) =
    (q-c ski)^2 + t^2*(q+1-c ski) := by
  cases ski
  · simp [α,β,c,radius];ring
  · simp only [α,β,if_true]
    field_simp
    unfold radius c
    simp
    ring

lemma band_aux {ski : Bool} {t L U k : ℝ} (pt : 0 < t) (pk : 0 < k)
    (pr : 0 < radius ski t)
    (good : 1+t*|U| < 2*k*(c ski+t*L-β ski t))
    {q : ℝ} (lo : c ski+t*L ≤ q) (hi : q ≤ c ski+t*U) :
    α ski t*q ≤ (radius ski t-q+2*(t^2*(k*wt L U)))*(q-β ski t) := by
  have vs : (q-c ski)^2 ≤ t^2*max (L^2) (U^2) := by
    rcases le_total q (c ski) with h|h
    · apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left ..) (sq_nonneg t))
      rw [← mul_pow, ← neg_sq (q-c ski),← neg_sq (t*L)]
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right ..) (sq_nonneg t))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have b : 0 ≤ max (L^2) (U^2) := (sq_nonneg _).trans (le_max_left ..)
  have z : 1+t*|U| < 2*k*(q-β ski t) := good.trans_le (by gcongr)
  have x := mul_le_mul_of_nonneg_left z.le (show 0 ≤ t^2*wt L U from mul_nonneg (sq_nonneg t) (wp L U).le)
  unfold wt at x ⊢
  linarith only [identity pr q,vs,x,
    mul_le_mul_of_nonneg_left hi (sq_nonneg t),
    mul_nonneg (pow_nonneg pt.le 3) (mul_nonneg b (abs_nonneg U)),
    mul_le_mul_of_nonneg_left (le_abs_self U) (pow_nonneg pt.le 3)]

def lft (ski : Bool) (L t : ℝ) := c ski+t*L
def wid (L U k t : ℝ) := t^2*(k*wt L U)
def rgt (ski : Bool) (L U k t : ℝ) := c ski+t*U-2*wid L U k t
def lead (ski : Bool) (k : ℝ) := log 2 * (c ski + 2) / k^2

lemma evband (ski : Bool) {k : ℝ} (pk : 0 < k) (kc0 : 1 < 2*k*(c ski-β ski 0))
    {L U : ℝ} (lu : L < U) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), band (radius ski t) (α ski t) (β ski t)
      (lft ski L t) (rgt ski L U k t) (wid L U k t) := by
  have p : ∀ᶠ t in 𝓝 (0:ℝ), 0 < lft ski L t :=
    continuousAt_const.eventually_lt (by unfold lft;fun_prop) (by simpa [lft] using cp ski)
  have w : ∀ᶠ t in 𝓝 (0:ℝ), 2*t*(k*wt L U) < U-L :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using sub_pos.mpr lu)
  have u : ∀ᶠ t in 𝓝 (0:ℝ), 1 < radius ski t-rgt ski L U k t-wid L U k t :=
    continuousAt_const.eventually_lt (by unfold radius rgt wid;fun_prop)
      (by simp [radius,rgt,wid])
  have v : ∀ᶠ t in 𝓝 (0:ℝ), 0 < α ski t :=
    continuousAt_const.eventually_lt (ca ski) (by cases ski <;> norm_num [α,radius,c])
  have m : ∀ᶠ t in 𝓝 (0:ℝ), α ski t < radius ski t-rgt ski L U k t :=
    (ca ski).eventually_lt (by unfold radius rgt wid;fun_prop)
      (by cases ski <;> norm_num [α,radius,rgt,wid,c])
  have y : ∀ᶠ t in 𝓝 (0:ℝ), 1+t*|U| < 2*k*(c ski+t*L-β ski t) :=
    ContinuousAt.eventually_lt (by fun_prop)
      (continuousAt_const.mul (ContinuousAt.sub (by fun_prop) (cb ski)))
      (by simpa using kc0)
  have r := continuousAt_const.eventually_lt (cr ski) (rp ski)
  have all := (p.and (w.and (u.and (v.and (m.and (y.and r)))))).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  filter_upwards [all, eventually_mem_nhdsWithin] with t h pt
  obtain ⟨p1,w1,u1,v1,m1,y1,r1⟩ := h
  change 0 < t at pt
  have dp : 0 < wid L U k t := mul_pos (by positivity) (mul_pos pk (wp L U))
  refine ⟨p1,?_,dp,u1.le,v1,m1.le,?_⟩
  · unfold lft rgt wid
    linarith only [mul_lt_mul_of_pos_left w1 pt]
  intro q q0 q1
  apply band_aux pt pk r1 y1
  · change lft ski L t ≤ q
    linarith
  unfold rgt at q1
  linarith

def score (ski : Bool) (L U k t : ℝ) :=
  (U-L-2*t*(k*wt L U)) * log (radius ski t-rgt ski L U k t) *
  (lft ski L t+(radius ski t-rgt ski L U k t-wid L U k t)) / (k*wt L U)^2

lemma value (ski : Bool) (L U k : ℝ) :
    score ski L U k 0 = ((U-L)/(wt L U)^2)*lead ski k := by
  unfold score lft rgt wid radius lead
  rw [show c ski+2-(0:ℝ)^2-(c ski+0*U-2*(0^2*(k*wt L U)))=2 by ring]
  simp only [mul_pow,div_eq_mul_inv,mul_inv]
  ring

lemma sc (ski : Bool) (L U k : ℝ) : ContinuousAt (score ski L U k) 0 := by
  have nz : radius ski 0-rgt ski L U k 0 ≠ 0 := by simp [radius,rgt,wid]
  unfold score
  apply ContinuousAt.div_const
  apply ContinuousAt.mul
  · exact (by fun_prop : ContinuousAt (fun t => U-L-2*t*(k*wt L U)) (0:ℝ)).mul
      (ContinuousAt.log (by unfold radius rgt wid; fun_prop) nz)
  unfold radius rgt wid lft
  fun_prop

lemma score_le {ski : Bool} {k : ℝ} (pk : 0 < k) (kc0 : 1 < 2*k*(c ski-β ski 0))
    {n : ℕ} {u : ℕ → ℝ} (hu : StrictMono u) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a : Rows, a.r = radius ski t → a.α = α ski t →
      a.β = β ski t →
      ∑ i ∈ range n, score ski (u i) (u (i+1)) k t ≤ (a.n:ℝ)*t^3 := by
  let l := fun i => lft ski (u i)
  let s := fun i => rgt ski (u i) (u (i+1)) k
  let d := fun i => wid (u i) (u (i+1)) k
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ∈ range n, band (radius ski t) (α ski t) (β ski t)
      (l i t) (s i t) (d i t) :=
    (eventually_all_finset _).mpr (fun i _ => evband ski pk kc0 (hu (Nat.lt_succ_self i)))
  filter_upwards [ev,eventually_mem_nhdsWithin] with t ht pt
  change 0 < t at pt
  intro a ar aa ab
  have ordered (i j : ℕ) (ij : i < j) : s i t + 2*d i t ≤ l j t := by
    unfold l s d lft rgt
    linarith only [mul_le_mul_of_nonneg_left (hu.monotone (show i+1 ≤ j from ij)) pt.le]
  have h := ski_bidding_disjoint_band_budget a (range n) (fun i => l i t) (fun i => s i t)
    (fun i => d i t) (fun i hi => by rw [ar,aa,ab];exact ht i hi)
    (fun i _ j _ ne => (lt_or_gt_of_ne ne).imp (ordered i j) (ordered j i))
  apply le_trans _ (mul_le_mul_of_nonneg_right h (pow_nonneg pt.le 3))
  rw [sum_mul,ar]
  apply le_of_eq
  refine sum_congr rfl ?_
  intro i _
  unfold score l s d
  rw [show rgt ski (u i) (u (i+1)) k t - lft ski (u i) t =
    (u (i+1)-u i-2*t*(k*wt (u i) (u (i+1))))*t by unfold rgt wid lft;ring]
  unfold wid
  have pp := wp (u i) (u (i+1))
  field_simp

lemma limit_aux {ski : Bool} {k M : ℝ} (pk : 0 < k) (kc0 : 1 < 2*k*(c ski-β ski 0))
    (hM : M < π/2 * lead ski k) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a : Rows, a.r = radius ski t → a.α = α ski t →
      a.β = β ski t → M < (a.n:ℝ)*t^3 := by
  have p : 0 < lead ski k :=
    div_pos (mul_pos (log_pos (by norm_num)) (by linarith [cp ski])) (by positivity)
  obtain ⟨n,u,hu,y⟩ := grid ((div_lt_iff₀ p).mpr hM)
  let f := fun t => ∑ i ∈ range n, score ski (u i) (u (i+1)) k t
  have g : ContinuousAt f 0 := by
    unfold ContinuousAt f
    exact tendsto_finsetSum (f:=fun i t => score ski (u i) (u (i+1)) k t)
      (range n) (fun i _ => (sc ..).tendsto)
  have v : M < f 0 := by
    unfold f
    simp_rw [value]
    rw [← sum_mul]
    exact (div_lt_iff₀ p).mp y
  have ge : ∀ᶠ t in 𝓝[>] (0:ℝ), M < f t :=
    (continuousAt_const.eventually_lt g v).filter_mono nhdsWithin_le_nhds
  filter_upwards [ge,score_le (n:=n) pk kc0 hu] with t h w a ar aa ab
  exact h.trans_le (w a ar aa ab)

def factor (ski : Bool) : ℝ := if ski then 1/3 else 1

end
end SharpSki

open SharpSki Real Filter Topology in
theorem ski_bidding_scaled_row_lower (ski : Bool) : ∀ (M : ℝ), M < 8*π*log 2*factor ski →
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a : Rows, a.r = radius ski t → a.α = α ski t →
      a.β = β ski t → M < (a.n:ℝ)*t^3 := by
  intro M hM
  let k := if ski then (3/4:ℝ) else 1/2
  have pk : 0 < k := by cases ski <;> norm_num [k]
  have hk : 2*k*(SharpSki.c ski-SharpSki.β ski 0)=1 := by cases ski <;> norm_num [k,SharpSki.c,SharpSki.β,SharpSki.radius]
  have v : M < π/2*SharpSki.lead ski k := by
    apply hM.trans_eq
    cases ski <;> norm_num [SharpSki.factor,SharpSki.lead,SharpSki.c,k] <;> ring
  have lc : ContinuousAt (fun t => π/2*SharpSki.lead ski t) k := by
    unfold SharpSki.lead
    fun_prop (disch := positivity)
  have ev : ∀ᶠ t in 𝓝[>] k, M < π/2*SharpSki.lead ski t :=
    (continuousAt_const.eventually_lt lc v).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,gt⟩ := (ev.and eventually_mem_nhdsWithin).exists
  change k < t at gt
  exact SharpSki.limit_aux (pk.trans gt) (by
    have g : 0 < SharpSki.c ski-SharpSki.β ski 0 := by cases ski <;> norm_num [SharpSki.c,SharpSki.β,SharpSki.radius]
    linarith [mul_lt_mul_of_pos_right gt g]) ht
