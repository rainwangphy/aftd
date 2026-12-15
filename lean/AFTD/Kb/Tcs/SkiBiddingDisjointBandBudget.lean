import AFTD.Prelude
import AFTD.Kb.Tcs.SkiPredecessorLogThresholdBudget
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.V

/-!
# ski_bidding_disjoint_band_budget

Topic: online_algorithms   Node: d556b32544d0

Provenance: helper lemma. Related work for OP-3623, arXiv:2612.13287, Definitions 6.1 and 6.4, Theorem 6.7 and Section 7. Strengthens the threshold idea in AFTD ski_predecessor_log_threshold_budget by separating the two cutoffs and keeping the vertical changes.

Take any SharpSki.Rows with n transitions, nondecreasing positive D, nondecreasing A with A(0)=0, dual predecessor indices, A(i+1)=α A(p(i+1))+β D(i), and r D(i)≤A(i)+D(T(i)). For any finite family of bands (l,s,d) satisfying SharpSki.band r α β l s d and with the intervals (l,s+2d) pairwise disjoint, the sum of (s−l) log(r−s) (l+r−s−d)/d² is at most n. The band conditions are 0<l≤s, d>0, r−s−d≥1, 0<α≤r−s and αq≤(r−q+2d)(q−β) for every l+d≤q≤s+2d.
-/

namespace SharpSki
noncomputable section
open Set intervalIntegral
set_option maxHeartbeats 1000000

def tent (a b d x : ℝ) := max 0 (min (x/a) ((d-x)/b))

lemma tc (a b d : ℝ) : Continuous (tent a b d) := by
  unfold tent
  fun_prop

lemma area {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    (∫ x in (0:ℝ)..d, tent a b d x) = d^2/(2*(a+b)) := by
  let p := d*a/(a+b)
  have h : 0 < a+b := by positivity
  have hp : 0 ≤ p := by unfold p; positivity
  have pd : p ≤ d := by
    unfold p
    rw [div_le_iff₀ h]
    nlinarith
  have left : (∫ x in (0:ℝ)..p, tent a b d x) = ∫ x in (0:ℝ)..p, x/a := by
    apply integral_congr
    intro x hx
    rw [uIcc_of_le hp] at hx
    have g := (le_div_iff₀ h).mp hx.2
    have u := div_nonneg hx.1 ha.le
    rw [tent, min_eq_left ((div_le_div_iff₀ ha hb).mpr (by linarith)), max_eq_right u]
  have right : (∫ x in p..d, tent a b d x) = ∫ x in p..d, (d-x)/b := by
    apply integral_congr
    intro x hx
    rw [uIcc_of_le pd] at hx
    have g := (div_le_iff₀ h).mp hx.1
    have u := div_nonneg (sub_nonneg.mpr hx.2) hb.le
    rw [tent, min_eq_right ((div_le_div_iff₀ hb ha).mpr (by linarith)), max_eq_right u]
  rw [← integral_add_adjacent_intervals ((tc a b d).intervalIntegrable (0:ℝ) p)
    ((tc a b d).intervalIntegrable p d),left,right,integral_div,integral_div,
    integral_sub (f:=fun _ => d) (g:=fun x : ℝ => x) intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
    integral_const, smul_eq_mul,integral_id,integral_id]
  unfold p
  field_simp
  ring

lemma area_le {a b d l h : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (lh : l ≤ h) :
    (∫ x in l..h, tent a b d x) ≤ d^2/(2*(a+b)) := by
  let f := tent a b d
  have ci := tc a b d
  have aux := integral_mono_interval (min_le_left l 0) lh (le_max_left h d)
    (Filter.Eventually.of_forall (fun x => (le_max_left .. : 0 ≤ f x)))
    (ci.intervalIntegrable _ _ (μ:=MeasureTheory.volume))
  have lo : (∫ x in min l 0..(0:ℝ), tent a b d x) = 0 := by
    trans ∫ _ in min l 0..(0:ℝ), (0:ℝ)
    · apply integral_congr
      intro x hx
      rw [uIcc_of_le (min_le_right ..)] at hx
      exact max_eq_left ((min_le_left ..).trans (div_nonpos_of_nonpos_of_nonneg hx.2 ha.le))
    simp
  have hi : (∫ x in d..max h d, tent a b d x) = 0 := by
    trans ∫ _ in d..max h d, (0:ℝ)
    · apply integral_congr
      intro x hx
      rw [uIcc_of_le (le_max_right ..)] at hx
      exact max_eq_left ((min_le_right ..).trans
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.1) hb.le))
    simp
  refine aux.trans_eq ?_
  change (∫ x in min l 0..max h d, tent a b d x) = _
  rw [← integral_add_adjacent_intervals (ci.intervalIntegrable _ d)
      (ci.intervalIntegrable d _), hi, add_zero,
      ← integral_add_adjacent_intervals (ci.intervalIntegrable _ 0)
      (ci.intervalIntegrable 0 _),lo,zero_add,area ha hb hd]
end
end SharpSki

namespace SharpSki
open Real SkiTable
noncomputable section
set_option maxHeartbeats 1000000

lemma log_cut {u v c : ℝ} (hu : 0 < u) (hv : 0 < v) (hc : 0 < c) (cv : c ≤ v)
    (vu : v ≤ u) : Real.log u - Real.log v ≤ (u-v)/c := by
  rw [← Real.log_div hu.ne' hv.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos hu hv)).trans
  rw [show u/v-1=(u-v)/v by field_simp]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr vu) hc cv

lemma vert {u b w h z k d l m x : ℝ} (hu : 0 < u)
    (hl : 0 < l) (hm : 0 < m) (lz : l ≤ z) (kd : m+d ≤ k) (hd : 0 < d)
    (bh : b ≤ h) (eq : (k+z-x)*u ≤ w) (hw : 0 < w) (eb : b=x*u) :
    L (z+d) (k*h) w - L (z+d) (k*b) w -
      (L (z+d) h u - L (z+d) b u) ≤ tent m l d (x-z) := by
  let t := z+d
  have ht : 0 < t := by unfold t; linarith
  have hk : 0 < k := by linarith
  let C := L t (k*h) w - L t (k*b) w - (L t h u - L t b u)
  change C ≤ _
  by_cases hc : C ≤ 0
  · exact hc.trans (le_max_left ..)
  have wh : t*w < k*h := by
    by_contra! bad
    have g := log_le_log (lpos ht hu b) (max_le_max (le_refl (t*u)) bh)
    have e := log_le_log (mul_pos ht hw) (le_max_left (t*w) (k*b))
    apply hc
    unfold C L
    rw [max_eq_left bad]
    linarith
  have main : C ≤ log k + log (max (t*u) b) - log (max (t*w) (k*b)) := by
    have h1 : max (t*w) (k*h) ≤ k * max (t*u) h := by
      rw [max_eq_right wh.le]
      exact mul_le_mul_of_nonneg_left (le_max_right ..) hk.le
    have h2 := log_le_log (lpos ht hw _) h1
    rw [log_mul hk.ne' (lpos ht hu _).ne'] at h2
    unfold C L
    linarith
  have bt : b < t*u := by
    by_contra! bh
    have bp := (mul_pos ht hu).trans_le bh
    rw [max_eq_right bh,← log_mul hk.ne' bp.ne'] at main
    exact hc (main.trans (sub_nonpos.mpr (log_le_log (mul_pos hk bp) (le_max_right ..))))
  rw [max_eq_left bt.le,log_mul ht.ne' hu.ne'] at main
  have high : x < t := lt_of_mul_lt_mul_right (by rwa [← eb]) hu.le
  have wp : 0 < k+z-x := by unfold t at high;linarith
  have g := log_le_log (mul_pos ht (mul_pos wp hu))
    ((mul_le_mul_of_nonneg_left eq ht.le).trans (le_max_left _ (k*b)))
  rw [log_mul ht.ne' (mul_pos wp hu).ne',log_mul wp.ne' hu.ne'] at g
  have zx : z < x := by
    by_contra! v
    have y := log_le_log hk (show k ≤ k+z-x by linarith)
    exact hc (by linarith)
  have xp : 0 < x := by linarith
  have bp : 0 < b := by rw [eb];exact mul_pos xp hu
  apply le_max_of_le_right
  apply le_min
  · have h1 := log_cut hk wp hm (by unfold t at high;linarith) (by linarith)
    rw [show k-(k+z-x)=x-z by ring] at h1
    linarith
  · have g := log_le_log (mul_pos hk bp) (le_max_right (t*w) (k*b))
    rw [log_mul hk.ne' bp.ne', eb,log_mul xp.ne' hu.ne'] at g
    rw [eb] at main
    have h1 := log_cut ht xp hl (by linarith) high.le
    rw [show t-x=d-(x-z) by unfold t;ring] at h1
    linarith
end
end SharpSki

namespace SharpSki
open Real SkiTable
noncomputable section
set_option maxHeartbeats 1000000

def band (r α β l s d : ℝ) : Prop :=
  0 < l ∧ l ≤ s ∧ 0 < d ∧ 1 ≤ r-s-d ∧ 0 < α ∧ α ≤ r-s ∧
  ∀ q : ℝ, l+d ≤ q → q ≤ s+2*d → α*q ≤ (r-q+2*d)*(q-β)

lemma horiz {r α β l s d u v a h z q : ℝ} (hb : band r α β l s d)
    (lz : l ≤ z) (zs : z ≤ s) (hu : 0 < u) (uv : u ≤ v)
    (eq : h=α*a+β*u) (hq : h=q*u) :
    L (z+d) h u - L (z+d) h v -
    (L (z+d) ((r-z)*a) u - L (z+d) ((r-z)*a) v) ≤
    tent l (r-s-d) d (q-d-z) := by
  obtain ⟨hl,ls,hd,m1,pa,ar,bd⟩ := hb
  let t := z+d
  let k := r-z
  let m := r-s-d
  have ht : 0 < t := by unfold t; linarith
  have hk : 0 < k := by unfold k; linarith
  have hm : 0 < m := by unfold m; linarith
  have hv := hu.trans_le uv
  let C := L t h u - L t h v - (L t (k*a) u - L t (k*a) v)
  change C ≤ tent l m d (q-d-z)
  by_cases hc : C ≤ 0
  · exact hc.trans (le_max_left ..)
  have av : k*a ≤ t*v := by
    by_contra! bad
    have au := (mul_le_mul_of_nonneg_left uv ht.le).trans bad.le
    apply hc
    unfold C L
    rw [max_eq_right bad.le,max_eq_right au,sub_self,sub_zero,sub_nonpos]
    exact log_le_log (lpos ht hu _) (max_le_max (by gcongr) le_rfl)
  have main : C ≤ log (max (t*u) h) - log (max (t*u) (k*a)) := by
    have w := log_le_log (mul_pos ht hv) (le_max_left (t*v) h)
    unfold C L
    rw [max_eq_left av]
    linarith
  have lo : max (t*u) (k*a) < h := by
    by_contra! bad
    exact hc (main.trans (sub_nonpos.mpr (log_le_log (lpos ht hu _)
      (max_le (le_max_left ..) bad))))
  obtain ⟨lu,la⟩ := max_lt_iff.mp lo
  rw [max_eq_right lu.le] at main
  have tq : t < q := lt_of_mul_lt_mul_right (by rwa [← hq]) hu.le
  have pq := ht.trans tq
  have qq : l+d ≤ q := by unfold t at tq;linarith
  have small : k*(q-β) < α*q := by
    apply lt_of_mul_lt_mul_right _ hu.le
    rw [mul_assoc,mul_assoc,← hq,show (q-β)*u=α*a by linarith]
    rw [mul_left_comm]
    exact mul_lt_mul_of_pos_left la pa
  have cap : q < s+2*d := by
    by_contra! bad
    have e := bd (s+2*d) (by linarith) le_rfl
    have r1 : r-s ≤ k := by unfold k;linarith
    have qp : 0 ≤ s+2*d-β := by
      by_contra! neg
      have g := mul_neg_of_pos_of_neg (show 0 < r-(s+2*d)+2*d by linarith) neg
      have y : 0 < α*(s+2*d) := mul_pos pa (by linarith)
      linarith
    linarith only [e,small,mul_le_mul_of_nonneg_right r1 qp,
      mul_le_mul_of_nonneg_right (ar.trans r1) (sub_nonneg.mpr bad)]
  have e := bd q qq cap.le
  have qa : 0 < q-β := by
    by_contra! bad
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ r-q+2*d by linarith) bad
    linarith [mul_pos pa pq]
  have ap : 0 < a := by
    have : 0 < α*a := by linarith [mul_pos qa hu]
    exact pos_of_mul_pos_right this pa.le
  have upper : h ≤ (r-q+2*d)*a := by
    apply le_of_mul_le_mul_left _ pa
    have y := mul_le_mul_of_nonneg_right e hu.le
    rw [mul_assoc,mul_assoc,← hq,show (q-β)*u=α*a by linarith] at y
    rwa [mul_left_comm (r-q+2*d)] at y
  have rr : k ≤ r-q+2*d := le_of_mul_le_mul_right (la.le.trans upper) ap
  apply le_max_of_le_right
  apply le_min
  · have g := log_le_log (mul_pos ht hu) (le_max_left (t*u) (k*a))
    rw [log_mul ht.ne' hu.ne'] at g
    rw [hq,log_mul pq.ne' hu.ne'] at main
    have e1 := log_cut pq ht hl (by unfold t;linarith) tq.le
    rw [show q-t=q-d-z by unfold t;ring] at e1
    linarith
  · have g := log_le_log (mul_pos hk ap) (le_max_right (t*u) (k*a))
    have pu := hk.trans_le rr
    have f := log_le_log ((mul_pos ht hu).trans lu) upper
    rw [log_mul hk.ne' ap.ne'] at g
    rw [log_mul pu.ne' ap.ne'] at f
    have e1 := log_cut pu hk hm (by unfold m k;linarith) rr
    rw [show r-q+2*d-k=d-(q-d-z) by unfold k;ring] at e1
    linarith
end
end SharpSki

namespace SharpSki
open Real SkiTable Finset
noncomputable section
set_option maxHeartbeats 1500000

structure Rows where
  n : ℕ
  p : ℕ → ℕ
  T : ℕ → ℕ
  A : ℕ → ℝ
  D : ℕ → ℝ
  r : ℝ
  α : ℝ
  β : ℝ
  az : A 0 = 0
  dp : ∀ i, i ≤ n → 0 < D i
  up : ∀ i, i < n → D i ≤ D (i+1)
  back : ∀ i, i < n → p (i+1) ≤ i
  bound : ∀ i, i ≤ n → T i ≤ n
  dual : ∀ i j, i ≤ n → j < n → (i < p (j+1) ↔ T i ≤ j)
  last : T n = n
  left : ∀ i, i < n → A (i+1) = α * A (p (i+1)) + β * D i
  inc : ∀ i, i < n → A i ≤ A (i+1)
  right : ∀ i, i ≤ n → r * D i ≤ A i + D (T i)

namespace Rows
variable (a : Rows)
def x (i : ℕ) := a.A i / a.D i
def y (i : ℕ) := a.A (i+1) / a.D i

lemma demand {l s d z : ℝ} (hb : band a.r a.α a.β l s d) (lz : l ≤ z) (zs : z ≤ s) :
    log (a.r-s) ≤ ∑ i ∈ range a.n,
    (tent (a.r-s-d) l d (a.x i-z) + tent l (a.r-s-d) d (a.y i-d-z)) := by
  have h1 := hb.2.2.2.1
  have hd := hb.2.2.1
  have hl := hb.1
  let k := a.r-z
  let t := z+d
  have hk : 1 ≤ k := by unfold k;linarith
  have kp : 0 < k := by linarith
  have tp : 0 < t := by unfold t;linarith
  let F := fun i j => L t (k*a.A i) (a.D j)
  let G := fun i j => L t (a.A i) (a.D j)
  have base : F 0 0 = G 0 0 := by simp [F,G,a.az]
  have top : F a.n a.n = log k + G a.n a.n := by
    have eq := a.right a.n le_rfl
    rw [a.last] at eq
    have pos := a.dp a.n le_rfl
    have ge : t*a.D a.n ≤ a.A a.n := by
      have : t+1 ≤ a.r := by unfold t;linarith
      linarith [mul_le_mul_of_nonneg_right this pos.le]
    have pa := (mul_pos tp pos).trans_le ge
    have ge' := ge.trans (le_mul_of_one_le_left pa.le hk)
    unfold F G L
    rw [max_eq_right ge',max_eq_right ge,log_mul kp.ne' pa.ne']
  have e := exchange a.back a.bound a.dual F
  rw [base, top] at e
  have le : log (a.r-s) ≤ log k := log_le_log (by linarith) (by unfold k;linarith)
  refine le.trans (le_trans (b:=∑ i ∈ range a.n,
    ((F (i+1) (a.T i) - F i (a.T i)) -
    (F (a.p (i+1)) i - F (a.p (i+1)) (i+1)) + (G i i - G (i+1) (i+1)))) ?_ ?_)
  · rw [sum_add_distrib,sum_sub_distrib, sum_range_sub' (fun i => G i i)]
    linarith only [e]
  refine sum_le_sum ?_
  intro i hi
  have ii := mem_range.mp hi
  have pp := a.dp i ii.le
  have xeq : a.A i = a.x i * a.D i := (div_mul_cancel₀ _ pp.ne').symm
  have yeq : a.A (i+1) = a.y i * a.D i := (div_mul_cancel₀ _ pp.ne').symm
  have ww : (k+z-a.x i)*a.D i ≤ a.D (a.T i) := by
    unfold k
    linarith only [a.right i ii.le,xeq]
  have u := vert (h:=a.A (i+1)) pp hl (show 0 < a.r-s-d by linarith)
    lz (show a.r-s-d+d ≤ k by unfold k;linarith) hd (a.inc i ii) ww (a.dp _ (a.bound i ii.le)) xeq
  have v := horiz hb lz zs pp (a.up i ii) (a.left i ii) yeq
  unfold F G t k
  unfold k at u
  linarith only [u,v]
end Rows
end
end SharpSki


namespace SharpSki
open Real Finset intervalIntegral
noncomputable section
set_option maxHeartbeats 1800000

lemma shifted_int {a b d l s : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (ls : l ≤ s) (x : ℝ) :
    (∫ z in l..s, tent a b d (x-z)) ≤
      (if x ∈ Set.Ioo l (s+d) then 1 else 0 : ℝ) * (d^2/(2*(a+b))) := by
  split_ifs with h
  · rw [one_mul,integral_comp_sub_left (tent a b d) x]
    exact area_le ha hb hd (by linarith)
  rw [zero_mul]
  have v : (∫ z in l..s, tent a b d (x-z)) = ∫ _ in l..s, (0:ℝ) := by
    apply integral_congr
    intro z hz
    rw [Set.uIcc_of_le ls] at hz
    apply max_eq_left
    by_cases xz : x ≤ z
    · exact (min_le_left ..).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le)
    have hh : s+d ≤ x := le_of_not_gt (fun g => h ⟨hz.1.trans_lt (lt_of_not_ge xz),g⟩)
    exact (min_le_right ..).trans (div_nonpos_of_nonpos_of_nonneg (by linarith [hz.2]) hb.le)
  rw [v]
  simp

def hits (l s x : ℝ) : ℝ := if x ∈ Set.Ioo l s then 1 else 0

lemma interval_bound (a : Rows) {l s d : ℝ} (hb : band a.r a.α a.β l s d) :
    (s-l)*log (a.r-s)*(l+(a.r-s-d))/d^2 ≤
    ∑ i ∈ range a.n, (hits l (s+2*d) (a.x i) + hits l (s+2*d) (a.y i))/2 := by
  let m := a.r-s-d
  have hm : 0 < m := lt_of_lt_of_le zero_lt_one hb.2.2.2.1
  have hd := hb.2.2.1
  have hl := hb.1
  have ls := hb.2.1
  let V := fun (i : ℕ) (z : ℝ) => tent m l d (a.x i-z)
  let H := fun (i : ℕ) (z : ℝ) => tent l m d (a.y i-d-z)
  have cv (i) : Continuous (V i) := (tc m l d).comp (continuous_const.sub continuous_id)
  have ch (i) : Continuous (H i) := (tc l m d).comp (continuous_const.sub continuous_id)
  have cg : Continuous (fun z => ∑ i ∈ range a.n, (V i z + H i z)) :=
    continuous_finsetSum _ (fun i _ => (cv i).add (ch i))
  have t : (∫ _ in l..s, log (a.r-s)) ≤ ∫ z in l..s, ∑ i ∈ range a.n, (V i z + H i z) :=
    integral_mono_on ls intervalIntegrable_const (cg.intervalIntegrable _ _)
      (fun z hz => a.demand hb hz.1 hz.2)
  rw [integral_const,smul_eq_mul,
    integral_finsetSum (f:=fun i z => V i z + H i z)
      (fun i _ => ((cv i).add (ch i)).intervalIntegrable _ _)] at t
  rw [div_le_iff₀ (by positivity), sum_mul]
  apply (mul_le_mul_of_nonneg_right t (by change 0 ≤ l+m; positivity)).trans
  rw [sum_mul]
  refine sum_le_sum ?_
  intro i hi
  rw [integral_add ((cv i).intervalIntegrable _ _) ((ch i).intervalIntegrable _ _)]
  have v := shifted_int hm hl hd ls (a.x i)
  have h := shifted_int hl hm hd ls (a.y i-d)
  rw [add_comm m l] at v
  have vx : (if a.x i ∈ Set.Ioo l (s+d) then 1 else 0 : ℝ) ≤ hits l (s+2*d) (a.x i) := by
    unfold hits
    split_ifs with u w
    · exact le_rfl
    · exact (w ⟨u.1,by linarith [u.2]⟩).elim
    · norm_num
    · exact le_rfl
  have hy : (if a.y i-d ∈ Set.Ioo l (s+d) then 1 else 0 : ℝ) ≤ hits l (s+2*d) (a.y i) := by
    unfold hits
    split_ifs with u w
    · exact le_rfl
    · exact (w ⟨by linarith [u.1],by linarith [u.2]⟩).elim
    · norm_num
    · exact le_rfl
  have e := (add_le_add v h).trans (add_le_add
    (mul_le_mul_of_nonneg_right vx (by positivity))
    (mul_le_mul_of_nonneg_right hy (by positivity)))
  refine (mul_le_mul_of_nonneg_right e (show 0 ≤ l+m by positivity)).trans_eq ?_
  have z : 0 < l+m := by positivity
  field_simp
  <;> ring

lemma hit_sum {ι : Type} {I : Finset ι} {l s : ι → ℝ}
    (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → s i ≤ l j ∨ s j ≤ l i)
    (x : ℝ) : ∑ i ∈ I, hits (l i) (s i) x ≤ 1 := by
  classical
  by_cases h : ∃ i ∈ I, x ∈ Set.Ioo (l i) (s i)
  · obtain ⟨i,hi,xi⟩ := h
    rw [sum_eq_single_of_mem i hi]
    · simp [hits,xi]
    intro j hj ne
    have u : x ∉ Set.Ioo (l j) (s j) := by
      intro xj
      rcases sep j hj i hi ne with w|w
      · exact (xj.2.trans_le w).not_ge xi.1.le
      · exact (xi.2.trans_le w).not_ge xj.1.le
    simp [hits,u]
  push Not at h
  rw [sum_eq_zero (fun i hi => by simp [hits,h i hi])]
  norm_num
end
end SharpSki

open SharpSki Finset in
theorem ski_bidding_disjoint_band_budget (a : SharpSki.Rows) {ι : Type} (I : Finset ι)
    (l s d : ι → ℝ) (hb : ∀ i ∈ I, band a.r a.α a.β (l i) (s i) (d i))
    (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      s i+2*d i ≤ l j ∨ s j+2*d j ≤ l i) :
    (∑ i ∈ I, (s i-l i)*Real.log (a.r-s i)*(l i+(a.r-s i-d i))/(d i)^2) ≤ (a.n:ℝ) := by
  refine (sum_le_sum (fun i hi => interval_bound a (hb i hi))).trans ?_
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ 1 ?_).trans (by simp)
  intro i hi
  rw [← sum_div,sum_add_distrib]
  have t := hit_sum (s:=fun j => s j+2*d j) sep (a.x i)
  have u := hit_sum (s:=fun j => s j+2*d j) sep (a.y i)
  linarith only [t,u]
