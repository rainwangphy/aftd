import AFTD.Prelude

/-!
# condorcet_seeded_clock_convergence

Topic: social_choice   Node: ae2118092dd4

Provenance: helper lemma. OP-4157, IN-2587. The independent-clock obstruction test for the fold approach to https://hexagonmath.org/pdf/2611.00898v1. The 28-component floor law mixture in experiment 74479 motivates producing stationary distributions with a prescribed first arrival time. See state/campaigns/condorcet_four_tools/floor_laws.md.

A sequence of nondecreasing distribution functions on (c,1) updates by adding a seed H to t g(F(t)) minus a primitive of g(F). The seed increments dominate a positive multiple of length just to the left of every interior point. Secants of the continuous function g are bounded by the slopes at or before their left end and from below by their right slope. Assume the stated primitive increment bounds and an eventual lower bound w at each interior point with c times its slope below one. Then the sequence converges at every interior point.
-/

open Set Filter Topology
set_option maxHeartbeats 3400000
set_option maxRecDepth 2400
namespace ClockLimit
structure Rule (c : ℝ) (g s H : ℝ → ℝ) (F I : ℕ → ℝ → ℝ) : Prop where
  hc : 0 ≤ c
  hc' : c < 1
  gc : ContinuousOn g (Set.Icc 0 1)
  sp : ∀ z ∈ Set.Icc (0:ℝ) 1, 0 ≤ s z
  slope : ∀ a x y, 0 ≤ a → a ≤ x → x ≤ y → y ≤ 1 →
      s y*(y-x) ≤ g y - g x ∧ g y - g x ≤ s a*(y-x)
  seed : ∀ T ∈ Set.Ioo c 1, ∃ p d : ℝ, c < p ∧ p < T ∧ 0 < d ∧
      ∀ x y, p ≤ x → x < y → y < T → d*(y-x) ≤ H y - H x
  bd : ∀ n, ∀ t ∈ Set.Ioo c 1, F n t ∈ Set.Icc (0:ℝ) 1
  mon : ∀ n, MonotoneOn (F n) (Set.Ioo c 1)
  iterate : ∀ n, ∀ t ∈ Set.Ioo c 1, F (n+1) t = H t + t*g (F n t) - I n t
  upper : ∀ n, ∀ x ∈ Set.Ioo c 1, ∀ y ∈ Set.Ioo c 1, x ≤ y →
      I n y - I n x ≤ (y-x)*g (F n y)
  start : ∀ n m, ∀ x ∈ Set.Ioo c 1, |I n x - I m x| ≤ x-c
  bound : ∀ n m, ∀ x ∈ Set.Ioo c 1, ∀ y ∈ Set.Ioo c 1, x ≤ y → ∀ M : ℝ, 0 ≤ M →
      (∀ t ∈ Set.Icc x y, |g (F n t) - g (F m t)| ≤ M) →
      |(I n y-I m y)-(I n x-I m x)| ≤ (y-x)*M
variable {c : ℝ} {g s H : ℝ → ℝ} {F I : ℕ → ℝ → ℝ}
variable (D : Rule c g s H F I)
include D

lemma Rule.lipschitz (w a b : ℝ) (hw : w ∈ Icc (0:ℝ) 1)
    (ha : a ∈ Icc w 1) (hb : b ∈ Icc w 1) :
    |g a - g b| ≤ s w * |a-b| := by
  have step (x y) (hx : x ∈ Icc w (1:ℝ)) (hy : y ∈ Icc w (1:ℝ)) (le : x ≤ y) :
      |g y-g x| ≤ s w * |y-x| := by
    obtain ⟨l,u⟩ := D.slope w x y hw.1 hx.1 le hy.2
    rw [abs_of_nonneg ((mul_nonneg (D.sp y ⟨hw.1.trans hy.1,hy.2⟩) (sub_nonneg.mpr le)).trans l),
      abs_of_nonneg (sub_nonneg.mpr le)]
    exact u
  rcases le_total b a with h|h
  · exact step b a hb ha h
  rw [abs_sub_comm,abs_sub_comm a]
  exact step a b ha hb h

lemma Rule.step {a z w q M δ : ℝ} {k : ℕ}
    (ha : c < a) (hz : z < 1) (hw : w ∈ Icc (0:ℝ) 1)
    (rate : (2*z-a)*s w ≤ q) (hM : 0 ≤ M)
    (start : ∀ n ≥ k, w ≤ F n a)
    (err : ∀ n ≥ k, ∀ m ≥ k, |I n a - I m a| ≤ δ)
    (prev : ∀ n ≥ k, ∀ m ≥ k, ∀ x ∈ Icc a z, |F n x - F m x| ≤ M) :
    ∀ n ≥ k+1, ∀ m ≥ k+1, ∀ x ∈ Icc a z, |F n x - F m x| ≤ δ+q*M := by
  rintro (_|n) hn (_|m) hm x hx <;> try omega
  have nk : k ≤ n := by omega
  have mk : k ≤ m := by omega
  have ha' : a ∈ Ioo c 1 := ⟨ha,lt_of_le_of_lt (hx.1.trans hx.2) hz⟩
  have hx' : x ∈ Ioo c 1 := ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hz⟩
  have low (i) (hi : k ≤ i) (t) (ht : t ∈ Icc a x) : F i t ∈ Icc w 1 := by
    have h : t ∈ Ioo c 1 := ⟨lt_of_lt_of_le ha ht.1,lt_of_le_of_lt ht.2 hx'.2⟩
    exact ⟨(start i hi).trans (D.mon i ha' h ht.1),(D.bd i t h).2⟩
  have sn := D.sp _ hw
  have lp (t) (ht : t ∈ Icc a x) : |g (F n t)-g (F m t)| ≤ s w*M :=
    (D.lipschitz w _ _ hw (low n nk t ht) (low m mk t ht)).trans
      (mul_le_mul_of_nonneg_left (prev n nk m mk t ⟨ht.1,ht.2.trans hx.2⟩) sn)
  have b := D.bound n m a ha' x hx' hx.1 _ (mul_nonneg sn hM) lp
  have e := err n nk m mk
  have h := mul_le_mul_of_nonneg_left (lp x ⟨hx.1,le_rfl⟩) (D.hc.trans hx'.1.le)
  have l : (2*x-a)*s w*M ≤ q*M :=
    mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (by linarith [hx.2] : 2*x-a ≤ 2*z-a) sn).trans rate) hM
  rw [D.iterate n x hx',D.iterate m x hx',abs_le]
  have x0 := D.hc.trans hx'.1.le
  have u := mul_le_mul_of_nonneg_left (le_abs_self (g (F n x)-g (F m x))) x0
  have v := mul_le_mul_of_nonneg_left (neg_le_abs (g (F n x)-g (F m x))) x0
  rw [abs_le] at b e
  constructor <;> linarith only [b.1,b.2,e.1,e.2,h,l,u,v]

lemma Rule.est {w q a z η : ℝ} (ha : c < a) (hz : z < 1)
    (hw : w ∈ Icc (0:ℝ) 1) (rate : (2*z-a)*s w ≤ q)
    (q0 : 0 ≤ q) (q1 : q < 1) (pos : 0 < η)
    (start : ∃ k, ∀ n ≥ k, w ≤ F n a)
    (err : ∃ k, ∀ n ≥ k, ∀ m ≥ k, |I n a - I m a| ≤ (1-q)*η/2) :
    ∃ k, ∀ n ≥ k, ∀ m ≥ k, ∀ x ∈ Icc a z, |F n x-F m x| ≤ η := by
  obtain ⟨j,hj⟩ := start
  obtain ⟨i,hi⟩ := err
  let K := max j i
  let δ := (1-q)*η/2
  have dp : 0 < δ := half_pos (mul_pos (sub_pos.mpr q1) pos)
  have aux (p : ℕ) : ∀ n ≥ K+p, ∀ m ≥ K+p, ∀ x ∈ Icc a z,
      |F n x-F m x| ≤ max η (1-p*δ) := by
    induction p with
    | zero =>
      intro n _ m _ x hx
      have d : x ∈ Ioo c 1 := ⟨lt_of_lt_of_le ha hx.1,lt_of_le_of_lt hx.2 hz⟩
      refine le_trans ?_ (le_max_right _ _)
      rw [abs_le,Nat.cast_zero,zero_mul,sub_zero]
      obtain ⟨a,b⟩ := D.bd n x d
      obtain ⟨u,v⟩ := D.bd m x d
      constructor <;> linarith
    | succ p ih =>
      intro n hn m hm x hx
      have jK : j ≤ K+p := (le_max_left j i).trans (Nat.le_add_right _ _)
      have iK : i ≤ K+p := (le_max_right j i).trans (Nat.le_add_right _ _)
      have st := D.step (k:=K+p) (δ:=δ) ha hz hw rate (pos.le.trans (le_max_left _ _))
        (fun l hl => hj l (jK.trans hl))
        (fun l hl v hv => hi l (iK.trans hl) v (iK.trans hv)) ih n hn m hm x hx
      refine st.trans ?_
      have qe : δ+q*η ≤ η := by unfold δ; nlinarith
      push_cast
      by_cases h : 1-p*δ ≤ η
      · rw [max_eq_left h]
        exact qe.trans (le_max_left _ _)
      rw [max_eq_right (le_of_not_ge h)]
      refine le_trans ?_ (le_max_right _ _)
      have l := mul_nonneg (sub_nonneg.mpr q1.le) (sub_nonneg.mpr (le_of_not_ge h))
      have dd : 2*δ = (1-q)*η := by unfold δ; ring
      linarith
  obtain ⟨p,hp⟩ := exists_nat_gt (1/δ)
  have e : 1-p*δ ≤ η := by linarith [(div_lt_iff₀ dp).mp hp]
  refine ⟨K+p,?_⟩
  simpa only [max_eq_left e] using aux p

def Good (F : ℕ → ℝ → ℝ) (t : ℝ) :=
  ∃ l : ℝ, Tendsto (fun n => F n t) atTop (𝓝 l)

lemma Rule.tendG {t l : ℝ} (ht : t ∈ Ioo c 1)
    (h : Tendsto (fun n => F n t) atTop (𝓝 l)) :
    Tendsto (fun n => g (F n t)) atTop (𝓝 (g l)) := by
  have hl : l ∈ Icc (0:ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto h (Eventually.of_forall fun n => D.bd n t ht)
  have htend : Tendsto (fun n => F n t) atTop (𝓝[Icc (0:ℝ) 1] l) :=
    tendsto_nhdsWithin_iff.mpr ⟨h,Eventually.of_forall fun n => D.bd n t ht⟩
  exact (D.gc l hl).tendsto.comp htend

lemma Rule.tendI {t : ℝ} (ht : t ∈ Ioo c 1) (h : Good F t) : Good I t := by
  obtain ⟨l,hl⟩ := h
  refine ⟨H t+t*g l-l,?_⟩
  have h' := (tendsto_const_nhds (x:=H t)).add
    ((tendsto_const_nhds (x:=t)).mul (D.tendG ht hl))
  refine (h'.sub (hl.comp (tendsto_add_atTop_nat 1))).congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,D.iterate n t ht]
  ring

lemma Rule.endpoint {T : ℝ} (ht : T ∈ Ioo c 1)
    (before : ∀ x ∈ Ioo c T, Good F x) :
    ∃ w ∈ Icc (0:ℝ) 1, T*s w < 1 ∧ ∃ b ∈ Ioo c T, ∃ k, ∀ n ≥ k, w ≤ F n b := by
  classical
  obtain ⟨p,d,cp,pt,dp,Hpos⟩ := D.seed T ht
  let L (x : ℝ) := if h : x ∈ Ioo c T then (before x h).choose else 0
  have LT (x) (hx : x ∈ Ioo c T) : Tendsto (fun n => F n x) atTop (𝓝 (L x)) := by
    rw [show L x = _ from dif_pos hx]
    exact (before x hx).choose_spec
  have old {x : ℝ} (hx : x ∈ Ico p T) : x ∈ Ioo c T := ⟨cp.trans_le hx.1,hx.2⟩
  have dom {x : ℝ} (hx : x ∈ Ico p T) : x ∈ Ioo c 1 := ⟨cp.trans_le hx.1,hx.2.trans ht.2⟩
  have valid (x) (hx : x ∈ Ico p T) : L x ∈ Icc (0:ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto (LT x (old hx)) (Eventually.of_forall fun n => D.bd n x (dom hx))
  have inc (x y) (px : p ≤ x) (xy : x < y) (yt : y < T) :
      0 < L y-L x ∧ d*(y-x)+x*(s (L y)*(L y-L x)) ≤ L y-L x := by
    have hx : x ∈ Ico p T := ⟨px,xy.trans yt⟩
    have hy : y ∈ Ico p T := ⟨px.trans xy.le,yt⟩
    have tx := LT x (old hx)
    have ty := LT y (old hy)
    have le : L x ≤ L y := le_of_tendsto_of_tendsto' tx ty
      (fun n => D.mon n (dom hx) (dom hy) xy.le)
    have h : H y-H x+x*(g (L y)-g (L x)) ≤ L y-L x := by
      refine le_of_tendsto_of_tendsto'
        ((tendsto_const_nhds (x:=H y-H x)).add ((tendsto_const_nhds (x:=x)).mul
          ((D.tendG (dom hy) ty).sub (D.tendG (dom hx) tx))))
        ((ty.sub tx).comp (tendsto_add_atTop_nat 1)) ?_
      intro n
      simp only [Function.comp_apply,D.iterate n y (dom hy),D.iterate n x (dom hx)]
      linarith only [D.upper n x (dom hx) y (dom hy) xy.le]
    have sl := (D.slope 0 (L x) (L y) le_rfl (valid x hx).1 le (valid y hy).2).1
    have xp := D.hc.trans (dom hx).1.le
    have h' := (add_le_add (Hpos _ _ px xy yt) (mul_le_mul_of_nonneg_left sl xp)).trans h
    exact ⟨lt_of_lt_of_le (add_pos_of_pos_of_nonneg (mul_pos dp (sub_pos.mpr xy))
      (mul_nonneg xp (mul_nonneg (D.sp _ (valid y hy)) (sub_nonneg.mpr le)))) h',h'⟩
  let S := L '' Ico p T
  have ne : S.Nonempty := ⟨_,⟨p,⟨le_rfl,pt⟩,rfl⟩⟩
  have bdd : BddAbove S := by
    refine ⟨1,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (valid x hx).2
  have tp := D.hc.trans_lt ht.1
  obtain ⟨_,⟨x,hx,rfl⟩,large⟩ := exists_lt_of_lt_csSup ne
    (show sSup S - d*T/2 < sSup S by have := mul_pos dp tp; linarith)
  let y := (x+T)/2
  have xy : x < y := by unfold y; linarith [hx.2]
  have yt : y < T := by unfold y; linarith [hx.2]
  have hy : y ∈ Ico p T := ⟨hx.1.trans xy.le,yt⟩
  have yu : L y ≤ sSup S := le_csSup bdd ⟨y,hy,rfl⟩
  obtain ⟨pos,jump⟩ := inc x y hx.1 xy yt
  have strict : T*s (L y) < 1 := by
    by_contra! h
    have xp := D.hc.trans (dom hx).1.le
    have bound := mul_le_mul_of_nonneg_left h (mul_nonneg xp pos.le)
    have bad := mul_pos (sub_pos.mpr hx.2) (by linarith : 0 < d*T/2-(L y-L x))
    have j := mul_le_mul_of_nonneg_left jump tp.le
    unfold y at j
    linarith only [bad,bound,j]
  obtain ⟨b,yb,bt⟩ := exists_between yt
  have hb : b ∈ Ico p T := ⟨hy.1.trans yb.le,bt⟩
  have lb : L y < L b := sub_pos.mp (inc y b hy.1 yb bt).1
  obtain ⟨k,hk⟩ := eventually_atTop.1 ((LT b (old hb)).eventually (lt_mem_nhds lb))
  exact ⟨L y,valid y hy,strict,b,old hb,k,fun i hi => (hk i hi).le⟩

lemma Rule.extend {T : ℝ} (hcT : c ≤ T) (ht : T < 1)
    (before : ∀ x ∈ Ioo c T, Good F x)
    (init : ∃ w ∈ Icc (0:ℝ) 1, c*s w < 1 ∧
      ∀ x ∈ Ioo c 1, ∃ k, ∀ n ≥ k, w ≤ F n x) :
    ∃ z, T < z ∧ ∀ x ∈ Ioo c z, Good F x := by
  have prep : ∃ w ∈ Icc (0:ℝ) 1, T*s w < 1 ∧ ∃ b, c ≤ b ∧ b ≤ T ∧
      (b = T → c = T) ∧ (∀ x ∈ Ioo b 1, ∃ k, ∀ n ≥ k, w ≤ F n x) := by
    rcases hcT.eq_or_lt with he|hlt
    · subst T
      obtain ⟨w,hw,l,lo⟩ := init
      exact ⟨w,hw,l,c,le_rfl,le_rfl,fun _ => rfl,lo⟩
    obtain ⟨w,hw,l,b,hb,k,hk⟩ := D.endpoint ⟨hlt,ht⟩ before
    refine ⟨w,hw,l,b,hb.1.le,hb.2.le,fun e => (hb.2.ne e).elim,?_⟩
    intro x hx
    exact ⟨k,fun n hn => (hk n hn).trans
      (D.mon n ⟨hb.1,hb.2.trans ht⟩ ⟨hb.1.trans hx.1,hx.2⟩ hx.1.le)⟩
  obtain ⟨w,hw,l,b,cb,bt,eq,low⟩ := prep
  have sn := D.sp _ hw
  let r := min ((1-T)/2) ((1-T*s w)/(4*(s w+1)))
  have rp : 0 < r := by
    unfold r
    have a : 0 < 1-T := by linarith
    have u : 0 < 1-T*s w := by linarith
    positivity
  have r1 : r ≤ (1-T)/2 := min_le_left _ _
  have rs : r*(4*(s w+1)) ≤ 1-T*s w :=
    (le_div_iff₀ (by positivity : (0:ℝ) < 4*(s w+1))).mp (min_le_right _ _)
  let z := T+r
  let q := (T+3*r)*s w
  have tz : T < z := by unfold z; linarith
  have hz : z < 1 := by unfold z; linarith
  have q0 : 0 ≤ q := mul_nonneg (by linarith [D.hc]) sn
  have q1 : q < 1 := by unfold q; nlinarith
  refine ⟨z,tz,?_⟩
  intro x hx
  by_cases hxt : x < T
  · exact before x ⟨hx.1,hxt⟩
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε he
  let η := ε/2
  have pos : 0 < η := half_pos he
  let δ := (1-q)*η/2
  have dp : 0 < δ := half_pos (mul_pos (sub_pos.mpr q1) pos)
  have pret : ∃ a, a ∈ Ioo b 1 ∧ T-r ≤ a ∧ a ≤ x ∧
      ∃ k, ∀ n ≥ k, ∀ m ≥ k, |I n a - I m a| ≤ δ := by
    rcases bt.eq_or_lt with h|h
    · have e := eq h
      obtain ⟨a,ca,al⟩ := exists_between
        (show c < min x (c+δ) from lt_min hx.1 (by linarith))
      obtain ⟨ax,ad⟩ := lt_min_iff.mp al
      have ha : a ∈ Ioo c 1 := ⟨ca,ax.trans (hx.2.trans hz)⟩
      exact ⟨a,⟨by linarith,ha.2⟩,by linarith,ax.le,0,
        fun n _ m _ => (D.start n m a ha).trans (by linarith)⟩
    · obtain ⟨a,ab,at'⟩ := exists_between
        (show max b (T-r) < T from max_lt h (by linarith))
      obtain ⟨ba,ra⟩ := max_lt_iff.mp ab
      have ac := cb.trans_lt ba
      obtain ⟨v,hv⟩ := D.tendI ⟨ac,at'.trans ht⟩ (before a ⟨ac,at'⟩)
      obtain ⟨k,hk⟩ := Metric.cauchySeq_iff.mp hv.cauchySeq δ dp
      exact ⟨a,⟨ba,at'.trans ht⟩,ra.le,by linarith,k,fun n hn m hm => by
        simpa [Real.dist_eq] using (hk n hn m hm).le⟩
  obtain ⟨a,ha,ra,ax,err⟩ := pret
  have rate : (2*z-a)*s w ≤ q := mul_le_mul_of_nonneg_right (by unfold z; linarith) sn
  obtain ⟨k,hk⟩ := D.est (cb.trans_lt ha.1) hz hw rate q0 q1 pos (low a ha) err
  exact ⟨k,fun n hn m hm => by
    rw [Real.dist_eq]
    exact (hk n hn m hm x ⟨ax,hx.2.le⟩).trans_lt (half_lt_self he)⟩

end ClockLimit
open ClockLimit

theorem condorcet_seeded_clock_convergence
    (c : ℝ) (hc : 0 ≤ c) (hc' : c < 1)
    (g s H : ℝ → ℝ) (F I : ℕ → ℝ → ℝ)
    (gc : ContinuousOn g (Set.Icc 0 1))
    (sp : ∀ z ∈ Set.Icc (0:ℝ) 1, 0 ≤ s z)
    (slope : ∀ a x y, 0 ≤ a → a ≤ x → x ≤ y → y ≤ 1 →
      s y*(y-x) ≤ g y - g x ∧ g y - g x ≤ s a*(y-x))
    (seed : ∀ T ∈ Set.Ioo c 1, ∃ p d : ℝ, c < p ∧ p < T ∧ 0 < d ∧
      ∀ x y, p ≤ x → x < y → y < T → d*(y-x) ≤ H y - H x)
    (bd : ∀ n, ∀ t ∈ Set.Ioo c 1, F n t ∈ Set.Icc (0:ℝ) 1)
    (mon : ∀ n, MonotoneOn (F n) (Set.Ioo c 1))
    (iterate : ∀ n, ∀ t ∈ Set.Ioo c 1, F (n+1) t = H t + t*g (F n t) - I n t)
    (upper : ∀ n, ∀ x ∈ Set.Ioo c 1, ∀ y ∈ Set.Ioo c 1, x ≤ y →
      I n y - I n x ≤ (y-x)*g (F n y))
    (start : ∀ n m, ∀ x ∈ Set.Ioo c 1, |I n x - I m x| ≤ x-c)
    (bound : ∀ n m, ∀ x ∈ Set.Ioo c 1, ∀ y ∈ Set.Ioo c 1, x ≤ y → ∀ M : ℝ, 0 ≤ M →
      (∀ t ∈ Set.Icc x y, |g (F n t) - g (F m t)| ≤ M) →
      |(I n y-I m y)-(I n x-I m x)| ≤ (y-x)*M)
    (init : ∃ w ∈ Set.Icc (0:ℝ) 1, c*s w < 1 ∧
      ∀ x ∈ Set.Ioo c 1, ∃ k, ∀ n ≥ k, w ≤ F n x) :
    ∀ t ∈ Set.Ioo c 1, ∃ l : ℝ, Filter.Tendsto (fun n => F n t) Filter.atTop (nhds l) := by
  classical
  have D : Rule c g s H F I := ⟨hc,hc',gc,sp,slope,seed,bd,mon,iterate,upper,start,bound⟩
  intro t ht
  change Good F t
  by_contra h
  let B := {x | x ∈ Ioo c 1 ∧ ¬Good F x}
  have ne : B.Nonempty := ⟨t,ht,h⟩
  have lb : c ∈ lowerBounds B := fun _ ob => ob.1.1.le
  have low : BddBelow B := ⟨c,lb⟩
  let T := sInf B
  have ct : c ≤ T := le_csInf ne lb
  have up : T < 1 := (csInf_le low (show t ∈ B from ⟨ht,h⟩)).trans_lt ht.2
  have before (x) (hx : x ∈ Ioo c T) : Good F x := by
    by_contra hh
    exact (not_le.mpr hx.2) (csInf_le low (show x ∈ B from ⟨⟨hx.1,hx.2.trans up⟩,hh⟩))
  obtain ⟨z,tz,done_all⟩ := D.extend ct up before init
  obtain ⟨x,hx,xz⟩ := exists_lt_of_csInf_lt ne tz
  exact hx.2 (done_all x ⟨hx.1.1,xz⟩)
