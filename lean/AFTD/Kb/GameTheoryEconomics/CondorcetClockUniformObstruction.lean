import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetIdealFoldClockObstruction
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSupportLimit
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrimitiveControl
import AFTD.Kb.GameTheoryEconomics.CondorcetSeededClockSaturation

/-!
# condorcet_clock_uniform_obstruction

Topic: social_choice   Node: 4b330e494b8b

Provenance: helper lemma. OP-4157, IN-2587. Obstruction to the particular fold certificate for the election problem in https://hexagonmath.org/pdf/2611.00898v1. The mixture in 74479 and the cumulative arithmetic in 74506 are described in state/campaigns/condorcet_four_tools/floor_laws.md.

There is no sequence of convex families of monotone unit-interval distributions with vanishing errors in both the regular source and the unary and four-copy clock gates, and the stated loss bound 4998/10000 plus the same error for the latter. The distribution comparison with error e allows both horizontal and vertical shifts of e.
-/

open Set Filter Topology MeasureTheory
set_option maxHeartbeats 3800000
set_option maxRecDepth 3200
noncomputable section
namespace ClockWeak
abbrev unit := Ioo (0:ℝ) 1
def Law (f : ℝ → ℝ) := MonotoneOn f unit ∧ ∀ t ∈ unit, f t ∈ Icc (0:ℝ) 1
def Near (e : ℝ) (f g : ℝ → ℝ) :=
  ∀ x ∈ unit, ∀ y ∈ unit, x+e ≤ y → f x ≤ g y+e ∧ g x ≤ f y+e
def Gate (p v : ℝ → ℝ) :=
  (∀ x ∈ unit, 0 ≤ v x ∧ v x ≤ x*p x) ∧
  (∀ x ∈ unit, ∀ y ∈ unit, x ≤ y →
    x*(p y-p x) ≤ v y-v x ∧ v y-v x ≤ y*(p y-p x))
def four (f : ℝ → ℝ) (x : ℝ) := 1-(1-f x)^4
def ext (f : ℝ → ℝ) (x : ℝ) := if x=0 then 0 else f x
def I (p v : ℝ → ℝ) (x : ℝ) := x*ext p x-ext v x
def exactGate (p : ℝ → ℝ) (x : ℝ) := x*p x - ∫ u in (0:ℝ)..x, ext p u

variable {f g h p q u v : ℝ → ℝ} {d e : ℝ}

lemma Near.mono (near : Near e f g) (le : e ≤ d) : Near d f g := by
  intro x hx y hy xy
  obtain ⟨a,b⟩ := near x hx y hy (by linarith)
  constructor <;> linarith

lemma Near.swap (h : Near e f g) : Near e g f := fun x hx y hy xy => (h x hx y hy xy).symm

lemma Near.trans (h1 : Near e f g) (h2 : Near d g h) (he : 0 < e) (hd : 0 < d) :
    Near (e+d) f h := by
  intro x hx y hy xy
  have a : x+e ∈ unit := ⟨by linarith [hx.1],by linarith [hy.2]⟩
  have b : x+d ∈ unit := ⟨by linarith [hx.1],by linarith [hy.2]⟩
  constructor
  · linarith only [(h1 x hx _ a le_rfl).1,(h2 _ a y hy (by linarith)).1]
  · linarith only [(h2 x hx _ b le_rfl).2,(h1 _ b y hy (by linarith)).2]

lemma Law.four (a : Law f) : Law (four f) := by
  constructor
  · intro x hx y hy xy
    exact sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr (a.2 y hy).2)
      (sub_le_sub_left (a.1 hx hy xy) _) 4) _
  intro x hx
  unfold ClockWeak.four
  exact ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (a.2 x hx).2)
    (sub_le_self _ (a.2 x hx).1)),sub_le_self _ (by positivity)⟩

lemma Near.four (h : Near e f g) (a : Law f) (b : Law g) (he : 0 < e) :
    Near (4*e) (four f) (four g) := by
  have step (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (xy : x ≤ y+e) :
      1-(1-x)^4 ≤ 1-(1-y)^4 + 4*e := by
    rcases le_or_gt x y with l|l
    · have p := pow_le_pow_left₀ (sub_nonneg.mpr hy.2) (sub_le_sub_left l 1) 4
      linarith
    have j := ClockSupport.slopes (a:=0) (b:=1) le_rfl zero_lt_one 0 y x le_rfl hy.1 l.le hx.2
    unfold ClockSaturation.G ClockSaturation.S at j
    linarith only [xy,j.2]
  intro x hx y hy xy
  obtain ⟨l,r⟩ := h x hx y hy (by linarith)
  exact ⟨step _ _ (a.2 x hx) (b.2 y hy) l,step _ _ (b.2 x hx) (a.2 y hy) r⟩

lemma Law.extMono (a : Law p) {z : ℝ} (hz : z < 1) : MonotoneOn (ext p) (Icc 0 z) := by
  intro x hx y hy xy
  by_cases zx : x=0
  · rw [zx]
    unfold ext
    simp only [if_true]
    split
    · exact le_rfl
    next ny => exact (a.2 y ⟨lt_of_le_of_ne hy.1 (Ne.symm ny),hy.2.trans_lt hz⟩).1
  have xp := lt_of_le_of_ne hx.1 (Ne.symm zx)
  have yp := xp.trans_le xy
  simp only [ext,if_neg zx,if_neg yp.ne']
  exact a.1 ⟨xp,hx.2.trans_lt hz⟩ ⟨yp,hy.2.trans_lt hz⟩ xy

lemma canonical (hp : Law p) : Gate p (exactGate p) := by
  have integrable (x y : ℝ) (hx : 0 ≤ x) (xy : x ≤ y) (hy : y < 1) :
      IntervalIntegrable (ext p) volume x y := by
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le xy]
    exact (hp.extMono hy).mono (Icc_subset_Icc hx le_rfl)
  have sandwich (x y : ℝ) (hx : 0 ≤ x) (xy : x ≤ y) (hy : y < 1) :
      (y-x)*ext p x ≤ (∫ u in x..y, ext p u) ∧ (∫ u in x..y, ext p u) ≤ (y-x)*ext p y := by
    have hm := hp.extMono hy
    have hc := integrable x y hx xy hy
    have lo := intervalIntegral.integral_mono_on xy
      (intervalIntegrable_const (c:=ext p x)) hc
      (fun u hu => hm ⟨hx,xy⟩ ⟨hx.trans hu.1,hu.2⟩ hu.1)
    have up := intervalIntegral.integral_mono_on xy hc
      (intervalIntegrable_const (c:=ext p y))
      (fun u hu => hm ⟨hx.trans hu.1,hu.2⟩ ⟨hx.trans xy,le_rfl⟩ hu.2)
    simpa [intervalIntegral.integral_const,smul_eq_mul] using And.intro lo up
  constructor
  · intro x hx
    have h := sandwich 0 x le_rfl hx.1.le hx.2
    simp only [ext,if_true,if_neg hx.1.ne',sub_zero,mul_zero] at h
    unfold exactGate
    exact ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  intro x hx y hy xy
  have eq := intervalIntegral.integral_add_adjacent_intervals (integrable 0 x le_rfl hx.1.le hx.2)
    (integrable x y hx.1.le xy hy.2)
  have h := sandwich x y hx.1.le xy hy.2
  have sx : ext p x = p x := if_neg hx.1.ne'
  have sy : ext p y = p y := if_neg hy.1.ne'
  rw [sx,sy] at h
  unfold exactGate
  constructor <;> linarith only [eq,h.1,h.2]

lemma Gate.mono (h : Gate p u) (hp : Law p) : MonotoneOn u unit := by
  intro x hx y hy xy
  exact sub_nonneg.mp ((mul_nonneg hx.1.le (sub_nonneg.mpr (hp.1 hx hy xy))).trans
    (h.2 _ hx _ hy xy).1)

lemma izero (p v : ℝ → ℝ) : I p v 0 = 0 := by simp [I,ext]
lemma ireal (p v : ℝ → ℝ) (x : ℝ) (hx : x ∈ unit) : I p v x = x*p x-v x := by
  simp [I,ext,hx.1.ne']

lemma Gate.isand (h : Gate p v) {x y : ℝ} (xp : 0 ≤ x) (xy : x ≤ y) (yu : y < 1) :
    (y-x)*ext p x ≤ I p v y-I p v x ∧ I p v y-I p v x ≤ (y-x)*ext p y := by
  rcases eq_or_lt_of_le xp with eq|lt
  · subst x
    rcases eq_or_lt_of_le xy with eq|lt
    · subst y
      simp
    rw [ireal p v y ⟨lt,yu⟩,izero]
    simp only [ext,if_true,if_neg lt.ne']
    constructor <;> linarith only [(h.1 y ⟨lt,yu⟩).1,(h.1 y ⟨lt,yu⟩).2]
  have yp := lt.trans_le xy
  obtain ⟨l,r⟩ := h.2 x ⟨lt,xy.trans_lt yu⟩ y ⟨yp,yu⟩ xy
  simp only [I,ext,if_neg lt.ne',if_neg yp.ne']
  constructor <;> linarith only [l,r]

lemma side (hp : Law p) (hq : Law q) (hu : Gate p u) (hv : Gate q v)
    (near : Near e p q) (he : 0 < e) (t : ℝ) (ht : t ∈ unit) :
    I p u t ≤ I q v t + 2*e := by
  have qpos : 0 ≤ I q v t := by rw [ireal _ _ _ ht]; exact sub_nonneg.mpr (hv.1 _ ht).2
  rcases le_or_gt t e with l|l
  · rw [ireal _ _ _ ht]
    have g := mul_le_mul_of_nonneg_left (hp.2 t ht).2 ht.1.le
    linarith only [qpos,g,he,l,(hu.1 t ht).1]
  let z := t-e
  have zp : 0 < z := sub_pos.mpr l
  have zt : z ≤ t := sub_le_self _ he.le
  have eq : z+e = t := sub_add_cancel _ _
  have shift := ClockPrimitives.side 0 z e zp.le (ext p) (fun x => ext q (x+e))
    (I p u) (fun x => I q v (x+e)) (hp.extMono (zt.trans_lt ht.2))
    (fun a ha b hb ab => (hu.isand ha.1 ab (hb.2.trans_lt (zt.trans_lt ht.2))).2)
    (by
      intro a ha b hb ab
      have k := (hv.isand (x:=a+e) (y:=b+e) (by linarith [ha.1]) (by linarith)
        (by linarith [hb.2,ht.2])).1
      rw [add_sub_add_right_eq_sub] at k
      exact k)
    (by
      intro x hx
      have xe : x+e ∈ unit := ⟨by linarith [hx.1],by linarith [hx.2,ht.2]⟩
      rcases hx.1.eq_or_lt with h|h
      · subst x
        simp only [ext,if_true,if_neg xe.1.ne']
        linarith [(hq.2 _ xe).1]
      have xh : x ∈ unit := ⟨h,hx.2.trans_lt (zt.trans_lt ht.2)⟩
      simp only [ext,if_neg h.ne',if_neg xe.1.ne']
      linarith only [(near x xh _ xe le_rfl).1])
  rw [eq,izero,zero_add] at shift
  have add := (hu.isand zp.le zt ht.2).2
  rw [show ext p t = p t from if_neg ht.1.ne'] at add
  have pos : 0 ≤ I q v e := by
    have ee : e ∈ unit := ⟨he,l.trans ht.2⟩
    rw [ireal q v e ee]
    exact sub_nonneg.mpr (hv.1 _ ee).2
  have g := mul_le_mul_of_nonneg_left (hp.2 _ ht).2 (sub_nonneg.mpr zt)
  have lim := mul_le_mul_of_nonneg_right (zt.trans ht.2.le) he.le
  linarith only [add,g,lim,shift,pos,eq]

lemma gate_close (hp : Law p) (hq : Law q) (hu : Gate p u) (hv : Gate q v)
    (near : Near e p q) (he : 0 < e) : Near (4*e) u v := by
  have once {f g m n : ℝ → ℝ} (a : Law f) (b : Law g) (c : Gate f m) (d : Gate g n)
      (z : Near e f g) (x y) (hx : x ∈ unit) (hy : y ∈ unit) (xy : x+4*e ≤ y) :
      m x ≤ n y + 4*e := by
    have hr : x+e ∈ unit := ⟨by linarith [hx.1],by linarith [hy.2]⟩
    have p1 := side b a d c z.swap he x hx
    have p2 := (d.isand hx.1.le (le_add_of_nonneg_right he.le) hr.2).2
    rw [show ext g (x+e) = g (x+e) from if_neg hr.1.ne',ireal g n _ hr,ireal g n _ hx] at p2
    rw [ireal g n _ hx,ireal f m _ hx] at p1
    have p3 := mul_le_mul_of_nonneg_left (z x hx _ hr le_rfl).1 hx.1.le
    have p4 := d.mono b hr hy (by linarith)
    linarith only [p1,p2,p3,p4,mul_le_mul_of_nonneg_right hx.2.le he.le,he]
  exact fun x hx y hy xy => ⟨once hp hq hu hv near x y hx hy xy,
    once hq hp hv hu near.swap x y hx hy xy⟩

lemma mesh (he : 0 < e) : ∃ S : Finset ℝ, (∀ z ∈ S, z ∈ unit) ∧
    ∀ x ∈ unit, ∀ y ∈ unit, x+e ≤ y → ∃ z ∈ S, x ≤ z ∧ z ≤ y := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/e)
  have np : (0:ℝ) < n := (by positivity : 0 < 1/e).trans hn
  let S := (Finset.range n).image (fun i : ℕ => (i:ℝ)/n)
  letI : DecidablePred (fun u : ℝ => u ∈ unit) := fun u => Classical.propDecidable _
  refine ⟨S.filter (fun u => u ∈ unit),fun z hz => (Finset.mem_filter.mp hz).2,?_⟩
  intro x hx y hy gap
  let i := ⌊x*n⌋₊+1
  have up : x ≤ (i:ℝ)/n := by
    apply (le_div_iff₀ np).mpr
    unfold i
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have lo : (i:ℝ)/n ≤ y := by
    apply (div_le_iff₀ np).mpr
    unfold i
    push_cast
    linarith only [Nat.floor_le (mul_pos hx.1 np).le,(div_lt_iff₀ he).mp hn,
      mul_le_mul_of_nonneg_right gap np.le]
  have li : i < n := by
    have v := (div_lt_iff₀ np).mp (lo.trans_lt hy.2)
    rw [one_mul] at v
    exact_mod_cast v
  exact ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr li,rfl⟩,
    ⟨hx.1.trans_le up,lo.trans_lt hy.2⟩⟩,up,lo⟩

lemma near_of_vals (hf : Law f) (hg : Law g) (S : Finset ℝ)
    (hs : ∀ z ∈ S, z ∈ unit)
    (grid : ∀ x ∈ unit, ∀ y ∈ unit, x+e ≤ y → ∃ z ∈ S, x ≤ z ∧ z ≤ y)
    (cmp : ∀ z ∈ S, |f z-g z| ≤ e) : Near e f g := by
  intro x hx y hy xy
  obtain ⟨z,hz,xz,zy⟩ := grid x hx y hy xy
  obtain ⟨l,r⟩ := abs_le.mp (cmp z hz)
  exact ⟨by linarith only [hf.1 hx (hs z hz) xz,hg.1 (hs z hz) hy zy,r],
    by linarith only [hg.1 hx (hs z hz) xz,hf.1 (hs z hz) hy zy,l]⟩

def limits (B : ℕ → Set (ℝ → ℝ)) : Set (ℝ → ℝ) :=
  {f | Law f ∧ ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∃ g ∈ B n, Near e f g}

variable {B : ℕ → Set (ℝ → ℝ)}

lemma closed (f : ℕ → ℝ → ℝ) (hm : ∀ n, f n ∈ limits B)
    (lim : ∀ t ∈ unit, ∃ l : ℝ, Tendsto (fun n => f n t) atTop (𝓝 l)) :
    ∃ L ∈ limits B, ∀ t ∈ unit, Tendsto (fun n => f n t) atTop (𝓝 (L t)) := by
  classical
  let L (t : ℝ) := if h : t ∈ unit then (lim t h).choose else 0
  have lt (x) (hx : x ∈ unit) : Tendsto (fun n => f n x) atTop (𝓝 (L x)) := by
    rw [show L x = _ from dif_pos hx]
    exact (lim x hx).choose_spec
  have law : Law L := by
    refine ⟨fun x hx y hy hxy => le_of_tendsto_of_tendsto' (lt x hx) (lt y hy)
      (fun n => (hm n).1.1 hx hy hxy),fun t ht => ?_⟩
    exact isClosed_Icc.mem_of_tendsto (lt t ht) (Eventually.of_forall fun n => (hm n).1.2 t ht)
  refine ⟨L,⟨law,?_⟩,lt⟩
  intro e he
  obtain ⟨S,hs,hg⟩ := mesh (half_pos he)
  have all : ∀ᶠ n in atTop, ∀ x ∈ S, |f n x - L x| ≤ e/2 := by
    rw [eventually_all_finset]
    intro x hx
    filter_upwards [Metric.tendsto_nhds.mp (lt _ (hs x hx)) _ (half_pos he)] with n hn
    simpa [Real.dist_eq] using hn.le
  obtain ⟨k,hk⟩ := all.exists
  have a := near_of_vals (hm k).1 law S hs hg hk
  filter_upwards [(hm k).2 _ (half_pos he)] with n hn
  obtain ⟨g,hg,l⟩ := hn
  exact ⟨g,hg,(a.swap.trans l (half_pos he) (half_pos he)).mono (by linarith)⟩

lemma convex (cv : ∀ n, Convex ℝ (B n)) : Convex ℝ (limits B) := by
  intro f hf g hg a b ha hb sum
  constructor
  · constructor
    · intro x hx y hy xy
      exact add_le_add (mul_le_mul_of_nonneg_left (hf.1.1 hx hy xy) ha)
        (mul_le_mul_of_nonneg_left (hg.1.1 hx hy xy) hb)
    intro x hx
    obtain ⟨f0,f1⟩ := hf.1.2 x hx
    obtain ⟨g0,g1⟩ := hg.1.2 x hx
    change a*f x+b*g x ∈ Icc (0:ℝ) 1
    exact ⟨add_nonneg (mul_nonneg ha f0) (mul_nonneg hb g0),
      (add_le_add (mul_le_of_le_one_right ha f1) (mul_le_of_le_one_right hb g1)).trans_eq sum⟩
  intro e he
  filter_upwards [hf.2 _ he,hg.2 _ he] with n a' b'
  obtain ⟨p,hp,ap⟩ := a'
  obtain ⟨q,hq,bq⟩ := b'
  refine ⟨_,cv n hp hq ha hb sum,?_⟩
  intro x hx y hy xy
  obtain ⟨l,r⟩ := ap x hx y hy xy
  obtain ⟨j,k⟩ := bq x hx y hy xy
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have de := congrArg (fun z => z*e) sum
  constructor
  · linarith only [de,mul_le_mul_of_nonneg_left l ha,mul_le_mul_of_nonneg_left j hb]
  · linarith only [de,mul_le_mul_of_nonneg_left r ha,mul_le_mul_of_nonneg_left k hb]

lemma Gate.law (hp : Law p) (h : Gate p v) : Law v := by
  refine ⟨h.mono hp,fun x hx => ⟨(h.1 _ hx).1,?_⟩⟩
  exact (h.1 _ hx).2.trans ((mul_le_of_le_one_right hx.1.le (hp.2 _ hx).2).trans hx.2.le)

def Test (k : Bool) (p v : ℝ → ℝ) (e : ℝ) :=
  Gate p v ∧ (k = true → ∀ x ∈ unit, x*p x-v x ≤ 4998/10000+e)
def mode (k : Bool) (p : ℝ → ℝ) := if k then four p else p

lemma liftGate (valid : ∀ n, ∀ f ∈ B n, Law f)
    {ε : ℕ → ℝ} (eps : ∀ n, 0 < ε n) (zero : Tendsto ε atTop (𝓝 0))
    (step : ∀ n, ∀ f ∈ B n, ∀ k : Bool, ∃ v u, u ∈ B n ∧ Near (ε n) v u ∧ Test k (mode k f) v (ε n))
    (f) (hf : f ∈ limits B) (k : Bool) :
    ∃ v ∈ limits B, Test k (mode k f) v 0 := by
  let p := mode k f
  let u := exactGate p
  have islaw (g) (hg : Law g) : Law (mode k g) := by
    cases k
    · exact hg
    · exact hg.four
  have hp : Law p := islaw f hf.1
  have hu : Gate p u := canonical hp
  have prep (e : ℝ) (he : 0 < e) : ∀ᶠ n in atTop, ∃ q v w, w ∈ B n ∧ Law q ∧ Gate q v ∧
      Near (4*e) p q ∧ Near (ε n) v w ∧ Test k q v (ε n) := by
    filter_upwards [hf.2 e he] with n hn
    obtain ⟨g,hg,near⟩ := hn
    obtain ⟨v,w,hw,rel,test⟩ := step n g hg k
    refine ⟨mode k g,v,w,hw,islaw g (valid n g hg),test.1,?_,rel,test⟩
    change Near _ (mode k f) _
    cases k
    · exact near.mono (by linarith)
    · exact near.four hf.1 (valid n g hg) he
  refine ⟨u,⟨hu.law hp,?_⟩,hu,?_⟩
  · intro d hd
    let e := d/20
    have he : 0 < e := by unfold e; positivity
    filter_upwards [prep e he,zero.eventually (gt_mem_nhds he)] with n hn ln
    obtain ⟨q,v,w,hw,hq,hv,near,rel,_⟩ := hn
    have a := gate_close hp hq hu hv near (by positivity)
    exact ⟨w,hw,(a.trans rel (by positivity) (eps n)).mono (by unfold e at *; linarith)⟩
  intro h x hx
  by_contra! bad
  let e := (x*p x-u x-4998/10000)/12
  have he : 0 < e := by unfold e; change _ < x*p x-u x at bad; linarith
  obtain ⟨n,hn,ln⟩ := ((prep e he).and (zero.eventually (gt_mem_nhds he))).exists
  obtain ⟨q,v,w,hw,hq,hv,near,_,test⟩ := hn
  have a := side hp hq hu hv near (by positivity) x hx
  rw [ireal _ _ _ hx,ireal _ _ _ hx] at a
  have er := test.2 h x hx
  unfold e at ln a he
  linarith only [ln,a,er,he]
lemma act (cv : ∀ n, Convex ℝ (B n))
    (lift : ∀ f ∈ limits B, ∀ k : Bool, ∃ u ∈ limits B, Test k (mode k f) u 0)
    (H) (hh : H ∈ limits B) (F) (hf : F ∈ limits B)
    (a b e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (sum : a+b+e=1) :
      ∃ Y ∈ limits B,
        let V := fun x => a*F x + b*(1-(1-F x)^4)
        (∀ x ∈ unit, Y x ≤ e*H x+x*V x) ∧
        (∀ x ∈ unit, ∀ y ∈ unit, x ≤ y →
          e*(H y-H x)+x*(V y-V x) ≤ Y y-Y x ∧ Y y-Y x ≤ e*(H y-H x)+y*(V y-V x)) := by
  obtain ⟨U,hu,gu,_⟩ := lift F hf false
  obtain ⟨W,hw,gw,_⟩ := lift F hf true
  change Gate F U at gu
  change Gate (four F) W at gw
  let z : Fin 3 → ℝ → ℝ := ![U,W,H]
  let k : Fin 3 → ℝ := ![a,b,e]
  have incl (i : Fin 3) (_ : i ∈ Finset.univ) : z i ∈ limits B := by
    fin_cases i
    · exact hu
    · exact hw
    · exact hh
  have pos (i : Fin 3) (_ : i ∈ Finset.univ) : 0 ≤ k i := by
    fin_cases i
    · exact ha
    · exact hb
    · exact he
  have one : ∑ i, k i = 1 := by simpa [Fin.sum_univ_three,k,add_assoc] using sum
  refine ⟨_,(convex cv).sum_mem pos one incl,?_⟩
  have eq (x) : (∑ i, k i • z i) x = a*U x+b*W x+e*H x := by
    simp [Fin.sum_univ_three,k,z,add_assoc]
  constructor
  · intro x hx
    rw [eq]
    have l := mul_le_mul_of_nonneg_left (gu.1 _ hx).2 ha
    have r := mul_le_mul_of_nonneg_left (gw.1 _ hx).2 hb
    unfold four at r
    linarith only [l,r]
  intro x hx y hy xy
  rw [eq,eq]
  obtain ⟨l,r⟩ := gu.2 _ hx _ hy xy
  obtain ⟨s,t⟩ := gw.2 _ hx _ hy xy
  unfold four at s t
  constructor
  · linarith only [mul_le_mul_of_nonneg_left l ha,mul_le_mul_of_nonneg_left s hb]
  · linarith only [mul_le_mul_of_nonneg_left r ha,mul_le_mul_of_nonneg_left t hb]

end ClockWeak
end
open ClockWeak

theorem condorcet_clock_uniform_obstruction
    (B : ℕ → Set (ℝ → ℝ)) (valid : ∀ n, ∀ f ∈ B n,
      MonotoneOn f (Set.Ioo 0 1) ∧ ∀ t ∈ Set.Ioo (0:ℝ) 1, f t ∈ Set.Icc (0:ℝ) 1)
    (cv : ∀ n, Convex ℝ (B n))
    (ε : ℕ → ℝ) (eps : ∀ n, 0 < ε n) (zero : Filter.Tendsto ε Filter.atTop (nhds 0))
    (H : ℝ → ℝ) (hl : MonotoneOn H (Set.Ioo 0 1) ∧
      ∀ t ∈ Set.Ioo (0:ℝ) 1, H t ∈ Set.Icc (0:ℝ) 1)
    (hz : H (1/4) = 0) (hr : ∀ t ∈ Set.Ioo (1/4:ℝ) 1, 4*t*(1-H t)^3=1) :
    let near := fun (n : ℕ) (f g : ℝ → ℝ) => ∀ x ∈ Set.Ioo (0:ℝ) 1, ∀ y ∈ Set.Ioo (0:ℝ) 1,
      x+ε n ≤ y → f x ≤ g y+ε n ∧ g x ≤ f y+ε n
    (∀ n, ∃ f ∈ B n, near n H f) →
    (∀ n, ∀ f ∈ B n, ∀ k : Bool, ∃ v u : ℝ → ℝ, u ∈ B n ∧ near n v u ∧
      let p := fun x => if k then 1-(1-f x)^4 else f x
      ((∀ x ∈ Set.Ioo (0:ℝ) 1, 0 ≤ v x ∧ v x ≤ x*p x) ∧
       (∀ x ∈ Set.Ioo (0:ℝ) 1, ∀ y ∈ Set.Ioo (0:ℝ) 1, x ≤ y →
          x*(p y-p x) ≤ v y-v x ∧ v y-v x ≤ y*(p y-p x))) ∧
      (k = true → ∀ x ∈ Set.Ioo (0:ℝ) 1, x*p x-v x ≤ 4998/10000+ε n)) →
    False := by
  intro near src step
  have data : ∀ n, ∀ f ∈ B n, ∀ k : Bool, ∃ v u, u ∈ B n ∧ Near (ε n) v u ∧
      Test k (mode k f) v (ε n) := by
    intro n f hf k
    obtain ⟨v,u,hu,e,g,cond⟩ := step n f hf k
    refine ⟨v,u,hu,e,?_⟩
    cases k <;> exact ⟨g,cond⟩
  have mem : H ∈ limits B := by
    refine ⟨hl,?_⟩
    intro e he
    filter_upwards [zero.eventually (gt_mem_nhds he)] with n hn
    obtain ⟨f,hf,r⟩ := src n
    exact ⟨_,hf,Near.mono r hn.le⟩
  have lift := liftGate (B:=B) valid eps zero data
  refine condorcet_ideal_fold_clock_obstruction (limits B) (fun f hf => hf.1)
    (fun f hf => ClockWeak.closed f hf) (act cv lift) H mem hz hr (ClockWeak.convex cv) ?_
  intro f hf
  obtain ⟨Y,hy,p,q⟩ := lift f hf true
  have h : Gate (four f) Y := p
  refine ⟨Y,hy,?_,h.2⟩
  intro x hx
  exact ⟨(h.1 x hx).2,by simpa [mode,four] using q rfl x hx⟩
