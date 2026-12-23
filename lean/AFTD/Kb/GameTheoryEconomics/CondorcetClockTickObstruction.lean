import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockTickTable

/-!
# condorcet_clock_tick_obstruction

Topic: social_choice   Node: 608a36bd6da3

Provenance: helper lemma. OP-4157, IN-2587. Testing the four-child fold rule for the election problem in https://hexagonmath.org/pdf/2611.00898v1. The finite analysis and integer pricing experiment 74547 are in state/campaigns/condorcet_four_tools/finite_floor.md.

On any grid with step at most .0001 reaching .951, one cannot realize all the forty-floor mixtures satisfying the stated bounds on early mass, saturation and weighted deficit, followed by five four-branch gates with a terminal cost at most .4998.
-/

open Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 3500
noncomputable section
namespace ClockGroups

def g (x : ℝ) := 1-(1-x)^4
def X (h : ℝ) (n : ℕ) := n*h
def k (h : ℝ) (t : ℕ → ℝ) (i : ℕ) := ⌈t i/h⌉₊
def stop (h : ℝ) (t : ℕ → ℝ) (i : ℕ) :=
  if i < 40 then k h t (i+1) else k h t i+1
def group (h : ℝ) (t : ℕ → ℝ) (i : ℕ) := Ico (k h t i) (stop h t i)
def weight (t : ℕ → ℝ) (i : ℕ) := t (i+1)-t i
def z (t : ℕ → ℝ) (i : ℕ) := (if i < 40 then t (i+1) else t i)+1/10000
def mean (h : ℝ) (t : ℕ → ℝ) (f : ℕ → ℝ) (i : ℕ) :=
  (∑ j ∈ group h t i, f j)/(group h t i).card
def I (h : ℝ) (f : ℕ → ℝ) (n : ℕ) := h*(∑ j ∈ range n, f j)
def C (h : ℝ) (t : ℕ → ℝ) (f : ℕ → ℝ) (i : ℕ) :=
  ∑ j ∈ range i, weight t j*mean h t f j
def error : ℝ := 1/10000000000000000
structure Cuts (h : ℝ) (t : ℕ → ℝ) (M : ℕ) : Prop where
  pos : 0 < h
  small : h ≤ 1/10000
  high : 951/1000 ≤ X h M
  last : t 40=95/100
  endpt : t 41=1
  spec : ∀ i < 41, 32/100 ≤ t i ∧ t i ≤ 95/100 ∧ t i+1/10000 < t (i+1)

variable {h : ℝ} {t : ℕ → ℝ} {M : ℕ}

lemma xp (p : 0 < h) (n : ℕ) : 0 ≤ X h n := by unfold X; positivity
lemma xm (p : 0 < h) : StrictMono (X h) := by
  intro i j hij
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) p

lemma round (a : Cuts h t M) {i : ℕ} (hi : i < 41) :
    t i ≤ X h (k h t i) ∧ X h (k h t i) < t i+h := by
  have p : 0 < t i := by linarith [(a.spec i hi).1]
  refine ⟨(div_le_iff₀ a.pos).mp (Nat.le_ceil _),?_⟩
  have e := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg p.le a.pos.le)) a.pos
  rwa [add_mul,div_mul_cancel₀ _ a.pos.ne',one_mul] at e

lemma increase (a : Cuts h t M) {i : ℕ} (hi : i < 40) : k h t i < k h t (i+1) := by
  apply (xm a.pos).lt_iff_lt.mp
  have b : i < 41 := by omega
  linarith only [(round a b).2,a.small,(a.spec i b).2.2,(round a (show i+1<41 by omega)).1]

lemma belongs (a : Cuts h t M) {i : ℕ} (hi : i < 41) : k h t i ∈ group h t i := by
  refine mem_Ico.mpr ⟨le_rfl,?_⟩
  unfold stop
  split
  next l => exact increase a l
  next => omega

lemma size (a : Cuts h t M) {i : ℕ} (hi : i < 41) : 0 < ((group h t i).card:ℝ) := by
  exact_mod_cast card_pos.mpr (show (group h t i).Nonempty from ⟨_,belongs a hi⟩)

lemma indices (a : Cuts h t M) {i n : ℕ} (hi : i < 41) (hn : n ∈ group h t i) :
    k h t i ≤ n ∧ t i ≤ X h n ∧ X h n ≤ z t i ∧ n ≤ M := by
  obtain ⟨l,r⟩ := mem_Ico.mp hn
  refine ⟨l,(round a hi).1.trans ((xm a.pos).monotone l),?_⟩
  have b : X h n ≤ z t i ∧ z t i < X h M := by
    unfold stop at r
    unfold z
    split_ifs at r ⊢ with c
    · have d : i+1 < 41 := by omega
      constructor
      · linarith only [(xm a.pos) r,(round a d).2,a.small]
      · linarith only [(a.spec (i+1) d).2.1,a.high]
    · have eq : n = k h t i := by omega
      rw [eq]
      constructor
      · linarith only [(round a hi).2,a.small]
      · linarith only [(a.spec i hi).2.1,a.high]
  exact ⟨b.1,(xm a.pos).le_iff_le.mp (b.1.trans b.2.le)⟩

lemma avg_le (a : Cuts h t M) {i : ℕ} (hi : i < 41) {f : ℕ → ℝ} {c : ℝ}
    (b : ∀ j ∈ group h t i, f j ≤ c) : mean h t f i ≤ c := by
  rw [mean,div_le_iff₀ (size a hi)]
  simpa only [sum_const,nsmul_eq_mul,mul_comm c] using sum_le_sum b
lemma le_avg (a : Cuts h t M) {i : ℕ} (hi : i < 41) {f : ℕ → ℝ} {c : ℝ}
    (b : ∀ j ∈ group h t i, c ≤ f j) : c ≤ mean h t f i := by
  rw [mean,le_div_iff₀ (size a hi)]
  simpa only [sum_const,nsmul_eq_mul,mul_comm c] using sum_le_sum b

lemma avg_lin (a : Cuts h t M) {i : ℕ} (hi : i < 41) (f q : ℕ → ℝ) (A B : ℝ) :
    mean h t (fun j => A*f j-B*q j) i = A*mean h t f i-B*mean h t q i := by
  simp only [mean,sum_sub_distrib,←mul_sum]
  ring

lemma block (a : Cuts h t M) (f : ℕ → ℝ) {i : ℕ} (hi : i < 40) :
    I h f (k h t (i+1)) - I h f (k h t i) =
      (X h (k h t (i+1))-X h (k h t i))*mean h t f i := by
  have l := increase a hi
  have c : (group h t i).card = k h t (i+1)-k h t i := by simp [group,stop,hi]
  have e : X h (k h t (i+1))-X h (k h t i) = h*((group h t i).card:ℝ) := by
    unfold X
    rw [c,Nat.cast_sub l.le]
    ring
  rw [e,mean,mul_assoc,mul_div_cancel₀ _ (size a (show i<41 by omega)).ne']
  unfold I
  rw [←sum_range_add_sum_Ico f l.le]
  simp only [group,stop,if_pos hi]
  ring

lemma tail_block (p : 0 < h) (f : ℕ → ℝ) (i n : ℕ) (le : i ≤ n) (low high : ℝ)
    (b : ∀ j ∈ Ico i n, f j ∈ Set.Icc low high) :
    (X h n-X h i)*low ≤ I h f n-I h f i ∧ I h f n-I h f i ≤ (X h n-X h i)*high := by
  have l := sum_le_sum (s:=Ico i n) (fun j hj => (b j hj).1)
  have u := sum_le_sum (s:=Ico i n) (fun j hj => (b j hj).2)
  simp only [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub le] at l u
  unfold I X
  rw [←sum_range_add_sum_Ico f le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left l p.le,mul_le_mul_of_nonneg_left u p.le]

lemma offset (a : Cuts h t M) (f : ℕ → ℝ) (mon : Monotone f)
    (low : ∀ n, 0 ≤ f n) (start : I h f (k h t 0) ≤ 1/10000000000)
    (i : ℕ) (hi : i < 41) (n : ℕ) (hn : k h t i ≤ n) :
    (X h (k h t i)-t i-h)*f n ≤ I h f (k h t i)-C h t f i ∧
    I h f (k h t i)-C h t f i ≤ (X h (k h t i)-t i)*f n+1/10000000000 := by
  induction i generalizing n with
  | zero =>
    have l : 0 ≤ I h f (k h t 0) := mul_nonneg a.pos.le (sum_nonneg fun j _ => low j)
    rw [show C h t f 0 = 0 by simp [C]]
    obtain ⟨s,u⟩ := round a hi
    constructor
    · linarith only [l,mul_nonpos_of_nonpos_of_nonneg (show X h (k h t 0)-t 0-h ≤ 0 by linarith) (low n)]
    · linarith only [start,mul_nonneg (sub_nonneg.mpr s) (low n)]
  | succ i ih =>
    have ii : i < 41 := by omega
    have il : i < 40 := by omega
    have m : f (k h t i) ≤ mean h t f i :=
      le_avg a ii (fun j hj => mon (mem_Ico.mp hj).1)
    have v : mean h t f i ≤ f n := by
      apply avg_le a ii
      intro j hj
      have y := (mem_Ico.mp hj).2
      rw [stop,if_pos il] at y
      exact mon (y.le.trans hn)
    obtain ⟨l,u⟩ := ih ii (k h t i) le_rfl
    have a1 := round a ii
    have a2 := round a hi
    have l1 := mul_le_mul_of_nonpos_left m (show X h (k h t i)-t i-h ≤ 0 by linarith)
    have l2 := mul_le_mul_of_nonpos_left v (show X h (k h t (i+1))-t (i+1)-h ≤ 0 by linarith)
    have u1 := mul_le_mul_of_nonneg_left m (sub_nonneg.mpr a1.1)
    have u2 := mul_le_mul_of_nonneg_left v (sub_nonneg.mpr a2.1)
    have e : C h t f (i+1) = C h t f i + (t (i+1)-t i)*mean h t f i := sum_range_succ _ _
    constructor <;> linarith only [l1,l2,u1,u2,l,u,e,block a f il]

lemma gm {x y : ℝ} (xy : x ≤ y) (uy : y ≤ 1) : g x ≤ g y :=
  sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr uy) (sub_le_sub_left xy _) 4) _

lemma ge {x : ℝ} (b : x ∈ Set.Icc (0:ℝ) 1) : 0 ≤ g x ∧ g x ≤ 4*x := by
  refine ⟨(show 0 = g 0 by norm_num [g]).trans_le (gm b.1 b.2),?_⟩
  unfold g
  have h := mul_nonneg (sq_nonneg x) (show 0 ≤ 6-4*x+x^2 by nlinarith [b.2])
  linarith only [h]

lemma point_min {l x u : ℝ} (xl : l ≤ x) (xu : x ≤ u) (top : u ≤ 1) (a b : ℝ)
    (bp : 0 ≤ b) : min (a*g l-b*l) (a*g u-b*u) ≤ a*g x-b*x := by
  rcases le_total a 0 with h|h
  · exact min_le_of_right_le (sub_le_sub (mul_le_mul_of_nonpos_left (gm xu top) h)
      (mul_le_mul_of_nonneg_left xu bp))
  let s := 4*(1-x)^3
  have lo : g x-g l ≥ s*(x-l) := by
    have po := sub_nonneg.mpr (xu.trans top)
    have q := sub_nonneg.mpr xl
    have e : 0 ≤ (x-l)^2*(6*(1-x)^2+4*(x-l)*(1-x)+(x-l)^2) := by positivity
    unfold g s
    linarith only [e]
  have up : g u-g x ≤ s*(u-x) := by
    have e := (TickTable.secant xu top).2
    exact e
  rcases le_total b (a*s) with p|p
  · apply min_le_of_left_le
    linarith only [mul_le_mul_of_nonneg_left lo h,mul_le_mul_of_nonneg_right p (sub_nonneg.mpr xl)]
  apply min_le_of_right_le
  linarith only [mul_le_mul_of_nonneg_left up h,mul_le_mul_of_nonneg_right p (sub_nonneg.mpr xu)]

structure Process (h : ℝ) (M : ℕ) (F : ℕ → ℕ → ℝ) : Prop where
  valid : ∀ d < 6, Monotone (F d) ∧ ∀ n, F d n ∈ Set.Icc (0:ℝ) 1
  step : ∀ d < 5, ∀ n ≤ M,
    X h n*g (F d n) ≤ F (d+1) n + I h (fun k => g (F d k)) n ∧
    F (d+1) n + I h (fun k => g (F d k)) n ≤ (X h n+h)*g (F d n) + error
  cap : ∀ n ≤ M, I h (fun k => g (F 5 k)) n + (1-X h n-h)*g (F 5 n) ≤ 4998/10000
variable {F : ℕ → ℕ → ℝ}

def hit (F : ℕ → ℕ → ℝ) (d n : ℕ) := g (F d n)

lemma mono (r : Process h M F) {d : ℕ} (hd : d < 6) : Monotone (hit F d) :=
  fun _ n l => gm ((r.valid d hd).1 l) ((r.valid d hd).2 n).2
lemma pos (r : Process h M F) {d : ℕ} (hd : d < 6) (n) : 0 ≤ hit F d n :=
  (ge ((r.valid d hd).2 n)).1

lemma starts (a : Cuts h t M) (r : Process h M F)
    (low : ∀ n, X h n < t 0 → F 0 n ≤ error)
    (d : ℕ) (hd : d < 6) : I h (hit F d) (k h t 0) ≤ 1/10000000000 := by
  have i : 0 < (41:ℕ) := by decide
  have z : X h (k h t 0) ≤ 1 := by linarith [(round a i).2,(a.spec 0 i).2.1,a.small]
  have pre (n : ℕ) (hn : n < k h t 0) : F d n ≤ 5^d * error := by
    have x : X h n < t 0 := (lt_div_iff₀ a.pos).mp (Nat.lt_ceil.mp hn)
    have b : n ≤ M := (xm a.pos).le_iff_le.mp (by linarith [a.high,(a.spec 0 i).2.1])
    induction d with
    | zero => simpa using low n x
    | succ d ih =>
      have dt : d < 5 := by omega
      have u := (r.step d dt n b).2
      have y : 0 ≤ I h (hit F d) n := mul_nonneg a.pos.le (sum_nonneg fun j _ => pos r (Nat.lt_succ_of_lt dt) j)
      have p : hit F d n ≤ 4*F d n := (ge ((r.valid _ (Nat.lt_succ_of_lt dt)).2 n)).2
      have c := mul_le_of_le_one_left (pos r (Nat.lt_succ_of_lt dt) n)
        (show X h n+h ≤ 1 by linarith [(a.spec 0 i).2.1,a.small])
      have e : error ≤ (5:ℝ)^d * error :=
        le_mul_of_one_le_left (by unfold error; norm_num) (one_le_pow₀ (by norm_num))
      change _ + I h (hit F d) n ≤ _ * hit F d n + error at u
      rw [pow_succ]
      linarith only [u,c,y,p,e,ih (Nat.lt_succ_of_lt dt)]
  have b : ∀ j ∈ range (k h t 0), hit F d j ≤ 4*(5:ℝ)^5*error := by
    intro j hj
    have e := pow_le_pow_right₀ (show (1:ℝ) ≤ 5 by norm_num) (show d ≤ 5 by omega)
    have p := mul_le_mul_of_nonneg_right e (show 0 ≤ error by unfold error; norm_num)
    exact (ge ((r.valid _ hd).2 j)).2.trans (by linarith [pre j (mem_range.mp hj)])
  have u := sum_le_sum b
  rw [sum_const,card_range,nsmul_eq_mul] at u
  have p := mul_le_mul_of_nonneg_left u a.pos.le
  have v := mul_le_mul_of_nonneg_right z (show 0 ≤ 4*(5:ℝ)^5*error by unfold error; norm_num)
  unfold error X at v
  unfold error at p
  unfold I
  linarith only [p,v]

lemma grid_step (a : Cuts h t M) (r : Process h M F)
    (low : ∀ n, X h n < t 0 → F 0 n ≤ error)
    {d i n : ℕ} (hd : d < 5) (hi : i < 41) (hn : n ∈ group h t i)
    (L U : ℝ) (top : U ≤ 1)
    (b : ∀ j ∈ group h t i, F d j ∈ Set.Icc L U) :
    t i * hit F d n ≤ F (d+1) n + C h t (hit F d) i + 1/10000000000 ∧
    F (d+1) n + C h t (hit F d) i ≤ (t i+2/10000)*g U+(z t i-t i)*(g U-g L)+1/10000000000 := by
  obtain ⟨l,x,y,sm⟩ := indices a hi hn
  have pre := offset a (hit F d) (mono r (Nat.lt_succ_of_lt hd)) (pos r (Nat.lt_succ_of_lt hd)) (starts a r low _ (Nat.lt_succ_of_lt hd)) i hi n l
  have step := r.step d hd n sm
  change X h n * hit F d n ≤ F (d+1) n + I h (hit F d) n ∧
    F (d+1) n + I h (hit F d) n ≤ (X h n+h)*hit F d n + error at step
  have mid (j) (hj : j ∈ Ico (k h t i) n) : hit F d j ∈ Set.Icc (g L) (hit F d n) := by
    obtain ⟨a1,a2⟩ := mem_Ico.mp hj
    have m := b j (mem_Ico.mpr ⟨a1,a2.trans (mem_Ico.mp hn).2⟩)
    exact ⟨gm m.1 (m.2.trans top),mono r (Nat.lt_succ_of_lt hd) a2.le⟩
  have inc := tail_block a.pos _ _ _ l _ _ mid
  constructor
  · linarith only [step.1,pre.2,inc.2]
  have u : hit F d n ≤ g U := gm (b n hn).2 top
  have gl : g L ≤ hit F d n := gm (b n hn).1 ((r.valid _ (Nat.lt_succ_of_lt hd)).2 n).2
  have c := mul_le_mul_of_nonneg_right a.small (pos r (Nat.lt_succ_of_lt hd) n)
  have cost := mul_le_mul_of_nonneg_right (show X h n-X h (k h t i) ≤ z t i-t i by
    linarith [(round a hi).1]) (sub_nonneg.mpr gl)
  have tk : t i ≤ z t i := x.trans y
  have b1 := mul_le_mul_of_nonneg_left u (show 0 ≤ t i+2/10000+ (z t i-t i) by
    linarith [(a.spec i hi).1])
  have lim : error ≤ 1/10000000000 := by unfold error; norm_num
  linarith only [step.2,pre.1,inc.1,c,cost,b1,lim]

lemma grouped (a : Cuts h t M) (r : Process h M F)
    (low : ∀ n, X h n < t 0 → F 0 n ≤ error)
    {L U : ℕ → ℕ → ℝ}
    (box : ∀ d < 6, ∀ i < 41, 0 ≤ L d i ∧ L d i ≤ U d i ∧ U d i ≤ 1)
    (init : ∀ i < 41, ∀ n ∈ group h t i, F 0 n ∈ Set.Icc (L 0 i) (U 0 i))
    (adv : ∀ d < 5, ∀ i < 41,
      (L (d+1) i = 0 ∨ L (d+1) i + (∑ j ∈ range i, weight t j*g (U d j)) + 1/10000000000 ≤
        t i * g (L d i)) ∧
      (t i+2/10000)*g (U d i) + (z t i-t i)*(g (U d i)-g (L d i)) + 1/10000000000 ≤
        U (d+1) i + (∑ j ∈ range i, weight t j*g (L d j)))
    (price : ∀ V B : ℕ → ℕ → ℝ,
      (∀ d < 6, ∀ i < 41, ∀ a b : ℝ, 0 ≤ b →
        min (a*g (L d i)-b*L d i) (a*g (U d i)-b*U d i) ≤ a*B d i-b*V d i) →
      (∀ d < 5, ∀ i < 41, t i*B d i ≤ V (d+1) i +
        (∑ j ∈ range i, weight t j * B d j) + 1/10000000000) →
      1/2 < ∑ i ∈ range 41, weight t i * B 5 i) : False := by
  have all (d) (hd : d < 6) : ∀ i < 41, ∀ n ∈ group h t i, F d n ∈ Set.Icc (L d i) (U d i) := by
    induction d with
    | zero => exact init
    | succ d ih =>
      have lt : d < 5 := by omega
      have ind := ih (Nat.lt_succ_of_lt lt)
      intro i hi n hn
      have range_ (j) (hj : j ∈ range i) :
          weight t j*g (L d j) ≤ weight t j*mean h t (hit F d) j ∧
          weight t j*mean h t (hit F d) j ≤ weight t j*g (U d j) := by
        have ji : j < 41 := (mem_range.mp hj).trans hi
        have wp : 0 ≤ weight t j := by unfold weight; linarith [(a.spec j ji).2.2]
        exact ⟨mul_le_mul_of_nonneg_left (le_avg a ji (fun k hk =>
          gm (ind _ ji _ hk).1 ((r.valid _ (Nat.lt_succ_of_lt lt)).2 k).2)) wp,
          mul_le_mul_of_nonneg_left (avg_le a ji (fun k hk =>
            gm (ind _ ji _ hk).2 (box _ (Nat.lt_succ_of_lt lt) _ ji).2.2)) wp⟩
      have y := grid_step a r low lt hi hn (L d i) (U d i) (box _ (Nat.lt_succ_of_lt lt) _ hi).2.2 (ind _ hi)
      unfold C at y
      obtain ⟨c,e⟩ := adv d lt i hi
      constructor
      · rcases c with c|c
        · rw [c]
          exact ((r.valid _ hd).2 n).1
        have l : g (L d i) ≤ hit F d n := gm (ind _ hi _ hn).1 ((r.valid _ (Nat.lt_succ_of_lt lt)).2 n).2
        have p := mul_le_mul_of_nonneg_left l (show 0 ≤ t i by linarith [(a.spec i hi).1])
        have v := sum_le_sum (s:=range i) fun j hj => (range_ j hj).2
        linarith only [y.1,p,c,v]
      · have v := sum_le_sum (s:=range i) fun j hj => (range_ j hj).1
        linarith only [e,y.2,v]
  let V (d) := mean h t (F d)
  let B (d) := mean h t (hit F d)
  have cap : ∑ i ∈ range 41, weight t i * B 5 i ≤ 1/2 := by
    have i : 40 < (41:ℕ) := by decide
    let j := k h t 40
    have m : B 5 40 = hit F 5 j := by
      simp [B,mean,group,stop,j,Nat.Ico_succ_singleton]
    have cap := r.cap j (indices a i (belongs a i)).2.2.2
    change I h (hit F 5) j + (1-X h j-h)*hit F 5 j ≤ _ at cap
    have bd := (offset a (hit F 5) (mono r (by decide)) (pos r (by decide))
      (starts a r low 5 (by decide)) 40 i j le_rfl).1
    change (X h j-t 40-h)*hit F 5 j ≤ I h (hit F 5) j-C h t (hit F 5) 40 at bd
    have gup : hit F 5 j ≤ 1 := by unfold hit g; exact sub_le_self _ (by positivity)
    have hu := (mul_le_of_le_one_right a.pos.le gup).trans a.small
    rw [sum_range_succ,m,show weight t 40 = 1-t 40 by rw [weight,a.endpt]]
    change C h t (hit F 5) 40 + _ ≤ _
    linarith only [cap,bd,hu]
  apply (not_lt.mpr cap)
  apply price V B
  · intro d hd i hi c b bp
    have rel := le_avg a hi (f:=fun j => c*hit F d j-b*F d j) (fun j hj =>
      point_min (all d hd i hi j hj).1 (all d hd i hi j hj).2 (box d hd i hi).2.2 c b bp)
    rw [avg_lin a hi (hit F d) (F d)] at rel
    exact rel
  intro d hd i hi
  have rel : mean h t (fun j => t i*hit F d j-1*F (d+1) j) i ≤
      C h t (hit F d) i + 1/10000000000 := by
    apply avg_le a hi
    intro j hj
    linarith only [(grid_step a r low hd hi hj _ _ (box _ (Nat.lt_succ_of_lt hd) _ hi).2.2 (all _ (Nat.lt_succ_of_lt hd) _ hi)).1]
  rw [avg_lin a hi (hit F d) (F (d+1)),one_mul] at rel
  change t i*B d i-V (d+1) i ≤ C h t (hit F d) i+1/10000000000 at rel
  change _ ≤ _ + C h t (hit F d) i + _
  linarith only [rel]

end ClockGroups
end
open ClockGroups

theorem condorcet_clock_tick_obstruction (M : ℕ) (h : ℝ) (hp : 0 < h) (hs : h ≤ 1/10000)
    (hm : 951/1000 ≤ M*h) :
    let g := fun x : ℝ => 1-(1-x)^4
    let P := fun x : ℝ => (1+(1-x))*(1+(1-x)^2)
    let S := fun x : ℝ => 4*(1-x)^3
    let x := fun n : ℕ => (n:ℝ)*h
    let e : ℝ := 1/10000000000000000
    ¬∀ t a : ℕ → ℝ, t 41 = 1 → t 40 = 95/100 → a 40 = 0 → (∑ j ∈ Finset.range 41, a j)=1 →
      (∀ i < 41, 0 ≤ a i ∧ 32/100 ≤ t i ∧ t i ≤ 95/100 ∧ t i+1/10000 < t (i+1)) →
      ∃ Z F : ℕ → ℕ → ℝ,
        (∀ j < 40, ∀ n ≤ M,
          Z j n ∈ Set.Icc (0:ℝ) 1 ∧ (x n < t j → Z j n ≤ e) ∧
          (t j ≤ x n →
            (∀ r ∈ Set.Icc (0:ℝ) 1, 1 ≤ t j*P r ∨ 1 ≤ x n*S r → r ≤ Z j n+1/1000000) ∧
            ∀ r ∈ Set.Icc (0:ℝ) 1, (t j+1/10000)*P r ≤ 1 →
              x n*t j*(g r-g (Z j n)) ≤ (r-Z j n)*t j+(18/100000)*x n)) ∧
        (∀ n, F 0 n = ∑ j ∈ Finset.range 41, a j * Z j n) ∧
        (∀ d < 6, Monotone (F d) ∧ ∀ n, F d n ∈ Set.Icc (0:ℝ) 1) ∧
        let I := fun (d n : ℕ) => h*(∑ k ∈ Finset.range n, g (F d k))
        (∀ d < 5, ∀ n ≤ M,
          x n*g (F d n) ≤ F (d+1) n + I d n ∧
          F (d+1) n + I d n ≤ (x n+h)*g (F d n)+e) ∧
        (∀ n ≤ M, I 5 n + (1-x n-h)*g (F 5 n) ≤ 4998/10000) := by
  intro g' P S x e obtainAll
  obtain ⟨t,a,L,U,endpt,last,zero,sum,info,box,init,move,quote⟩ := condorcet_clock_tick_table
  obtain ⟨Z,F,src,mix,ok,act,cap⟩ := obtainAll t a endpt last zero sum info
  have cuts : Cuts h t M := ⟨hp,hs,hm,last,endpt,fun i hi => (info i hi).2⟩
  have proc : Process h M F := ⟨ok,act,cap⟩
  have sorted : StrictMonoOn t (Set.Iic 41) := by
    intro i hi j hj ij
    change j ≤ 41 at hj
    clear hi
    induction j, ij using Nat.le_induction with
    | base => linarith [(info i (by omega)).2.2.2]
    | succ j hij ih => exact (ih (by omega)).trans (by linarith [(info j (by omega)).2.2.2])
  have low (n) (l : X h n < t 0) : F 0 n ≤ error := by
    have b : n ≤ M := (xm hp).le_iff_le.mp (by linarith [(info 0 (by decide)).2.2.1,cuts.high])
    rw [mix]
    calc
      _ ≤ ∑ j ∈ range 41, a j * error := by
        refine sum_le_sum fun j hj => ?_
        have lt := mem_range.mp hj
        by_cases u : j < 40
        · have tj : t 0 ≤ t j := sorted.monotoneOn (show (0:ℕ) ≤ 41 by decide)
            (show j ≤ 41 by omega) (Nat.zero_le j)
          exact mul_le_mul_of_nonneg_left ((src j u n b).2.1 (l.trans_le tj)) (info j lt).1
        rw [show j=40 by omega,zero,zero_mul,zero_mul]
      _ = error := by rw [←sum_mul,sum,one_mul]
  refine grouped cuts proc low box ?_ move quote
  intro i hi n hn
  obtain ⟨l,tx,xz,le⟩ := indices cuts hi hn
  rw [mix]
  refine init i hi (fun j => Z j n) ?_
  intro j hj
  obtain ⟨b,sm,large⟩ := src j hj n le
  refine ⟨b,?_,?_⟩
  · intro ij
    have nk : n < k h t (i+1) := by
      have y := (mem_Ico.mp hn).2
      rwa [stop,if_pos (show i < 40 by omega)] at y
    have lt : X h n < t (i+1) := (lt_div_iff₀ hp).mp (Nat.lt_ceil.mp nk)
    have tj : t (i+1) ≤ t j := sorted.monotoneOn (show i+1 ≤ 41 by omega)
      (show j ≤ 41 by omega) ij
    exact (sm (lt.trans_le tj)).trans (by unfold e; norm_num)
  intro ji
  have tj : t j ≤ t i := sorted.monotoneOn (show j ≤ 41 by omega) (show i ≤ 41 by omega) ji
  obtain ⟨bound,up⟩ := large (tj.trans tx)
  refine ⟨?_,X h n,⟨tx,xz⟩,up⟩
  intro r hr c
  apply bound r hr
  rcases c with l|l
  · exact Or.inl l
  have m := sub_nonneg.mpr hr.2
  exact Or.inr (l.trans (mul_le_mul_of_nonneg_right tx (by change 0 ≤ 4*(1-r)^3; positivity)))
