import AFTD.Prelude
import AFTD.Kb.Tcs.UlamLocalResamplingWalk
import AFTD.Kb.Tcs.UlamLocalResamplingGenerator
import AFTD.Kb.Tcs.UlamTraceFourth

/-!
# ulam_walk_conflict_cut

Topic: combinatorics   Node: 86e08198363a

Provenance: helper lemma. IN-3959, for ulam_three_regular_slices at OP-4544, arXiv:2403.02276. See state/campaigns/ulam_anticode_conjecture/history-3959.md, using the conditional grouping of ulam_local_resampling_generator.

Run the uniform stationary walk of ulam_local_resampling_walk for n steps at b≥0 with 2b times the block count at most one. Assume nonempty local blocks of size at most d with weights in [0,1], site and strict conditional loads at most a≥0, and sum of expected weights Λ. Set t=nb. For an integer H≥0 and a unit interval test on the two endpoints, its expectation is at most 5t²·2^d aΛ + 2tΛ/(H+1) plus the expectation of a truncated series. The series sums over at most H successive accepted resamplings, each weighted by t times the sum of its two endpoint weights. Equal blocks may repeat and distinct blocks must be disjoint.
-/

set_option maxHeartbeats 1800000
namespace UPath
open Finset UFilter UFans
open scoped BigOperators
noncomputable section

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
  {B S : Finset (Finset ι)} {c : Finset ι → (ι → A) → ℝ} {b t v : ℝ}

def clash (T U : Finset ι) := T ≠ U ∧ touches T U
instance (T U : Finset ι) : Decidable (clash T U) := by unfold clash; infer_instance

def yes (S : Finset (Finset ι)) (U : Finset ι) := ∀ T ∈ S, ¬ clash T U
instance (S : Finset (Finset ι)) (U : Finset ι) : Decidable (yes S U) := by unfold yes; infer_instance

def accept (c : Finset ι → (ι → A) → ℝ) (T : Finset ι) (f : (ι → A) → ℝ) (x : ι → A) : ℝ :=
  𝔼 y, (c T x + c T y) * f (mix T y x)

def pay (B : Finset (Finset ι)) (c : Finset ι → (ι → A) → ℝ) (b : ℝ) (x : ι → A) : ℝ :=
  b * ∑ U ∈ B, UFilter.rate c U x

def pairs (B : Finset (Finset ι)) (c : Finset ι → (ι → A) → ℝ) : ℝ :=
  ∑ T ∈ B, ∑ U ∈ B, if clash T U then 𝔼 x, UFilter.rate c T x * UFilter.rate c U x else 0

def hazard (B : Finset (Finset ι)) (c : Finset ι → (ι → A) → ℝ) (b : ℝ) :
    ℕ → Finset ι → (ι → A) → ℝ
  | 0 => fun _ _ => 0
  | m+1 => fun T x =>
    update (B.filter (fun U => Disjoint T U)) c b (hazard B c b m T) x +
      b * ∑ U ∈ B, if clash T U then UFilter.rate c U x else 0

def risk (B : Finset (Finset ι)) (c : Finset ι → (ι → A) → ℝ) (b v : ℝ) :
    ℕ → (ι → A) → ℝ
  | 0 => fun _ => 0
  | m+1 => fun x => update B c b (risk B c b v m) x +
    b * (∑ T ∈ B, accept c T (hazard B c b m T) x) + pay B c b x * v

def paths (B : Finset (Finset ι)) (c : Finset ι → (ι → A) → ℝ) (f : (ι → A) → ℝ)
    (t : ℝ) : ℕ → Finset (Finset ι) → (ι → A) → ℝ
  | 0 => fun _ x => f x
  | h+1 => fun S x => f x + t * ∑ U ∈ B,
      if yes S U then accept c U (paths B c f t h (insert U S)) x else 0


variable {f g : (ι → A) → ℝ} {U : Finset ι}

lemma subloc (hc : Local B c) (ss : S ⊆ B) : Local S c := fun T ht => hc T (ss ht)

lemma rate_pos (hc : Local B c) (hu : U ∈ B) (x) : 0 ≤ UFilter.rate c U x :=
  add_nonneg ((hc U hu).2.1 x).1 (expect_nonneg fun y _ => ((hc U hu).2.1 y).1)

lemma pay_bounds (hc : Local B c) (hb : 0 ≤ b) (hb' : 2*b*B.card ≤ 1) (x) :
    0 ≤ pay B c b x ∧ pay B c b x ≤ 1 := by
  refine ⟨mul_nonneg hb (sum_nonneg fun U hu => rate_pos hc hu x),?_⟩
  have h (T) (ht : T ∈ B) : UFilter.rate c T x ≤ 2 :=
    (add_le_add ((hc T ht).2.1 x).2 (expect_le univ_nonempty fun y _ =>
      ((hc T ht).2.1 y).2)).trans (by norm_num)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum h) hb).trans ?_
  rw [sum_const,nsmul_eq_mul]
  linarith only [hb']

lemma ac_mono (hc : Local B c) (hu : U ∈ B) (x) (le : ∀ y, f y ≤ g y) :
    accept c U f x ≤ accept c U g x :=
  expect_le_expect fun y _ => mul_le_mul_of_nonneg_left (le _)
    (add_nonneg ((hc U hu).2.1 _).1 ((hc U hu).2.1 _).1)

lemma ac_pos (hc : Local B c) (hu : U ∈ B) (x) (hf : ∀ y, 0 ≤ f y) :
    0 ≤ accept c U f x :=
  expect_nonneg fun y _ => mul_nonneg
    (add_nonneg ((hc U hu).2.1 _).1 ((hc U hu).2.1 _).1) (hf _)

lemma ac_const (c : Finset ι → (ι → A) → ℝ) (U : Finset ι) (x : ι → A) (v : ℝ) :
    accept c U (fun _ => v) x = UFilter.rate c U x * v := by
  rw [accept,← expect_mul,expect_add_distrib,Fintype.expect_const,UFilter.rate]

lemma compose_update (hc : Local B c) (b : ℝ) (f : (ι → A) → ℝ) (x) :
    update B c b f x = (1-pay B c b x)*f x + b * ∑ U ∈ B, accept c U f x := by
  have hx (T) (ht : T ∈ B) :
      (𝔼 z, (c T x + c T (mix T z x))*(f x-f (mix T z x))) =
        UFilter.rate c T x * f x - accept c T f x := by
    simp only [(hc T ht).2.2, mul_sub,expect_sub_distrib,← expect_mul,
      expect_add_distrib,Fintype.expect_const,UFilter.rate,accept]
  unfold update gen pay
  rw [sum_congr rfl hx, sum_sub_distrib,← sum_mul]
  ring

lemma hazard_pos (hc : Local B c) (hb : 0 ≤ b) (hb' : 2*b*B.card ≤ 1) (m : ℕ) (T) (x) :
    0 ≤ hazard B c b m T x := by
  induction m generalizing x with
  | zero => exact le_rfl
  | succ m ih =>
    simp only [hazard]
    refine add_nonneg (update_const (subloc hc (filter_subset _ _)) hb ?_ ih x)
      (mul_nonneg hb (sum_nonneg fun U hu => ?_))
    · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        (card_le_card (filter_subset _ _))) (by positivity)).trans hb'
    split
    · exact rate_pos hc hu _
    exact le_rfl

lemma risk_pos (hc : Local B c) (hb : 0 ≤ b) (hb' : 2*b*B.card ≤ 1) (hv : 0 ≤ v)
    (m : ℕ) (x) : 0 ≤ risk B c b v m x := by
  induction m generalizing x with
  | zero => exact le_rfl
  | succ m ih =>
    exact add_nonneg (add_nonneg (update_const hc hb hb' ih x)
      (mul_nonneg hb (sum_nonneg fun T ht => ac_pos hc ht _ (hazard_pos hc hb hb' m T))))
      (mul_nonneg (pay_bounds hc hb hb' x).1 hv)


lemma path_ite {P : Prop} [Decidable P] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ if P then a else b := by split <;> assumption

def carry (B : Finset (Finset ι)) (c : Finset ι → (ι → A) → ℝ)
    (b v k : ℝ) (m : ℕ) (S : Finset (Finset ι)) (x : ι → A) :=
  risk B c b v m x + k + ∑ T ∈ S, hazard B c b m T x

def watch (B : Finset (Finset ι)) (c : Finset ι → (ι → A) → ℝ) (b : ℝ)
    (m : ℕ) (U T : Finset ι) (x : ι → A) : ℝ :=
  (if Disjoint T U then accept c U (hazard B c b m T) x else 0) +
  (if clash T U then UFilter.rate c U x else 0)

def fresh (B : Finset (Finset ι)) (c : Finset ι → (ι → A) → ℝ)
    (b v k : ℝ) (m : ℕ) (S : Finset (Finset ι)) (U : Finset ι) (x : ι → A) :=
  accept c U (risk B c b v m) x + UFilter.rate c U x * (k+v) +
  accept c U (hazard B c b m U) x + ∑ T ∈ S, watch B c b m U T x

lemma watch_bound (hc : Local B c) (hb : 0 ≤ b) (hb' : 2*b*B.card ≤ 1)
    (m : ℕ) (T) (x) :
    (1-pay B c b x)*hazard B c b m T x + b*(∑ U ∈ B, watch B c b m U T x) ≤
      hazard B c b (m+1) T x := by
  let D := B.filter (fun U => Disjoint T U)
  have ss : D ⊆ B := filter_subset _ _
  have pay_le : pay D c b x ≤ pay B c b x := mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg ss fun U hu _ => rate_pos hc hu x) hb
  simp only [hazard]
  rw [compose_update (subloc hc ss)]
  unfold watch
  rw [sum_add_distrib,mul_add,← add_assoc,← sum_filter]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right
    (sub_le_sub_left pay_le 1) (hazard_pos hc hb hb' m T x)) le_rfl) le_rfl

lemma pay_step (hc : Local B c) (hb : 0 ≤ b) (hb' : 2*b*B.card ≤ 1)
    (k : ℝ) (m : ℕ) (S : Finset (Finset ι)) (x) :
    (1-pay B c b x)*carry B c b v k m S x +
      b * (∑ U ∈ B, fresh B c b v k m S U x) ≤ carry B c b v k (m+1) S x := by
  have h := sum_le_sum (s := S) fun T _ => watch_bound hc hb hb' m T x
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_comm] at h
  unfold fresh carry
  simp only [sum_add_distrib,← sum_mul]
  simp only [risk]
  rw [compose_update hc b (risk B c b v m)]
  unfold pay at *
  linarith only [h]

lemma watch_pos (hc : Local B c) (hb : 0 ≤ b) (hb' : 2*b*B.card ≤ 1)
    (hu : U ∈ B) (m : ℕ) (T) (x) : 0 ≤ watch B c b m U T x := by
  unfold watch
  exact add_nonneg (path_ite (ac_pos hc hu x (hazard_pos hc hb hb' m T)) le_rfl)
    (path_ite (rate_pos hc hu x) le_rfl)


lemma fresh_yes (hc : Local B c) (hb : 0 ≤ b) (hb' : 2*b*B.card ≤ 1)
    (hu : U ∈ B) (gy : yes S U) (m : ℕ) (x) (k : ℝ) :
    accept c U (carry B c b v (k+v) m (insert U S)) x ≤ fresh B c b v k m S U x := by
  have eq : insert U S = insert U (S.erase U) := by ext; simp; tauto
  rw [eq]
  have co := ac_const c U x (k+v)
  unfold fresh
  generalize k+v = a at co ⊢
  unfold carry
  simp only [sum_insert (notMem_erase _ _),accept,mul_add,mul_sum,
    expect_add_distrib,expect_sum_comm]
  unfold accept at co
  rw [co]
  simp only [add_assoc]
  refine add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl ?_))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset U S)
    (fun T _ _ => watch_pos hc hb hb' hu m T x))
  refine sum_le_sum fun T ht => ?_
  obtain ⟨ne,ts⟩ := mem_erase.mp ht
  have h := gy T ts
  have d : Disjoint T U := by by_contra hn; exact h ⟨ne,hn⟩
  rw [watch,if_pos d,if_neg h,add_zero]
  exact le_rfl

lemma fresh_no (hc : Local B c) (hb : 0 ≤ b) (hb' : 2*b*B.card ≤ 1) (hv : 0 ≤ v)
    (hu : U ∈ B) (gn : ¬ yes S U) (m : ℕ) (x) {k : ℝ} (hk : 0 ≤ k) :
    UFilter.rate c U x ≤ fresh B c b v k m S U x := by
  unfold yes at gn
  push Not at gn
  obtain ⟨T,ht,ch⟩ := gn
  have q : UFilter.rate c U x ≤ watch B c b m U T x := by
    rw [watch,if_pos ch]
    exact le_add_of_nonneg_left (path_ite (ac_pos hc hu x (hazard_pos hc hb hb' m T)) le_rfl)
  exact (q.trans (single_le_sum (fun V _ => watch_pos hc hb hb' hu m V x) ht)).trans
    (le_add_of_nonneg_left (add_nonneg (add_nonneg (ac_pos hc hu x (risk_pos hc hb hb' hv m))
      (mul_nonneg (rate_pos hc hu x) (add_nonneg hk hv))) (ac_pos hc hu x (hazard_pos hc hb hb' m U))))

lemma paths_low (hc : Local B c) (hf : ∀ x, 0 ≤ f x) (ht : 0 ≤ t)
    (h : ℕ) (S : Finset (Finset ι)) (x) : f x ≤ paths B c f t h S x := by
  induction h generalizing S x with
  | zero => exact le_rfl
  | succ h ih =>
    rw [paths]
    exact le_add_of_nonneg_right (mul_nonneg ht (sum_nonneg fun U hu =>
      path_ite (ac_pos hc hu x (fun y => (hf y).trans (ih _ y))) le_rfl))

lemma paths_mono (hc : Local B c) (hf : ∀ x, 0 ≤ f x) (ht : 0 ≤ t)
    {u : ℝ} (tu : t ≤ u) (h : ℕ) (S : Finset (Finset ι)) (x) :
    paths B c f t h S x ≤ paths B c f u h S x := by
  induction h generalizing S x with
  | zero => exact le_rfl
  | succ h ih =>
    rw [paths,paths]
    refine add_le_add le_rfl (mul_le_mul tu (sum_le_sum fun U hu => ?_)
      (sum_nonneg fun U hu => path_ite
        (ac_pos hc hu x (fun y => (hf y).trans (paths_low hc hf ht h _ _))) le_rfl) (ht.trans tu))
    split
    · exact ac_mono hc hu x (ih _)
    exact le_rfl

def nextTerm (B : Finset (Finset ι)) (c : Finset ι → (ι → A) → ℝ)
    (f : (ι → A) → ℝ) (t : ℝ) (S : Finset (Finset ι)) (U : Finset ι) (x : ι → A) : ℕ → ℝ
  | 0 => 0
  | h+1 => if yes S U then accept c U (paths B c f t h (insert U S)) x else 0

lemma spend (hc : Local B c) (hf : ∀ x, 0 ≤ f x) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (h : ℕ) (S : Finset (Finset ι)) (x) :
    paths B c f t h S x + b*(∑ U ∈ B, nextTerm B c f t S U x h) ≤
      paths B c f (t+b) h S x := by
  cases h with
  | zero => simp [paths,nextTerm]
  | succ h =>
    simp only [paths,nextTerm]
    rw [add_assoc, ← add_mul]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum fun U hu => ?_) (by positivity))
    by_cases gy : yes S U
    · simp only [if_pos gy]
      exact ac_mono hc hu x (paths_mono hc hf ht (le_add_of_nonneg_right hb) _ _)
    simp [gy]

lemma carry_nonneg (hc : Local B c) (hb : 0 ≤ b) (hb' : 2*b*B.card ≤ 1) (hv : 0 ≤ v)
    (k : ℝ) (m : ℕ) (S : Finset (Finset ι)) (x) : k ≤ carry B c b v k m S x :=
  le_trans (le_add_of_nonneg_left (risk_pos hc hb hb' hv m x))
    (le_add_of_nonneg_right (sum_nonneg fun T _ => hazard_pos hc hb hb' m T x))

lemma ac_add (c : Finset ι → (ι → A) → ℝ) (U) (f g : (ι → A) → ℝ) (x) :
    accept c U (fun y => f y + g y) x = accept c U f x + accept c U g x := by
  simp only [accept,mul_add, expect_add_distrib]


private lemma risk_accept_avg (hc : Local B c) {T : Finset ι} (ht : T ∈ B)
    (f : (ι → A) → ℝ) :
    (𝔼 x, accept c T f x) = 𝔼 x, UFilter.rate c T x * f x := by
  let s : (ι → A) × (ι → A) → (ι → A) × (ι → A) :=
    fun z => (mix T z.2 z.1, mix T z.1 z.2)
  have hs : Function.Involutive s := by
    intro z
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ T <;> simp [s, mix, hi]
  calc
    _ = 𝔼 x, 𝔼 y, (c T x + c T y) * f x := by
      simpa only [UFans.eprod, s, accept, (hc T ht).2.2, add_comm] using
        UFans.exinv s hs (fun z => (c T z.1 + c T z.2) * f z.1)
    _ = _ := by
      simp only [← expect_mul, expect_add_distrib, Fintype.expect_const, UFilter.rate]

private lemma risk_update_avg (hc : Local B c) {T : Finset ι} (ht : T ∈ B)
    (f : (ι → A) → ℝ) :
    (𝔼 x, UFilter.rate c T x * update (B.filter (fun U => Disjoint T U)) c b f x) =
      𝔼 x, UFilter.rate c T x * f x := by
  let C := B.filter (fun U => Disjoint T U)
  have keep (U : Finset ι) (hu : U ∈ C) (x y : ι → A) :
      UFilter.rate c T (mix U y x) = UFilter.rate c T x := by
    have dis : Disjoint T U := (mem_filter.mp hu).2
    have e : mix T (mix U y x) x = x := by
      funext i
      by_cases hi : i ∈ T
      · have no : i ∉ U := fun hj => disjoint_left.mp dis hi hj
        simp [mix, hi, no]
      simp [mix, hi]
    unfold UFilter.rate
    rw [← (hc T ht).2.2 (mix U y x) x, e]
  have g (x : ι → A) : gen C c (fun z => UFilter.rate c T z * f z) x =
      UFilter.rate c T x * gen C c f x := by
    unfold gen
    rw [mul_sum]
    refine sum_congr rfl fun U hu => ?_
    rw [mul_expect]
    refine expect_congr rfl fun y _ => ?_
    dsimp only
    rw [keep U hu]
    ring
  calc
    _ = 𝔼 x, update C c b (fun z => UFilter.rate c T z * f z) x := by
      refine expect_congr rfl fun x _ => ?_
      change UFilter.rate c T x * update C c b f x = _
      unfold update
      rw [g]
      ring
    _ = _ := update_mean C c b _

private lemma risk_hazard_avg (hc : Local B c) {T : Finset ι} (ht : T ∈ B) (n : ℕ) :
    (𝔼 x, UFilter.rate c T x * hazard B c b n T x) =
      (n:ℝ)*b * ∑ U ∈ B, if clash T U then 𝔼 x, UFilter.rate c T x * UFilter.rate c U x else 0 := by
  have hq : (𝔼 x, UFilter.rate c T x * (b * ∑ U ∈ B, if clash T U then UFilter.rate c U x else 0)) =
      b * ∑ U ∈ B, if clash T U then 𝔼 x, UFilter.rate c T x * UFilter.rate c U x else 0 := by
    calc
      _ = b * 𝔼 x, UFilter.rate c T x * (∑ U ∈ B, if clash T U then UFilter.rate c U x else 0) := by
        rw [mul_expect]
        exact expect_congr rfl fun x _ => mul_left_comm _ _ _
      _ = _ := by
        apply congrArg (fun z : ℝ => b * z)
        simp only [mul_sum, expect_sum_comm]
        refine sum_congr rfl fun U _ => ?_
        by_cases h : clash T U
        · simp only [if_pos h]
        · simp only [if_neg h, mul_zero, expect_const_zero]
  induction n with
  | zero => simp [hazard]
  | succ n ih =>
    simp only [hazard, mul_add, expect_add_distrib]
    rw [risk_update_avg hc ht, ih, hq, Nat.cast_succ]
    ring

private lemma risk_pay_avg (B : Finset (Finset ι)) (c : Finset ι → (ι → A) → ℝ) (b : ℝ) :
    (𝔼 x, pay B c b x) = 2*b*(∑ T ∈ B, 𝔼 x, c T x) := by
  simp only [pay, ← mul_expect, expect_sum_comm, UFilter.rate, expect_add_distrib, Fintype.expect_const,
    sum_add_distrib]
  ring

private lemma risk_pairs_nonneg (hc : Local B c) : 0 ≤ pairs B c := by
  have h (T) (ht : T ∈ B) (x) : 0 ≤ UFilter.rate c T x :=
    add_nonneg ((hc T ht).2.1 x).1 (expect_nonneg fun y _ => ((hc T ht).2.1 y).1)
  unfold pairs
  refine sum_nonneg fun T ht => sum_nonneg fun U hu => ?_
  by_cases htu : clash T U
  · rw [if_pos htu]
    exact expect_nonneg fun x _ => mul_nonneg (h T ht x) (h U hu x)
  simp only [if_neg htu, le_refl]

lemma risk_avg (hc : Local B c) (hb : 0 ≤ b) (n : ℕ) :
    (𝔼 x, risk B c b v n x) ≤
      ((n:ℝ)*b)^2 * pairs B c + 2*((n:ℝ)*b)*v*(∑ T ∈ B, 𝔼 x, c T x) := by
  induction n with
  | zero => simp [risk]
  | succ n ih =>
    have charge : (𝔼 x, ∑ T ∈ B, accept c T (hazard B c b n T) x) =
        (n:ℝ)*b * pairs B c := by
      rw [expect_sum_comm, pairs, mul_sum]
      refine sum_congr rfl fun T ht => ?_
      rw [risk_accept_avg hc ht, risk_hazard_avg hc ht]
    simp only [risk, expect_add_distrib, ← mul_expect, ← expect_mul]
    rw [update_mean, charge, risk_pay_avg, Nat.cast_succ]
    have extra : 0 ≤ ((n:ℝ)+1) * (b*b) * pairs B c :=
      mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hb hb)) (risk_pairs_nonneg hc)
    refine le_trans (add_le_add (add_le_add ih le_rfl) le_rfl) ?_
    linarith only [extra]

lemma tracked (hc : Local B c) (hb : 0 ≤ b) (hb' : 2*b*B.card ≤ 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hv : 0 ≤ v)
    (m h : ℕ) {k : ℝ} (hk : 0 ≤ k) (bal : 1 ≤ ((h:ℝ)+1)*v+k)
    (S : Finset (Finset ι)) (x) :
    walk B c b f m x ≤ paths B c f (m*b) h S x + carry B c b v k m S x := by
  have fn : ∀ x, 0 ≤ f x := fun x => (hf x).1
  induction m generalizing h k S x with
  | zero =>
    exact (paths_low hc fn (by positivity : 0 ≤ (↑(0:ℕ):ℝ)*b) h S x).trans
      (le_add_of_nonneg_right (hk.trans (carry_nonneg hc hb hb' hv k 0 S x)))
  | succ m ih =>
    have step (U) (hu : U ∈ B) :
        accept c U (walk B c b f m) x ≤ nextTerm B c f (m*b) S U x h + fresh B c b v k m S U x := by
      by_cases ok : yes S U
      · have paid := fresh_yes (v := v) hc hb hb' hu ok m x k
        cases h with
        | zero =>
          rw [nextTerm,zero_add]
          have one : 1 ≤ k+v := by push_cast at bal; linarith
          exact (ac_mono hc hu x fun y =>
            ((walk_range hc hb hb' hf m y).2.trans one).trans
              (carry_nonneg hc hb hb' hv (k+v) m (insert U S) y)).trans paid
        | succ h =>
          rw [nextTerm,if_pos ok]
          have bal' : 1 ≤ ((h:ℝ)+1)*v+(k+v) := by push_cast at bal; linarith
          refine (ac_mono hc hu x (ih h (add_nonneg hk hv) bal' (insert U S))).trans ?_
          rw [ac_add]
          exact add_le_add le_rfl paid
      have zero : nextTerm B c f (m*b) S U x h = 0 := by cases h <;> simp [nextTerm,ok]
      rw [zero,zero_add]
      refine (ac_mono (g := fun _ => (1:ℝ)) hc hu x fun y => (walk_range hc hb hb' hf m y).2).trans ?_
      rw [ac_const,mul_one]
      exact fresh_no hc hb hb' hv hu ok m x hk
    have pst := pay_bounds hc hb hb' x
    have rest := mul_le_mul_of_nonneg_left (ih h hk bal S x) (sub_nonneg.mpr pst.2)
    have acc := mul_le_mul_of_nonneg_left (sum_le_sum step) hb
    rw [sum_add_distrib] at acc
    have ps : 0 ≤ paths B c f (m*b) h S x := (fn x).trans (paths_low hc fn (by positivity) h S x)
    rw [walk,compose_update hc,Nat.cast_succ,add_mul,one_mul]
    linarith only [rest,acc,mul_nonneg pst.1 ps, pay_step (v := v) hc hb hb' k m S x,
      spend hc fn (by positivity : 0 ≤ (m:ℝ)*b) hb h S x]

lemma cut (hc : Local B c) (hb : 0 ≤ b) (hb' : 2*b*B.card ≤ 1)
    {F : (ι → A) → (ι → A) → ℝ} (hf : ∀ x y, 0 ≤ F x y ∧ F x y ≤ 1)
    (n H : ℕ) :
    (𝔼 x, walk B c b (F x) n x) ≤ (𝔼 x, paths B c (F x) (n*b) H ∅ x) +
      (((n:ℝ)*b)^2 * pairs B c +
       2*((n:ℝ)*b)*(1/((H:ℝ)+1))*(∑ T ∈ B, 𝔼 x, c T x)) := by
  have bal : 1 ≤ ((H:ℝ)+1)*(1/((H:ℝ)+1))+0 := by
    rw [add_zero,mul_one_div_cancel (by positivity)]
  have hi (x) := tracked hc hb hb' (hf x) (by positivity) n H (le_refl 0) bal ∅ x
  have h := expect_le_expect (s := univ) fun x _ => hi x
  simp only [carry,add_zero,sum_empty,expect_add_distrib] at h
  exact h.trans (add_le_add le_rfl (risk_avg hc hb n))

-- For each proper overlap, average the larger tuple off the common coordinates.
private lemma path_pair_partial {a : ℝ} {d : ℕ}
    (hc : Local B c) (hl : Load B c d a) (ha : 0 ≤ a) (S : Finset ι) (hs : S ∈ B) :
    (∑ T ∈ B.filter (fun T => touches T S ∧ ¬ T ⊆ S), 𝔼 x, c T x * c S x) ≤
      (2:ℝ)^d * a * (𝔼 x, c S x) := by
  let D := B.filter (fun T => touches T S ∧ ¬ T ⊆ S)
  have cost (x : ι → A) : (∑ T ∈ D, pin S (c T) x) ≤ (2:ℝ)^d * a := by
    refine local_charge_groups D S _ (hl.1 S hs) ha (fun T ht => (mem_filter.mp ht).2.1) ?_
    intro I hi
    have sub : D.filter (fun T => T ∩ S = I) ⊆ B.filter (fun T => I ⊂ T) := by
      intro T ht
      obtain ⟨td,e⟩ := mem_filter.mp ht
      obtain ⟨tb,_,ns⟩ := mem_filter.mp td
      refine mem_filter.mpr ⟨tb, ?_⟩
      rw [← e]
      exact ⟨inter_subset_left, fun h => ns (h.trans inter_subset_right)⟩
    calc
      _ = ∑ T ∈ D.filter (fun T => T ∩ S = I), pin I (c T) x := by
        refine sum_congr rfl fun T ht => ?_
        obtain ⟨td,e⟩ := mem_filter.mp ht
        rw [local_charge_pin hc S T (mem_filter.mp td).1, e]
      _ ≤ ∑ T ∈ B.filter (fun T => I ⊂ T), pin I (c T) x :=
        sum_le_sum_of_subset_of_nonneg sub fun T ht _ =>
          expect_nonneg fun y _ => ((hc T (mem_filter.mp ht).1).2.1 (mix I x y)).1
      _ ≤ _ := hl.2.2 I hi x
  calc
    _ = ∑ T ∈ D, 𝔼 x, pin S (c T) x * c S x :=
      sum_congr rfl fun T _ => (pin_sub S (f := c T) (hc S hs).2.2).symm
    _ = 𝔼 x, (∑ T ∈ D, pin S (c T) x) * c S x := by
      simp only [sum_mul, expect_sum_comm]
    _ ≤ 𝔼 x, ((2:ℝ)^d * a) * c S x :=
      expect_le_expect fun x _ => mul_le_mul_of_nonneg_right (cost x) ((hc S hs).2.1 x).1
    _ = _ := (mul_expect _ _ _).symm

omit [Nonempty A] in
private lemma path_pair_mean {a : ℝ} {d : ℕ}
    (hc : Local B c) (hl : Load B c d a) (ha : 0 ≤ a) (S : Finset ι) (hs : S ∈ B) :
    (∑ T ∈ B.filter (fun T => touches T S), 𝔼 x, c T x) ≤ (2:ℝ)^d * a := by
  refine local_charge_groups _ S _ (hl.1 S hs) ha (fun T ht => (mem_filter.mp ht).2) ?_
  intro I hi
  obtain ⟨i,hi⟩ := hi
  refine le_trans ?_ (hl.2.1 i)
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro T ht
    obtain ⟨td,e⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨(mem_filter.mp td).1, ?_⟩
    exact (mem_inter.mp (show i ∈ T ∩ S by rw [e]; exact hi)).1
  · intro T ht _
    exact expect_nonneg fun z _ => ((hc T (mem_filter.mp ht).1).2.1 z).1

lemma pairs_small {a : ℝ} {d : ℕ} (hc : Local B c) (hl : Load B c d a) (ha : 0 ≤ a) :
    pairs B c ≤ 5*2^d*a*(∑ T ∈ B, 𝔼 x, c T x) := by
  let F (S T : Finset ι) := if touches T S ∧ ¬ T ⊆ S then 𝔼 x, c T x * c S x else 0
  let P (S T : Finset ι) := if touches T S then (𝔼 x, c T x) * (𝔼 x, c S x) else 0
  let C := (2:ℝ)^d * a * (∑ T ∈ B, 𝔼 x, c T x)
  have pos (S : Finset ι) (hs : S ∈ B) : 0 ≤ 𝔼 x, c S x :=
    expect_nonneg fun x _ => ((hc S hs).2.1 x).1
  have fp (S T : Finset ι) (hs : S ∈ B) (ht : T ∈ B) : 0 ≤ F S T := by
    unfold F
    split
    · exact expect_nonneg fun x _ => mul_nonneg ((hc T ht).2.1 x).1 ((hc S hs).2.1 x).1
    exact le_rfl
  have fb : (∑ S ∈ B, ∑ T ∈ B, F S T) ≤ C := by
    unfold C
    rw [mul_sum]
    refine sum_le_sum fun S hs => ?_
    simpa only [sum_filter, F] using path_pair_partial hc hl ha S hs
  have rev : (∑ S ∈ B, ∑ T ∈ B, F T S) ≤ C := by
    rw [sum_comm]
    exact fb
  have pb : (∑ S ∈ B, ∑ T ∈ B, P S T) ≤ C := by
    unfold C
    rw [mul_sum]
    refine sum_le_sum fun S hs => ?_
    have e := mul_le_mul_of_nonneg_right (path_pair_mean hc hl ha S hs) (pos S hs)
    rw [sum_mul] at e
    simpa only [sum_filter, P] using e
  have expand (S T : Finset ι) :
      (𝔼 x, UFilter.rate c S x * UFilter.rate c T x) =
        (𝔼 x, c S x * c T x) + 3 * ((𝔼 x, c T x) * (𝔼 x, c S x)) := by
    simp only [UFilter.rate, add_mul, mul_add, expect_add_distrib, Fintype.expect_const,
      ← mul_expect, ← expect_mul]
    ring
  calc
    _ ≤ ∑ S ∈ B, ∑ T ∈ B, (F S T + F T S + 3 * P S T) := by
      unfold pairs
      refine sum_le_sum fun S hs => sum_le_sum fun T ht => ?_
      by_cases h : clash S T
      · have hit : touches T S := fun e => h.2 e.symm
        have pp : P S T = (𝔼 x, c T x) * (𝔼 x, c S x) := by simp only [P, if_pos hit]
        rw [if_pos h, expand, pp]
        refine add_le_add ?_ le_rfl
        by_cases sub : T ⊆ S
        · have ns : ¬ S ⊆ T := fun ss => h.1 (Subset.antisymm ss sub)
          have fe : F T S = (𝔼 x, c S x * c T x) := by
            simp only [F, if_pos (show touches S T ∧ ¬ S ⊆ T from ⟨h.2, ns⟩)]
          rw [fe]
          exact le_add_of_nonneg_left (fp S T hs ht)
        have fe : F S T = (𝔼 x, c T x * c S x) := by
          simp only [F, if_pos (show touches T S ∧ ¬ T ⊆ S from ⟨hit, sub⟩)]
        have sym : (𝔼 x, c S x * c T x) = 𝔼 x, c T x * c S x := by simp only [mul_comm]
        rw [fe, sym]
        exact le_add_of_nonneg_right (fp T S ht hs)
      rw [if_neg h]
      have pp : 0 ≤ P S T := by
        unfold P
        split
        · exact mul_nonneg (pos T ht) (pos S hs)
        exact le_rfl
      exact add_nonneg (add_nonneg (fp S T hs ht) (fp T S ht hs)) (mul_nonneg (by norm_num) pp)
    _ = (∑ S ∈ B, ∑ T ∈ B, F S T) + (∑ S ∈ B, ∑ T ∈ B, F T S) +
        3 * (∑ S ∈ B, ∑ T ∈ B, P S T) := by simp only [sum_add_distrib, mul_sum]
    _ ≤ C + C + 3*C := add_le_add (add_le_add fb rev) (mul_le_mul_of_nonneg_left pb (by norm_num))
    _ = _ := by unfold C; ring


end
end UPath

open scoped BigOperators

theorem ulam_walk_conflict_cut {ι A : Type} [Fintype ι] [DecidableEq ι]
    [Fintype A] [Nonempty A] {B : Finset (Finset ι)} {c : Finset ι → (ι → A) → ℝ}
    {a b : ℝ} {d : ℕ} (hc : UFilter.Local B c) (hl : UFilter.Load B c d a) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hb' : 2*b*B.card ≤ 1) {F : (ι → A) → (ι → A) → ℝ}
    (hf : ∀ x y, 0 ≤ F x y ∧ F x y ≤ 1) (n H : ℕ) :
    (𝔼 x, UFilter.walk B c b (F x) n x) ≤
      (𝔼 x, UPath.paths B c (F x) (n*b) H ∅ x) +
        (((n:ℝ)*b)^2 * (5 * 2^d * a * ∑ T ∈ B, 𝔼 x, c T x) +
         2*((n:ℝ)*b)*(1/((H:ℝ)+1))*(∑ T ∈ B, 𝔼 x, c T x)) := by
  refine (UPath.cut hc hb hb' hf n H).trans (add_le_add le_rfl (add_le_add ?_ le_rfl))
  exact mul_le_mul_of_nonneg_left (UPath.pairs_small hc hl ha) (sq_nonneg _)
