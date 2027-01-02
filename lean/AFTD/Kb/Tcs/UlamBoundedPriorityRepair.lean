import AFTD.Prelude
import AFTD.Kb.Tcs.UlamLocalResamplingGenerator
import AFTD.Kb.Tcs.UlamLocalResamplingWalk
import AFTD.Kb.Tcs.UlamPriorityDerivativeFourth
import AFTD.Kb.Tcs.UlamMarkedScoreBound
import AFTD.Kb.Tcs.UlamSparsePriorityPreparation
import AFTD.Kb.Tcs.UlamTraceFourth
import AFTD.Kb.Tcs.UlamCellSmoothing
import AFTD.Kb.Tcs.UlamCellJumpCharge

/-!
# ulam_bounded_priority_repair

Topic: combinatorics   Node: 16246edd43f5

Provenance: original. Related work: IN-3959, for the fixed-length approach to OP-4544, arXiv:2403.02276 Conjecture 1. See state/campaigns/ulam_anticode_conjecture/resampling.md. Compare the fourth moment approach in arXiv:2307.01356 and the low-influence setting of arXiv:math/0503503.

For every retention 0≤s<1 and ε>0 there are a cutoff r and time N with the following property. For any positive tolerance function w on positive reals there are δ,K>0 independent of alphabet, dimension and ensemble size. Take any nonempty finite ensemble of [0,1] functions on a common uniform finite product with every influence through degree r at most δ. There is a common band with 0≤l<e and e≥δ giving score marks on sets of size at most r as in ulam_marked_score_bound. Their expected count per function is at most 2^r/e, and their single-label and strict conditional loads are at most t² for a common 0<t≤w(e). For each function the associated walk with common step b and length n, nb=N≤K, changes at most K coordinates on average in stationarity. Follow this walk by independent resampling noise with retention s. The resulting functions preserve the individual means and unit interval. Averaged over functions and inputs the maximum absolute change under integration of one coordinate is at most ε.
-/

set_option maxHeartbeats 1600000
namespace UFilter
open Finset UFans UPulse Filter Topology
open scoped BigOperators
noncomputable section

def bound (r : ℕ) (u w v : ℝ) : ℝ :=
  2*w + (r:ℝ)*144^r *
    (2*(u + u * 4^r) * 2^r + 2*(4^r)^2 * u + 2*4^r * (2^r * (u^2 * price r r))) / w^4 + v/w^2

lemma parameters {ε s : ℝ} (he : 0 < ε) (hs : 0 ≤ s) (hs' : s < 1) :
    ∃ w v : ℝ, 0 < w ∧ 0 < v ∧ ∃ r : ℕ, (∀ k : ℕ, r < k → (k:ℝ)*(s^2)^k ≤ v) ∧
      ∃ u : ℝ, 0 < u ∧ bound r u w v ≤ ε := by
  let w := ε/4
  have wp : 0 < w := by unfold w; positivity
  refine ⟨w, w^3, wp, by positivity, ?_⟩
  have sl : s^2 < 1 := by nlinarith
  have lim := tendsto_self_mul_const_pow_of_lt_one (sq_nonneg s) sl
  obtain ⟨r,hr⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (show 0 < w^3 by positivity)))
  refine ⟨r,fun k hk => (hr k hk.le).le, ?_⟩
  have c : Continuous (fun u => bound r u w (w^3)) := by
    unfold bound
    fun_prop (disch := positivity)
  have b0 : bound r 0 w (w^3) < ε := by
    have eq : w^3/w^2 = w := by field_simp
    simp only [bound, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
      zero_div, eq]
    unfold w
    linarith
  have cv : Tendsto (fun u => bound r u w (w^3)) (𝓝[>] 0) (𝓝 (bound r 0 w (w^3))) :=
    (c.tendsto _).mono_left nhdsWithin_le_nhds
  exact ((eventually_mem_nhdsWithin.and (cv.eventually (gt_mem_nhds b0)))).exists.imp
    fun u h => ⟨h.1, h.2.le⟩

lemma steps (N m : ℕ) :
    ∃ b : ℝ, ∃ n : ℕ, 0 ≤ b ∧ 2*b*m ≤ 1 ∧ (n:ℝ)*b = N ∧
      (1-b)^(2*n) ≤ 1 / (1+(N:ℝ)) := by
  let j := 2*m+1
  have jp : (0:ℝ) < j := by exact_mod_cast (by unfold j; omega : 0 < j)
  let b : ℝ := 1 / j
  let n := N*j
  have bp : 0 < b := by unfold b; positivity
  have bq : b ≤ 1 := by
    have j1 : (1:ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
    exact (div_le_one jp).mpr j1
  have eq : (n:ℝ)*b = N := by
    unfold n b
    rw [Nat.cast_mul]
    field_simp
  refine ⟨b, n, bp.le, ?_, eq, ?_⟩
  · unfold b
    field_simp
    unfold j
    push_cast
    linarith
  have p : 0 ≤ (1-b)^(2*n) := pow_nonneg (sub_nonneg.mpr bq) _
  rw [le_div_iff₀ (by positivity : 0 < 1 + (N:ℝ)), ← eq]
  calc
    _ ≤ (1-b)^(2*n) * (1+b)^(2*n) := by
      apply mul_le_mul_of_nonneg_left _ p
      refine le_trans ?_ (one_add_mul_le_pow (show -2 ≤ b by linarith) (2*n))
      push_cast
      nlinarith only [mul_nonneg bp.le (Nat.cast_nonneg (α:=ℝ) n)]
    _ ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (sub_nonneg.mpr bq) (by positivity)) (by nlinarith)

lemma ceil_compare {u b t w v : ℝ} {n : ℕ} (r : ℕ) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hp : (1-b)^(2*n) ≤ u) (hq : (n:ℝ)*b*t ≤ u) :
    ceilingCost r n b t u u w v ≤ bound r u w v := by
  have pp : 0 ≤ price r r := by unfold price; positivity
  unfold ceilingCost ceilingMass bound
  gcongr

def scales (u h : ℝ) (target : ℝ → ℝ) : ℕ → ℝ
  | 0 => u
  | i+1 => let e := scales u h target i
           e * (min h (target e))^2

lemma scales_ok {u h : ℝ} {target : ℝ → ℝ} (hu : 0 < u) (hh : 0 < h) (hh' : h ≤ 1)
    (hp : ∀ e, 0 < e → 0 < target e) :
    (∀ i, 0 < scales u h target i) ∧ Antitone (scales u h target) := by
  have p (i : ℕ) : 0 < scales u h target i := by
    induction i with
    | zero => exact hu
    | succ i ih =>
      have aux := hp _ ih
      rw [scales]
      positivity
  refine ⟨p, antitone_nat_of_succ_le ?_⟩
  intro i
  rw [scales]
  exact mul_le_of_le_one_right (p _).le
    (pow_le_one₀ (le_min hh.le (hp _ (p _)).le) ((min_le_left _ _).trans hh'))


structure Menu (r : ℕ) (u : ℝ) (N m : ℕ) (target : ℝ → ℝ) where
  l : Fin (m+1) → ℝ
  e : Fin (m+1) → ℝ
  t : Fin (m+1) → ℝ
  δ : ℝ
  small : 0 < δ
  range : ∀ i, 0 < e i ∧ e i ≤ u
  rates : ∀ i, 0 < t i ∧ t i ≤ 1
  bands : ∀ i, 0 ≤ l i ∧ 2^r*l i ≤ (t i)^2*e i
  disj : ∀ i j, i ≠ j → e i ≤ l j ∨ e j ≤ l i
  levels : ∀ i, δ ≤ l i ∧ δ ≤ e i
  size : ∀ i, N * t i ≤ u ∧ t i ≤ target (e i)

lemma build_menu {u : ℝ} (r N m : ℕ) (hu : 0 < u) {target : ℝ → ℝ}
    (p : ∀ e, 0 < e → 0 < target e) : Nonempty (Menu r u N m target) := by
  let h := min 1 (u / ((N:ℝ)+1))
  have hp : 0 < h := by unfold h; positivity
  have h1 : h ≤ 1 := min_le_left _ _
  let v (x) := target x / 2^r
  let a := scales u (h / 2^r) v
  have p' : ∀ i, 0 < a i ∧ a i ≤ u := by
    have z := scales_ok hu (show 0 < h/2^r by positivity)
      (div_le_one (by positivity) |>.mpr (h1.trans (one_le_pow₀ (by norm_num : (1:ℝ)≤2))))
      (show ∀ x, 0 < x → 0 < v x from fun x hx => div_pos (p _ hx) (by positivity))
    exact fun i => ⟨z.1 i, z.2 (Nat.zero_le i)⟩
  have anti : Antitone a := (scales_ok hu (show 0 < h/2^r by positivity)
      (div_le_one (by positivity) |>.mpr (h1.trans (one_le_pow₀ (by norm_num : (1:ℝ)≤2))))
      (show ∀ x, 0 < x → 0 < v x from fun x hx => div_pos (p _ hx) (by positivity))).2
  let t (i : Fin (m+1)) := min h (target (a i))
  have tp (i : Fin (m+1)) : 0 < t i := lt_min hp (p _ (p' _).1)
  refine ⟨⟨fun i => a (i.val+1), fun i => a i, t, a (m+1), (p' _).1, fun i => p' i,
    fun i => ⟨tp i, (min_le_left _ _).trans h1⟩, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    refine ⟨(p' _).1.le, ?_⟩
    have ea : a (i.val+1) = a i * (t i / 2^r)^2 := by
      unfold a
      rw [scales]
      simp only [v, t, a, min_div_div_right (by positivity : 0 ≤ (2:ℝ)^r)]
    rw [ea, mul_comm ((t i)^2)]
    calc
      _ = a i * (t i)^2 / 2^r := by field_simp
      _ ≤ _ := div_le_self (mul_nonneg (p' _).1.le (sq_nonneg _))
        (one_le_pow₀ (by norm_num))
  · intro i j ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact Or.inr (anti (show i.val+1 ≤ j.val from lt))
    exact Or.inl (anti (show j.val+1 ≤ i.val from gt))
  · intro i
    exact ⟨anti i.isLt, anti i.isLt.le⟩
  intro i
  refine ⟨?_, min_le_right _ _⟩
  have hq : t i ≤ u / ((N:ℝ)+1) := (min_le_left _ _).trans (min_le_right _ _)
  linarith only [tp i,(le_div_iff₀ (by positivity : 0 < (N:ℝ)+1)).mp hq]



variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A] [DecidableEq A]
    {B : Finset (Finset ι)} {c : Finset ι → (ι → A) → ℝ} {r : ℕ} {b : ℝ}

def changes (x y : ι → A) : ℝ :=
  ∑ i : ι, if x i = y i then (0:ℝ) else 1

def moved (B : Finset (Finset ι)) (c : Finset ι → (ι → A) → ℝ) (b : ℝ) (n : ℕ) : ℝ :=
  𝔼 x, walk B c b (changes x) n x

omit [DecidableEq ι] [Fintype A] [Nonempty A] in
lemma changes_self (x : ι → A) : changes x x = 0 := by simp [changes]

omit [DecidableEq ι] [Fintype A] [Nonempty A] in
lemma changes_tri (x y z : ι → A) : changes x z ≤ changes x y + changes y z := by
  unfold changes
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases h : x i = y i
  · simp [h]
  by_cases k : y i = z i
  · simp [k]
  split <;> simp [h,k]

omit [Fintype A] [Nonempty A] in
lemma changes_block (T : Finset ι) (x z : ι → A) : changes x (mix T z x) ≤ T.card := by
  calc
    _ ≤ ∑ i : ι, if i ∈ T then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro i _
      by_cases h : i ∈ T
      · simp only [if_pos h, mix]; split <;> norm_num
      simp [mix,h]
    _ = _ := by simp

omit [DecidableEq A] in
lemma update_affine (B : Finset (Finset ι)) (c : Finset ι → (ι → A) → ℝ) (b a : ℝ)
    (f g : (ι → A) → ℝ) (x : ι → A) :
    update B c b (fun y => a+f y-g y) x = a + update B c b f x - update B c b g x := by
  have sub (u v w t : ℝ) : a + u - v - (a + w - t) = u-w-(v-t) := by ring
  unfold update gen
  simp only [sub, mul_sub, expect_sub_distrib, sum_sub_distrib]
  ring

omit [DecidableEq A] in
lemma walk_affine (B : Finset (Finset ι)) (c : Finset ι → (ι → A) → ℝ) (b a : ℝ)
    (f g : (ι → A) → ℝ) (n : ℕ) (x : ι → A) :
    walk B c b (fun y => a+f y-g y) n x =
      a + walk B c b f n x - walk B c b g n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [walk,funext ih,update_affine]

omit [DecidableEq A] in
lemma walk_nonneg (hc : Local B c) (hb : 0 ≤ b) (hb' : 2 * b * B.card ≤ 1)
    {f : (ι → A) → ℝ} (hf : ∀ x, 0 ≤ f x) (n : ℕ) (x : ι → A) : 0 ≤ walk B c b f n x := by
  induction n generalizing x with
  | zero => exact hf x
  | succ n ih => exact update_const hc hb hb' ih x

lemma step_change (hc : Local B c) (hr : ∀ T ∈ B, T.card ≤ r) (hb : 0 ≤ b) (x : ι → A) :
    update B c b (changes x) x ≤ b * ((r:ℝ) * ∑ T ∈ B, rate c T x) := by
  simp only [update, changes_self, zero_sub, gen, mul_neg, expect_neg_distrib, sum_neg_distrib,
    neg_neg]
  apply mul_le_mul_of_nonneg_left _ hb
  rw [mul_sum]
  apply sum_le_sum
  intro T hT
  unfold rate
  have heq : (r:ℝ)* (c T x + 𝔼 y, c T y) =
      𝔼 y, (c T x + c T y)*(r:ℝ) := by
    rw [mul_comm,← expect_mul,expect_add_distrib,Fintype.expect_const]
  rw [heq]
  apply expect_le_expect
  intro z _
  rw [(hc T hT).2.2 z x]
  exact mul_le_mul_of_nonneg_left ((changes_block T x z).trans (Nat.cast_le.mpr (hr T hT)))
    (add_nonneg ((hc T hT).2.1 _).1 ((hc T hT).2.1 _).1)

lemma budget_changes (hc : Local B c) (hr : ∀ T ∈ B, T.card ≤ r) (hb : 0 ≤ b)
    (hb' : 2*b*B.card ≤ 1) (n : ℕ) :
    moved B c b n ≤ 2*((n:ℝ)*b)*r * (∑ T ∈ B, 𝔼 x, c T x) := by
  induction n with
  | zero => simp [moved, walk, changes_self]
  | succ n ih =>
    let d := fun y => walk B c b (changes y) n y
    have h (x y : ι → A) : walk B c b (changes x) n y ≤ changes x y + d y := by
      have aux := walk_nonneg hc hb hb'
        (f := fun z => changes x y + changes y z - changes x z)
        (fun z => sub_nonneg.mpr (changes_tri x y z)) n y
      rw [walk_affine] at aux
      exact sub_nonneg.mp aux
    have st (x : ι → A) :
        walk B c b (changes x) (n+1) x ≤ b*((r:ℝ)*∑ T ∈ B, rate c T x) + update B c b d x := by
      have q := update_const hc hb hb' (f := fun y => 0 + (changes x y + d y) -
        walk B c b (changes x) n y) (m := 0)
        (fun y => by simpa using h x y) x
      rw [update_affine, zero_add] at q
      have eq : update B c b (fun y => changes x y + d y) x =
          update B c b (changes x) x + update B c b d x := by
        have aux (u v w t : ℝ) : u + v - (w + t) = u-w+(v-t) := by ring
        unfold update gen
        simp only [aux, mul_add, expect_add_distrib, sum_add_distrib]
      rw [eq] at q
      exact (sub_nonneg.mp q).trans (add_le_add (step_change hc hr hb x) le_rfl)
    refine (expect_le_expect fun x _ => st x).trans ?_
    rw [expect_add_distrib, update_mean, ← mul_expect, ← mul_expect, expect_sum_comm]
    have aux (T : Finset ι) : (𝔼 x, rate c T x) = 2 * 𝔼 x, c T x := by
      rw [two_mul]; simp only [rate,expect_add_distrib,Fintype.expect_const]
    simp only [aux, ← mul_sum, Nat.cast_succ]
    change (𝔼 x, d x) ≤ _ at ih
    linarith only [ih]



/-- A walk that changes a bounded number of coordinates on average, followed by
ordinary noise. The cost m bounds all leave-one-coordinate changes at each point. -/
def Prepared (r N : ℕ) (δ K s ε : ℝ) (want : ℝ → ℝ)
    {Ω : Type} [Fintype Ω] (F : Ω → (ι → A) → ℝ) : Prop :=
  ∃ (l e t b : ℝ) (n : ℕ), δ ≤ e ∧ 0 ≤ l ∧ l < e ∧ 0 < t ∧ t ≤ want e ∧
    0 ≤ b ∧ 2*b*(active ι r).card ≤ 1 ∧ (n:ℝ)*b = N ∧ (n:ℝ)*b ≤ K ∧
    let B := active ι r
    let c := fun o => mark r (F o) l e
    let G := fun o => walk B (c o) b (F o) n
    let H := fun o => smooth s (G o)
    (∀ o, Local B (c o) ∧ Load B (c o) r (t^2) ∧
      e * (∑ T ∈ B, 𝔼 x, c o T x) ≤ 2^r ∧ moved B (c o) b n ≤ K ∧
      (𝔼 x, H o x) = (𝔼 x, F o x) ∧ ∀ x, 0 ≤ H o x ∧ H o x ≤ 1) ∧
    ∃ m : Ω → (ι → A) → ℝ, (∀ o x, 0 ≤ m o x ∧ m o x ≤ 1) ∧
      (∀ o x j, |H o x - 𝔼 a, H o (Function.update x j a)| ≤ m o x) ∧
      (𝔼 o, 𝔼 x, m o x) ≤ ε

lemma prepare {s ε : ℝ} (hs : 0 ≤ s) (hs' : s < 1) (he : 0 < ε) :
    ∃ r N : ℕ, ∀ want : ℝ → ℝ, (∀ a, 0 < a → 0 < want a) →
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
    ∀ {ι A Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A] [DecidableEq A]
      [Fintype Ω] [Nonempty Ω] (F : Ω → (ι → A) → ℝ), (∀ o x, 0 ≤ F o x ∧ F o x ≤ 1) →
      (∀ o i, infLow r (F o) i ≤ δ) → Prepared r N δ K s ε want F := by
  obtain ⟨w,v,wp,vp,r,vr,u,up,bu⟩ := parameters he hs hs'
  obtain ⟨N,hN⟩ := exists_nat_gt (1/u)
  refine ⟨r,N,?_⟩
  intro want hp
  obtain ⟨m,hm⟩ := exists_nat_gt (4^r/(u*u))
  obtain ⟨M⟩ := build_menu r N m up (target := fun x => min (1/2) (want x))
    (fun x hx => lt_min (by norm_num) (hp x hx))
  let K := 1 + (N:ℝ) + 2*N*r*(2^r / M.δ)
  have dp := M.small
  refine ⟨M.δ,K,dp,by unfold K; positivity,?_⟩
  intro ι A Ω _ _ _ _ _ _ _ F hf hinf
  obtain ⟨b,n,bp,bq,eq,hb⟩ := steps N (active ι r).card


  have bu' : (1-b)^(2*n) ≤ u := by
    refine hb.trans ((div_le_iff₀ (by positivity : 0 < 1+(N:ℝ))).mpr ?_)
    linarith only [up, (div_lt_iff₀ up).mp hN]
  have hz : 4^r ≤ u * (Fintype.card (Fin (m+1)):ℝ) * u := by
    rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    nlinarith only [sq_nonneg u, (div_lt_iff₀ (mul_pos up up)).mp hm]
  have small (o) (i : Fin (m+1)) (a) :
      2^r * infLow r (F o) a ≤ (M.t i)^2*M.e i :=
    (mul_le_mul_of_nonneg_left ((hinf o a).trans (M.levels i).1)
      (by positivity : 0 ≤ (2:ℝ)^r)).trans (M.bands i).2
  obtain ⟨i,h,mc,hmc,hbound,hmn⟩ := ulam_sparse_priority_preparation r n F hf bp bq
    hs hs'.le up wp vp.le vr hz M.range M.rates M.bands M.disj small
  have ti := (M.rates i).1
  have ti' : M.t i ≤ 1/2 := (M.size i).2.trans (min_le_left _ _)
  have ei := (M.range i).1
  have lt : M.l i < M.e i := by
    calc
      _ ≤ 2^r*M.l i := le_mul_of_one_le_left (M.bands i).1 (one_le_pow₀ (by norm_num))
      _ ≤ (M.t i)^2*M.e i := (M.bands i).2
      _ < M.e i := mul_lt_of_lt_one_left ei (by nlinarith)
  have time : (n:ℝ)*b ≤ K := by
    rw [eq]
    exact le_trans (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_right (by positivity))
  refine ⟨M.l i,M.e i,M.t i,b,n,(M.levels i).2,(M.bands i).1,lt,ti,
    (M.size i).2.trans (min_le_right _ _),bp,bq,eq,time,?_,mc,hmc,hbound,?_⟩
  · intro o
    obtain ⟨hc,hl,cost,hg,hg'⟩ := h o
    refine ⟨hc,hl,cost,?_,hg,hg'⟩
    refine (budget_changes hc hl.1 bp bq n).trans ?_
    rw [eq]
    refine le_trans ?_ (le_add_of_nonneg_left (show 0 ≤ 1+(N:ℝ) by positivity))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (le_div_iff₀ dp).mpr ?_
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (M.levels i).2
      (sum_nonneg fun T ht => expect_nonneg fun x _ => ((hc T ht).2.1 x).1)).trans cost
  · have bt : (n:ℝ)*b*M.t i ≤ u := by rw [eq]; exact (M.size i).1
    exact hmn.trans ((ceil_compare (w := w) (v := v) r bp ti.le bu' bt).trans bu)

end
end UFilter

theorem ulam_bounded_priority_repair {s ε : ℝ} (hs : 0 ≤ s) (hs' : s < 1)
    (he : 0 < ε) :
    ∃ r N : ℕ, ∀ want : ℝ → ℝ, (∀ a, 0 < a → 0 < want a) →
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
    ∀ {ι A Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A] [DecidableEq A]
      [Fintype Ω] [Nonempty Ω] (F : Ω → (ι → A) → ℝ), (∀ o x, 0 ≤ F o x ∧ F o x ≤ 1) →
      (∀ o i, UPulse.infLow r (F o) i ≤ δ) → UFilter.Prepared r N δ K s ε want F := by
  exact UFilter.prepare hs hs' he
