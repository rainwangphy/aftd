import AFTD.Prelude
import AFTD.Kb.Tcs.UlamPriorityDerivativeFourth
import AFTD.Kb.Tcs.UlamLocalResamplingWalk
import AFTD.Kb.Tcs.UlamLocalResamplingGenerator
import AFTD.Kb.Tcs.UlamTraceFourth
import AFTD.Kb.Tcs.UlamCellSmoothing

/-!
# ulam_marked_score_bound

Topic: combinatorics   Node: 6be1a770a53f

Provenance: helper lemma. IN-3959. Toward ulam_three_regular_slices and ulam_three_bounded_cover for OP-4544. Finite product proof in state/campaigns/ulam_anticode_conjecture/resampling.md, replacing the argument of sweep.md. Uses ulam_trace_fourth (including its private conditional moment argument for the score cap), ulam_cell_smoothing and ulam_cell_jump_charge. Compare global hypercontractivity in arXiv:2307.01356.

For a real function f on a uniform finite product, fix r≥0 and write B_I for the conditional sum given I of squared centered components on sets S containing I with |S|≤r. Let M be the sum of the second moments of B_I over nonempty I with |I|≤r. On each such I mark a tuple if B_I exceeds e and every proper nonempty subset has score at most l. Suppose 0≤f≤1, u≥0 and 0<t≤1. Assume the marks have expected weight touching each label at most t² and conditional expected weight strictly above each nonempty set at most t² as in UFilter.Load. With all nonempty sets of size at most r as blocks, run n steps of ulam_local_resampling_walk at b≥0 with 2b times the number of blocks at most one. Let Z be the expected number of nonempty sets of size at most r with B_I>u and no marked subset. The new M is at most 2·2^r(u+4^r(1−b)^(2n))+2·16^r Z+2·8^r (nbt)^2 C(r,r), with C from the walk theorem.
-/

set_option maxHeartbeats 1600000
namespace UFilter
open UFans UPulse Finset
open scoped BigOperators
noncomputable section
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
omit [Nonempty A] in
lemma score_pos (r : ℕ) (f : (ι → A) → ℝ) (I : Finset ι) (x : ι → A) :
    0 ≤ score r f I x :=
  sum_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _

-- After interchanging sums, a fixed support S is counted at most once per subset of S.
lemma mark_counts (r : ℕ) (D : Finset (Finset ι)) (P : Finset ι → Prop)
    [DecidablePred P] (g : Finset ι → ℝ) (hg : ∀ S, 0 ≤ g S)
    (hp : ∀ T ∈ D, ∀ S, T ⊆ S → P S) :
    (∑ T ∈ D, ∑ S ∈ (layer ι r).filter (fun S => T ⊆ S), g S) ≤
      2^r * ∑ S ∈ (layer ι r).filter P, g S := by
  simp only [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun S hS => ?_
  by_cases h : P S
  · rw [if_pos h, ← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hg S)
    have hd : D.filter (fun T => T ⊆ S) ⊆ S.powerset :=
      fun T ht => mem_powerset.mpr (mem_filter.mp ht).2
    have hn : (D.filter (fun T => T ⊆ S)).card ≤ 2^r := by
      refine (card_le_card hd).trans ?_
      rw [card_powerset]
      exact Nat.pow_le_pow_right (by decide) (mem_filter.mp hS).2
    exact_mod_cast hn
  · rw [if_neg h, mul_zero]
    exact le_of_eq (sum_eq_zero fun T ht => if_neg (fun ts => h (hp T ht S ts)))

lemma mark_score_expect (r : ℕ) (f : (ι → A) → ℝ) (T : Finset ι) :
    (𝔼 x, score r f T x) = ∑ S ∈ (layer ι r).filter (fun S => T ⊆ S), en f S := by
  unfold score powerAt
  rw [expect_sum_comm]
  exact sum_congr rfl fun S _ => avmix T (fun y => Coord f S y ^ 2)

lemma score_total (r : ℕ) (f : (ι → A) → ℝ) :
    (∑ T ∈ active ι r, 𝔼 x, score r f T x) ≤ 2^r * (𝔼 x, f x ^ 2) := by
  simp only [mark_score_expect]
  refine (mark_counts r _ (fun _ => True) (en f)
    (fun S => expect_nonneg fun _ _ => sq_nonneg _) (fun _ _ _ _ => trivial)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← UFans.parseval f]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
    expect_nonneg fun _ _ => sq_nonneg _

lemma mark_incidence (r : ℕ) (f : (ι → A) → ℝ) (i : ι) :
    (∑ T ∈ (active ι r).filter (fun T => i ∈ T), 𝔼 x, score r f T x) ≤
      2^r * infLow r f i := by
  simp only [mark_score_expect]
  refine (mark_counts r _ (fun S => i ∈ S) (en f)
    (fun S => expect_nonneg fun _ _ => sq_nonneg _)
    (fun T ht S ts => ts (mem_filter.mp ht).2)).trans ?_
  have eq : (layer ι r).filter (fun S => i ∈ S) =
      (univ : Finset (Finset ι)).filter (fun S => i ∈ S ∧ S.card ≤ r) := by
    ext S
    simp [layer, and_comm]
  rw [eq, infLow]

lemma mark_score_mix (r : ℕ) (f : (ι → A) → ℝ) {I T : Finset ι} (hi : I ⊆ T)
    (x y : ι → A) : score r f I (mix T x y) = score r f I x :=
  sum_congr rfl fun _ _ => pin_stable hi _ x y

lemma mark_score_pin (r : ℕ) (f : (ι → A) → ℝ) {I T : Finset ι} (hi : I ⊆ T)
    (x : ι → A) :
    pin I (score r f T) x =
      ∑ S ∈ (layer ι r).filter (fun S => T ⊆ S), pin I (fun y => Coord f S y ^ 2) x := by
  unfold pin score powerAt
  rw [expect_sum_comm]
  refine sum_congr rfl fun S _ => ?_
  simpa only [pin, inter_eq_left.mpr hi] using pin_pin I T (fun y => Coord f S y ^ 2) x

lemma mark_score_cond (r : ℕ) (f : (ι → A) → ℝ) (I : Finset ι) (x : ι → A) :
    (∑ T ∈ (active ι r).filter (fun T => I ⊂ T), pin I (score r f T) x) ≤
      2^r * score r f I x := by
  refine le_trans ?_ (mark_counts r ((active ι r).filter (fun T => I ⊂ T))
    (fun S => I ⊆ S) (fun S => pin I (fun y => Coord f S y ^ 2) x)
    (fun S => expect_nonneg fun _ _ => sq_nonneg _)
    (fun T ht S ts => ((mem_filter.mp ht).2).1.trans ts))
  exact le_of_eq (sum_congr rfl fun T ht => mark_score_pin r f (mem_filter.mp ht).2.1 x)

lemma mark_local (r : ℕ) (f : (ι → A) → ℝ) (l e : ℝ) :
    Local (active ι r) (mark r f l e) := by
  classical
  intro T ht
  refine ⟨nonempty_iff_ne_empty.mpr (mem_erase.mp ht).1, ?_, ?_⟩
  · intro x
    unfold mark
    split <;> norm_num
  intro x y
  have hp : (∀ J ∈ active ι r, J ⊂ T → score r f J (mix T x y) ≤ l) ↔
      (∀ J ∈ active ι r, J ⊂ T → score r f J x ≤ l) := by
    constructor
    · intro h J hj hjt
      rw [← mark_score_mix r f hjt.1 x y]
      exact h J hj hjt
    · intro h J hj hjt
      rw [mark_score_mix r f hjt.1 x y]
      exact h J hj hjt
  simp only [mark, mark_score_mix r f (Subset.refl T), hp]

omit [Nonempty A] in
lemma mark_le (r : ℕ) (f : (ι → A) → ℝ) (l e : ℝ) (T : Finset ι) (x : ι → A) :
    e * mark r f l e T x ≤ score r f T x := by
  unfold mark
  split
  · rename_i h
    rw [mul_one]
    exact h.1.le
  rw [mul_zero]
  exact score_pos r f T x

omit [Nonempty A] in
lemma mark_sum_le (r : ℕ) (f : (ι → A) → ℝ) (l e : ℝ) (D : Finset (Finset ι)) :
    e * (∑ T ∈ D, 𝔼 x, mark r f l e T x) ≤ ∑ T ∈ D, 𝔼 x, score r f T x := by
  rw [mul_sum]
  refine sum_le_sum fun T _ => ?_
  rw [mul_expect]
  exact expect_le_expect fun x _ => mark_le r f l e T x

lemma mark_cond (r : ℕ) (f : (ι → A) → ℝ) {l e a : ℝ} (he : 0 < e) (ha : 0 ≤ a)
    (hle : 2^r*l ≤ a*e) (I : Finset ι) (hi : I.Nonempty) (x : ι → A) :
    (∑ T ∈ (active ι r).filter (fun T => I ⊂ T), pin I (mark r f l e T) x) ≤ a := by
  by_cases h : score r f I x ≤ l
  · refine le_of_mul_le_mul_left ?_ he
    rw [mul_comm e a]
    refine le_trans ?_ ((mark_score_cond r f I x).trans
      ((mul_le_mul_of_nonneg_left h (by positivity)).trans hle))
    rw [mul_sum]
    refine sum_le_sum fun T _ => ?_
    unfold pin
    rw [mul_expect]
    exact expect_le_expect fun y _ => mark_le r f l e T _
  · refine le_trans (le_of_eq (sum_eq_zero ?_)) ha
    intro T ht
    obtain ⟨hT, hIT⟩ := mem_filter.mp ht
    have hI : I ∈ active ι r := by
      refine mem_erase.mpr ⟨hi.ne_empty, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      exact (card_le_card hIT.1).trans (mem_filter.mp (mem_erase.mp hT).2).2
    refine expect_eq_zero fun y _ => ?_
    unfold mark
    refine if_neg fun h' => h ?_
    simpa only [mark_score_mix r f (Subset.refl I)] using h'.2 I hI hIT

lemma mark_load (r : ℕ) (f : (ι → A) → ℝ) {l e a : ℝ}
    (_hl : 0 ≤ l) (he : 0 < e) (ha : 0 ≤ a) (hle : 2^r*l ≤ a*e)
    (hf : ∀ i, 2^r * infLow r f i ≤ a*e) :
    Local (active ι r) (mark r f l e) ∧ Load (active ι r) (mark r f l e) r a ∧
      e * (∑ T ∈ active ι r, 𝔼 x, mark r f l e T x) ≤ 2^r * (𝔼 x, f x ^ 2) := by
  refine ⟨mark_local r f l e, ⟨?_, ?_, mark_cond r f he ha hle⟩,
    (mark_sum_le r f l e _).trans (score_total r f)⟩
  · exact fun T ht => (mem_filter.mp (mem_erase.mp ht).2).2
  · intro i
    refine le_of_mul_le_mul_left ?_ he
    rw [mul_comm e a]
    exact (mark_sum_le r f l e _).trans ((mark_incidence r f i).trans (hf i))


omit [Nonempty A] in
lemma band_witness (r : ℕ) (f : (ι → A) → ℝ) {I : Finset ι} (hI : I ∈ active ι r)
    (x : ι → A) {l e : ℝ} (h : e < score r f I x)
    (hz : ∀ J ∈ active ι r, J ⊆ I → mark r f l e J x = 0) :
    ∃ K ∈ I.powerset, l < score r f K x ∧ score r f K x ≤ e := by
  classical
  let D := (active ι r).filter (fun J => J ⊆ I ∧ e < score r f J x)
  have hi : I ∈ D := mem_filter.mpr ⟨hI, Subset.rfl, h⟩
  obtain ⟨J, hj, hmin⟩ := exists_min_image D Finset.card ⟨I, hi⟩
  obtain ⟨hj, hji, he⟩ := mem_filter.mp hj
  have bad : ¬ ∀ K ∈ active ι r, K ⊂ J → score r f K x ≤ l := by
    intro good
    have one : mark r f l e J x = 1 := by
      unfold mark
      exact if_pos ⟨he, good⟩
    exact one_ne_zero (one.symm.trans (hz J hj hji))
  push Not at bad
  obtain ⟨K, hk, hkj, hl⟩ := bad
  have hki : K ⊆ I := hkj.1.trans hji
  refine ⟨K, mem_powerset.mpr hki, hl, le_of_not_gt fun hk' => ?_⟩
  exact (card_lt_card hkj).not_ge (hmin K (mem_filter.mpr ⟨hk, hki, hk'⟩))

lemma band_count {β γ : Type} [Fintype β] [Nonempty γ] (W : Finset γ) (g : γ → ℝ)
    {l e : β → ℝ} (hd : ∀ i j, i ≠ j → e i ≤ l j ∨ e j ≤ l i)
    (P : β → Prop) [DecidablePred P]
    (hw : ∀ i, P i → ∃ K ∈ W, l i < g K ∧ g K ≤ e i) :
    (∑ i : β, if P i then (1:ℝ) else 0) ≤ (W.card : ℝ) := by
  classical
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have pick (i) (hi : i ∈ univ.filter P) := hw i (mem_filter.mp hi).2
  choose! k hk hlo hhi using pick
  refine Nat.cast_le.mpr (card_le_card_of_injOn k (fun i hi => hk i hi) ?_)
  intro i hi j hj eq
  by_contra ne
  rcases hd i j ne with hij | hji
  · have h := hlo j hj
    rw [← eq] at h
    exact h.not_ge ((hhi i hi).trans hij)
  · have h := hlo i hi
    rw [eq] at h
    exact h.not_ge ((hhi j hj).trans hji)

omit [Nonempty A] in
lemma gap_sum {β : Type} [Fintype β] (r : ℕ) (f : (ι → A) → ℝ)
    {l e : β → ℝ} {u : ℝ} (hu : 0 < u) (he : ∀ i, e i ≤ u)
    (hd : ∀ i j, i ≠ j → e i ≤ l j ∨ e j ≤ l i) :
    u * (∑ i : β, gap r f (l i) (e i) u) ≤
      2^r * ∑ I ∈ active ι r, 𝔼 x, score r f I x := by
  classical
  unfold gap
  rw [sum_comm, mul_sum, mul_sum]
  apply sum_le_sum
  intro I hI
  rw [← expect_sum_comm, mul_expect, mul_expect]
  apply expect_le_expect
  intro x _
  by_cases high : u < score r f I x
  · simp only [high, true_and]
    have hc : I.card ≤ r := (mem_filter.mp (mem_erase.mp hI).2).2
    have hp : (I.powerset.card : ℝ) ≤ 2^r := by
      rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) hc
    have hb := band_count I.powerset (fun K => score r f K x) hd
      (fun i => ∀ J ∈ active ι r, J ⊆ I → mark r f (l i) (e i) J x = 0)
      (fun i hi => band_witness r f hI x ((he i).trans_lt high) hi)
    rw [mul_comm u]
    exact mul_le_mul (hb.trans hp) high.le hu.le (by positivity)
  · simp only [high, false_and, if_false, sum_const_zero, mul_zero]
    refine mul_nonneg (by positivity) ?_
    unfold score powerAt
    exact sum_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _


-- The private conditional moment argument is from ulam_trace_fourth.
-- Retaining all components containing I applies the product of centering
-- operators on I. Each new factor costs at most four in conditional energy.
private def overSum (f : (ι → A) → ℝ) (I : Finset ι) (x : ι → A) : ℝ :=
  ∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => I ⊆ S), Coord f S x

private lemma over_insert (f : (ι → A) → ℝ) (I : Finset ι) (i : ι) (x : ι → A) :
    overSum f (insert i I) x = overSum f I x -
      𝔼 a, overSum f I (Function.update x i a) := by
  unfold overSum
  rw [expect_sum_comm, ← sum_sub_distrib]
  simp only [sum_filter]
  refine sum_congr rfl fun S _ => ?_
  by_cases hi : i ∈ S
  · rw [(clean f S).2 i hi x]
    simp [insert_subset_iff, hi]
  · simp [insert_subset_iff, hi, stable_upd (clean f S) hi]

private lemma centered_pin {J : Finset ι} {i : ι} (hi : i ∈ J)
    (g : (ι → A) → ℝ) {c : ℝ} (hc : ∀ x, pin J (fun y => (g y)^2) x ≤ c)
    (x : ι → A) :
    pin J (fun y => (g y - 𝔼 a, g (Function.update y i a))^2) x ≤ 4 * c := by
  have commute (y : ι → A) (a : A) :
      Function.update (mix J x y) i a = mix J (Function.update x i a) y := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [mix, hi]
    simp [mix, hj]
  let u := fun y => g (mix J x y)
  let v := fun y => 𝔼 a, g (Function.update (mix J x y) i a)
  have hu : (𝔼 y, (u y)^2) ≤ c := hc x
  have hv : (𝔼 y, (v y)^2) ≤ c := by
    calc
      _ ≤ 𝔼 y, 𝔼 a, (g (Function.update (mix J x y) i a))^2 :=
        expect_le_expect fun y _ => jensen (fun a => g (Function.update (mix J x y) i a))
      _ = 𝔼 a, pin J (fun y => (g y)^2) (Function.update x i a) := by
        rw [expect_comm]
        simp only [commute, pin]
      _ ≤ _ := expect_le univ_nonempty fun a _ => hc _
  change (𝔼 y, (u y - v y)^2) ≤ _
  calc
    _ ≤ 𝔼 y, (2 * (u y)^2 + 2 * (v y)^2) :=
      expect_le_expect fun y _ => by nlinarith only [sq_nonneg (u y + v y)]
    _ ≤ _ := by
      simp only [expect_add_distrib, ← mul_expect]
      linarith only [hu, hv]

private lemma over_bound (f : (ι → A) → ℝ) (J : Finset ι) {δ : ℝ}
    (h : ∀ x, pin J (fun y => (f y)^2) x ≤ δ) (I : Finset ι) :
    I ⊆ J → ∀ x, pin J (fun y => (overSum f I y)^2) x ≤ (4 : ℝ)^I.card * δ := by
  induction I using Finset.induction_on with
  | empty =>
    intro _ x
    have e (y : ι → A) : overSum f ∅ y = f y := by simp [overSum, UFans.split]
    simpa only [e, card_empty, pow_zero, one_mul] using h x
  | @insert i I hi ih =>
    intro hI x
    obtain ⟨hj, sub⟩ := insert_subset_iff.mp hI
    simp_rw [over_insert f I i]
    rw [card_insert_of_notMem hi, pow_succ', mul_assoc]
    exact centered_pin hj (overSum f I) (ih sub) x

-- After fixing the coordinates in I, a component on S is clean on S \ I.
private lemma clean_rest (f : (ι → A) → ℝ) (I S : Finset ι) (x : ι → A) :
    Clean (S \ I) (fun y => Coord f S (mix I x y)) := by
  constructor
  · intro y z
    have e : mix I x (mix (S \ I) y z) = mix S (mix I x y) (mix I x z) := by
      funext i
      by_cases hi : i ∈ I <;> by_cases hs : i ∈ S <;> simp [mix, hi, hs]
    dsimp only
    rw [e]
    exact (clean f S).1 _ _
  intro i hi y
  obtain ⟨hs, hn⟩ := mem_sdiff.mp hi
  have e (a : A) : mix I x (Function.update y i a) = Function.update (mix I x y) i a := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [mix, hn]
    simp [mix, hj]
  simp_rw [e]
  exact (clean f S).2 i hs _

private def atomSq (f : (ι → A) → ℝ) (S : Finset ι) (x : ι → A) : ℝ := (Coord f S x)^2

private lemma over_energy (f : (ι → A) → ℝ) (I : Finset ι) (x : ι → A) :
    (∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => I ⊆ S), pin I (atomSq f S) x) =
      pin I (fun y => (overSum f I y)^2) x := by
  symm
  simp only [pin, overSum, atomSq, sq, sum_mul, mul_sum, expect_sum_comm]
  refine sum_congr rfl fun S hS => sum_eq_single_of_mem S hS ?_
  intro T hT ne
  have hs : I ⊆ S := (mem_filter.mp hS).2
  have ht : I ⊆ T := (mem_filter.mp hT).2
  have diff : T \ I ≠ S \ I := by
    intro h
    apply ne
    ext i
    by_cases hi : i ∈ I
    · exact iff_of_true (ht hi) (hs hi)
    simpa [hi] using Finset.ext_iff.mp h i
  exact ortho (clean_rest f I T x) (clean_rest f I S x) diff

private lemma mass_cap (r : ℕ) (f : (ι → A) → ℝ) (δ : ℝ) (hd : 0 ≤ δ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ S : Finset ι, S.card ≤ r → ∀ x, pin S f x ≤ δ)
    (I : Finset ι) (hi : I.card ≤ r) (x : ι → A) :
    (∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => I ⊆ S), pin I (atomSq f S) x) ≤
      (4 : ℝ)^r * δ := by
  have h (z : ι → A) : pin I (fun y => (f y)^2) z ≤ δ := by
    refine le_trans ?_ (hg I hi z)
    unfold pin
    refine expect_le_expect fun y _ => ?_
    nlinarith only [(hf (mix I z y)).1, (hf (mix I z y)).2]
  rw [over_energy]
  exact (over_bound f I h I (Subset.refl I) x).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) hd)


variable {r : ℕ} {f g : (ι → A) → ℝ} {b l e u t : ℝ}

lemma bounded_score (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {I : Finset ι}
    (hi : I ∈ active ι r) (x : ι → A) : score r f I x ≤ (4:ℝ)^r := by
  have hS (S : Finset ι) (_ : S.card ≤ r) (y : ι → A) : pin S f y ≤ 1 :=
    expect_le univ_nonempty fun z _ => (hf _).2
  have hr := mass_cap r f 1 zero_le_one hf hS I (mem_layer.mp (mem_erase.mp hi).2) x
  rw [mul_one] at hr
  apply le_trans _ hr
  exact sum_le_sum_of_subset_of_nonneg (fun S hs => mem_filter.mpr
    ⟨mem_univ _,(mem_filter.mp hs).2⟩) fun _ _ _ => expect_nonneg fun _ _ => sq_nonneg _

lemma power_sum (r : ℕ) (F : Finset ι → (ι → A) → ℝ) :
    (∑ I ∈ active ι r, 𝔼 x, powerAt r F I x) ≤
      2^r * ∑ S ∈ layer ι r, 𝔼 x, F S x ^ 2 := by
  have p (S I : Finset ι) : (𝔼 x, pin I (fun y => F S y ^ 2) x) = 𝔼 x, F S x ^ 2 :=
    avmix I (fun y => F S y ^ 2)
  simp only [powerAt, expect_sum_comm, p]; simp_rw [sum_filter]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro S hS
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have aux : ((active ι r).filter (fun I => I ⊆ S)).card ≤ S.powerset.card :=
    card_le_card fun _ h => mem_powerset.mpr (mem_filter.mp h).2
  rw [card_powerset] at aux
  apply mul_le_mul_of_nonneg_right _ (expect_nonneg fun _ _ => sq_nonneg _)
  exact_mod_cast aux.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (mem_layer.mp hS))

lemma total_bound (r : ℕ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    (∑ I ∈ active ι r, 𝔼 x, score r f I x) ≤ 2^r := by
  have sh : (∑ S ∈ layer ι r, 𝔼 x, (Coord f S x)^2) ≤ 𝔼 x, f x ^ 2 := by
    rw [← parseval f]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      expect_nonneg fun _ _ => sq_nonneg _
  refine (power_sum r (Coord f)).trans (mul_le_of_le_one_right (by positivity) (sh.trans ?_))
  exact expect_le univ_nonempty fun x _ => pow_le_one₀ (hf x).1 (hf x).2

def missed (r : ℕ) (f : (ι → A) → ℝ) (l e u : ℝ) (I : Finset ι) (x : ι → A) : ℝ := by
  classical
  exact if u < score r f I x ∧ (∀ J ∈ active ι r, J ⊆ I → mark r f l e J x = 0) then 1 else 0

lemma keep_score {n : ℕ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hu : 0 ≤ u)
    (hc : Local (active ι r) (mark r f l e))
    (hb : 0 ≤ b) (hb' : 2*b*(active ι r).card ≤ 1) {I : Finset ι} (hi : I ∈ active ι r)
    (x : ι → A) :
    powerAt r (fun S y => (1-b*mask (active ι r) (mark r f l e) S y)^n * Coord f S y) I x ≤
      u + 4^r * missed r f l e u I x + (1-b)^(2*n) * 4^r := by
  classical
  let M := mask (active ι r) (mark r f l e)
  let V := fun (S : Finset ι) y => (1-b*M S y)^n * Coord f S y
  have aux (q : ℝ) (_hq : 0 ≤ q)
      (h : ∀ S, I ⊆ S → ∀ z, 1-b*M S (mix I x z) ≤ q) :
      powerAt r V I x ≤ q^(2*n) * score r f I x := by
    unfold score powerAt
    rw [mul_sum]
    apply sum_le_sum
    intro S hs
    unfold pin
    rw [mul_expect]
    apply expect_le_expect
    intro z _
    simp only [V,mul_pow,← pow_mul, Nat.mul_comm n 2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (factor hc hb hb' S _).1
      (h S (mem_filter.mp hs).2 z) _) (sq_nonneg _)
  have any : powerAt r V I x ≤ score r f I x := by
    simpa using aux 1 zero_le_one (fun S _ z => (factor hc hb hb' S _).2)
  have cpos : 0 ≤ (1-b)^(2*n) := by rw [pow_mul]; positivity
  have nonneg : 0 ≤ missed r f l e u I x := by unfold missed; split <;> norm_num
  have ub := bounded_score hf hi x
  change powerAt r V I x ≤ _
  by_cases high : u < score r f I x
  · by_cases fail : ∀ J ∈ active ι r, J ⊆ I → mark r f l e J x = 0
    · rw [show missed r f l e u I x = 1 by unfold missed; exact if_pos ⟨high,fail⟩, mul_one]
      linarith only [any,ub,hu,mul_nonneg cpos (show 0 ≤ (4:ℝ)^r by positivity)]
    push Not at fail
    obtain ⟨J, hj, ji, on⟩ := fail
    have markOne : mark r f l e J x = 1 := by
      unfold mark at on ⊢
      split
      · rfl
      next bad => exact (on (if_neg bad)).elim
    have h (S) (is : I ⊆ S) (z : ι → A) : 1-b*M S (mix I x z) ≤ 1-b := by
      have s : 1 ≤ M S (mix I x z) := by
        have hJ : J ∈ (active ι r).filter (fun T => T ⊆ S) := mem_filter.mpr ⟨hj,ji.trans is⟩
        have k : mark r f l e J (mix I x z) = 1 := by
          rw [← (hc J hj).2.2 (mix I x z) z]
          have mixeq : mix J (mix I x z) z = mix J x z := by
            funext i; by_cases h : i ∈ J
            · simp [mix,h,ji h]
            simp [mix,h]
          rw [mixeq, (hc J hj).2.2, markOne]
        exact k.ge.trans (single_le_sum (f := fun T => mark r f l e T (mix I x z))
          (fun T ht => ((hc T (mem_filter.mp ht).1).2.1 _).1) hJ)
      exact sub_le_sub_left (le_mul_of_one_le_right hb s) _
    have qb := (factor hc hb hb' I (mix I x x)).1.trans (h I (Subset.refl I) x)
    exact (aux (1-b) qb h).trans ((mul_le_mul_of_nonneg_left ub cpos).trans
      (le_add_of_nonneg_left (by positivity)))
  exact any.trans ((le_of_not_gt high).trans
    ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right
      (mul_nonneg cpos (by positivity)))))


def forecast (r : ℕ) (f : (ι → A) → ℝ) (l e b : ℝ) (n : ℕ)
    (S : Finset ι) (x : ι → A) : ℝ :=
  (1-b*mask (active ι r) (mark r f l e) S x)^n * Coord f S x

omit [Nonempty A] in
lemma two_scores (f : (ι → A) → ℝ) (V : Finset ι → (ι → A) → ℝ)
    (I : Finset ι) (x : ι → A) (r : ℕ) :
    score r f I x ≤ 2*powerAt r V I x +
      2*powerAt r (fun S y => Coord f S y - V S y) I x := by
  unfold score powerAt
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro S _
  unfold pin
  rw [mul_expect,mul_expect,← expect_add_distrib]
  apply expect_le_expect
  intro y _
  nlinarith only [sq_nonneg (Coord f S (mix I x y)-2*V S (mix I x y))]

omit [Nonempty A] in
lemma power_nonneg (r : ℕ) (F : Finset ι → (ι → A) → ℝ) (I : Finset ι) (x : ι → A) :
    0 ≤ powerAt r F I x :=
  sum_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _

lemma mass_bound (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hu : 0 ≤ u)
    (hc : Local (active ι r) (mark r f l e))
    (hl : Load (active ι r) (mark r f l e) r (t^2))
    (ht : 0 < t) (ht' : t ≤ 1) (hb : 0 ≤ b) (hb' : 2*b*(active ι r).card ≤ 1) (n : ℕ) :
    mass r (walk (active ι r) (mark r f l e) b f n) ≤
      2*(u + (1-b)^(2*n) * 4^r) * 2^r +
      2*(4^r)^2 * gap r f l e u + 2*4^r * (2^r * (((n:ℝ)*b*t)^2 * price r r)) := by
  let g := walk (active ι r) (mark r f l e) b f n
  let q := 2*(u + (1-b)^(2*n) * 4^r)
  let V := forecast r f l e b n
  let R := fun S y => Coord g S y - V S y
  have qp : 0 ≤ q := by unfold q; rw [pow_mul]; positivity
  have hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := walk_range hc hb hb' hf n
  have point (I : Finset ι) (hi : I ∈ active ι r) (x : ι → A) :
      score r g I x ^ 2 ≤ q * score r g I x + 2*(4^r)^2 * missed r f l e u I x +
          2*4^r * powerAt r R I x := by
    have hp : 0 ≤ score r g I x := power_nonneg _ _ _ _
    have hp' : 0 ≤ missed r f l e u I x := by unfold missed; split <;> norm_num
    have bound : score r g I x ≤ q + 2*(4^r*missed r f l e u I x + powerAt r R I x) := by
      have hv : powerAt r V I x ≤ u + 4^r*missed r f l e u I x + (1-b)^(2*n)*4^r :=
        keep_score hf hu hc hb hb' hi x
      have tw : score r g I x ≤ 2*powerAt r V I x + 2*powerAt r R I x := two_scores g V I x r
      unfold q
      linarith only [hv, tw]
    have w := bounded_score hg hi x
    linarith only [mul_le_mul_of_nonneg_right bound hp,
      mul_le_mul_of_nonneg_right w (show 0 ≤ 4^r*missed r f l e u I x + powerAt r R I x from
        add_nonneg (by positivity) (power_nonneg _ _ _ _))]
  have eR : (∑ S ∈ layer ι r, 𝔼 x, R S x ^ 2) ≤ ((n:ℝ)*b*t)^2 * price r r := by
    have e := walk_approx hc hl ht ht' hb hb' r f n
    have hp : 0 ≤ price r r := by unfold price; positivity
    exact e.trans (mul_le_of_le_one_right (by positivity)
      (expect_le univ_nonempty fun x _ => pow_le_one₀ (hf x).1 (hf x).2))
  have ee := (power_sum r R).trans (mul_le_mul_of_nonneg_left eR (by positivity))
  have est := sum_le_sum fun I hi => Finset.expect_le_expect (s := univ) fun x _ => point I hi x
  simp only [expect_add_distrib, ← mul_expect, sum_add_distrib, ← mul_sum] at est
  exact est.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (total_bound r hg) qp)
      (le_refl _)) (mul_le_mul_of_nonneg_left ee (by positivity)))


end
end UFilter

open scoped BigOperators

theorem ulam_marked_score_bound {ι A : Type} [Fintype ι] [DecidableEq ι]
    [Fintype A] [Nonempty A] {r : ℕ} {f : (ι → A) → ℝ} {b l e u t : ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hu : 0 ≤ u)
    (hl : UFilter.Load (UFilter.active ι r) (UFilter.mark r f l e) r (t^2))
    (ht : 0 < t) (ht' : t ≤ 1) (hb : 0 ≤ b) (hb' : 2*b*(UFilter.active ι r).card ≤ 1) (n : ℕ) :
    UFilter.mass r (UFilter.walk (UFilter.active ι r) (UFilter.mark r f l e) b f n) ≤
      2*(u + (1-b)^(2*n) * 4^r) * 2^r +
      2*(4^r)^2 * UFilter.gap r f l e u +
      2*4^r * (2^r * (((n:ℝ)*b*t)^2 * UFilter.price r r)) := by
  exact UFilter.mass_bound hf hu (UFilter.mark_local _ _ _ _) hl ht ht' hb hb' n
