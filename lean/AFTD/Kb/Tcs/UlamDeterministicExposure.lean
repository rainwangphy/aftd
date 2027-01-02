import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTraceFourth
import AFTD.Kb.Tcs.UlamCellSmoothing
import AFTD.Kb.Tcs.UlamSparsePriorityPreparation

/-!
# ulam_deterministic_exposure

Topic: combinatorics   Node: 8edd8b3caf25

Provenance: helper lemma. IN-3959, toward ulam_three_regular_slices for OP-4544, arXiv:2403.02276. See state/campaigns/ulam_anticode_conjecture/deterministic-3959.md and unified-3959.md.

For each degree D, set bound L, nonnegative function B on natural numbers and ε>0 there is m independent of the finite product and auxiliary ensemble of [0,1]-valued functions. There is a fixed set H of at most m sites such that after fixing their letters, the expected squared mass of components through degree D meeting a guessed set U of at most L sites is at most 3ε. The cut H works simultaneously for every nonnegative joint density w of a guess index and a function with its priority vector, relative to independent uniform draws, whose marginal density on the function and vector is at most one and whose excess mass above B(|H|) is at most ε. The guessed set may be any function of the guess index.
-/

set_option maxHeartbeats 2000000
namespace UFreeze
open UFans UPulse UFilter Finset
open scoped BigOperators
noncomputable section
variable {ι A Ω X : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A] [Fintype Ω] [Nonempty Ω] [Fintype X] [Nonempty X]

def fixAt (H : Finset ι) (f : (ι → A) → ℝ) (x y : ι → A) := f (mix H x y)
def wt (D : ℕ) (H R : Finset ι) : ℝ := ((D+1-(R \ H).card : ℕ) : ℝ)
def pot (D : ℕ) (e : Finset ι → ℝ) (H : Finset ι) :=
  ∑ R, wt D H R * e R
def hit (D : ℕ) (J S : Finset ι) := S.card ≤ D ∧ ¬ Disjoint S J
instance (D : ℕ) (J S : Finset ι) : Decidable (hit D J S) := by unfold hit; infer_instance
def partCost (D : ℕ) (u : Finset ι → ℝ) (J : Finset ι) :=
  ∑ S ∈ univ.filter (hit D J), u S
def restrictE (H : Finset ι) (e : Finset ι → ℝ) (S : Finset ι) :=
  ∑ R ∈ univ.filter (fun R => R \ H = S), e R

lemma part_pos {u : Finset ι → ℝ} (hu : ∀ S, 0 ≤ u S) (D : ℕ) (J : Finset ι) :
    0 ≤ partCost D u J := sum_nonneg fun S _ => hu S

lemma part_le {u : Finset ι → ℝ} (hu : ∀ S, 0 ≤ u S) (D : ℕ) (J : Finset ι) :
    partCost D u J ≤ ∑ S, u S :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) fun S _ _ => hu S

lemma part_cut {u : Finset ι → ℝ} (hu : ∀ S, 0 ≤ u S) (D : ℕ) (J L : Finset ι) :
    partCost D u L ≤ partCost D u J + partCost D u (L \ J) := by
  unfold partCost
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  by_cases h : hit D L S
  · obtain ⟨i, hi, hi'⟩ := not_disjoint_iff.mp h.2
    rw [if_pos h]
    by_cases hj : i ∈ J
    · rw [if_pos (show hit D J S from ⟨h.1,not_disjoint_iff.mpr ⟨i,hi,hj⟩⟩)]
      exact le_add_of_nonneg_right (ite_nonneg (hu _) le_rfl)
    · rw [if_pos (show hit D (L \ J) S from
        ⟨h.1,not_disjoint_iff.mpr ⟨i,hi,mem_sdiff.mpr ⟨hi',hj⟩⟩⟩)]
      exact le_add_of_nonneg_left (ite_nonneg (hu _) le_rfl)
  · rw [if_neg h]
    exact add_nonneg (ite_nonneg (hu _) le_rfl) (ite_nonneg (hu _) le_rfl)

variable {Y : Type} [Fintype Y] [Nonempty Y]

lemma cost_avg (u : Y → Finset ι → ℝ) (D : ℕ) (J : Finset ι) :
    (𝔼 y, partCost D (u y) J) = partCost D (fun S => 𝔼 y, u y S) J := by
  unfold partCost
  rw [expect_sum_comm]

lemma combine (D L : ℕ) (J : Finset ι) (u : Y → Finset ι → ℝ)
    (hu : ∀ y S, 0 ≤ u y S) (ht : ∀ y, ∑ S, u y S ≤ 1)
    {B δ ε : ℝ} (hb : 0 ≤ B) (hd : 0 < δ) (he : B*(L*δ) ≤ ε)
    (hj : partCost D (fun S => 𝔼 y, u y S) J ≤ ε)
    (hs : ∀ V, partCost D (fun S => 𝔼 y, u y S) (V \ J) ≤ V.card*δ)
    (w : X → Y → ℝ) (hw : ∀ x y, 0 ≤ w x y) (hm : ∀ y, (𝔼 x, w x y) ≤ 1)
    (hz : (𝔼 x, 𝔼 y, max (w x y - B) 0) ≤ ε)
    (U : X → Finset ι) (hx : ∀ x, (U x).card ≤ L) :
    (𝔼 x, 𝔼 y, w x y * partCost D (u y) (U x)) ≤ 3 * ε := by
  have mw : (𝔼 x, 𝔼 y, w x y * partCost D (u y) J) ≤ ε := by
    rw [expect_comm]
    refine le_trans ?_ hj
    rw [← cost_avg]
    refine Finset.expect_le_expect fun y _ => ?_
    rw [← expect_mul]
    exact mul_le_of_le_one_left (part_pos (hu y) _ _) (hm y)
  have mb : (𝔼 x, 𝔼 y, B * partCost D (u y) (U x \ J)) ≤ ε := by
    refine expect_le univ_nonempty fun x _ => ?_
    rw [← mul_expect, cost_avg]
    refine le_trans (mul_le_mul_of_nonneg_left (hs (U x)) hb) ?_
    exact le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hx x)) hd.le) hb) he
  have p (x : X) (y : Y) :
      w x y * partCost D (u y) (U x) ≤ w x y * partCost D (u y) J +
      B * partCost D (u y) (U x \ J) + max (w x y - B) 0 := by
    refine (mul_le_mul_of_nonneg_left (part_cut (hu y) D J (U x)) (hw x y)).trans ?_
    let q := partCost D (u y) (U x \ J)
    have a := mul_le_mul_of_nonneg_right (le_max_left (w x y - B) 0)
      (part_pos (hu y) D (U x \ J))
    have b := mul_le_of_le_one_right (le_max_right (w x y - B) 0)
      ((part_le (hu y) D (U x \ J)).trans (ht y))
    linarith only [a.trans b]
  have a := Finset.expect_le_expect (s := univ) fun x _ =>
    Finset.expect_le_expect (s := univ) fun y _ => p x y
  simp only [expect_add_distrib] at a
  linarith only [a,mw,mb,hz]

def stride (D : ℕ) (δ : ℕ → ℝ) (m : ℕ) :=
  (range (m+1)).sup fun n => ⌈(D:ℝ)/δ n⌉₊

def ladder (D : ℕ) (δ : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | n+1 => ladder D δ n + stride D δ (ladder D δ n)
-- A fixed component is still centered on exactly its remaining coordinates.
lemma fix_rest_clean (H : Finset ι) (f : (ι → A) → ℝ) (R : Finset ι) (x : ι → A) :
    Clean (R \ H) (fun y => Coord f R (mix H x y)) := by
  constructor
  · intro y z
    have e : mix H x (mix (R \ H) y z) = mix R (mix H x y) (mix H x z) := by
      funext i
      by_cases hi : i ∈ H <;> by_cases hr : i ∈ R <;> simp [mix, hi, hr]
    dsimp only
    rw [e]
    exact (clean f R).1 _ _
  intro i hi y
  obtain ⟨hr, hn⟩ := mem_sdiff.mp hi
  have e (a : A) : mix H x (Function.update y i a) = Function.update (mix H x y) i a := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [mix, hn]
    simp [mix, hj]
  simp_rw [e]
  exact (clean f R).2 i hr _

private lemma fix_pair_clean (v : (ι → A) → ℝ) {S : Finset ι} {g : (ι → A) → ℝ}
    (hg : Clean S g) :
    (𝔼 y, Coord v S y * g y) = 𝔼 y, v y * g y := by
  calc
    _ = ∑ R, 𝔼 y, Coord v R y * g y := by
      symm
      exact sum_eq_single_of_mem S (mem_univ _) fun R _ ne => ortho (clean v R) hg ne
    _ = _ := by simp only [← expect_sum_comm, ← sum_mul, UFans.split]

lemma fix_en (H : Finset ι) (f : (ι → A) → ℝ) (S : Finset ι) :
    (𝔼 x, en (fixAt H f x) S) = restrictE H (en f) S := by
  -- Pair the section with its S component. Only the terms with R \ H = S survive.
  have decomp (x : ι → A) :
      en (fixAt H f x) S = ∑ R ∈ univ.filter (fun R => R \ H = S),
        𝔼 y, Coord f R (mix H x y) * f (mix H x y) := by
    let F := fixAt H f x
    calc
      _ = 𝔼 y, F y * Coord F S y := by
        simp only [en, sq]
        exact fix_pair_clean F (clean F S)
      _ = ∑ R, 𝔼 y, Coord f R (mix H x y) * Coord F S y := by
        simp only [← expect_sum_comm, ← sum_mul, UFans.split, F, fixAt]
      _ = _ := by
        rw [sum_filter]
        refine sum_congr rfl fun R _ => ?_
        have hr := fix_rest_clean H f R x
        by_cases h : R \ H = S
        · rw [if_pos h]
          rw [h] at hr
          simpa only [F, fixAt, mul_comm] using fix_pair_clean F hr
        rw [if_neg h]
        exact ortho hr (clean F S) h
  simp only [decomp, expect_sum_comm, restrictE]
  refine sum_congr rfl fun R _ => ?_
  rw [avmix H (fun y => Coord f R y * f y)]
  simpa only [en, sq, mul_comm] using (fix_pair_clean f (clean f R)).symm


lemma pot_bdd (D : ℕ) {e : Finset ι → ℝ} (he : ∀ R, 0 ≤ e R)
    (ht : ∑ R, e R ≤ 1) (H : Finset ι) :
    0 ≤ pot D e H ∧ pot D e H ≤ (D:ℝ)+1 := by
  unfold pot
  constructor
  · exact sum_nonneg fun R _ => mul_nonneg (by unfold wt; positivity) (he R)
  calc
    _ ≤ ∑ R, ((D:ℝ)+1) * e R := by
      refine sum_le_sum fun R _ => mul_le_mul_of_nonneg_right ?_ (he R)
      unfold wt
      exact_mod_cast Nat.sub_le (D+1) (R \ H).card
    _ = ((D:ℝ)+1) * (∑ R, e R) := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ht

private lemma pot_cost_sum (D : ℕ) (e : Finset ι → ℝ) (H J : Finset ι) :
    partCost D (restrictE H e) J =
      ∑ R, if hit D J (R \ H) then e R else 0 := by
  rw [partCost, sum_filter, ← sum_fiberwise univ (fun R => R \ H)
    (fun R => if hit D J (R \ H) then e R else 0)]
  refine sum_congr rfl fun S _ => ?_
  unfold restrictE
  by_cases hs : hit D J S
  · rw [if_pos hs]
    refine sum_congr rfl fun R hr => ?_
    rw [(mem_filter.mp hr).2, if_pos hs]
  rw [if_neg hs]
  symm
  refine sum_eq_zero fun R hr => ?_
  rw [(mem_filter.mp hr).2, if_neg hs]

lemma pot_inc (D : ℕ) {e : Finset ι → ℝ} (he : ∀ R, 0 ≤ e R) (H J : Finset ι) :
    pot D e H + partCost D (restrictE H e) J ≤ pot D e (H ∪ J) := by
  rw [pot_cost_sum, pot, pot, ← sum_add_distrib]
  refine sum_le_sum fun R _ => ?_
  have sub : R \ (H ∪ J) ⊆ R \ H := by
    intro i hi
    obtain ⟨hr, hn⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨hr, fun hh => hn (mem_union_left _ hh)⟩
  by_cases h : hit D J (R \ H)
  · obtain ⟨i, hi, hj⟩ := Finset.not_disjoint_iff.mp h.2
    have lt : (R \ (H ∪ J)).card < (R \ H).card := by
      exact card_lt_card ⟨sub, fun rev => (mem_sdiff.mp (rev hi)).2 (mem_union_right _ hj)⟩
    have hs := h.1
    have hw : wt D H R + 1 ≤ wt D (H ∪ J) R := by
      unfold wt
      exact_mod_cast (show D+1-(R \ H).card+1 ≤ D+1-(R \ (H ∪ J)).card by omega)
    rw [if_pos h]
    simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hw (he R)
  rw [if_neg h, add_zero]
  refine mul_le_mul_of_nonneg_right ?_ (he R)
  have hm := card_le_card sub
  unfold wt
  exact Nat.cast_le.mpr (by omega)

lemma small_set (D : ℕ) {u : Finset ι → ℝ} (hu : ∀ S, 0 ≤ u S)
    (ht : ∑ S, u S ≤ 1) {δ : ℝ} (hd : 0 < δ) :
    ∃ J : Finset ι, (J.card : ℝ) * δ ≤ D ∧
      ∀ L : Finset ι, partCost D u (L \ J) ≤ L.card * δ := by
  let m := fun i : ι => ∑ S : Finset ι, if S.card ≤ D ∧ i ∈ S then u S else 0
  have nn (S : Finset ι) (i : ι) : 0 ≤ (if S.card ≤ D ∧ i ∈ S then u S else 0) := by
    split
    · exact hu S
    · exact le_rfl
  have total : (∑ i, m i) ≤ (D : ℝ) := by
    unfold m
    rw [sum_comm]
    calc
      _ ≤ ∑ S, (D : ℝ) * u S := by
        refine sum_le_sum fun S _ => ?_
        by_cases h : S.card ≤ D
        · have eq : univ.filter (fun i => i ∈ S) = S := by ext i; simp
          simp only [h, true_and]
          rw [← sum_filter, eq, sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (hu S)
        · simp only [h, false_and, if_false, sum_const_zero]
          exact mul_nonneg (Nat.cast_nonneg _) (hu S)
      _ ≤ (D : ℝ) := by
        rw [← mul_sum]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) ht
  let J := univ.filter (fun i => δ < m i)
  refine ⟨J, ?_, ?_⟩
  · calc
      _ = ∑ _i ∈ J, δ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ J, m i := sum_le_sum fun i hi => (mem_filter.mp hi).2.le
      _ ≤ ∑ i, m i := sum_le_sum_of_subset_of_nonneg (subset_univ J)
        fun i _ _ => sum_nonneg fun S _ => nn S i
      _ ≤ _ := total
  intro L
  calc
    _ ≤ ∑ i ∈ L \ J, m i := by
      unfold partCost m
      rw [sum_filter, sum_comm]
      refine sum_le_sum fun S _ => ?_
      by_cases h : hit D (L \ J) S
      · obtain ⟨i, hi, hL⟩ := Finset.not_disjoint_iff.mp h.2
        have he := single_le_sum (s := L \ J)
          (f := fun j => if S.card ≤ D ∧ j ∈ S then u S else 0) (fun j _ => nn S j) hL
        rw [if_pos (show S.card ≤ D ∧ i ∈ S from ⟨h.1,hi⟩)] at he
        rw [if_pos h]
        exact he
      · rw [if_neg h]
        exact sum_nonneg fun i _ => nn S i
    _ ≤ ∑ _i ∈ L \ J, δ := by
      refine sum_le_sum fun i hi => le_of_not_gt fun h => ?_
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    _ = ((L \ J).card : ℝ) * δ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) hd.le

lemma totals (H : Finset ι) (e : Finset ι → ℝ) :
    (∑ S, restrictE H e S) = ∑ R, e R := by
  unfold restrictE
  simp only [sum_filter]
  rw [sum_comm]
  simp

lemma pick (D : ℕ) (e : Finset ι → ℝ) (hp : ∀ R, 0 ≤ e R) (ht : ∑ R, e R ≤ 1)
    (δ : ℕ → ℝ) (hd : ∀ m, 0 < δ m) (ε : ℝ) (n : ℕ) :
    (∃ H : Finset ι, H.card ≤ ladder D δ n ∧ (n:ℝ)*ε ≤ pot D e H) ∨
    (∃ H J : Finset ι, H.card ≤ ladder D δ n ∧
      partCost D (restrictE H e) J ≤ ε ∧
      ∀ V : Finset ι, partCost D (restrictE H e) (V \ J) ≤ V.card * δ H.card) := by
  induction n with
  | zero =>
    left
    refine ⟨∅, le_rfl, ?_⟩
    simpa using (pot_bdd D hp ht (∅:Finset ι)).1
  | succ n ih =>
    have hl : ladder D δ n ≤ ladder D δ (n+1) := by rw [ladder]; omega
    rcases ih with ⟨H, hn, hh⟩ | ⟨H,J,hn,hj,hv⟩
    · have hu : ∀ S, 0 ≤ restrictE H e S :=
        fun S => sum_nonneg fun R _ => hp R
      obtain ⟨J,hj,hv⟩ := small_set D hu (by rw [totals]; exact ht) (hd H.card)
      by_cases c : partCost D (restrictE H e) J ≤ ε
      · exact Or.inr ⟨H,J,hn.trans hl,c,hv⟩
      left
      refine ⟨H ∪ J, ?_, ?_⟩
      · have b : J.card ≤ ⌈(D:ℝ) / δ H.card⌉₊ := by
          exact_mod_cast ((le_div_iff₀ (hd H.card)).mpr hj).trans (Nat.le_ceil _)
        have a : J.card ≤ stride D δ (ladder D δ n) :=
          b.trans (Finset.le_sup (f := fun m => ⌈(D:ℝ) / δ m⌉₊)
            (mem_range.mpr (Nat.lt_succ_of_le hn)))
        rw [ladder]
        exact (card_union_le H J).trans (Nat.add_le_add hn a)
      · rw [Nat.cast_succ, add_mul, one_mul]
        exact (add_le_add hh (le_of_not_ge c)).trans (pot_inc D hp H J)
    · exact Or.inr ⟨H,J,hn.trans hl,hj,hv⟩

def obs (f : Ω → (ι → A) → ℝ) (H : Finset ι) (y : Ω × (ι → A)) :=
  en (fixAt H (f y.1) y.2)

lemma average_obs (f : Ω → (ι → A) → ℝ) (H : Finset ι) :
    (fun S => 𝔼 y, obs f H y S) = restrictE H (fun R => 𝔼 o, en (f o) R) := by
  funext S
  rw [UFans.eprod]
  simp only [obs, fix_en, restrictE, expect_sum_comm]

lemma energies {f : (ι → A) → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ∑ R, en f R ≤ 1 := by
  unfold en
  rw [UFans.parseval]
  exact expect_le univ_nonempty fun x _ => pow_le_one₀ (hf x).1 (hf x).2

end
end UFreeze

open scoped BigOperators
open UFreeze Finset

theorem ulam_deterministic_exposure (D L : ℕ) (B : ℕ → ℝ) (hb : ∀ n, 0 ≤ B n)
    {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∀ {ι A Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
      [Fintype Ω] [Nonempty Ω] (f : Ω → (ι → A) → ℝ), (∀ o x, 0 ≤ f o x ∧ f o x ≤ 1) →
      ∃ H : Finset ι, H.card ≤ m ∧
        ∀ {X : Type} [Fintype X] [Nonempty X] (w : X → Ω × (ι → A) → ℝ),
          (∀ x y, 0 ≤ w x y) → (∀ y, (𝔼 x, w x y) ≤ 1) →
          (𝔼 x, 𝔼 y, max (w x y - B H.card) 0) ≤ ε →
          ∀ U : X → Finset ι, (∀ x, (U x).card ≤ L) →
          (𝔼 x, 𝔼 y, w x y * UFreeze.partCost D (UFreeze.obs f H y) (U x)) ≤ 3 * ε := by
  let δ (n : ℕ) := ε / (1 + B n * L)
  have dp (n : ℕ) : 0 < 1 + B n * L := by have := hb n; positivity
  have hd (n : ℕ) : 0 < δ n := div_pos he (dp n)
  have hδ (n : ℕ) : B n * (L * δ n) ≤ ε := by
    have eq : (1 + B n * L)*δ n = ε := mul_div_cancel₀ _ (dp n).ne'
    linarith only [eq,hd n]
  obtain ⟨n,hn⟩ := exists_nat_gt (((D:ℝ)+1) / ε)
  refine ⟨UFreeze.ladder D δ n, ?_⟩
  intro ι A Ω _ _ _ _ _ _ f hf
  let e := fun R => 𝔼 o, UPulse.en (f o) R
  have hp : ∀ R, 0 ≤ e R :=
    fun _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _
  have ht : ∑ R, e R ≤ 1 := by
    unfold e
    rw [← expect_sum_comm]
    exact expect_le univ_nonempty fun o _ => UFreeze.energies (hf o)
  rcases UFreeze.pick D e hp ht δ hd ε n with ⟨H,_,hh⟩ | ⟨H,J,hm,hj,hv⟩
  · exact False.elim (not_le_of_gt ((div_lt_iff₀ he).mp hn)
      (hh.trans (UFreeze.pot_bdd D hp ht H).2))
  refine ⟨H,hm,?_⟩
  intro X _ _ w hw hw' hz U hx
  refine UFreeze.combine D L J (UFreeze.obs f H) ?_ ?_ (hb H.card) (hd H.card) (hδ H.card)
    ?_ ?_ w hw hw' hz U hx
  · intro y S
    exact expect_nonneg fun _ _ => sq_nonneg _
  · intro y
    exact UFreeze.energies fun x => hf y.1 _
  · rw [UFreeze.average_obs]
    exact hj
  · rw [UFreeze.average_obs]
    exact hv
