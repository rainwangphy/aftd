import AFTD.Prelude
import AFTD.Kb.Tcs.MultislopeSampleMixture
import AFTD.Kb.Tcs.MultislopeTimedFlow
import AFTD.Kb.Tcs.MultislopeTimedBill
import AFTD.Kb.Tcs.MultislopeDeadlineTransfer
import AFTD.Kb.Tcs.MultislopeMenu
import AFTD.Kb.Tcs.MultislopeHorizonObstruction
import AFTD.Kb.Tcs.MultislopeScheduleCost
import AFTD.Kb.Tcs.MultislopeOfflineCost

/-!
# multislope_timed_of_no_obstruction

Topic: online_algorithms   Node: 4de51e88f4cd

Provenance: helper lemma. Helper for randomized_multislope_ski_level_flow_iff (OP-3626), arXiv:2612.13287 §7. The level game with measure-valued flows is in https://research.luminaryoddities.org/LO-2026-0497/v/1. The finite logarithmic test builds on AFTD’s OP-3377 technique note.

Suppose m≥1 and R>1. If no menu with m upgrades has a finite strict horizon obstruction at R, then for every list d increasing strictly from zero through m and every δ>0, there is a finite timed flow with additive allowance δ at R.
-/

namespace SkiTransfer

open SkiDeadline Finset

def Covers (m : ℕ) (d l : ℕ → ℝ) (x T : ℝ) : Prop :=
  0 < T ∧ ∀ i, i < m →
    (if d (i+1) ≤ x then 2 * d m else max 0 (x - d i)) ≤ (l i - l (i+1)) * T

lemma price_le {m : ℕ} {d : ℕ → ℝ} (hi : ∀ i j, i < j → j ≤ m → d i < d j)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) : d i ≤ d j :=
  hij.eq_or_lt.elim (fun e => (congrArg d e).le) (fun lt => (hi i j lt hj).le)

lemma separated_clock {m : ℕ} {d : ℕ → ℝ} (hd : d 0 = 0)
    (hi : ∀ i j, i < j → j ≤ m → d i < d j) {ε : ℝ} (he : 0 < ε) :
    ∃ (l : ℕ → ℝ), multislope_menu m d l ∧ ∀ x : ℝ, 0 ≤ x → x ≤ d m →
      ∃ T, Covers m d l x T ∧ multislope_offline_cost m d l T ≤ x + ε := by
  have dm : 0 ≤ d m := hd ▸ price_le hi (Nat.zero_le m) le_rfl
  let r := min (1 / 2 : ℝ) (ε / (4 * d m + 1))
  have hr : 0 < r := by unfold r; positivity
  have hsmall : r ≤ 1 / 2 := min_le_left _ _
  have h₁ : r < 1 := by linarith
  have hδ : r * (4 * d m + 1) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let l (i : ℕ) := r ^ i
  have lp (i) : 0 < l i := pow_pos hr _
  have ls (i) : l (i+1) = l i * r := pow_succ _ _
  refine ⟨l, ⟨hd, pow_zero _, (lp _).le,
    fun i j hij hj => ⟨hi i j hij hj, pow_lt_pow_right_of_lt_one₀ hr h₁ hij⟩⟩, ?_⟩
  intro x hx hx'
  let S := (range (m+1)).filter (fun i => d i ≤ x)
  have hs : S.Nonempty := ⟨0, mem_filter.mpr ⟨by simp, hd ▸ hx⟩⟩
  let k := S.max' hs
  obtain ⟨hk, hdx⟩ := mem_filter.mp (show k ∈ S from max'_mem _ _)
  have hk' : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
  have dk : 0 ≤ d k := hd ▸ price_le hi (Nat.zero_le k) hk'
  let T := (x - d k + ε) / l k
  have hT : 0 < T := div_pos (by linarith) (lp _)
  have eq : l k * T = x - d k + ε := mul_div_cancel₀ _ (lp _).ne'
  refine ⟨T, ⟨hT, ?_⟩, ?_⟩
  · intro i hmi
    have hf : l i / 2 ≤ l i - l (i+1) := by
      rw [ls]
      linarith only [mul_le_mul_of_nonneg_left hsmall (lp i).le]
    have hlo := mul_le_mul_of_nonneg_right hf hT.le
    have hnon := mul_nonneg (show 0 ≤ l i / 2 by have := lp i; positivity) hT.le
    split_ifs with h
    · have hik : i+1 ≤ k := le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩)
      have hk₁ : l k ≤ l i * r := by
        rw [← ls]
        exact pow_le_pow_of_le_one hr.le h₁.le hik
      have h₁' := mul_le_mul_of_nonneg_right hk₁ hT.le
      apply le_of_mul_le_mul_left _ hr
      linarith only [hδ, hr, eq, hdx, h₁', mul_le_mul_of_nonneg_left hlo hr.le]
    · refine max_le (hnon.trans hlo) ?_
      have hki : k ≤ i := by
        by_contra! gt
        exact h ((price_le hi gt hk').trans hdx)
      rcases hki.eq_or_lt with rfl | lt
      · rw [ls, sub_mul, mul_right_comm (l k), eq]
        linarith only [mul_le_mul_of_nonneg_left (show x - d k ≤ d m by linarith) hr.le,
          mul_le_mul_of_nonneg_right hsmall he.le, hδ, hr, mul_nonneg hr.le dm]
      exact le_trans (sub_nonpos.mpr (le_of_not_ge
        (fun hi' => (not_le.mpr lt) (le_max' S i (mem_filter.mpr
          ⟨mem_range.mpr (by omega), hi'⟩))))) (hnon.trans hlo)
  refine le_trans (inf'_le (fun i => d i + l i * T) hk) ?_
  linarith only [eq]

lemma entry_bound {m i : ℕ} {t : ℕ → ℝ} (T S : ℝ) :
    min T (entry m i t S) ≤ entry m i t T := by
  apply le_min'
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · exact min_le_left _ _
  exact (min_le_right _ _).trans (min'_le _ _ (mem_insert_of_mem hz))

lemma entry_nonneg {m i : ℕ} {t : ℕ → ℝ} {T : ℝ} (ht : 0 ≤ T) :
    0 ≤ entry m i t T := by
  rw [← entry_zero m i t]
  exact entry_mono ht

lemma row {m i : ℕ} {d l : ℕ → ℝ} (hm : multislope_menu m d l) (hi : i < m)
    (t : ℕ → ℝ) :
    ∃ (j : ℕ) (u : ℝ), i < j ∧ j ≤ m ∧ 0 ≤ u ∧ u ≤ d (i+1) - d i ∧
      ∀ x T, Covers m d l x T →
      min u (max 0 (x - d i)) + (if d i + u ≤ x then d j else 0) ≤
        (l i - l (i+1)) * entry m i t T + paid d t T j := by
  let c := l i - l (i+1)
  let D := d (i+1) - d i
  have cp : 0 < c := sub_pos.mpr (hm.2.2.2 i (i+1) (Nat.lt_succ_self _) hi).2
  have dp : 0 < D := sub_pos.mpr (hm.2.2.2 i (i+1) (Nat.lt_succ_self _) hi).1
  have hinc := fun a b ha hb => (hm.2.2.2 a b ha hb).1
  have di : 0 ≤ d i := hm.1 ▸ price_le hinc (Nat.zero_le i) hi.le
  have Dm : D ≤ d m := (sub_le_self _ di).trans (price_le hinc hi le_rfl)
  have dm : 0 < d m := dp.trans_le Dm
  let B := 2 * d m / c
  have bp : 0 < B := div_pos (by positivity) cp
  have be : c * B = 2 * d m := mul_div_cancel₀ _ cp.ne'
  let a := entry m i t B
  have ap : 0 ≤ a := entry_nonneg bp.le
  have ab : a ≤ B := entry_le _ _ _ _
  let u := min D (c * a)
  have up : 0 ≤ u := le_min dp.le (mul_nonneg cp.le ap)
  have uD : u ≤ D := min_le_left _ _
  have ua : u ≤ c * a := min_le_right _ _
  have rent (x T : ℝ) (h : Covers m d l x T) :
      min u (max 0 (x - d i)) ≤ c * entry m i t T := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (entry_bound T B) cp.le)
    rw [mul_min_of_nonneg _ _ cp.le]
    refine le_min ?_ ((min_le_left _ _).trans ua)
    have hg := h.2 i hi
    split_ifs at hg
    · exact (min_le_left _ _).trans (uD.trans (Dm.trans (by unfold c; linarith)))
    exact (min_le_right _ _).trans hg
  have bought (x T : ℝ) (h : Covers m d l x T) (hx : d i + u ≤ x) : a ≤ T := by
    have hg := h.2 i hi
    split_ifs at hg with hx'
    · exact ab.trans (le_of_mul_le_mul_left (be.trans_le hg) cp)
    have eq : u = c * a := min_eq_right (by
      by_contra! hn
      have hu : u = D := min_eq_left hn.le
      rw [hu] at hx
      unfold D at hx
      linarith)
    apply le_of_mul_le_mul_left _ cp
    rw [← eq]
    exact (show u ≤ x - d i by linarith).trans ((le_max_right _ _).trans hg)
  have mem : a ∈ insert B (((Icc (i+1) m).filter (fun j => 0 ≤ t j)).image t) :=
    min'_mem _ _
  rcases mem_insert.mp mem with miss | hit
  · refine ⟨m, u, hi, le_rfl, up, uD, fun x T h => ?_⟩
    have pp : 0 ≤ paid d t T m := by unfold paid; split <;> positivity
    split_ifs with hx
    · have hT := bought x T h hx
      have hh := mul_le_mul_of_nonneg_left (entry_mono (show B ≤ T from miss ▸ hT)
        (n := m) (i := i) (t := t)) cp.le
      change c * a ≤ c * entry m i t T at hh
      rw [miss, be] at hh
      change _ ≤ c * entry m i t T + _
      linarith only [hh, pp, (min_le_left u (max 0 (x - d i))).trans (uD.trans Dm)]
    exact add_le_add (rent _ _ h) pp
  obtain ⟨j, hj, eq⟩ := mem_image.mp hit
  obtain ⟨hj, ht⟩ := mem_filter.mp hj
  obtain ⟨hij, hjm⟩ := mem_Icc.mp hj
  refine ⟨j, u, hij, hjm, up, uD, fun x T h => add_le_add (rent _ _ h) ?_⟩
  unfold paid
  split_ifs with hx hp
  · exact le_rfl
  · exact False.elim (hp ⟨ht, eq.trans_le (bought _ _ h hx)⟩)
  · exact (di.trans (hinc i j hij hjm).le)
  · exact le_rfl

end SkiTransfer

namespace SkiTransfer
open Finset SkiDeadline

def Live (s : ℕ → ℕ) (i : ℕ) := ∃ k : ℕ, s^[k] 0 = i

lemma Live.step {s : ℕ → ℕ} {i : ℕ} (h : Live s i) : Live s (s i) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k+1, Function.iterate_succ_apply' s k 0⟩

lemma unique_step {s : ℕ → ℕ} (hs : ∀ i, i < s i) {i j : ℕ}
    (hi : Live s i) (hj : Live s j) (he : s i = s j) : i = j := by
  have h : StrictMono (fun k : ℕ => s^[k] 0) := by
    apply strictMono_nat_of_lt_succ
    intro k
    rw [Function.iterate_succ_apply']
    exact hs _
  obtain ⟨k, rfl⟩ := hi
  obtain ⟨n, rfl⟩ := hj
  have e : k+1 = n+1 := h.injective (by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', he])
  rw [Nat.succ.inj e]

open scoped Classical in
noncomputable def arc (s : ℕ → ℕ) (i j : ℕ) : ℝ :=
  if Live s i ∧ s i = j then 1 else 0

lemma arc_balance {s : ℕ → ℕ} {m i : ℕ} (hs : ∀ k, k < s k)
    (hb : ∀ k, k < m → s k ≤ m) (hi : i < m) :
    (∑ j ∈ Ioc i m, arc s i j) =
      (if i = 0 then 1 else ∑ k ∈ range i, arc s k i) := by
  classical
  rw [sum_eq_single_of_mem (s i) (mem_Ioc.mpr ⟨hs i, hb i hi⟩)
    (fun j _ ne => by simp [arc, Ne.symm ne])]
  by_cases init : i = 0
  · subst i
    have : Live s 0 := ⟨0, rfl⟩
    simp [arc, this]
  rw [if_neg init]
  by_cases h : Live s i
  · have prev : ∃ k, Live s k ∧ s k = i := by
      obtain ⟨n, hn⟩ := h
      cases n with
      | zero => exact False.elim (init hn.symm)
      | succ n => exact ⟨_, ⟨n, rfl⟩, (Function.iterate_succ_apply' s n 0).symm.trans hn⟩
    obtain ⟨k, hk, eq⟩ := prev
    rw [sum_eq_single_of_mem k (mem_range.mpr ((hs k).trans_eq eq))]
    · simp [arc, h, hk, eq]
    intro j _ hj
    exact if_neg (fun hc : Live s j ∧ s j = i =>
      hj (unique_step hs hc.1 hk (hc.2.trans eq.symm)))
  rw [show arc s i (s i) = 0 from if_neg fun hc => h hc.1]
  exact (sum_eq_zero fun k _ => if_neg fun hc : Live s k ∧ s k = i =>
    h (hc.2 ▸ hc.1.step)).symm

lemma on_path {m : ℕ} {d l : ℕ → ℝ} (hm : multislope_menu m d l)
    (t : ℕ → ℝ) :
    ∃ (w : ℕ → ℕ → ℝ) (u : ℕ → ℝ),
      (∀ i j, i < j → j ≤ m → 0 ≤ w i j ∧ 0 ≤ u i ∧ u i ≤ d (i+1) - d i) ∧
      (∀ i, i < m → (∑ j ∈ Ioc i m, w i j) =
        (if i = 0 then 1 else ∑ k ∈ range i, w k i)) ∧
      ∀ x T, Covers m d l x T →
        (∑ i ∈ range m, ∑ j ∈ Ioc i m,
          w i j * (min (u i) (max 0 (x - d i)) + if d i + u i ≤ x then d j else 0)) ≤
            multislope_schedule_cost m d l t T := by
  classical
  choose! f u h using fun i (hi : i < m) => row hm hi t
  let s (i : ℕ) := if i < m then f i else i+1
  have se (i) (hi : i < m) : s i = f i := if_pos hi
  have hs (i) : i < s i := by
    unfold s
    split
    · next hi => exact (h i hi).1
    exact Nat.lt_succ_self _
  have hb (i) (hi : i < m) : s i ≤ m := by rw [se _ hi]; exact (h i hi).2.1
  refine ⟨arc s, u, ?_, fun _ hi => arc_balance hs hb hi, ?_⟩
  · intro i j hij hj
    have hi := hij.trans_le hj
    exact ⟨by unfold arc; split <;> norm_num, (h i hi).2.2.1, (h i hi).2.2.2.1⟩
  intro x T hT
  let P := paid d t T
  let L i := (l i - l (i+1)) * entry m i t T
  let I := (range m).filter (Live s)
  have ip : ∀ i ∈ I, i < m := fun i hi => mem_range.mp (mem_filter.mp hi).1
  have pp (j) (hj : j ∈ Icc 1 m) : 0 ≤ P j := by
    unfold P paid
    split
    · exact (price_pos hm hj).le
    exact le_rfl
  have lp (i) (hi : i ∈ range m) : 0 ≤ L i :=
    mul_nonneg (sub_nonneg.mpr (hm.2.2.2 i (i+1) (Nat.lt_succ_self _)
      (mem_range.mp hi)).2.le) (entry_nonneg hT.1.le)
  have bound : (∑ i ∈ I, P (s i)) ≤ ∑ j ∈ Icc 1 m, P j := by
    have sub : I.image s ⊆ Icc 1 m := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      exact mem_Icc.mpr ⟨(Nat.zero_le i).trans_lt (hs i), hb i (ip i hi)⟩
    have inj : Set.InjOn s I := fun _ hi _ hj =>
      unique_step hs (mem_filter.mp hi).2 (mem_filter.mp hj).2
    rw [← sum_image inj]
    exact sum_le_sum_of_subset_of_nonneg sub (fun _ h₁ _ => pp _ h₁)
  refine le_trans (b := (∑ i ∈ range m, L i) + ∑ i ∈ I, P (s i)) ?_ ?_
  · unfold I
    rw [sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    rw [sum_eq_single_of_mem (s i) (mem_Ioc.mpr ⟨hs i, hb i hi'⟩)
      (fun j _ ne => by simp [arc, Ne.symm ne])]
    by_cases live : Live s i
    · simp only [arc, live, and_self, if_true, one_mul, se i hi']
      exact (h i hi').2.2.2.2 _ _ hT
    simp only [arc, live, false_and, if_false, zero_mul, add_zero]
    exact lp i hi
  change _ ≤ (∑ j ∈ Icc 1 m, P j) + l m * T + ∑ i ∈ range m, L i
  linarith only [bound, mul_nonneg hm.2.2.1 hT.1.le]

end SkiTransfer

namespace SkiTransfer
open Finset

lemma upper_mesh {B ε : ℝ} (hb : 0 ≤ B) (he : 0 < ε) :
    ∃ (N : ℕ) (y : Fin N → ℝ), (∀ i, 0 ≤ y i ∧ y i ≤ B) ∧
      ∀ x, 0 ≤ x → x ≤ B → ∃ i, x ≤ y i ∧ y i ≤ x + ε := by
  let N := ⌈B/ε⌉₊ + 1
  refine ⟨N, fun i => min B (i.val * ε), fun i => ⟨by positivity, min_le_left _ _⟩, ?_⟩
  intro x hx hx'
  have h : ⌈x/ε⌉₊ ≤ ⌈B/ε⌉₊ := Nat.ceil_mono (div_le_div_of_nonneg_right hx' he.le)
  refine ⟨⟨_, Nat.lt_succ_of_le h⟩, le_min hx' ((div_le_iff₀ he).mp (Nat.le_ceil (x/ε))), ?_⟩
  apply (min_le_right _ _).trans
  have b := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg hx he.le)).le he.le
  rwa [add_mul, div_mul_cancel₀ _ he.ne', one_mul] at b

lemma combine {m K : ℕ} {d : ℕ → ℝ} (hd : d 0 = 0)
    (hi : ∀ i j, i < j → j ≤ m → d i < d j)
    (p : Fin K → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (w : Fin K → ℕ → ℕ → ℝ) (u : Fin K → ℕ → ℝ)
    (hw : ∀ a i j, i < j → j ≤ m →
      0 ≤ w a i j ∧ 0 ≤ u a i ∧ u a i ≤ d (i+1) - d i)
    (hflow : ∀ a i, i < m → (∑ j ∈ Ioc i m, w a i j) =
      (if i = 0 then 1 else ∑ k ∈ range i, w a k i))
    {R δ : ℝ}
    (budget : ∀ x : ℝ, 0 ≤ x → x ≤ d m → ∃ y, x ≤ y ∧
      (∑ a, p a * (∑ i ∈ range m, ∑ j ∈ Ioc i m,
        w a i j * (min (u a i) (max 0 (y - d i)) +
          if d i + u a i ≤ y then d j else 0))) ≤ R * x + δ) :
    multislope_timed_flow m d R δ := by
  refine ⟨K, fun i j a => p a * w a i j, fun i _ a => u a i, ?_, ?_, ?_⟩
  · intro i j hij hj a
    exact ⟨mul_nonneg (hp a) (hw a i j hij hj).1, (hw a i j hij hj).2⟩
  · intro i hi'
    rw [sum_comm]
    simp only [← mul_sum, hflow _ i hi']
    split_ifs with h
    · simpa using hs
    simp_rw [mul_sum]
    exact sum_comm
  intro x hx hx'
  obtain ⟨y, hxy, hcost⟩ := budget x hx hx'
  refine le_trans ?_ hcost
  unfold multislope_timed_bill
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm (s := univ) (t := range m)]
  apply sum_le_sum
  intro i hi'
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro j hj
  obtain ⟨hij, hjm⟩ := mem_Ioc.mp hj
  have dp : 0 ≤ d j := hd ▸ price_le hi (Nat.zero_le _) hjm
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hp a) (hw a i j hij hjm).1)
  refine add_le_add (min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_right hxy _))) ?_
  split_ifs <;> first | exact le_rfl | exact dp | linarith

end SkiTransfer

theorem multislope_timed_of_no_obstruction (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : d 0 = 0)
    (hi : ∀ i j, i < j → j ≤ m → d i < d j) (R : ℝ) (hR : 1 < R)
    (h : ∀ b l : ℕ → ℝ, multislope_menu m b l → ¬ multislope_horizon_obstruction m b l R)
    (δ : ℝ) (hδ : 0 < δ) : multislope_timed_flow m d R δ := by
  open SkiTransfer Finset in
    have rp : 0 < R := by linarith
    let ε := δ / (2 * R + 1)
    have ep : 0 < ε := by unfold ε; positivity
    have eq : ε * (2 * R + 1) = δ := div_mul_cancel₀ _ (by positivity)
    obtain ⟨l, hl, hc⟩ := separated_clock hd hi ep
    have dm : 0 < d m := hd ▸ hi 0 m hm le_rfl
    obtain ⟨N, y, hy, mesh⟩ := upper_mesh dm.le ep
    choose T ht hv using fun i => hc (y i) (hy i).1 (hy i).2
    obtain ⟨K, p, t, hp, hs, bound⟩ :=
      multislope_sample_mixture (h d l hl) ep T (fun i => (ht i).1)
    choose w u hw hflow cost using fun a => on_path hl (t a)
    apply combine hd hi p hp hs w u hw hflow
    intro x hx hx'
    obtain ⟨i, lo, up⟩ := mesh x hx hx'
    refine ⟨y i, lo, le_trans (sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (cost a _ _ (ht i)) (hp a)) ((bound i).trans ?_)⟩
    linarith only [eq, mul_le_mul_of_nonneg_left (hv i) rp.le,
      mul_le_mul_of_nonneg_left up rp.le]
