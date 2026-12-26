import AFTD.Prelude
import AFTD.Kb.Tcs.MultislopeOfflineCost
import AFTD.Kb.Tcs.MultislopeScheduleCost
import AFTD.Kb.Tcs.MultislopeMenu
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# multislope_log_grid_schedule

Topic: online_algorithms   Node: 24ec114dabca

Provenance: helper lemma. Helper for randomized_multislope_ski_rental_cubic_gap (OP-3625), arXiv:2612.13287 §7. The rate was also obtained in Theorem 1.4 of https://research.luminaryoddities.org/LO-2026-0497/v/1 (doi:10.5281/zenodo.25029969). This proof follows the AFTD OP-3377 technique note of 2026-12-14 and its randomized extension.

For any multislope menu with n≥1 upgrades, at most n+1 fixed real log levels D suffice for the following bound. Let f be a strictly increasing grid indexed by the integers whose consecutive half-open intervals cover ℝ, and p nonnegative with p(k+1)≥p(k)+exp(f(k+1)). A single schedule then works for all T>0. If x=log OPT(T) lies in [f(k),f(k+1)), the cost is at most p(k)+max(OPT(T),exp(d)) for some d≤f(k+1) with d in D or d≤x.
-/

namespace SkiClock
open Finset

variable {n : ℕ} {b l : ℕ → ℝ}

lemma rate (hm : multislope_menu n b l) {i : ℕ} (hi : i ≤ n) : 0 ≤ l i := by
  rcases hi.eq_or_lt with h | h
  · exact h.symm ▸ hm.2.2.1
  · exact hm.2.2.1.trans (hm.2.2.2 _ _ h le_rfl).2.le

lemma price (hm : multislope_menu n b l) {i : ℕ} (hi : i ≤ n) : 0 ≤ b i := by
  rcases (Nat.zero_le i).eq_or_lt with h | h
  · rw [← h, hm.1]
  · exact hm.1.symm.le.trans (hm.2.2.2 _ _ h hi).1.le

lemma attain (n : ℕ) (b l : ℕ → ℝ) (T : ℝ) :
    ∃ i, i ≤ n ∧ multislope_offline_cost n b l T = b i + l i * T := by
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_inf' (s := range (n+1)) (by simp)
    (fun i => b i + l i * T)
  exact ⟨i, Nat.le_of_lt_succ (mem_range.mp hi), h⟩

lemma off_le {i : ℕ} (hi : i ≤ n) (b l : ℕ → ℝ) (T : ℝ) :
    multislope_offline_cost n b l T ≤ b i + l i * T :=
  inf'_le _ (mem_range.mpr (Nat.lt_succ_of_le hi))

lemma off_pos (hm : multislope_menu n b l) {T : ℝ} (hT : 0 < T) :
    0 < multislope_offline_cost n b l T := by
  obtain ⟨i, hi, he⟩ := attain n b l T
  rw [he]
  rcases (Nat.zero_le i).eq_or_lt with h | h
  · simpa [← h, hm.1, hm.2.1] using hT
  · exact add_pos_of_pos_of_nonneg
      (hm.1.symm.trans_lt (hm.2.2.2 _ _ h hi).1) (mul_nonneg (rate hm hi) hT.le)

lemma off_cont (n : ℕ) (b l : ℕ → ℝ) :
    Continuous (multislope_offline_cost n b l) :=
  Continuous.finset_inf'_apply (s := range (n+1)) (f := fun i (T : ℝ) => b i + l i * T)
    (by simp) (fun _ _ => by fun_prop)

lemma off_mono (hm : multislope_menu n b l) : Monotone (multislope_offline_cost n b l) := by
  intro S T h
  obtain ⟨i, hi, he⟩ := attain n b l T
  rw [he]
  exact (off_le hi b l S).trans (by gcongr; exact rate hm hi)

-- Record the largest cost on line i at which an earlier option undercuts it.
noncomputable def entry (b l : ℕ → ℝ) (i : ℕ) : ℝ :=
  sSup (insert (b i) {v | ∃ (T : ℝ) (j : ℕ), v = b i + l i * T ∧
    j < i ∧ b j + l j * T < b i + l i * T})

lemma cover (hm : multislope_menu n b l) {y : ℝ} (hy : 0 < y) :
    ∃ i, i ≤ n ∧ b i ≤ y ∧ entry b l i ≤ y ∧
      ∀ T, 0 ≤ T → multislope_offline_cost n b l T ≤ y →
        b i + l i * T ≤ max (multislope_offline_cost n b l T) (entry b l i) := by
  by_cases hf : l n = 0 ∧ b n ≤ y
  · have he : entry b l n = b n := by
      have h : insert (b n) {v | ∃ (T : ℝ) (j : ℕ), v = b n + l n * T ∧
          j < n ∧ b j + l j * T < b n + l n * T} = ({b n} : Set ℝ) := by
        ext v
        simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, hf.1, zero_mul, add_zero,
          Set.mem_singleton_iff]
        exact or_iff_left_of_imp (fun ⟨_, _, e, _⟩ => e)
      rw [entry, h, csSup_singleton]
    refine ⟨n, le_rfl, hf.2, he.trans_le hf.2, ?_⟩
    intro T _ _
    rw [hf.1, zero_mul, add_zero, he]
    exact le_max_right _ _
  let q := fun i => (y - b i) / l i
  obtain ⟨i, hi, hq⟩ := exists_max_image (range (n+1)) q (by simp)
  have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have hp : 0 < q i := hy.trans_le (by
    simpa [q, hm.1, hm.2.1] using hq 0 (by simp))
  have hnz : 0 < l i := (rate hm hi').lt_of_ne (fun h => by simp [q, ← h] at hp)
  have he : b i + l i * q i = y := by
    dsimp [q]
    field_simp
    ring
  have hu : ∀ j, j ≤ n → l j = 0 → y < b j := by
    intro j hj h
    rcases hj.eq_or_lt with h' | h'
    · subst j
      exact lt_of_not_ge (fun hny => hf ⟨h, hny⟩)
    · exact ((hm.2.2.1.trans_lt (hm.2.2.2 _ _ h' le_rfl).2).ne' h).elim
  have ha : ∀ j, j ≤ n → y ≤ b j + l j * q i := by
    intro j hj
    rcases (rate hm hj).eq_or_lt with h | h
    · rw [← h, zero_mul, add_zero]
      exact (hu _ hj h.symm).le
    · have h' := (div_le_iff₀ h).mp (hq j (mem_range.mpr (Nat.lt_succ_of_le hj)))
      linarith
  have hb : b i ≤ y := by nlinarith [mul_pos hnz hp]
  let B := insert (b i) {v | ∃ (T : ℝ) (j : ℕ), v = b i + l i * T ∧
    j < i ∧ b j + l j * T < b i + l i * T}
  have hB : y ∈ upperBounds B := by
    rintro _ (rfl | ⟨T, j, rfl, hji, hl⟩)
    · exact hb
    have hle : T ≤ q i := by
      by_contra! ht
      have hrate := (hm.2.2.2 j i hji hi').2
      linarith [ha j (hji.le.trans hi'), mul_pos (sub_pos.mpr hrate) (sub_pos.mpr ht)]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hle hnz.le) _).trans_eq he
  refine ⟨i, hi', hb, csSup_le (Set.insert_nonempty _ _) hB, ?_⟩
  intro T _ hT
  obtain ⟨j, hj, hjt⟩ := attain n b l T
  rw [hjt] at hT ⊢
  by_cases hc : b j + l j * T < b i + l i * T
  · have hjpos : 0 < l j := (rate hm hj).lt_of_ne (fun h => by
      rw [← h, zero_mul, add_zero] at hT
      exact (hu _ hj h.symm).not_ge hT)
    have ht : T ≤ q i := le_trans ((le_div_iff₀ hjpos).mpr (by linarith))
      (hq j (mem_range.mpr (Nat.lt_succ_of_le hj)))
    have hji : j < i := by
      by_contra! hij
      rcases hij.eq_or_lt with e | h
      · subst j
        exact hc.false
      · have hrate := (hm.2.2.2 i j h hj).2
        linarith [ha j hj, mul_nonneg (sub_nonneg.mpr hrate.le) (sub_nonneg.mpr ht)]
    exact le_max_of_le_right (le_csSup (show BddAbove B from ⟨y, hB⟩)
      (Or.inr ⟨T, j, rfl, hji, hc⟩))
  · exact le_max_of_le_left (le_of_not_gt hc)


lemma cut (hm : multislope_menu n b l) (x : ℝ) :
    ∃ t : ℝ, ∀ T, 0 ≤ T →
      ((0 ≤ t ∧ t ≤ T) ↔ x ≤ multislope_offline_cost n b l T) := by
  let U := {T : ℝ | 0 ≤ T ∧ x ≤ multislope_offline_cost n b l T}
  by_cases hu : U.Nonempty
  · have hc : IsClosed U := isClosed_Ici.inter
      (isClosed_le continuous_const (off_cont n b l))
    have hb : BddBelow U := ⟨0, fun _ h => h.1⟩
    have hs : sInf U ∈ U := hc.csInf_mem hu hb
    refine ⟨sInf U, fun T hT => ⟨fun h => hs.2.trans (off_mono hm h.2),
      fun h => ⟨hs.1, csInf_le hb ⟨hT, h⟩⟩⟩⟩
  · exact ⟨-1, fun T hT => iff_of_false (by norm_num)
      (fun h => hu ⟨T, hT, h⟩)⟩

-- The first activation threshold for a target charges its price only once.
lemma times (hm : multislope_menu n b l) {Y : ℤ → ℝ} (hp : ∀ k, 0 < Y k)
    (hy : StrictMono Y) (j : ℤ → ℕ) :
    ∃ t : ℕ → ℝ,
      (∀ k T, 0 ≤ T → Y k ≤ multislope_offline_cost n b l T →
        0 ≤ t (j k) ∧ t (j k) ≤ T) ∧
      (∀ i T, 0 ≤ T → (0 ≤ t i ∧ t i ≤ T) → ∀ k,
        multislope_offline_cost n b l T < Y k → ∃ h < k, j h = i) := by
  classical
  let A := fun i => {v : ℝ | ∃ k, v = Y k ∧ j k = i}
  choose u hu using cut hm
  let t := fun i => if (A i).Nonempty then u (sInf (A i)) else -1
  refine ⟨t, ?_, ?_⟩
  · intro k T hT hk
    have hn : (A (j k)).Nonempty := ⟨Y k, k, rfl, rfl⟩
    dsimp [t]
    rw [if_pos hn, hu _ T hT]
    have hb : BddBelow (A (j k)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨h, rfl, _⟩
      exact (hp h).le
    exact (csInf_le hb (show Y k ∈ A (j k) from ⟨k, rfl, rfl⟩)).trans hk
  · intro i T hT hi k hk
    by_cases hn : (A i).Nonempty
    · dsimp [t] at hi
      rw [if_pos hn, hu _ T hT] at hi
      obtain ⟨_, ⟨h, rfl, hh⟩, he⟩ := exists_lt_of_csInf_lt hn (hi.trans_lt hk)
      exact ⟨h, hy.lt_iff_lt.mp he, hh⟩
    · norm_num [t, hn] at hi

lemma split_time (hm : multislope_menu n b l) {T y : ℝ} (hT : 0 ≤ T) (hy : 0 < y) :
    ∃ S, 0 ≤ S ∧ S ≤ T ∧ multislope_offline_cost n b l S ≤ y ∧
      (S = T ∨ y ≤ multislope_offline_cost n b l S) := by
  rcases le_total (multislope_offline_cost n b l T) y with h | h
  · exact ⟨T, hT, le_rfl, h, Or.inl rfl⟩
  have h0 : multislope_offline_cost n b l 0 ≤ y :=
    (off_le (Nat.zero_le n) b l 0).trans (by simpa [hm.1] using hy.le)
  obtain ⟨S, ⟨hS, hST⟩, hs⟩ := intermediate_value_Icc hT
    (off_cont n b l).continuousOn (show y ∈ Set.Icc _ _ from ⟨h0, h⟩)
  exact ⟨S, hS, hST, hs.le, Or.inr hs.ge⟩


noncomputable def untilTime (n : ℕ) (t : ℕ → ℝ) (i : ℕ) (T : ℝ) : ℝ :=
  (insert T (((Icc (i+1) n).filter (fun j => 0 ≤ t j)).image t)).min'
    (insert_nonempty _ _)

noncomputable def rent (n : ℕ) (l t : ℕ → ℝ) (T : ℝ) : ℝ :=
  l n * T + ∑ i ∈ range n, (l i - l (i+1)) * untilTime n t i T

lemma until_le (n : ℕ) (t : ℕ → ℝ) (i : ℕ) (T : ℝ) :
    untilTime n t i T ≤ T := min'_le _ _ (mem_insert_self _ _)

lemma until_nonneg (n : ℕ) (t : ℕ → ℝ) (i : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ untilTime n t i T := by
  unfold untilTime
  apply le_min'
  intro x hx
  rcases mem_insert.mp hx with rfl | h
  · exact hT
  obtain ⟨j, hj, rfl⟩ := mem_image.mp h
  exact (mem_filter.mp hj).2

lemma until_stop (n : ℕ) (t : ℕ → ℝ) {i j : ℕ} (h : i < j) (hj : j ≤ n)
    {S T : ℝ} (hs : S = T ∨ (0 ≤ t j ∧ t j ≤ S)) :
    untilTime n t i T ≤ untilTime n t i S := by
  rcases hs with rfl | ⟨h0, hs⟩
  · exact le_rfl
  unfold untilTime
  apply le_min'
  intro x hx
  rcases mem_insert.mp hx with rfl | h'
  · refine le_trans (min'_le _ (t j) ?_) hs
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨h, hj⟩, h0⟩))
  · exact min'_le _ _ (mem_insert_of_mem h')

lemma rent_step (hm : multislope_menu n b l) (t : ℕ → ℝ) {j : ℕ} (hj : j ≤ n)
    {S T : ℝ} (hS : 0 ≤ S) (hs : S = T ∨ (0 ≤ t j ∧ t j ≤ S)) :
    rent n l t T ≤ rent n l t S + l j * T := by
  let g := fun i => l (max j i)
  have hsum : (∑ i ∈ range n, (l i - l (i+1)) * untilTime n t i T) ≤
      ∑ i ∈ range n, ((l i - l (i+1)) * untilTime n t i S +
        (g i - g (i+1)) * T) := by
    apply sum_le_sum
    intro i hi
    have hrate := (hm.2.2.2 i (i+1) (Nat.lt_succ_self _) (mem_range.mp hi)).2
    have hd := sub_nonneg.mpr hrate.le
    rcases lt_or_ge i j with h | h
    · rw [show g i = l j by simp [g, max_eq_left h.le],
        show g (i+1) = l j by simp [g, max_eq_left (show i+1 ≤ j from h)],
        sub_self, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left (until_stop n t h hj hs) hd
    · rw [show g i = l i by simp [g, max_eq_right h],
        show g (i+1) = l (i+1) by simp [g, max_eq_right (h.trans (Nat.le_succ _))]]
      exact (mul_le_mul_of_nonneg_left (until_le n t i T) hd).trans
        (le_add_of_nonneg_left (mul_nonneg hd (until_nonneg _ _ _ hS)))
  rw [sum_add_distrib, ← sum_mul, sum_range_sub',
    show g 0 = l j by simp [g], show g n = l n by simp [g, max_eq_right hj]] at hsum
  unfold rent
  linarith only [hsum, mul_nonneg hm.2.2.1 hS]

lemma rent_le (hm : multislope_menu n b l) (t : ℕ → ℝ) (T : ℝ) :
    rent n l t T ≤ T := by
  have hsum : (∑ i ∈ range n, (l i - l (i+1)) * untilTime n t i T) ≤
      ∑ i ∈ range n, (l i - l (i+1)) * T := by
    apply sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (until_le _ _ _ _)
      (sub_nonneg.mpr (hm.2.2.2 i (i+1) (Nat.lt_succ_self _) (mem_range.mp hi)).2.le)
  rw [← sum_mul, sum_range_sub', hm.2.1] at hsum
  unfold rent
  linarith only [hsum]


noncomputable def bill (n : ℕ) (b : ℕ → ℝ) (j : ℤ → ℕ) (k : ℤ) : ℝ := by
  classical
  exact ∑ i ∈ Icc 1 n, if ∃ h < k, j h = i then b i else 0

lemma bill_step (hm : multislope_menu n b l) (j : ℤ → ℕ) (k : ℤ) (hj : j k ≤ n) :
    bill n b j (k+1) ≤ bill n b j k + b (j k) := by
  classical
  have h : (∑ i ∈ Icc 1 n, if i = j k then b i else 0) ≤ b (j k) := by
    rw [sum_ite_eq']
    split <;> first | exact le_rfl | exact price hm hj
  refine le_trans ?_ (add_le_add_right h _)
  unfold bill
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hp := price hm (mem_Icc.mp hi).2
  have h1 : 0 ≤ if ∃ h < k, j h = i then b i else 0 := by split <;> first | exact hp | exact le_rfl
  have h2 : 0 ≤ if i = j k then b i else 0 := by split <;> first | exact hp | exact le_rfl
  split
  · next hw =>
      obtain ⟨r, hr, e⟩ := hw
      rcases (show r ≤ k by omega).eq_or_lt with he | he
      · subst r
        rw [if_pos e.symm]
        exact le_add_of_nonneg_left h1
      · rw [if_pos (show ∃ h < k, j h = i from ⟨r, he, e⟩)]
        exact le_add_of_nonneg_right h2
  · exact add_nonneg h1 h2

lemma cost_le (hm : multislope_menu n b l) (t : ℕ → ℝ) (j : ℤ → ℕ) (k : ℤ) (T : ℝ)
    (h : ∀ i, (0 ≤ t i ∧ t i ≤ T) → ∃ a < k, j a = i) :
    multislope_schedule_cost n b l t T ≤ bill n b j k + rent n l t T := by
  classical
  unfold multislope_schedule_cost
  rw [add_assoc]
  apply add_le_add_left
  unfold bill
  apply sum_le_sum
  intro i hi
  split
  · next ht => rw [if_pos (h i ht)]
  · split
    · exact price hm (mem_Icc.mp hi).2
    · exact le_rfl


lemma series (hm : multislope_menu n b l) (Y p : ℤ → ℝ)
    (j : ℤ → ℕ) (t : ℕ → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hstep : ∀ k, p k + Y (k+1) ≤ p (k+1))
    (hy : StrictMono Y) (hpos : ∀ k, 0 < Y k) (hsmall : ∃ a, Y a < b 1)
    (hj : ∀ k, j k ≤ n) (hb : ∀ k, b (j k) ≤ Y (k+1))
    (hc : ∀ k T, 0 ≤ T → multislope_offline_cost n b l T ≤ Y (k+1) →
      b (j k) + l (j k) * T ≤ Y (k+1))
    (ht : ∀ k T, 0 ≤ T → Y k ≤ multislope_offline_cost n b l T →
      0 ≤ t (j k) ∧ t (j k) ≤ T) :
    ∀ k T, 0 ≤ T → bill n b j (k+1) + rent n l t T ≤ p k + (b (j k) + l (j k) * T) := by
  classical
  let P := fun k => ∀ T, 0 ≤ T → multislope_offline_cost n b l T ≤ Y k →
    bill n b j k + rent n l t T ≤ p k
  obtain ⟨a, ha⟩ := hsmall
  have base : ∀ k ≤ a, P k := by
    intro k hk T hT h
    have hyk : Y k < b 1 := (hy.monotone hk).trans_lt ha
    have hmin : ∀ i, 1 ≤ i → i ≤ n → Y k < b i := by
      intro i hi hin
      rcases hi.eq_or_lt with e | e
      · exact e ▸ hyk
      · exact hyk.trans (hm.2.2.2 _ _ e hin).1
    have hbill : bill n b j k = 0 := by
      unfold bill
      apply sum_eq_zero
      intro i hi
      refine if_neg ?_
      rintro ⟨r, hr, rfl⟩
      exact (hmin _ (mem_Icc.mp hi).1 (mem_Icc.mp hi).2).not_ge
        ((hb r).trans (hy.monotone (by omega)))
    obtain ⟨i, hi, hiT⟩ := attain n b l T
    have hi0 : i = 0 := by
      by_contra hi0
      exact (hmin i (by omega) hi).not_ge
        ((le_add_of_nonneg_right (mul_nonneg (rate hm hi) hT)).trans (hiT.ge.trans h))
    rw [hi0, hm.1, hm.2.1, one_mul, zero_add] at hiT
    have hpk : Y k ≤ p k := by
      have hs := hstep (k-1)
      rw [sub_add_cancel] at hs
      exact (le_add_of_nonneg_left (hp (k-1))).trans hs
    rw [hbill, zero_add]
    exact (rent_le hm _ _).trans (hiT.ge.trans (h.trans hpk))
  have step : ∀ k, P k → ∀ T, 0 ≤ T →
      bill n b j (k+1) + rent n l t T ≤ p k + (b (j k) + l (j k) * T) := by
    intro k ih T hT
    obtain ⟨S, hS, _, hlow, hhi⟩ := split_time hm hT (hpos k)
    have hr := rent_step hm t (hj k) hS (T := T) (hhi.imp_right (ht k S hS))
    linarith only [bill_step hm j k (hj k), hr, ih S hS hlow]
  have hpref : ∀ k, P k := by
    intro k
    refine Int.inductionOn' (motive := P) k a (base a le_rfl) ?_ ?_
    · intro r _ ih T hT h
      exact (step r ih T hT).trans
        ((add_le_add_right (hc r T hT h) _).trans (hstep r))
    · intro r hr _
      exact base (r-1) (by omega)
  exact fun k => step k (hpref k)


theorem schedule {n : ℕ} (hn : 1 ≤ n) {b l : ℕ → ℝ} (hm : multislope_menu n b l) :
    ∃ D : Finset ℝ, D.card ≤ n+1 ∧ ∀ f p : ℤ → ℝ, StrictMono f →
    (∀ x : ℝ, ∃ k : ℤ, f k ≤ x ∧ x < f (k+1)) →
    (∀ k, 0 ≤ p k) → (∀ k, p k + Real.exp (f (k+1)) ≤ p (k+1)) →
    ∃ t : ℕ → ℝ, ∀ T : ℝ, 0 < T → ∀ k : ℤ,
      f k ≤ Real.log (multislope_offline_cost n b l T) →
      Real.log (multislope_offline_cost n b l T) < f (k+1) →
      ∃ d : ℝ, (d ∈ D ∨ d ≤ Real.log (multislope_offline_cost n b l T)) ∧
        d ≤ f (k+1) ∧ multislope_schedule_cost n b l t T ≤
          p k + max (multislope_offline_cost n b l T) (Real.exp d) := by
  let D := (range (n+1)).image (fun i => Real.log (entry b l i))
  refine ⟨D, card_image_le.trans (by simp), ?_⟩
  intro f p hf hgrid hp hstep
  let Y := fun k => Real.exp (f k)
  have hpos : ∀ k, 0 < Y k := fun _ => Real.exp_pos _
  have hy : StrictMono Y := Real.exp_strictMono.comp hf
  choose j hj hb he hc using fun k => cover hm (hpos (k+1))
  obtain ⟨t, ht, ha⟩ := times hm hpos hy j
  have hb1 : 0 < b 1 := hm.1.symm.trans_lt (hm.2.2.2 0 1 Nat.zero_lt_one hn).1
  obtain ⟨a, hsmall, _⟩ := hgrid (Real.log (b 1) - 1)
  have hya : Y a < b 1 := (Real.lt_log_iff_exp_lt hb1).mp (by linarith only [hsmall])
  have hs := series hm Y p j t hp hstep hy hpos ⟨a, hya⟩ hj hb
    (fun k T hT h => (hc k T hT h).trans (max_le h (he k))) ht
  refine ⟨t, ?_⟩
  intro T hT k _ hk
  have hpositive := off_pos hm hT
  have hyT : multislope_offline_cost n b l T < Y (k+1) :=
    (Real.log_lt_iff_lt_exp hpositive).mp hk
  have htotal : multislope_schedule_cost n b l t T ≤
      p k + max (multislope_offline_cost n b l T) (entry b l (j k)) :=
    (cost_le hm t j (k+1) T (fun i h => ha i T hT.le h (k+1) hyT)).trans
      ((hs k T hT.le).trans (add_le_add_right (hc k T hT.le hyT.le) _))
  rcases le_or_gt (entry b l (j k)) 0 with h | h
  · refine ⟨Real.log (multislope_offline_cost n b l T), Or.inr le_rfl, hk.le, ?_⟩
    rw [Real.exp_log hpositive]
    exact htotal.trans (add_le_add_right (max_le_max le_rfl (h.trans hpositive.le)) _)
  · refine ⟨Real.log (entry b l (j k)), Or.inl (mem_image_of_mem _
      (mem_range.mpr (Nat.lt_succ_of_le (hj k)))), (Real.log_le_iff_le_exp h).mpr (he k), ?_⟩
    rwa [Real.exp_log h]

end SkiClock

theorem multislope_log_grid_schedule {n : ℕ} (hn : 1 ≤ n) {b l : ℕ → ℝ} (hm : multislope_menu n b l) :
    ∃ D : Finset ℝ, D.card ≤ n+1 ∧ ∀ f p : ℤ → ℝ, StrictMono f →
    (∀ x : ℝ, ∃ k : ℤ, f k ≤ x ∧ x < f (k+1)) →
    (∀ k, 0 ≤ p k) → (∀ k, p k + Real.exp (f (k+1)) ≤ p (k+1)) →
    ∃ t : ℕ → ℝ, ∀ T : ℝ, 0 < T → ∀ k : ℤ,
      f k ≤ Real.log (multislope_offline_cost n b l T) →
      Real.log (multislope_offline_cost n b l T) < f (k+1) →
      ∃ d : ℝ, (d ∈ D ∨ d ≤ Real.log (multislope_offline_cost n b l T)) ∧
        d ≤ f (k+1) ∧ multislope_schedule_cost n b l t T ≤
          p k + max (multislope_offline_cost n b l T) (Real.exp d) := by
  exact SkiClock.schedule hn hm
