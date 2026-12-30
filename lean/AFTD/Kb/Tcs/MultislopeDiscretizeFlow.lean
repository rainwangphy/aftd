import AFTD.Prelude
import AFTD.Kb.Tcs.MultislopeLevelFlow
import AFTD.Kb.Tcs.MultislopeFlowCapacity
import AFTD.Kb.Tcs.MultislopeTimedFlow
import AFTD.Kb.Tcs.MultislopeTimedBill
import AFTD.Kb.Tcs.MultislopeExitDuration
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# multislope_discretize_flow

Topic: online_algorithms   Node: b1232c922bb0

Provenance: helper lemma. Helper for randomized_multislope_ski_level_flow_iff (OP-3626), arXiv:2612.13287 §7. The level game with measure-valued flows is in https://research.luminaryoddities.org/LO-2026-0497/v/1. The finite logarithmic test builds on AFTD’s OP-3377 technique note.

For m≥1, strictly increasing levels from zero through m, R>1 and ε>0, multislope_level_flow m d R implies multislope_timed_flow m d (R+ε) 0.
-/

namespace SkiSlices
open Finset
noncomputable section

/-- Right endpoints of equal-mass slices starting at time b, with free rate q. -/
def stamp (q b d a : ℝ) (k : ℕ) :=
  b + d * Real.log ((q + k * a) / q)

lemma stamp_zero {q : ℝ} (hq : 0 < q) (b d a : ℝ) : stamp q b d a 0 = b := by
  simp [stamp, hq.ne']

lemma stamp_mono {q d a : ℝ} (hq : 0 < q) (hd : 0 ≤ d) (ha : 0 ≤ a) (b : ℝ) :
    Monotone (stamp q b d a) := by
  intro i j hij
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ hd
  exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
    (by gcongr) hq.le)

lemma stamp_last {K : ℕ} (hK : 0 < (K : ℝ)) (q b d f : ℝ) :
    stamp q b d (f / K) K = b + d * Real.log ((q + f) / q) := by
  simp [stamp, mul_div_cancel₀ _ hK.ne']

lemma piece {q d a ε : ℝ} (hq : 0 < q) (hd : 0 ≤ d) (ha : 0 ≤ a)
    (hε : a ≤ ε) (b x : ℝ) (k : ℕ) :
    a * (min (stamp q b d a (k+1)) x + if stamp q b d a (k+1) ≤ x then d else 0) ≤
    (q + ((k+1 : ℕ) : ℝ) * a + ε) * min (stamp q b d a (k+1)) x -
    (q + (k : ℝ) * a + ε) * min (stamp q b d a k) x := by
  have hm := stamp_mono hq hd ha b (Nat.le_succ k)
  have hp : 0 < q + (k : ℝ) * a := by positivity
  have hε0 : 0 ≤ ε := ha.trans hε
  have hr : q + ((k+1 : ℕ) : ℝ) * a = q + k * a + a := by push_cast; ring
  by_cases hx : stamp q b d a (k+1) ≤ x
  · rw [if_pos hx, min_eq_left hx, min_eq_left (hm.trans hx), hr]
    let r := q + (k : ℝ) * a
    have hr0 : 0 < r := hp
    have hr1 : 0 < r + a := by positivity
    have he : stamp q b d a (k+1) - stamp q b d a k =
        d * Real.log ((r + a) / r) := by
      unfold stamp
      rw [hr, Real.log_div hr1.ne' hq.ne', Real.log_div hr0.ne' hq.ne',
        Real.log_div hr1.ne' hr0.ne']
      dsimp [r]
      ring
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hr1 hr0)
    rw [inv_div] at h
    have hs : a ≤ (r+a) * Real.log ((r+a)/r) := calc
      a = (r+a) * (1 - r / (r+a)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h hr1.le
    have hu : d * a ≤ (r+ε) * (stamp q b d a (k+1) - stamp q b d a k) := calc
      d * a ≤ d * ((r+a) * Real.log ((r+a)/r)) := mul_le_mul_of_nonneg_left hs hd
      _ = (r+a) * (stamp q b d a (k+1) - stamp q b d a k) := by rw [he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hm)
    dsimp [r] at hu
    linarith only [hu]
  · rw [if_neg hx, min_eq_right (le_of_not_ge hx), hr]
    linarith only [mul_le_mul_of_nonneg_left (min_le_right (stamp q b d a k) x)
      (show 0 ≤ q + k * a + ε by positivity)]

def mass (K : ℕ) (f g : ℝ) : Fin (K+1) → ℝ := Fin.cases g (fun _ => f / K)

def time (K : ℕ) (q b d f : ℝ) : Fin (K+1) → ℝ :=
  Fin.cases 0 (fun z => stamp q b d (f / K) (z.val + 1))

lemma mass_sum {K : ℕ} (hK : 0 < (K : ℝ)) (f g : ℝ) :
    ∑ z, mass K f g z = f + g := by
  simp [mass, Fin.sum_univ_succ, mul_div_cancel₀ _ hK.ne', add_comm]

lemma block {K : ℕ} (hK : 0 < (K : ℝ)) {q b d f g ε : ℝ} (hq : 0 < q)
    (hd : 0 ≤ d) (hf : 0 ≤ f) (hε : f / K ≤ ε) {x : ℝ} (hx : 0 ≤ x) :
    (∑ z, mass K f g z * (min (time K q b d f z) x +
      if time K q b d f z ≤ x then d else 0)) ≤
    d * g + ((q + f + ε) * min (b + d * Real.log ((q+f)/q)) x -
      (q + ε) * min b x) := by
  let a := f / K
  let P := fun k : ℕ => (q + (k : ℝ) * a + ε) * min (stamp q b d a k) x
  rw [Fin.sum_univ_succ]
  apply add_le_add
  · rw [if_pos (show time K q b d f 0 ≤ x from hx)]
    change g * (min (0 : ℝ) x + d) ≤ d * g
    rw [min_eq_left hx, zero_add, mul_comm g]
  calc
    _ ≤ ∑ k : Fin K, (P (k.val+1) - P k.val) := by
      exact sum_le_sum fun k _ => piece hq hd (div_nonneg hf hK.le) hε b x k.val
    _ = P K - P 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => P (k+1) - P k), sum_range_sub]
    _ = _ := by
      simp only [P, a, stamp_last hK, stamp_zero hq, Nat.cast_zero, zero_mul, add_zero,
        mul_div_cancel₀ _ hK.ne']


lemma telescope (P : ℕ → ℝ) (i m : ℕ) (him : i ≤ m) :
    (∑ j ∈ Ioc i m, (P j - P (j-1))) = P m - P i := by
  induction m, him using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [sum_Ioc_succ_top hm, ih, Nat.add_sub_cancel]; ring

lemma row {K m i : ℕ} {d f g : ℕ → ℝ} {R ε D : ℝ}
    (hK : 0 < (K : ℝ)) (hKε : 1 / (K : ℝ) ≤ ε)
    (hm : i < m) (hR : 1 < R)
    (hn : ∀ j ∈ Ioc i m, 0 ≤ f j ∧ 0 ≤ g j ∧ 0 ≤ d j)
    (hcap : ∑ j ∈ Ioc i m, f j ≤ 1)
    (hD : (∑ j ∈ Ioc i m, d j * Real.log
      ((R - ∑ k ∈ Ioc j m, f k) / (R - ∑ k ∈ Icc j m, f k))) ≤ D) :
    ∃ u : ℕ → Fin (K+1) → ℝ,
    (∀ j ∈ Ioc i m, ∀ z, 0 ≤ mass K (f j) (g j) z ∧ 0 ≤ u j z ∧ u j z ≤ D) ∧
    ∀ x : ℝ, 0 ≤ x →
      (∑ j ∈ Ioc i m, ∑ z, mass K (f j) (g j) z *
        (min (u j z) x + if u j z ≤ x then d j else 0)) ≤
      (∑ j ∈ Ioc i m, d j * g j) + (R + ε) *
        min (∑ j ∈ Ioc i m, d j * Real.log
          ((R - ∑ k ∈ Ioc j m, f k) / (R - ∑ k ∈ Icc j m, f k))) x := by
  let r (j : ℕ) := R - ∑ k ∈ Ioc j m, f k
  let q (j : ℕ) := R - ∑ k ∈ Icc j m, f k
  let s (j : ℕ) := d j * Real.log (r j / q j)
  let H (j : ℕ) := ∑ k ∈ Ioc i j, s k
  change H m ≤ D at hD
  have hf (j : ℕ) (hj : j ∈ Ioc i m) : 0 ≤ f j := (hn j hj).1
  have hq (j : ℕ) (hj : j ∈ Ioc i m) : 0 < q j := by
    have hsub : Icc j m ⊆ Ioc i m := fun k hk => mem_Ioc.mpr
      ⟨(mem_Ioc.mp hj).1.trans_le (mem_Icc.mp hk).1, (mem_Icc.mp hk).2⟩
    exact sub_pos.mpr (lt_of_le_of_lt
      ((sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hf k hk)).trans hcap) hR)
  have hqr (j : ℕ) (hj : j ∈ Ioc i m) : q j + f j = r j := by
    dsimp only [r, q]
    rw [← add_sum_Ioc_eq_sum_Icc (mem_Ioc.mp hj).2]
    ring
  have hp (j : ℕ) (hj : j ∈ Ioc i m) : q j = r (j-1) := by
    have hcc : Icc j m = Ioc (j-1) m := by
      have hj' := mem_Ioc.mp hj
      ext k; rw [mem_Icc, mem_Ioc]; omega
    simp only [r, q, hcc]
  have hs (j : ℕ) (hj : j ∈ Ioc i m) : 0 ≤ s j := by
    refine mul_nonneg (hn j hj).2.2 (Real.log_nonneg ?_)
    rw [le_div_iff₀ (hq j hj), one_mul, ← hqr j hj]
    exact le_add_of_nonneg_right (hf j hj)
  have ht (j : ℕ) (hj : j ∈ Ioc i m) :
      H (j-1) + d j * Real.log ((q j + f j) / q j) = H j := by
    have hj' := mem_Ioc.mp hj
    rw [hqr j hj]
    have he := sum_Ioc_succ_top (show i ≤ j-1 by omega) s
    rw [Nat.sub_add_cancel (show 1 ≤ j by omega)] at he
    exact he.symm
  refine ⟨fun j => time K (q j) (H (j-1)) (d j) (f j), ?_, ?_⟩
  · intro j hj z
    obtain ⟨hfj, hgj, hdj⟩ := hn j hj
    have hj' := mem_Ioc.mp hj
    have hjm : H j ≤ D := by
      refine le_trans ?_ hD
      exact sum_le_sum_of_subset_of_nonneg
        (Ioc_subset_Ioc le_rfl hj'.2) (fun k hk _ => hs k hk)
    have h0 : 0 ≤ H (j-1) :=
      sum_nonneg (fun k hk => hs k (Ioc_subset_Ioc le_rfl (by omega : j-1 ≤ m) hk))
    have ha := div_nonneg hfj hK.le
    have hmono := stamp_mono (hq j hj) hdj ha (H (j-1))
    have hfirst := stamp_zero (hq j hj) (H (j-1)) (d j) (f j / K)
    have hlast := stamp_last hK (q j) (H (j-1)) (d j) (f j)
    rw [ht j hj] at hlast
    have top : stamp (q j) (H (j-1)) (d j) (f j / K) K ≤ D := hlast.le.trans hjm
    have bot : 0 ≤ stamp (q j) (H (j-1)) (d j) (f j / K) 0 := h0.trans hfirst.ge
    refine Fin.cases ?_ (fun k => ?_) z
    · exact ⟨hgj, le_rfl, bot.trans ((hmono (Nat.zero_le K)).trans top)⟩
    · exact ⟨ha, bot.trans (hmono (Nat.zero_le _)), (hmono k.isLt).trans top⟩
  · intro x hx
    let P := fun j => (r j + ε) * min (H j) x
    calc
      _ ≤ ∑ j ∈ Ioc i m, (d j * g j + (P j - P (j-1))) := by
        refine sum_le_sum fun j hj => ?_
        have hsmall : f j / K ≤ ε :=
          (div_le_div_of_nonneg_right ((single_le_sum hf hj).trans hcap) hK.le).trans hKε
        have h := block (b := H (j-1)) (g := g j) hK (hq j hj) (hn j hj).2.2 (hf j hj) hsmall hx
        rw [ht j hj, hqr j hj] at h
        dsimp only [P]
        rw [← hp j hj]
        exact h
      _ = _ := by
        rw [sum_add_distrib, telescope P i m hm.le]
        have hmi : H i = 0 := by simp [H]
        have hmr : r m = R := by simp [r]
        simp only [P, hmi, min_eq_left hx, mul_zero, sub_zero, hmr]
        rfl


lemma budget {R ε p c v a b x H : ℝ} (hR : 1 < R) (hε : 0 < ε) (hp : p ≤ c)
    (hH : H ≤ b - a) (hv : v ≤ c - p + R * (b - a - H)) (hx : a ≤ x) :
    p + (R+ε) * min H (x-a) ≤
      ((R+ε) * min b x - (if b ≤ x then v else 0)) -
      ((R+ε) * min a x - (if a ≤ x then c else 0)) := by
  rw [if_pos hx, min_eq_left hx]
  by_cases hb : b ≤ x
  · rw [if_pos hb, min_eq_left hb, min_eq_left (show H ≤ x-a by linarith)]
    linarith only [hv, mul_le_mul_of_nonneg_left hH hε.le]
  · rw [if_neg hb, min_eq_right (le_of_not_ge hb)]
    linarith only [hp, mul_le_mul_of_nonneg_left (min_le_right H (x-a))
      (show 0 ≤ R+ε by linarith)]

end
end SkiSlices

open Finset SkiSlices

theorem multislope_discretize_flow (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : d 0 = 0)
    (hi : ∀ i j, i < j → j ≤ m → d i < d j) (R : ℝ) (hR : 1 < R)
    (h : multislope_level_flow m d R) (ε : ℝ) (hε : 0 < ε) :
    multislope_timed_flow m d (R+ε) 0 := by
  obtain ⟨f, g, C, hC0, hC, hfg, hrow⟩ := h
  obtain ⟨K, hK'⟩ := exists_nat_gt (1 / ε)
  have hK : 0 < (K : ℝ) := lt_trans (by positivity) hK'
  have hKε : 1 / (K : ℝ) ≤ ε := (div_le_iff₀ hK).mpr (by
    rw [mul_comm]; exact ((div_lt_iff₀ hε).mp hK').le)
  let w := fun i j => mass K (f i j) (g i j)
  have cap (i : ℕ) (him : i < m) : ∑ j ∈ Ioc i m, f i j ≤ 1 := by
    refine le_trans ?_ (multislope_flow_capacity (m := m) (fun k j => f k j + g k j)
      (fun k j hkj hjm => add_nonneg (hfg k j hkj hjm).1 (hfg k j hkj hjm).2)
      (fun k hkm => (hrow k hkm).1) i him)
    exact sum_le_sum fun j hj =>
      le_add_of_nonneg_right (hfg i j (mem_Ioc.mp hj).1 (mem_Ioc.mp hj).2).2
  have hn (i j : ℕ) (hj : j ∈ Ioc i m) :
      0 ≤ f i j ∧ 0 ≤ g i j ∧ 0 ≤ d j := by
    obtain ⟨hij, hjm⟩ := mem_Ioc.mp hj
    exact ⟨(hfg i j hij hjm).1, (hfg i j hij hjm).2, hd ▸ (hi 0 j (by omega) hjm).le⟩
  choose! u ub uc using fun i him =>
    row (D := d (i+1) - d i) hK hKε him hR (hn i) (cap i him) (hrow i him).2.2.1
  refine ⟨K+1, w, u, ?_, ?_, ?_⟩
  · exact fun i j hij hjm z => ub i (hij.trans_le hjm) j (mem_Ioc.mpr ⟨hij, hjm⟩) z
  · intro i him
    simp only [w, mass_sum hK]
    exact (hrow i him).1
  intro x hx hxm
  let P := fun i => (R+ε) * min (d i) x - (if d i ≤ x then C i else 0)
  unfold multislope_timed_bill
  calc
    _ ≤ ∑ i ∈ range m, (P (i+1) - P i) := by
      refine sum_le_sum fun i him => ?_
      have him' := mem_range.mp him
      by_cases hix : d i ≤ x
      · simp only [max_eq_right (sub_nonneg.mpr hix), ← le_sub_iff_add_le']
        obtain ⟨_, hp, hH, hv⟩ := hrow i him'
        exact (uc i him' (x-d i) (sub_nonneg.mpr hix)).trans (budget hR hε hp hH hv hix)
      · have hb : ¬d (i+1) ≤ x := not_le.mpr ((lt_of_not_ge hix).trans
          (hi i (i+1) (Nat.lt_succ_self _) him'))
        simp only [P, if_neg hix, if_neg hb, min_eq_right (le_of_not_ge hix),
          min_eq_right (le_of_not_ge hb), sub_self, max_eq_left (sub_nonpos.mpr (le_of_not_ge hix))]
        refine le_of_eq (sum_eq_zero fun j hj => sum_eq_zero fun z _ => ?_)
        have hu := (ub i him' j hj z).2.1
        have hux : ¬d i + u i j z ≤ x := by linarith
        rw [if_neg hux, min_eq_right hu, add_zero, mul_zero]
    _ = P m - P 0 := sum_range_sub P m
    _ ≤ _ := by
      have h0 : P 0 = 0 := by simp [P, hd, hx, hC0]
      rw [h0, sub_zero, add_zero]
      dsimp only [P]
      rw [min_eq_right hxm]
      exact sub_le_self _ (by split; exact hC m le_rfl; exact le_rfl)
