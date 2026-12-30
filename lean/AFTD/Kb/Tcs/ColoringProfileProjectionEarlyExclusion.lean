import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# coloring_profile_projection_early_exclusion

Topic: information   Node: bd23b4a95c73

Provenance: helper lemma. OP-4256, IN-3559. A restriction from the variation of one shared unit toward coloring_profile_nested_shared_optimum in the signed nominal relaxation. See state/campaigns/color3559/Last.md. Motivation from arXiv:2612.27023 IV.13 and arXiv:2612.29650 Theorem 11.

Take a nonempty finite set T of indices below j, a price u at most one quarter and real arrays t,y,w. Suppose w at j equals u times the product of y over T and is nonnegative. On T suppose 0<t≤0.27 and t≤w. Each nonempty initial segment A of T must have a nonempty terminal part B and some K≥0 such that u times the product of y over A outside B times one minus the product over B is at most K times the product of one plus t over B minus K, and Kt is at most 0.527w throughout B. Then some subset of T with j adjoined has total weight strictly above u after discounting each weight by the sum of t over strictly earlier members of that subset.
-/

namespace ColoringEarlier
noncomputable section
open Finset
variable {m : ℕ} {T B A : Finset (Fin m)} {j : Fin m} {u : ℝ}
    {t y w : Fin m → ℝ}

def gain (t w : Fin m → ℝ) (B : Finset (Fin m)) : ℝ :=
  ∑ k ∈ B, w k * (1 - ∑ i ∈ B, if i < k then t i else 0)

lemma basic (t : Fin m → ℝ) (B : Finset (Fin m)) :
    (∑ i ∈ B, t i) - (∑ i ∈ B, t i)^2/2 ≤ gain t t B := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with e | ne
    · simp [e,gain]
    let j := B.max' ne
    have jb : j ∈ B := max'_mem B ne
    have g := ih _ (erase_ssubset jb)
    have diff : gain t t B =
        gain t t (B.erase j) + t j * (1 - ∑ i ∈ B.erase j, t i) := by
      unfold gain
      rw [← sum_erase_add B (fun k => t k * (1 - ∑ i ∈ B, if i < k then t i else 0)) jb]
      congr 1
      · refine sum_congr rfl fun k hk => ?_
        have h : ¬ j < k := not_lt.mpr (le_max' _ _ (mem_erase.mp hk).2)
        rw [← sum_erase_add B (fun i => if i < k then t i else 0) jb,if_neg h,add_zero]
      · rw [← sum_erase_add B (fun i => if i < j then t i else 0) jb,if_neg (lt_irrefl j),
          add_zero]
        have s : (∑ i ∈ B.erase j, if i < j then t i else 0) = ∑ i ∈ B.erase j, t i := by
          refine sum_congr rfl fun i hi => if_pos (lt_of_le_of_ne
            (le_max' _ _ (mem_erase.mp hi).2) (mem_erase.mp hi).1)
        rw [s]
    rw [diff,← sum_erase_add B t jb]
    linarith only [g,sq_nonneg (t j)]

lemma small (ht : ∀ i ∈ T, 0 < t i ∧ t i ≤ 27/100 ∧ t i ≤ w i)
    (b : ∀ B ⊆ T, gain t w B ≤ 1/4) : (∑ i ∈ T, t i) < 3/10 := by
  by_contra! e
  let D := T.powerset.filter fun B => 3/10 ≤ ∑ i ∈ B, t i
  obtain ⟨A,h,minimal⟩ := exists_min_image D Finset.card
    ⟨T,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,e⟩⟩
  obtain ⟨sub,lo⟩ := mem_filter.mp h
  have at' := mem_powerset.mp sub
  obtain ⟨i,ia⟩ : A.Nonempty := by
    by_contra a
    rw [not_nonempty_iff_eq_empty.mp a,sum_empty] at lo
    norm_num at lo
  have hi : (∑ i ∈ A, t i) < 57/100 := by
    have q : (∑ j ∈ A.erase i, t j) < 3/10 := by
      by_contra! u
      exact not_le.mpr (card_lt_card (erase_ssubset ia))
        (minimal _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset ..).trans at'),u⟩))
    linarith only [q,(ht _ (at' ia)).2.1,sum_erase_add A t ia]
  have g : gain t t A ≤ gain t w A := by
    refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (ht _ (at' hk)).2.2
      (sub_nonneg.mpr ?_)
    refine le_trans (sum_le_sum fun i hi => ?_) (show (∑ i ∈ A, t i) ≤ 1 by linarith only [hi])
    split
    · exact le_rfl
    exact (ht _ (at' hi)).1.le
  nlinarith only [basic t A,g,lo,hi,b _ at',mul_nonneg (sub_nonneg.mpr lo)
    (sub_nonneg.mpr hi.le)]

lemma prod (t : Fin m → ℝ) (ht : ∀ i ∈ B, 0 ≤ t i)
    (s : (∑ i ∈ B, t i) ≤ 3/10) :
    ((∏ i ∈ B, (1+t i))-1) * (1 - (∑ i ∈ B, t i)/2) ≤ ∑ i ∈ B, t i := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [sum_insert hi] at s
    rw [prod_insert hi,sum_insert hi]
    have u := ht i (mem_insert_self ..)
    have h := fun j (hj : j ∈ A) => ht j (mem_insert.mpr (Or.inr hj))
    have p := ih h (by linarith only [s,u])
    have n : 1 ≤ ∏ j ∈ A, (1+t j) :=
      one_le_prod fun j hj => le_add_of_nonneg_right (h j hj)
    have g := sum_nonneg h
    have a : 0 ≤ (∏ j ∈ A, (1+t j)) * t i * (t i + ∑ j ∈ A, t j) :=
      mul_nonneg (mul_nonneg (zero_le_one.trans n) u) (add_nonneg u g)
    have z := mul_le_mul_of_nonneg_left p (show 0 ≤ 1+t i/2 by positivity)
    have l := mul_nonneg (mul_nonneg (sub_nonneg.mpr n) u) (show 0 ≤ (∑ j ∈ A, t j)/4 by positivity)
    linarith only [a,z,l,mul_nonneg (mul_nonneg (zero_le_one.trans n) u) u]



def initialPart (T A : Finset (Fin m)) := A ⊆ T ∧ ∀ i ∈ A, ∀ j ∈ T, j < i → j ∈ A

lemma price (ht : ∀ i ∈ T, 0 < t i ∧ t i ≤ 27/100 ∧ t i ≤ w i)
    (sm : (∑ i ∈ T, t i) < 3/10)
    (grid : ∀ A, initialPart T A → A.Nonempty →
      ∃ B ⊆ A, B.Nonempty ∧ initialPart T (A \ B) ∧
        ∃ K : ℝ, 0 ≤ K ∧ u * (∏ i ∈ A \ B, y i) * (1 - ∏ i ∈ B, y i) ≤
          K * ((∏ i ∈ B, (1+t i))-1) ∧ ∀ i ∈ B, K*t i ≤ 527/1000 * w i)
    (init : initialPart T A) :
    u * (1 - ∏ i ∈ A, y i) ≤ 62/100 * ∑ i ∈ A, w i := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with e | ne
    · simp [e]
    obtain ⟨B,ba,bn,smaller,K,kp,cut,bd⟩ := grid _ init ne
    have bt := ba.trans init.1
    have step := ih _ (show A \ B ⊂ A from ⟨sdiff_subset,fun h => by
      obtain ⟨i,ib⟩ := bn
      exact (mem_sdiff.mp (h (ba ib))).2 ib⟩) smaller
    have ln : ∀ i ∈ B, 0 ≤ t i := fun i h => (ht _ (bt h)).1.le
    have size : (∑ i ∈ B, t i) ≤ 3/10 := le_trans
      (sum_le_sum_of_subset_of_nonneg bt fun i h _ => (ht i h).1.le) sm.le
    have P := prod t ln size
    have ge : 1 ≤ ∏ i ∈ B, (1+t i) :=
      one_le_prod fun j hj => le_add_of_nonneg_right (ln _ hj)
    have est : (17/20) * ((∏ i ∈ B, (1+t i))-1) ≤ (∑ i ∈ B, t i) := by
      linarith only [P,mul_nonneg (sub_nonneg.mpr ge) (sub_nonneg.mpr size)]
    have prices : K * (∑ i ∈ B, t i) ≤ 527/1000 * ∑ i ∈ B, w i := by
      rw [mul_sum,mul_sum]
      exact sum_le_sum bd
    have add : (∏ i ∈ A \ B, y i) * ∏ i ∈ B, y i = ∏ i ∈ A, y i :=
      prod_sdiff ba
    have plus : (∑ i ∈ A \ B, w i) + ∑ i ∈ B, w i = ∑ i ∈ A, w i :=
      sum_sdiff ba
    rw [← add,← plus]
    linarith only [step,cut,prices,mul_le_mul_of_nonneg_left est kp]

end
end ColoringEarlier

open Finset in
theorem coloring_profile_projection_early_exclusion {m : ℕ} {T : Finset (Fin m)}
    {j : Fin m} {t y w : Fin m → ℝ} {u : ℝ} (ne : T.Nonempty) (late : ∀ i ∈ T, i < j)
    (hu : u ≤ 1/4) (wj : w j = u * ∏ i ∈ T, y i) (jp : 0 ≤ w j)
    (ht : ∀ i ∈ T, 0 < t i ∧ t i ≤ 27/100 ∧ t i ≤ w i)
    (grid : ∀ A : Finset (Fin m), (A ⊆ T ∧ ∀ i ∈ A, ∀ j ∈ T, j < i → j ∈ A) → A.Nonempty →
      ∃ B ⊆ A, B.Nonempty ∧ ((A \ B) ⊆ T ∧ ∀ i ∈ A \ B, ∀ j ∈ T, j < i → j ∈ A \ B) ∧
        ∃ K : ℝ, 0 ≤ K ∧ u * (∏ i ∈ A \ B, y i) * (1 - ∏ i ∈ B, y i) ≤
          K * ((∏ i ∈ B, (1+t i))-1) ∧ ∀ i ∈ B, K*t i ≤ 527/1000 * w i) :
    ∃ B ⊆ insert j T, u < ∑ k ∈ B, w k * (1 - ∑ i ∈ B, if i < k then t i else 0) := by
  by_contra! b
  have sm := ColoringEarlier.small ht (fun B h => (b B (h.trans (subset_insert ..))).trans hu)
  have p := ColoringEarlier.price ht sm grid (show ColoringEarlier.initialPart T T from ⟨Subset.rfl,fun _ _ _ h _ => h⟩)
  have nt : j ∉ T := fun h => lt_irrefl j (late _ h)
  have lb : (w j + ∑ i ∈ T, w i)*(1 - ∑ i ∈ T, t i) ≤ ColoringEarlier.gain t w (insert j T) := by
    rw [← sum_insert nt,sum_mul]
    refine sum_le_sum fun k hk => ?_
    have h : 0 ≤ w k := by
      rcases mem_insert.mp hk with e | e
      · rwa [e]
      exact (ht k e).1.le.trans (ht k e).2.2
    apply mul_le_mul_of_nonneg_left _ h
    apply sub_le_sub_left
    have nk : ¬ j < k := by
      rcases mem_insert.mp hk with e | e
      · rw [e]; exact lt_irrefl _
      exact not_lt.mpr (late _ e).le
    rw [sum_insert nt,if_neg nk,zero_add]
    refine sum_le_sum fun i hi => ?_
    split
    · exact le_rfl
    exact (ht i hi).1.le
  have sp : 0 < ∑ i ∈ T, w i :=
    sum_pos (fun i h => (ht _ h).1.trans_le (ht _ h).2.2) ne
  have dl : (∑ i ∈ T, t i) ≤ ∑ i ∈ T, w i :=
    sum_le_sum fun i h => (ht _ h).2.2
  have dp : 0 ≤ ∑ i ∈ T, t i := sum_nonneg fun i h => (ht _ h).1.le
  have c : u - w j ≤ 62/100 * ∑ i ∈ T, w i := by linarith only [p,wj]
  have test : ColoringEarlier.gain t w (insert j T) ≤ u := b _ Subset.rfl
  linarith only [lb,test,sp,dl,
    mul_nonneg (sub_nonneg.mpr hu) dp, mul_nonneg sp.le (sub_nonneg.mpr sm.le),
    mul_le_mul_of_nonneg_right c (show 0 ≤ 1 - ∑ i ∈ T, t i by linarith only [sm])]
