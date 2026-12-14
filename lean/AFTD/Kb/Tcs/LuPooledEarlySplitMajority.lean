import AFTD.Prelude
import AFTD.Kb.Tcs.LuLayerConcentrationOfData
import AFTD.Kb.Tcs.LuRootLayerConcentration
import AFTD.Kb.Tcs.LuGirthUnitSlopeCoprime
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuEdgeDivisorMean
import AFTD.Kb.Tcs.LuShiftInjective
import AFTD.Kb.Tcs.LuEdgeCycleStateBounds
import AFTD.Kb.Tcs.LuPrefixMonicMass
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuPooledSurvivorCount
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibURMStateExt

/-!
# lu_pooled_early_split_majority

Topic: graphs   Node: ac837206c388

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Refine the method in lu_girth_linear_fields using a weighted prime-factor recurrence.

Write q for the odd field order, m for floor((n−1)/2) and R for 16d²+11. Assume q≥5, n≥3 nonzero in the field, d≥2, n²≤q^floor(d/2), m≥2R and 1≤r<n. If (r+1)(m+7R)<(m−R)(q−1), the pooled lower-layer count passing the first r splits is strictly less than the corresponding top count.
-/

namespace LUMass
open Polynomial Finset LUCount LUPoly LUMark Classical LUShift LUEdge LUGap
variable {F : Type} [Field F] [Fintype F] {K : F} {n d r : ℕ}
noncomputable section

def lowPop (F : Type) [Field F] [Fintype F] (n : ℕ) :=
  ∑ K ∈ univ.erase (0:F), lowerSum n K

lemma filter_count (h2 : (2:F) ≠ 0) (n : ℕ) (P : F[X] × F[X] → Prop) [DecidablePred P] :
    Nat.card { t : F × F[X] × F[X] // t.1 ≠ 0 ∧ State n t.1 t.2.1 t.2.2 ∧ P t.2 } =
      ∑ K ∈ univ.erase (0:F), ((states n K).filter P).card := by
  let T := fun K : F => ({K} : Finset F) ×ˢ (states n K).filter P
  let S := (univ.erase (0:F)).biUnion T
  have hc : S.card = ∑ K ∈ univ.erase (0:F), ((states n K).filter P).card := by
    unfold S
    rw [card_biUnion]
    · simp [T]
    intro K _ L _ ne
    exact disjoint_left.mpr (by rintro ⟨k,x⟩ hk hl; simp only [T,mem_product,mem_singleton] at hk hl;exact ne (hk.1.symm.trans hl.1))
  have hh : Nat.card S = S.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [←hc,←hh]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  rintro ⟨k,B,Q⟩
  simp only [S,T,mem_biUnion,mem_erase,mem_univ,and_true,mem_product,mem_singleton,
    mem_filter,mem_states h2]
  simp

lemma count_low (n : ℕ) (K : F) :
    ((states n K).filter (fun v => v.1.natDegree ≠ n-1)).card =
      (total n K (n/2-1)).card := by
  have h : (total n K (n/2)).filter (fun v => (pack n v).1.natDegree ≠ n-1) =
      total n K (n/2-1) := by ext w;exact below_iff w
  rw [states,filter_image,h,card_image_of_injective _ (pack_inj n)]

lemma count_top (h2 : (2:F) ≠ 0) (hn : 3 ≤ n) :
    lu_pooled_survivor_count F n 0 = population F n (LUCount.c n) (compressedWidth n) := by
  let P := fun v : F[X] × F[X] => v.1.natDegree=n-1
  apply Eq.trans _ ((filter_count h2 n P).trans _)
  · unfold lu_pooled_survivor_count
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    rintro ⟨k,B,Q⟩
    simp [P]
  unfold population
  apply sum_congr rfl
  intro K _
  have c := card_filter_add_card_filter_not (s:=states n K) P
  have e : (states n K).card = (total n K (n/2)).card := card_image_of_injective _ (pack_inj _)
  have g : ((states n K).filter fun v => ¬P v).card = (total n K (n/2-1)).card := count_low ..
  rw [g,e,above n hn K] at c
  exact Nat.add_right_cancel (c.trans (Nat.add_comm ..))

lemma lower_prefix (h2 : (2:F) ≠ 0) (n r : ℕ) :
    prefixPool F n r false ≤ lowPop F n := by
  let P := fun v : F[X] × F[X] => splitTest v.1 v.2 r ∧ (v.1.natDegree=n-1 ↔ false=true)
  unfold prefixPool
  apply (filter_count h2 n P).le.trans
  apply sum_le_sum
  intro K _
  apply le_trans _ (lower_sum_bound n K)
  rw [←count_low]
  apply card_le_card
  intro v hv
  obtain ⟨hv,h⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hv,fun e => Bool.false_ne_true (h.2.mp e)⟩

lemma accumulated (h2 : (2:F) ≠ 0) (hr : r < n) :
    lu_pooled_survivor_count F n 0 ≤ lu_pooled_survivor_count F n r + r*lowPop F n := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨e,z⟩ := lu_pooled_prefix_balance h2 hr
    have u := lower_prefix h2 n (r+1)
    have t := ih (by omega)
    rw [Nat.succ_mul]
    omega

lemma pop_large (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hn3 : 3 ≤ n)
    (hq : 5 ≤ Nat.card F) (hd : 2 ≤ d)
    (hsize : (n:ℝ)^2 ≤ (Nat.card F:ℝ)^(d/2))
    (hr : 2*radius d ≤ compressedWidth n) (w : ℕ)
    (hw : (w:ℝ)*((compressedWidth n:ℝ)+7*radius d) <
      ((compressedWidth n:ℝ) - radius d)*((Nat.card F:ℝ)-1)) :
    w*lowPop F n < lu_pooled_survivor_count F n 0 := by
  rw [count_top h2 hn3,lowPop,population,mul_sum]
  have h (K : F) (hk : K ≠ 0) (hp : 0 < lowerSum n K) :
      w*lowerSum n K < amount n K (LUCount.c n) (compressedWidth n) := by
    have h := compare_layers h2 hn hk hq hd hsize hr
    have rad := (radii d).1
    have z := dominates h (by linarith) w hw (by exact_mod_cast hp)
    exact_mod_cast z
  apply sum_lt_sum
  · intro K hk
    rcases Nat.eq_zero_or_pos (lowerSum n K) with e|e
    · simp [e]
    exact (h K (mem_erase.mp hk).1 e).le
  have neg : (-1:F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  exact ⟨-1,mem_erase.mpr ⟨neg,mem_univ _⟩,h _ neg (bottom_pos hn3)⟩

end
end LUMass

open LUMass LUMark LUGap in
theorem lu_pooled_early_split_majority {F : Type} [Field F] [Finite F]
    (h2 : (2:F) ≠ 0) {n d r : ℕ} (hn : (n:F) ≠ 0) (hn3 : 3 ≤ n)
    (hq : 5 ≤ Nat.card F) (hd : 2 ≤ d)
    (hsize : (n:ℝ)^2 ≤ (Nat.card F:ℝ)^(d/2)) (hr : 2*radius d ≤ compressedWidth n)
    (hr1 : 1 ≤ r) (hrn : r < n)
    (hw : ((r:ℝ)+1)*((compressedWidth n:ℝ)+7*radius d) <
      ((compressedWidth n:ℝ) - radius d)*((Nat.card F:ℝ)-1)) :
    prefixPool F n r false < prefixPool F n r true := by
  classical
  let := Fintype.ofFinite F
  have h := pop_large h2 hn hn3 hq hd hsize hr (r+1) (by simpa only [Nat.cast_add,Nat.cast_one] using hw)
  have t := accumulated h2 hrn
  have u := lower_prefix h2 n r
  have e : prefixPool F n r true = lu_pooled_survivor_count F n r := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    exact (lu_pooled_prefix_balance h2 hrn).1
  rw [Nat.succ_mul] at h
  rw [e]
  omega
