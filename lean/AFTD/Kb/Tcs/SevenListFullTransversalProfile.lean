import AFTD.Prelude
import AFTD.Kb.Tcs.UniformTransversalWeightSupportFormula
import AFTD.Kb.Tcs.FinsetTransversalNumberSupportFormula
import AFTD.Kb.Tcs.SupportCoverMinimalIffSingleErasures
import AFTD.Kb.Tcs.SevenListMaskSetCoverBridge
import AFTD.Kb.Tcs.SevenListFullSupportMaskCertificate
import AFTD.Kb.Tcs.SevenListFullMaskWeightNumerator
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.C

/-!
# seven_list_full_transversal_profile

Topic: combinatorics   Node: b35a4b5449d8

Provenance: helper lemma. Seven-list obstruction to the deletion induction for arXiv:2612.00371, Conjecture 8.2.

The seven-list eighteen-uniform family defined from the ten support classes has transversal number three and real minimal-transversal weight eight twenty-sevenths.
-/

namespace SevenListProfile
open SupportMaskBridge1521

def count (i : Fin 10) : ℕ := SupportWeightCert1521.multiplicities[i.val]!
def row (j : Fin 7) : Finset (Fin 10 × Fin 6) :=
  Finset.univ.filter (fun c => c.2.val < count c.1 ∧ j ∈ supportSet c.1)
def family (J : Finset (Fin 7)) := J.image row
def Covers (J : Finset (Fin 7)) (T : Finset (Fin 10)) : Prop :=
  ∀ j ∈ J, ∃ i ∈ T, j ∈ supportSet i
instance (J : Finset (Fin 7)) (T : Finset (Fin 10)) : Decidable (Covers J T) := by
  unfold Covers
  infer_instance
def Minimal (J : Finset (Fin 7)) (T : Finset (Fin 10)) : Prop :=
  Covers J T ∧ ∀ i ∈ T, ¬ Covers J (T.erase i)
instance (J : Finset (Fin 7)) (T : Finset (Fin 10)) : Decidable (Minimal J T) := by
  unfold Minimal
  infer_instance
def solutions (J : Finset (Fin 7)) := Finset.univ.filter (Minimal J)
def decoded (masks : List ℕ) : Finset (Finset (Fin 10)) := (masks.map decode).toFinset

def numerator (T : Finset (Fin 10)) := (∏ i ∈ T, count i) * 18 ^ (3 - T.card)
noncomputable def term (T : Finset (Fin 10)) := ∏ i ∈ T, (count i : ℝ) / 18

theorem weight_eq (J : Finset (Fin 7)) :
    uniform_minimal_transversal_weight 18 (family J) = ∑ T ∈ solutions J, term T := by
  classical
  unfold family row
  rw [uniform_transversal_weight_support_formula 7 10 6 supportSet count (by decide)]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext T
  simp only [solutions, Finset.mem_filter, Finset.mem_univ, true_and]
  exact support_cover_minimal_iff_single_erasures J supportSet T

theorem term_eq (T : Finset (Fin 10)) (h : T.card ≤ 3) :
    term T = (numerator T : ℝ) / 5832 := by
  have hp : (18 : ℝ) ^ T.card * 18 ^ (3 - T.card) = 5832 := by
    rw [← pow_add, Nat.add_sub_of_le h]
    norm_num
  unfold term numerator
  push_cast
  rw [Finset.prod_div_distrib, Finset.prod_const]
  field_simp
  nlinarith only [congrArg (fun t : ℝ => (∏ i ∈ T, (count i : ℝ)) * t) hp]

theorem sum_eq {C : Finset (Finset (Fin 10))} {n : ℕ}
    (hcard : ∀ T ∈ C, T.card ≤ 3) (hn : ∑ T ∈ C, numerator T = n) :
    ∑ T ∈ C, term T = (n : ℝ) / 5832 := by
  rw [← hn, Nat.cast_sum, Finset.sum_div]
  exact Finset.sum_congr rfl (fun T hT => term_eq T (hcard T hT))

theorem certified_lower {J : Finset (Fin 7)} (C : Finset (Finset (Fin 10))) {n : ℕ}
    (hm : ∀ T ∈ C, Minimal J T) (hc : ∀ T ∈ C, T.card ≤ 3)
    (hn : ∑ T ∈ C, numerator T = n) :
    (n : ℝ) / 5832 ≤ uniform_minimal_transversal_weight 18 (family J) := by
  rw [weight_eq, ← sum_eq hc hn]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro T hT
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm T hT⟩
  · intro T _ _
    unfold term
    positivity

theorem number_eq (J : Finset (Fin 7)) (k : ℕ) (hk : k ≤ 10) (hkpos : 0 < k)
    (hi : ∃ T ∈ (Finset.univ : Finset (Fin 10)).powersetCard k, Covers J T)
    (lo : ∀ T ∈ (Finset.univ : Finset (Fin 10)).powersetCard (k-1), ¬ Covers J T) :
    finset_transversal_number (family J) = k := by
  unfold family row
  rw [finset_transversal_number_support_formula 7 10 6 supportSet count (by decide)]
  let P : Set ℕ := {n | ∃ T : Finset (Fin 10), T.card = n ∧ (∀ i ∈ T, 0 < count i) ∧ Covers J T}
  change sInf P = k
  obtain ⟨T, hT, ht⟩ := hi
  have mem : k ∈ P := ⟨T, (Finset.mem_powersetCard.mp hT).2, fun i _ => (by decide : ∀ i, 0 < count i) i, ht⟩
  refine le_antisymm (Nat.sInf_le mem) ?_
  obtain ⟨U, hU, _, hu⟩ := Nat.sInf_mem (show P.Nonempty from ⟨k, mem⟩)
  by_contra! small
  obtain ⟨S, hUS, hS, hcard⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ U)
    (show U.card ≤ k-1 by omega) (show k-1 ≤ (Finset.univ : Finset (Fin 10)).card by simpa using (show k-1 ≤ 10 by omega))
  apply lo S (Finset.mem_powersetCard.mpr ⟨hS,hcard⟩)
  intro j hj
  obtain ⟨i, hi, hij⟩ := hu j hj
  exact ⟨i, hUS hi, hij⟩

end SevenListProfile

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace SevenListProfile
open SupportMaskBridge1521
open SupportWeightCert1521 (fullMasks)

theorem decode_surj : Function.Surjective (fun n : Fin 1024 => SupportMaskBridge1521.decode n.val) := by
  apply (Fintype.bijective_iff_injective_and_card _).2 _ |>.surjective
  constructor
  · intro a b hab
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 10
    · have h := Finset.ext_iff.mp hab (⟨i,hi⟩ : Fin 10)
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      apply Bool.eq_iff_iff.mpr
      simpa only [SupportMaskBridge1521.decode, Finset.mem_filter, Finset.mem_univ, true_and, SupportMaskBridge1521.member, beq_iff_eq, decide_eq_true_eq] using h
    · have hpow : 1024 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ i)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt hpow),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt hpow)]
  · simp

theorem split_blocks {P : ℕ → Prop}
    (h : ∀ q : Fin 8, ∀ r : Fin 128, P (128*q.val + r.val)) (n : ℕ) (hn : n < 1024) : P n := by
  have hb := h ⟨n / 128, by omega⟩ ⟨n % 128, by omega⟩
  simpa only [Nat.div_add_mod] using hb

theorem full_bridge (n : ℕ) (hn : n < 1024) :
    (covers 127 n = true ↔ setCovers 127 n) ∧
      ∀ i : Fin 10, member n i.val = true → decode (n-2^i.val) = (decode n).erase i := by
  apply split_blocks (P := fun x => (covers 127 x = true ↔ setCovers 127 x) ∧
    ∀ i : Fin 10, member x i.val = true → decode (x-2^i.val) = (decode x).erase i) _ n hn
  intro q
  fin_cases q
  · intro r
    exact ⟨seven_list_mask_set_cover_bridge.1 r, seven_list_mask_set_cover_bridge.2.1 r⟩
  · intro r
    exact ⟨seven_list_mask_set_cover_bridge.2.2.1 r, seven_list_mask_set_cover_bridge.2.2.2.1 r⟩
  · intro r
    exact ⟨seven_list_mask_set_cover_bridge.2.2.2.2.1 r, seven_list_mask_set_cover_bridge.2.2.2.2.2.1 r⟩
  · intro r
    exact ⟨seven_list_mask_set_cover_bridge.2.2.2.2.2.2.1 r, seven_list_mask_set_cover_bridge.2.2.2.2.2.2.2.1 r⟩
  · intro r
    exact ⟨seven_list_mask_set_cover_bridge.2.2.2.2.2.2.2.2.1 r, seven_list_mask_set_cover_bridge.2.2.2.2.2.2.2.2.2.1 r⟩
  · intro r
    exact ⟨seven_list_mask_set_cover_bridge.2.2.2.2.2.2.2.2.2.2.1 r, seven_list_mask_set_cover_bridge.2.2.2.2.2.2.2.2.2.2.2.1 r⟩
  · intro r
    exact ⟨seven_list_mask_set_cover_bridge.2.2.2.2.2.2.2.2.2.2.2.2.1 r, seven_list_mask_set_cover_bridge.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r⟩
  · intro r
    exact ⟨seven_list_mask_set_cover_bridge.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r, seven_list_mask_set_cover_bridge.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 r⟩

theorem listed_in_block (q r : ℕ) (hr : r < 128)
    (h : SupportCert1521.minimal 127 (q+r) = true) :
    q+r ∈ SupportCert1521.maskPart q 128 := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩, h⟩

theorem full_listed (n : ℕ) (hn : n < 1024) (h : SupportCert1521.minimal 127 n = true) :
    n ∈ fullMasks := by
  revert h
  apply split_blocks (P := fun x => SupportCert1521.minimal 127 x = true → x ∈ fullMasks) _ n hn
  intro q
  fin_cases q
  · intro r hr
    have H := listed_in_block 0 r.val r.isLt hr
    rw [seven_list_full_support_mask_certificate.1] at H
    exact (by decide : ∀ x ∈ [7,25,42,52,76,82,97], x ∈ fullMasks) _ H
  · intro r hr
    have H := listed_in_block 128 r.val r.isLt hr
    rw [seven_list_full_support_mask_certificate.2.1] at H
    exact (by decide : ∀ x ∈ [131,137,138,140,146,161], x ∈ fullMasks) _ H
  · intro r hr
    have H := listed_in_block 256 r.val r.isLt hr
    rw [seven_list_full_support_mask_certificate.2.2.1] at H
    exact (by decide : ∀ x ∈ [266,276,280,321,328,336], x ∈ fullMasks) _ H
  · intro r hr
    have H := listed_in_block 384 r.val r.isLt hr
    rw [seven_list_full_support_mask_certificate.2.2.2.1] at H
    exact (by decide : ∀ x ∈ [385,392,400], x ∈ fullMasks) _ H
  · intro r hr
    have H := listed_in_block 512 r.val r.isLt hr
    rw [seven_list_full_support_mask_certificate.2.2.2.2.1] at H
    exact (by decide : ∀ x ∈ [517,529,545,552,560,592], x ∈ fullMasks) _ H
  · intro r hr
    have H := listed_in_block 640 r.val r.isLt hr
    rw [seven_list_full_support_mask_certificate.2.2.2.2.2.1] at H
    exact (by decide : ∀ x ∈ [641,648,656], x ∈ fullMasks) _ H
  · intro r hr
    have H := listed_in_block 768 r.val r.isLt hr
    rw [seven_list_full_support_mask_certificate.2.2.2.2.2.2.1] at H
    exact (by decide : ∀ x ∈ [769,776,784], x ∈ fullMasks) _ H
  · intro r hr
    have H := listed_in_block 896 r.val r.isLt hr
    rw [seven_list_full_support_mask_certificate.2.2.2.2.2.2.2] at H
    exact (by decide : ∀ x ∈ ([] : List ℕ), x ∈ fullMasks) _ H

theorem full_set_covers (n : ℕ) : Covers Finset.univ (decode n) ↔ setCovers 127 n := by
  have hall : ∀ j : Fin 7, member 127 j.val = true := by decide
  constructor
  · exact fun hc j _ => hc j (Finset.mem_univ _)
  · exact fun hc j _ => hc j (hall j)

theorem full_subset (T : Finset (Fin 10)) (hT : Minimal Finset.univ T) : T ∈ decoded fullMasks := by
  obtain ⟨n,rfl⟩ := decode_surj T
  have hh := full_bridge n.val n.isLt
  have hm : SupportCert1521.minimal 127 n.val = true := by
    change (covers 127 n.val && (List.range 10).all (fun i => !(member n.val i) || !(covers 127 (n.val - 2^i)))) = true
    apply Bool.and_eq_true_iff.mpr
    refine ⟨hh.1.mpr ((full_set_covers _).mp hT.1), List.all_eq_true.mpr ?_⟩
    intro j hj
    let i : Fin 10 := ⟨j,List.mem_range.mp hj⟩
    cases hc : member n.val j with
    | false => simp
    | true =>
      have hmem : i ∈ decode n.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
      have hbad := hT.2 i hmem
      have hn' : n.val - 2^j < 1024 := lt_of_le_of_lt (Nat.sub_le _ _) n.isLt
      have he := hh.2 i hc
      have hnot : covers 127 (n.val-2^j) ≠ true := by
        intro h
        have hcover := (full_set_covers _).mpr ((full_bridge _ hn').1.mp h)
        rw [show decode (n.val-2^j) = (decode n.val).erase i from he] at hcover
        exact hbad hcover
      simp [hnot]
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨n.val,full_listed _ n.isLt hm,rfl⟩)

end SevenListProfile

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
open SevenListProfile SupportMaskBridge1521
open SupportWeightCert1521 (fullMasks)

theorem seven_list_full_transversal_profile :
    finset_transversal_number (family Finset.univ) = 3 ∧
      uniform_minimal_transversal_weight 18 (family Finset.univ) = (8:ℝ)/27 := by
  constructor
  · apply number_eq _ _ (by decide) (by decide)
    · exact ⟨decode 7, by decide, by decide⟩
    · decide
  · rw [weight_eq]
    have hC : ∀ T ∈ decoded fullMasks, Minimal Finset.univ T := by decide
    have he : solutions Finset.univ = decoded fullMasks := by
      ext T
      simp only [solutions, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨full_subset T, hC T⟩
    rw [he, sum_eq (n := 1728) (by decide) (by decide)]
    norm_num
