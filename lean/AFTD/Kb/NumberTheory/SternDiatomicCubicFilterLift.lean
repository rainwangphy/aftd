import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicFilteredTwoLifts
import AFTD.Kb.NumberTheory.SternDiatomicShiftOneDensity
import AFTD.Kb.NumberTheory.SternDiatomicDyadicComplementaryLifts
import AFTD.Kb.NumberTheory.SternDiatomicUnshiftedLift
import AFTD.Kb.NumberTheory.SternDiatomicDoublePair
import AFTD.Kb.Tcs.M
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges

/-!
# stern_diatomic_cubic_filter_lift

Topic: elementary_number_theory   Node: b3ed44df6b66

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Intermediate reduction for the dyadic shift criterion.

For each natural k there are lists u,v satisfying the binary pair conditions at k such that the sum of M(v,v,j) over j from two to eight weighted by 1,3,6,7,6,3,1 is divisible by eight. M sums the shifted diatomic moments over the two lists with multiplicity.
-/

private def stern_diatomic_cubic_filter_lift_F (v : List ℕ) : ℤ :=
  DiatomicOrigin.M v v 2 + 3 * DiatomicOrigin.M v v 3 + 6 * DiatomicOrigin.M v v 4 +
    7 * DiatomicOrigin.M v v 5 + 6 * DiatomicOrigin.M v v 6 +
    3 * DiatomicOrigin.M v v 7 + DiatomicOrigin.M v v 8

private def stern_diatomic_cubic_filter_lift_G (v : List ℕ) : ℤ :=
  6 * DiatomicOrigin.M v v 3 + 2 * DiatomicOrigin.M v v 4 +
    6 * DiatomicOrigin.M v v 5 + 6 * DiatomicOrigin.M v v 6 +
    2 * DiatomicOrigin.M v v 7 + 6 * DiatomicOrigin.M v v 8

private lemma stern_diatomic_cubic_filter_lift_sd0 : sternDiatomic 0 = 0 := by
  unfold sternDiatomic; rfl

private lemma stern_diatomic_cubic_filter_lift_sd1 : sternDiatomic 1 = 1 := by
  unfold sternDiatomic; rfl

private lemma stern_diatomic_cubic_filter_lift_sd2 : sternDiatomic 2 = 1 := by
  rw [(stern_diatomic_double_pair 1).1, stern_diatomic_cubic_filter_lift_sd1]

private lemma stern_diatomic_cubic_filter_lift_sd3 : sternDiatomic 3 = 2 := by
  rw [(stern_diatomic_double_pair 1).2, stern_diatomic_cubic_filter_lift_sd1,
    stern_diatomic_cubic_filter_lift_sd2]

private lemma stern_diatomic_cubic_filter_lift_sd4 : sternDiatomic 4 = 1 := by
  rw [(stern_diatomic_double_pair 2).1, stern_diatomic_cubic_filter_lift_sd2]

private lemma stern_diatomic_cubic_filter_lift_sd5 : sternDiatomic 5 = 3 := by
  rw [(stern_diatomic_double_pair 2).2, stern_diatomic_cubic_filter_lift_sd2,
    stern_diatomic_cubic_filter_lift_sd3]

private lemma stern_diatomic_cubic_filter_lift_sd6 : sternDiatomic 6 = 2 := by
  rw [(stern_diatomic_double_pair 3).1, stern_diatomic_cubic_filter_lift_sd3]

private lemma stern_diatomic_cubic_filter_lift_sd7 : sternDiatomic 7 = 3 := by
  rw [(stern_diatomic_double_pair 3).2, stern_diatomic_cubic_filter_lift_sd3,
    stern_diatomic_cubic_filter_lift_sd4]

private lemma stern_diatomic_cubic_filter_lift_sd8 : sternDiatomic 8 = 1 := by
  rw [(stern_diatomic_double_pair 4).1, stern_diatomic_cubic_filter_lift_sd4]

private lemma stern_diatomic_cubic_filter_lift_F_zero :
    (8 : ℤ) ∣ stern_diatomic_cubic_filter_lift_F [0] := by
  simp only [stern_diatomic_cubic_filter_lift_F, DiatomicOrigin.M,
    DiatomicPair.L, DiatomicPair.S, DiatomicLift.s]
  simp [stern_diatomic_cubic_filter_lift_sd2, stern_diatomic_cubic_filter_lift_sd3,
    stern_diatomic_cubic_filter_lift_sd4, stern_diatomic_cubic_filter_lift_sd5,
    stern_diatomic_cubic_filter_lift_sd6, stern_diatomic_cubic_filter_lift_sd7,
    stern_diatomic_cubic_filter_lift_sd8]

private lemma stern_diatomic_cubic_filter_lift_G_zero :
    (8 : ℤ) ∣ stern_diatomic_cubic_filter_lift_G [0] := by
  simp only [stern_diatomic_cubic_filter_lift_G, DiatomicOrigin.M,
    DiatomicPair.L, DiatomicPair.S, DiatomicLift.s]
  simp [stern_diatomic_cubic_filter_lift_sd3, stern_diatomic_cubic_filter_lift_sd4,
    stern_diatomic_cubic_filter_lift_sd5, stern_diatomic_cubic_filter_lift_sd6,
    stern_diatomic_cubic_filter_lift_sd7, stern_diatomic_cubic_filter_lift_sd8]

private lemma stern_diatomic_cubic_filter_lift_G_E_zero :
    (8 : ℤ) ∣ stern_diatomic_cubic_filter_lift_G (DiatomicPair.E [0]) := by
  simp only [stern_diatomic_cubic_filter_lift_G, DiatomicOrigin.ee, Nat.reduceAdd,
    DiatomicOrigin.n7, DiatomicOrigin.n8, DiatomicOrigin.n9,
    DiatomicOrigin.n10, DiatomicOrigin.n11, DiatomicOrigin.n12,
    DiatomicOrigin.n13, DiatomicOrigin.n14, DiatomicOrigin.n15, DiatomicOrigin.n16]
  simp only [DiatomicOrigin.M, DiatomicPair.L, DiatomicPair.S, DiatomicLift.s]
  simp [stern_diatomic_cubic_filter_lift_sd3, stern_diatomic_cubic_filter_lift_sd4,
    stern_diatomic_cubic_filter_lift_sd5, stern_diatomic_cubic_filter_lift_sd6,
    stern_diatomic_cubic_filter_lift_sd7, stern_diatomic_cubic_filter_lift_sd8]

private lemma stern_diatomic_cubic_filter_lift_F_O
    (u v : List ℕ) (h : DiatomicCount.Valid u v) :
    (8 : ℤ) ∣ stern_diatomic_cubic_filter_lift_F (DiatomicPair.O u v) := by
  have h1 : (8:ℤ) ∣ DiatomicCount.rel1 u v := h.h1
  have h4 : (8:ℤ) ∣ DiatomicCount.rel4 u v := h.h4
  have h6 : (8:ℤ) ∣ DiatomicCount.rel6 u v := h.h6
  have h11 : (8:ℤ) ∣ DiatomicCount.rel11 u v := h.h11
  have h12 : (8:ℤ) ∣ DiatomicCount.rel12 u v := h.h12
  have h14 : (8:ℤ) ∣ DiatomicCount.rel14 u v := h.h14
  simp only [DiatomicCount.rel1, DiatomicCount.rel4, DiatomicCount.rel6,
    DiatomicCount.rel11, DiatomicCount.rel12, DiatomicCount.rel14]
    at h1 h4 h6 h11 h12 h14
  simp only [stern_diatomic_cubic_filter_lift_F, DiatomicOrigin.oo,
    DiatomicOrigin.n2, DiatomicOrigin.n3, DiatomicOrigin.n4, DiatomicOrigin.n5,
    DiatomicOrigin.n6, DiatomicOrigin.n7, DiatomicOrigin.n8]
  omega

private lemma stern_diatomic_cubic_filter_lift_G_O
    (u v : List ℕ) (h : DiatomicCount.Valid u v)
    (hg : (8 : ℤ) ∣ stern_diatomic_cubic_filter_lift_G v) :
    (8 : ℤ) ∣ stern_diatomic_cubic_filter_lift_G (DiatomicPair.O u v) := by
  have h1 : (8:ℤ) ∣ DiatomicCount.rel1 u v := h.h1
  have h2 : (8:ℤ) ∣ DiatomicCount.rel2 u v := h.h2
  have h6 : (8:ℤ) ∣ DiatomicCount.rel6 u v := h.h6
  have h9 : (8:ℤ) ∣ DiatomicCount.rel9 u v := h.h9
  have h10 : (8:ℤ) ∣ DiatomicCount.rel10 u v := h.h10
  have h11 : (8:ℤ) ∣ DiatomicCount.rel11 u v := h.h11
  have h12 : (8:ℤ) ∣ DiatomicCount.rel12 u v := h.h12
  have h13 : (8:ℤ) ∣ DiatomicCount.rel13 u v := h.h13
  have h14 : (8:ℤ) ∣ DiatomicCount.rel14 u v := h.h14
  simp only [DiatomicCount.rel1, DiatomicCount.rel2, DiatomicCount.rel6,
    DiatomicCount.rel9, DiatomicCount.rel10, DiatomicCount.rel11,
    DiatomicCount.rel12, DiatomicCount.rel13, DiatomicCount.rel14]
    at h1 h2 h6 h9 h10 h11 h12 h13 h14
  simp only [stern_diatomic_cubic_filter_lift_G] at hg
  simp only [stern_diatomic_cubic_filter_lift_G, DiatomicOrigin.oo,
    DiatomicOrigin.n3, DiatomicOrigin.n4, DiatomicOrigin.n5,
    DiatomicOrigin.n6, DiatomicOrigin.n7, DiatomicOrigin.n8]
  omega

private lemma stern_diatomic_cubic_filter_lift_F_E
    (v : List ℕ)
    (hg : (8 : ℤ) ∣ stern_diatomic_cubic_filter_lift_G v) :
    (8 : ℤ) ∣ stern_diatomic_cubic_filter_lift_F (DiatomicPair.E v) := by
  simp only [stern_diatomic_cubic_filter_lift_G] at hg
  simp only [stern_diatomic_cubic_filter_lift_F, DiatomicOrigin.ee, Nat.reduceAdd,
    DiatomicOrigin.n6, DiatomicOrigin.n7, DiatomicOrigin.n8, DiatomicOrigin.n9,
    DiatomicOrigin.n10, DiatomicOrigin.n11, DiatomicOrigin.n12,
    DiatomicOrigin.n13, DiatomicOrigin.n14, DiatomicOrigin.n15, DiatomicOrigin.n16]
  omega

private lemma stern_diatomic_cubic_filter_lift_G_E
    (u v : List ℕ) (h : DiatomicCount.Valid u v)
    (hg : (8 : ℤ) ∣ stern_diatomic_cubic_filter_lift_G v) :
    (8 : ℤ) ∣ stern_diatomic_cubic_filter_lift_G (DiatomicPair.E v) := by
  have h11 : (8:ℤ) ∣ DiatomicCount.rel11 u v := h.h11
  have h12 : (8:ℤ) ∣ DiatomicCount.rel12 u v := h.h12
  have h14 : (8:ℤ) ∣ DiatomicCount.rel14 u v := h.h14
  simp only [DiatomicCount.rel11, DiatomicCount.rel12, DiatomicCount.rel14]
    at h11 h12 h14
  simp only [stern_diatomic_cubic_filter_lift_G] at hg
  simp only [stern_diatomic_cubic_filter_lift_G, DiatomicOrigin.ee, Nat.reduceAdd,
    DiatomicOrigin.n7, DiatomicOrigin.n8, DiatomicOrigin.n9,
    DiatomicOrigin.n10, DiatomicOrigin.n11, DiatomicOrigin.n12,
    DiatomicOrigin.n13, DiatomicOrigin.n14, DiatomicOrigin.n15, DiatomicOrigin.n16]
  omega

private lemma stern_diatomic_cubic_filter_lift_aux :
    ∀ k : ℕ, 1 ≤ k → ∃ u v : List ℕ, DiatomicPair.Pair k u v ∧
      DiatomicCount.Valid u v ∧
      (8 : ℤ) ∣ stern_diatomic_cubic_filter_lift_F v ∧
      (8 : ℤ) ∣ stern_diatomic_cubic_filter_lift_G v := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hk1 : k = 1
    · subst k
      refine ⟨[0], DiatomicPair.E [0], ?_, ?_, ?_, ?_⟩
      · simpa [DiatomicPair.O] using DiatomicPair.Pair.oddPair DiatomicPair.start
      · exact DiatomicCount.initial
      · exact stern_diatomic_cubic_filter_lift_F_E [0]
          stern_diatomic_cubic_filter_lift_G_zero
      · exact stern_diatomic_cubic_filter_lift_G_E_zero
    · have hk2 : 2 ≤ k := by omega
      have hmod_lt : k % 2 < 2 := Nat.mod_lt k (by norm_num)
      have hdecomp : 2 * (k / 2) + k % 2 = k := by
        have h := Nat.div_add_mod k 2
        omega
      have hmpos : 1 ≤ k / 2 := by omega
      have hmlt : k / 2 < k := by omega
      rcases ih (k / 2) hmlt hmpos with ⟨u, v, hpair, hvalid, hF, hG⟩
      have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hmod with hmod0 | hmod1
      · have hkeq : k = 2 * (k / 2) := by omega
        refine ⟨DiatomicPair.E u, DiatomicPair.O u v, ?_, ?_, ?_, ?_⟩
        · rw [hkeq]
          exact DiatomicPair.Pair.evenPair hpair
        · exact DiatomicCount.Valid.left hvalid
        · exact stern_diatomic_cubic_filter_lift_F_O u v hvalid
        · exact stern_diatomic_cubic_filter_lift_G_O u v hvalid hG
      · have hkeq : k = 2 * (k / 2) + 1 := by omega
        refine ⟨DiatomicPair.O u v, DiatomicPair.E v, ?_, ?_, ?_, ?_⟩
        · rw [hkeq]
          exact DiatomicPair.Pair.oddPair hpair
        · exact DiatomicCount.Valid.right hvalid
        · exact stern_diatomic_cubic_filter_lift_F_E v hG
        · exact stern_diatomic_cubic_filter_lift_G_E u v hvalid hG

theorem stern_diatomic_cubic_filter_lift (k : ℕ) :
    ∃ u v : List ℕ, DiatomicPair.Pair k u v ∧
      (8:ℤ) ∣ DiatomicOrigin.M v v 2 + 3*DiatomicOrigin.M v v 3 + 6*DiatomicOrigin.M v v 4 +
        7*DiatomicOrigin.M v v 5 + 6*DiatomicOrigin.M v v 6 + 3*DiatomicOrigin.M v v 7 +
        DiatomicOrigin.M v v 8 := by
  by_cases hk0 : k = 0
  · subst k
    refine ⟨[], [0], DiatomicPair.start, ?_⟩
    exact stern_diatomic_cubic_filter_lift_F_zero
  · have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)
    rcases stern_diatomic_cubic_filter_lift_aux k hk1 with
      ⟨u, v, hpair, hvalid, hF, hG⟩
    exact ⟨u, v, hpair, hF⟩
