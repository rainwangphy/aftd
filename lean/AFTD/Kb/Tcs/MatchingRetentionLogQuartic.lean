import AFTD.Prelude
import AFTD.Kb.Tcs.MatchingRetentionFilteredVariance
import AFTD.Kb.Tcs.MatchingRetentionLogCubic
import AFTD.Kb.Tcs.MatchingRetentionStableDeletions
import AFTD.Kb.Tcs.MatchingRetentionPivotalCap
import AFTD.Kb.Tcs.MatchingRetentionStableRanks
import AFTD.Kb.Tcs.BooleanAnalysisFlipBit
import AFTD.Kb.Tcs.BooleanAnalysisBoolCube
import AFTD.Kb.Tcs.BooleanAnalysisExpect
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionCubicBound
import AFTD.Kb.Tcs.BooleanAnalysisBooleanFunc
import AFTD.Kb.Tcs.HypergraphMatchingNumber

/-!
# matching_retention_log_quartic

Topic: combinatorics   Node: 66fcb7144676

Provenance: original. Related work: IN-3377, OP-4566. Multi-site variance argument toward arXiv:1801.05471 Conjecture 3. Compare arXiv:2603.18948 Theorem 1.2. Experiment 91353. Reuses the previous single-site spread argument for the first q+1 levels and the sparse fourth moment estimate.

On n>0 vertices let d be the number of masks retaining p disjoint edges in a hypergraph with nonempty edges and matching number at most p. Write N=2ⁿ. For nonnegative q and positive t,k with q+t≤p, assume k=1 or k³9ᵏtq(q+1)(q+2)≤24n(p+1). Then ktq(q+1)(q+2)d ≤ 24(n+ktq√n)(N−(p+1)d). Taking t about p/4 and q=p−t yields a denominator gain of order min(kp⁴/n,p²/√n).
-/

namespace Retain.Reserve.Multi
open Finset BooleanAnalysis
variable {V : Type} [DecidableEq V] {H : Finset (Finset V)} {W : Finset V} {p q : ℕ}

lemma spread_q (hq : q ≤ p) (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1)) (v : V) (m : ℝ) :
    (total H W p : ℝ) * ((q+1:ℝ)^3 - (q+1)) ≤
      12 * (∑ X ∈ W.powerset, (((min (level H X) q : ℕ) : ℝ) - m)^2) := by
  let F := fun j : ℕ => W.powerset.filter fun X => level H X = j
  let g := fun X : Finset V => (((min (level H X) q : ℕ) : ℝ)-m)^2
  have pair : Set.PairwiseDisjoint (↑(range (q+1)) : Set ℕ) F := by
    intro i _ j _ neq
    exact disjoint_left.mpr (fun _ u w => neq
      ((mem_filter.mp u).2.symm.trans (mem_filter.mp w).2))
  have one (j : ℕ) (hj : j ∈ range (q+1)) :
      (total H W p : ℝ) * ((j:ℝ)-m)^2 ≤ ∑ X ∈ F j, g X := by
    have lt := mem_range.mp hj
    have h := matching_retention_stable_ranks H W p hne hp v {j} (by simp; omega)
    rw [card_singleton,one_mul] at h
    have size : total H W p ≤ (F j).card := by
      refine h.trans (card_le_card ?_)
      intro X hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,mem_singleton.mp (mem_filter.mp hx).2.1⟩
    have e : (∑ X ∈ F j, g X) = ∑ _X ∈ F j, ((j:ℝ)-m)^2 := by
      refine sum_congr rfl fun X hx => ?_
      have l : level H X = j := (mem_filter.mp hx).2
      have c : min (level H X) q = j := by omega
      simp only [g,c]
    rw [e,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (sq_nonneg _)
  have h := sum_le_sum one
  rw [← mul_sum,← sum_biUnion pair] at h
  have all : (∑ X ∈ (range (q+1)).biUnion F, g X) ≤ ∑ X ∈ W.powerset, g X := by
    apply sum_le_sum_of_subset_of_nonneg
    · exact biUnion_subset.mpr (fun j _ => filter_subset _ _)
    · exact fun _ _ _ => sq_nonneg _
  have prog := progression (q+1) m
  push_cast at prog
  have c := mul_le_mul_of_nonneg_left prog
    (Nat.cast_nonneg (α := ℝ) (total H W p))
  rw [mul_left_comm (total H W p : ℝ) 12] at c
  exact c.trans (mul_le_mul_of_nonneg_left (h.trans all) (by norm_num))


def falling (H : Finset (Finset V)) (W : Finset V) (q : ℕ) (X : Finset V) :=
  W.filter fun i => min (level H (X.erase i)) q < min (level H X) q

lemma touched (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1))
    (U : Finset V) (hu : U.card + q ≤ p) :
    ((Retain.Multi.hits W.powerset (falling H W q) U).card : ℝ) ≤
      (2:ℝ)^W.card - (p+1:ℝ) * total H W p := by
  let F := W.powerset.filter fun Y => min (level H (Y \ U)) q = min (level H Y) q
  have h : (p+1) * total H W p ≤ F.card := matching_retention_stable_deletions H W p q hne hp U hu
  have d : Disjoint (Retain.Multi.hits W.powerset (falling H W q) U) F := by
    apply disjoint_left.mpr
    intro X x y
    have a := (mem_filter.mp x).2
    have eq := (mem_filter.mp y).2
    apply a
    apply disjoint_left.mpr
    intro i hi ui
    have m : level H (X \ U) ≤ level H (X.erase i) := by
      apply grow (H := H) (X := X \ U) (k := level H (X \ U)) le_rfl
      exact fun j hj => mem_erase.mpr ⟨fun e => (mem_sdiff.mp hj).2 (e.symm ▸ ui), (mem_sdiff.mp hj).1⟩
    exact (not_lt_of_ge (eq ▸ min_le_min_right q m)) (mem_filter.mp hi).2
  have b := card_le_card (union_subset
    (show Retain.Multi.hits W.powerset (falling H W q) U ⊆ W.powerset from filter_subset _ _)
    (show F ⊆ W.powerset from filter_subset _ _))
  rw [card_union_of_disjoint d,card_powerset] at b
  apply le_sub_iff_add_le.mpr
  exact_mod_cast (Nat.add_le_add_left h _).trans b

variable {n : ℕ}

lemma falling_eq (H : Finset (Finset (Fin n))) (q : ℕ) (i : Fin n) (x : BoolCube n) :
    (min (level H (mask x)) q : ℕ) - (pulse (fun y => falling H univ q (mask y)) i x : ℝ) =
    (min (level H ((mask x).erase i)) q : ℕ) := by
  have a := lose_one H (mask x) i
  by_cases h : min (level H ((mask x).erase i)) q < min (level H (mask x)) q
  · have m : i ∈ falling H univ q (mask x) := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [pulse, if_pos m, show min (level H (mask x)) q =
      min (level H ((mask x).erase i)) q + 1 by omega]
    push_cast
    ring
  · have m : i ∉ falling H univ q (mask x) := fun h' => h (mem_filter.mp h').2
    rw [pulse,if_neg m,sub_zero, show min (level H (mask x)) q =
      min (level H ((mask x).erase i)) q by omega]

end Retain.Reserve.Multi

namespace Retain.Reserve.Multi
open Finset BooleanAnalysis
variable {n p q t k : ℕ}

lemma one_touch (H : Finset (Finset (Fin n))) (q : ℕ) (i : Fin n) :
    (2:ℝ)^n * expect (pulse (fun x => falling H univ q (mask x)) i) =
      ((Retain.Multi.hits univ.powerset (falling H univ q) {i}).card : ℝ) := by
  unfold pulse
  rw [expect_mask n (fun X => if i ∈ falling H univ q X then 1 else 0),← sum_filter]
  simp [Retain.Multi.hits]

lemma main_step (H : Finset (Finset (Fin n))) (hn : 0 < n)
    (hqt : t + q ≤ p) (ht : 0 < t) (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H univ (p+1))
    (hs : ∀ i, k = 1 ∨ (k : ℝ)^2 * (9 : ℝ)^k *
      expect (pulse (fun x => falling H univ q (mask x)) i) ≤ 1) :
    (k : ℝ) * t * q * (q+1) * (q+2) * total H univ p ≤
      24 * ((n : ℝ) + t * (k * (q : ℝ) * Real.sqrt n)) *
        ((2:ℝ)^n - (p+1:ℝ) * total H univ p) := by
  let D := (2:ℝ)^n - (p+1:ℝ) * total H univ p
  let L := (k : ℝ) * q * Real.sqrt n
  let B := falling H univ q
  let f : BooleanFunc n := fun x => (min (level H (mask x)) q : ℕ)
  have hf : ∀ x, 0 ≤ f x ∧ f x ≤ q := fun x => ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (min_le_right _ _)⟩
  have hd : ∀ i x, f x - pulse (fun y => B (mask y)) i x =
      f (flipBit x i) - pulse (fun y => B (mask y)) i (flipBit x i) := by
    intro i x
    unfold f B
    rw [falling_eq,falling_eq]
    rcases mask_flip_cases x i with e|e <;> rw [e,Finset.erase_idem]
  have a := matching_retention_filtered_variance f (fun y => B (mask y)) k
    (q := (q:ℝ)) (Nat.cast_nonneg _) hf hd hs
  have c := mul_le_mul_of_nonneg_left a (by positivity : (0:ℝ) ≤ 2^n)
  rw [mul_left_comm,mul_left_comm ((2:ℝ)^n) 2] at c
  let M := expect f
  let G := fun X => ((min (level H X) q : ℕ) - M)^2
  let A := fun X => min ((B X).card : ℝ) L
  rw [expect_mask n G, expect_mask n A] at c
  have u : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  have h := matching_retention_pivotal_cap univ.powerset univ B u t L D
    (by unfold L; positivity) (fun U _ hu => by
      simpa only [card_univ,Fintype.card_fin] using touched (q := q) hne hp U (by omega))
  simp only [Retain.Multi.cap,inter_univ,card_univ,Fintype.card_fin] at h
  change (t : ℝ) * (∑ X ∈ univ.powerset, A X) ≤ ((n:ℝ) + t * L) * D at h
  have z := spread_q (q := q) (by omega) hne hp ⟨0,hn⟩ M
  change (total H univ p : ℝ) * ((q+1:ℝ)^3 - (q+1)) ≤
    12 * (∑ X ∈ univ.powerset, G X) at z
  change _ ≤ 24 * ((n:ℝ) + t * L) * D
  linarith only [mul_le_mul_of_nonneg_left z (by positivity : (0:ℝ) ≤ k * (t:ℝ)),
    mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α := ℝ) t),h]

end Retain.Reserve.Multi

open Finset BooleanAnalysis Retain Retain.Reserve Retain.Reserve.Multi in
/-- On n>0 vertices let d be the number of masks retaining p disjoint edges in a hypergraph with nonempty edges and matching number at most p. Write N=2ⁿ. For nonnegative q and positive t,k with q+t≤p, assume k=1 or k³9ᵏtq(q+1)(q+2)≤24n(p+1). Then ktq(q+1)(q+2)d ≤ 24(n+ktq√n)(N−(p+1)d). Taking t about p/4 and q=p−t yields a denominator gain of order min(kp⁴/n,p²/√n). -/
theorem matching_retention_log_quartic {n : ℕ} (H : Finset (Finset (Fin n))) (p q t k : ℕ)
    (hn : 0 < n) (hqt : t + q ≤ p) (ht : 0 < t) (hk : 0 < k)
    (bound : k = 1 ∨ k^3 * 9^k * t * q * (q+1) * (q+2) ≤ 24*n*(p+1))
    (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H univ (p+1)) :
    (k : ℝ) * t * q * (q+1) * (q+2) * total H univ p ≤
      24 * ((n : ℝ) + t * (k * (q : ℝ) * Real.sqrt n)) *
        ((2:ℝ)^n - (p+1:ℝ) * total H univ p) := by
  by_cases h : ∀ i, k = 1 ∨ (k : ℝ)^2 * (9 : ℝ)^k *
      expect (pulse (fun x => falling H univ q (mask x)) i) ≤ 1
  · exact main_step H hn hqt ht hne hp h
  push Not at h
  obtain ⟨i,ne,e⟩ := h
  let d := (total H univ p : ℝ)
  let D := (2:ℝ)^n - (p+1:ℝ) * d
  let r := (k : ℝ)^2 * (9 : ℝ)^k
  have a := touched (q := q) hne hp {i} (by rw [card_singleton]; omega)
  rw [card_univ,Fintype.card_fin,← one_touch] at a
  have d0 : 0 ≤ D := by
    unfold D d
    rw [one_touch] at a
    exact (Nat.cast_nonneg _).trans a
  have b : (2:ℝ)^n ≤ r * D := by
    refine (le_trans ?_ (mul_le_mul_of_nonneg_left a (by unfold r; positivity)))
    rw [mul_left_comm r]
    exact le_mul_of_one_le_right (by positivity) e.le
  have c : (k : ℝ)^3 * (9 : ℝ)^k * t * q * (q+1) * (q+2) ≤
      24 * n * (p+1:ℝ) := by exact_mod_cast bound.resolve_left ne
  have z : (p+1:ℝ) * d ≤ r * D := by
    refine le_trans (le_of_sub_nonneg ?_) b
    exact d0
  change _ ≤ 24 * ((n : ℝ) + t * (k * (q : ℝ) * Real.sqrt n)) * D
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num)) d0)
  apply le_of_mul_le_mul_left _ (by unfold r; positivity : 0 < r)
  change r * ((k : ℝ) * t * q * (q+1) * (q+2) * d) ≤ _
  have w := mul_le_mul_of_nonneg_right c (by unfold d; positivity : 0 ≤ d)
  have v := mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 24 * (n:ℝ))
  unfold r at v ⊢
  linarith only [w,v]
