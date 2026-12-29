import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionOneMixed
import AFTD.Kb.Tcs.MatchingRetentionLabelCount
import AFTD.Kb.Tcs.MatchingRetentionSignatureSum
import AFTD.Kb.Tcs.MatchingRetentionMarkedColors
import AFTD.Kb.Tcs.MatchingRetentionColorSum

/-!
# matching_retention_fractional_coloring

Topic: combinatorics   Node: 83034070be7c

Provenance: original. Related work: IN-3305, OP-4566. Partial bound toward arXiv:1801.05471 Conjecture 3. Compare Theorem 4 there, arXiv:2603.18948 Theorem 1.2, and the independent event comparison in arXiv:1905.02883 Theorem 1. Uses split labels from matching_retention_label_count. Experiment 89815.

Let H be a finite hypergraph with nonempty edges and W a finite set of vertices. Let p and b be natural numbers. Assume W contains no packing of p+1 disjoint edges. Assign each edge a set of exactly b colors from a finite set Q so that disjoint edges receive disjoint sets of colors. For every real t at least zero, set z = 2(t+1)^b−1. Multiply the number of subsets of W containing p disjoint edges of H by the factor z^p + p z^(p−1), with natural subtraction in the exponent. The result is at most (t+1)^|Q| times 2^|W|.
-/

open Finset Retain in
theorem matching_retention_fractional_coloring {V C : Type} [DecidableEq V] [DecidableEq C]
    (H : Finset (Finset V)) (W : Finset V) (p b : ℕ)
    (Q : Finset C) (c : Finset V → Finset C) (t : ℝ) (ht : 0 ≤ t)
    (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1))
    (hc : ∀ e ∈ H, ∀ f ∈ H, Disjoint e f → Disjoint (c e) (c f))
    (hb : ∀ e ∈ H, c e ⊆ Q ∧ (c e).card = b) :
    let z := 2*(t+1)^b-1
    (z^p + p * z^(p-1)) * (total H W p : ℝ) ≤ (t+1)^Q.card * 2^W.card := by
  classical
  let z := 2*(t+1)^b-1
  let T := W.powerset.filter fun X => Pack H X p
  have witnesses : ∀ X ∈ T, ∃ M : Finset (Finset V),
      Retain.Cuts.fits H X M ∧ M.card = p := by
    intro X hx
    obtain ⟨_,h⟩ := mem_filter.mp hx
    obtain ⟨M,le,hM,d⟩ := pack_iff.mp h
    obtain ⟨L,s,eq⟩ := exists_subset_card_eq le
    exact ⟨L,⟨fun e he => hM e (s he),
      fun e he a ha => d e (s he) a (s ha)⟩,eq⟩
  choose! M hm using witnesses
  let U := fun X => (M X).biUnion c
  let g := fun (X : Finset V) (S : Finset C) =>
    t^S.card * (Retain.Palette.score c S (M X) : ℝ)
  have row : ∀ X ∈ T, (∑ S ∈ Q.powerset, if S ⊆ U X then g X S else 0) =
      z^p + p * z^(p-1) := by
    intro X hx
    obtain ⟨f,d⟩ := hm X hx
    have u : U X ⊆ Q := biUnion_subset.mpr fun e he => (hb e (f.1 e he).1).1
    have eq : (Q.powerset.filter fun S => S ⊆ U X) = (U X).powerset := by
      ext S
      simp only [mem_filter,mem_powerset]
      exact and_iff_right_of_imp fun h => h.trans u
    rw [← sum_filter,eq]
    have h := matching_retention_color_sum H X c (M X) b t hc f
      (fun e he => (hb e (f.1 e he).1).2)
    rw [d] at h
    exact h
  have col (S : Finset C) :
      (∑ X ∈ T, if S ⊆ U X then g X S else 0) ≤ t^S.card * 2^W.card := by
    rw [← sum_filter]
    let R := T.filter fun X => S ⊆ U X
    have k := matching_retention_marked_colors H W p c hne hp hc S R
      ((filter_subset _ _).trans (filter_subset _ _)) M (by
        intro X hx
        obtain ⟨h,u⟩ := mem_filter.mp hx
        exact ⟨(hm X h).1,(hm X h).2,u⟩)
    have k' : (∑ X ∈ R, (Retain.Palette.score c S (M X) : ℝ)) ≤ 2^W.card := by
      exact_mod_cast k
    change (∑ X ∈ R, t^S.card * (Retain.Palette.score c S (M X) : ℝ)) ≤ _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left k' (pow_nonneg ht _)
  calc
    _ = ∑ _X ∈ T, (z^p + p * z^(p-1)) := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      rfl
    _ = ∑ X ∈ T, ∑ S ∈ Q.powerset, if S ⊆ U X then g X S else 0 :=
      sum_congr rfl (fun X hx => (row X hx).symm)
    _ ≤ ∑ S ∈ Q.powerset, t^S.card * 2^W.card := by
      rw [sum_comm]
      exact sum_le_sum fun S _ => col S
    _ = _ := by rw [← sum_mul, Retain.Palette.binomial]
