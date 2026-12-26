import AFTD.Prelude
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.ColoringProfileIntermediateAlphabetUpperBound
import AFTD.Kb.Tcs.ColoringProfileIntermediateAlphabetLowerBound
import AFTD.Kb.Tcs.ColoringProfileIntermediateAlphabetStability

/-!
# coloring_profile_intermediate_alphabet_cut_law

Topic: information   Node: 9a029e0e3974

Provenance: original. Related work: Yu, Ge and Schwartz, On the Maximum Capacity of Coloring Channel Sequences, arXiv:2612.29650, Problem 1, Theorems 7, 10 and 11 and §VI. The uniform asymptotic law with a cut constant and stability is proposed here.

For every real ε > 0 there exist a real δ > 0 and a natural N ≥ 1 such that the following holds for all positive integers q,t and integers c ≥ 3 with t ≤ binomial(q,c), Nq ≤ ct and N c² t ≤ q². Set B = floor(c²/4) times t, viewed as real. A profile is a finite set F of t distinct c-element subsets of Fin q. Unused letters are allowed. For any real r with IsGraphIndepRadius (coloring_profile_covered_graph F) r, write S = B r exp(q r). This radius uses the entire graph on Fin q, joining distinct letters that occur together in a row. First, some such profile and radius satisfy S ≤ (1+ε)q. Second, for every such profile and every such radius, S ≥ (1−ε)q. Moreover, if S ≤ (1+δ)q, let H be all x in Fin q for which r times (q minus the cardinality of the union of the rows containing x) is at most ε. Then q times the cardinality of H is at least (1−ε)B. All comparisons involving r, δ, ε or B are in the reals.
-/

theorem coloring_profile_intermediate_alphabet_cut_law :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 1 ≤ N ∧
      ∀ q t c : ℕ, 0 < q → 0 < t → 3 ≤ c → t ≤ Nat.choose q c →
        N * q ≤ c * t → N * c ^ 2 * t ≤ q ^ 2 →
        let B : ℝ := ((c ^ 2 / 4 * t : ℕ) : ℝ)
        (∃ (F : Finset (Finset (Fin q))) (r : ℝ),
          F.card = t ∧ (∀ I ∈ F, I.card = c) ∧
          IsGraphIndepRadius (coloring_profile_covered_graph F) r ∧
          B * r * Real.exp (q * r) ≤ (1 + ε) * q) ∧
        (∀ F : Finset (Finset (Fin q)), F.card = t → (∀ I ∈ F, I.card = c) →
          ∀ r : ℝ, IsGraphIndepRadius (coloring_profile_covered_graph F) r →
          (1 - ε) * q ≤ B * r * Real.exp (q * r) ∧
          (B * r * Real.exp (q * r) ≤ (1 + δ) * q →
            let H := Finset.univ.filter (fun x : Fin q =>
              ((q : ℝ) - ((F.filter (fun I => x ∈ I)).biUnion id).card) * r ≤ ε)
            (1 - ε) * B ≤ (H.card : ℝ) * q)) := by
  intro ε hp
  obtain ⟨u,hu,U⟩ := coloring_profile_intermediate_alphabet_upper_bound ε hp
  obtain ⟨l,hl,L⟩ := coloring_profile_intermediate_alphabet_lower_bound ε hp
  obtain ⟨δ,d,s,hs,S⟩ := coloring_profile_intermediate_alphabet_stability ε hp
  let n := max (max u l) s
  refine ⟨δ,d,n,by unfold n; omega,?_⟩
  intro q t c hq ht hc htq big small B
  have large (i : ℕ) (hi : i ≤ n) : i*q ≤ c*t := (Nat.mul_le_mul_right q hi).trans big
  have sparse (i : ℕ) (hi : i ≤ n) : i*c^2*t ≤ q^2 :=
    (Nat.mul_le_mul_right t (Nat.mul_le_mul_right (c^2) hi)).trans small
  have un : u ≤ n := le_trans (le_max_left _ l) (le_max_left _ s)
  have ln : l ≤ n := le_trans (le_max_right u _) (le_max_left _ s)
  have sn : s ≤ n := le_max_right _ _
  refine ⟨U q t c hq ht hc htq (large u un) (sparse u un),?_⟩
  intro F ft fc r rad
  exact ⟨L q t c hq ht hc htq (large l ln) (sparse l ln) F ft fc r rad,
    S q t c hq ht hc htq (large s sn) (sparse s sn) F ft fc r rad⟩
