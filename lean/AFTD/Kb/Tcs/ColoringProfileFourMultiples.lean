import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileFourContactOptimum
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.ColoringProfileAnchorCost
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.IsGraphIndepRadius

/-!
# coloring_profile_four_multiples

Topic: information   Node: e15313fcb9b4

Provenance: original. Related work: OP-4256, IN-3233, toward coloring_profile_projection_adjacent and coloring_profile_nested_shared_optimum. Starting from arXiv:2612.27023 Theorem IV.13, arXiv:2612.29650 Theorem 11, and the OP-3937 vertex deletion method. Specialize the four-row contact theorem with prefix load 35n, common load 41n and budget 1/36. The derivatives of the active prefix and diagonal comparisons both vanish. The loads 35n,41n,40n contradict successive unit updates in increasing size order. This works for every positive multiplier, with no finite search.

For a natural number n with 0<n, let s be the four sizes (77n,125n,149n,167n) indexed by Fin 4 in that order and put z=1/(252n) as a real number. Three claims hold. First, there are no real B,C,D with ColoringProjection.Allows z 0 B (s 0), ColoringProjection.Allows z B C (s 1), ColoringProjection.Allows z C D (s 2), and D≤1−(s 3)z. Here ColoringProjection.Allows z E L m means a unit update at radius parameter z from budget E to budget L on a row of size m. Second, for some natural q there exists an injective row family A from Fin 4 to finite subsets of Fin q, with each row k of cardinality s k and the union of all rows equal to the whole alphabet. Its covered graph on the image of A has IsGraphIndepRadius z, and ColoringAnchor.nested A holds, meaning that the supports of shared letters are pairwise comparable by inclusion. Third, for every natural q, every row family D from Fin 4 to finite subsets of Fin q with the same respective cardinalities and every real r satisfying IsGraphIndepRadius for the covered graph of the image of D, we have z≤r. There are no other conditions on D.
-/

open ColoringAnchor in
theorem coloring_profile_four_multiples (n : ℕ) (hn : 0 < n) :
    let s : Fin 4 → ℕ := ![77*n,125*n,149*n,167*n]
    let z : ℝ := 1/(252*(n:ℝ))
    (¬ ∃ B C D : ℝ, ColoringProjection.Allows z 0 B (s 0) ∧
      ColoringProjection.Allows z B C (s 1) ∧ ColoringProjection.Allows z C D (s 2) ∧
      D ≤ 1-(s 3:ℝ)*z) ∧
    (∃ (q : ℕ) (A : Fin 4 → Finset (Fin q)), Function.Injective A ∧
      (∀ k, (A k).card = s k) ∧ Finset.univ.biUnion A = Finset.univ ∧
      IsGraphIndepRadius (coloring_profile_covered_graph (Finset.univ.image A)) z ∧
      ColoringAnchor.nested A) ∧
    ∀ (q : ℕ) (D : Fin 4 → Finset (Fin q)), (∀ k, (D k).card = s k) →
      ∀ r : ℝ, IsGraphIndepRadius (coloring_profile_covered_graph (Finset.univ.image D)) r → z ≤ r := by
  intro s z
  have pos : 0 < z := by unfold z; positivity
  have nz : (n:ℝ) ≠ 0 := by positivity
  have sc (i : ℕ) : ((i*n:ℕ):ℝ)*z = (i:ℝ)/252 := by
    rw [Nat.cast_mul]
    unfold z
    field_simp
  have zl : z ≤ 1/252 := by
    unfold z
    have one : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have size (i : Fin 4) : 2 ≤ s i := by
    fin_cases i <;> norm_num [s] <;> omega
  have a : s 0 = 77*n := rfl
  have b : s 1 = 125*n := rfl
  have c : s 2 = 149*n := rfl
  have d : s 3 = 167*n := rfl
  constructor
  · rintro ⟨B,C,D,hB,hC,hD,h⟩
    rw [a] at hB
    rw [b] at hC
    rw [c] at hD
    rw [d] at h
    have f := hB.2.2.2 (35*n) (by omega)
    have g := hC.2.2.2 (41*n) (by omega)
    have k := hD.2.2.2 (40*n) (by omega)
    simp only [sc] at f g k h
    norm_num at f g k h
    linarith only [f,g,k,h]
  have g := coloring_profile_four_contact_optimum (l:=35*n) (m:=41*n) (E:=1/36)
    size pos (by rw [a,b]; omega) (by rw [b,c]; omega) (by rw [c,d]; omega)
    (by rw [a]; omega) (by omega) (by rw [b]; omega)
  simp only [a,b,c,d,sc] at g
  apply g
  all_goals norm_num [ColoringFour.slope4] <;> try linarith
  all_goals have h := le_min pos.le (show (0:ℝ) ≤ 1/14 by norm_num)
  all_goals nlinarith
