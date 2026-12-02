import AFTD.Prelude
import AFTD.Kb.Tcs.CubeOddCechCollapseLowerBound
import AFTD.Kb.Tcs.CubeCechFaces
import AFTD.Kb.Tcs.FiniteFaceElementaryCollapse

/-!
# cube_odd_cech_not_collapsible_question_value

Topic: combinatorics   Node: 5e3e76ea87f4

Provenance: original. Related work: Related work: arXiv:2212.05871 (Čech complexes of hypercube graphs), Question 7.4, odd clause: for n ≥ k+2, is the collapsibility number of N(I_n, 2k+1) equal to 3·2^k − 1? The paper proves the value 5 at k = 1 (Theorem 5.9, n ≥ 4); k = 0 gives 2. New here: for every k ≥ 5 the complex is not (3·2^k − 1)-collapsible, so its collapsibility number is larger than the value in the question; follows from cube_odd_cech_collapse_lower_bound since ⌊log₂(k+3)⌋ ≥ 3.

Let k and n be natural numbers with 5 ≤ k and k + 2 ≤ n. Then the Čech face family cube_cech_faces n (2k+1) of the binary n-cube at scale 2k+1 is not (3·2^k − 1)-collapsible: it does not reduce to the empty family by finitely many elementary d-collapses with d = 3·2^k − 1. Here cube_cech_faces n (2k+1) is the finite family of all sets F of binary words Fin n → Fin 2 contained in the union of two closed Hamming balls of radius k whose centers are equal or adjacent (Hamming distance at most 1), the empty set included; finite_face_elementary_collapse d is one elementary d-collapse (remove all members containing a member σ of cardinality at most d whose cofaces have a greatest member), and d-collapsible means that the family is related to the empty family ∅ by the reflexive-transitive closure of that relation. 
-/

theorem cube_odd_cech_not_collapsible_question_value (k n : ℕ) (hk : 5 ≤ k) (hn : k + 2 ≤ n) :
    ¬ Relation.ReflTransGen (finite_face_elementary_collapse (3 * 2 ^ k - 1)) (cube_cech_faces n (2 * k + 1)) ∅ := by
  intro hcol
  have hlow := cube_odd_cech_collapse_lower_bound k n _ hn hcol
  rw [Nat.log2_eq_log_two] at hlow
  have hlog : 3 ≤ Nat.log 2 (k + 3) :=
    Nat.le_log_of_pow_le (by norm_num) (by have h8 : (2 : ℕ) ^ 3 = 8 := by norm_num
                                           omega)
  have h1 : 2 ^ (k + 2 - Nat.log 2 (k + 3)) ≤ 2 ^ (k - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (k + 2) = 8 * 2 ^ (k - 1) := by
    have h5 : k + 2 = (k - 1) + 3 := by omega
    rw [h5, pow_add]; ring
  have h3 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have h5 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [h5]
    rw [pow_succ]; ring
  have h4 : 0 < 2 ^ (k - 1) := by positivity
  omega
