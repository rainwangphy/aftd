import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrBatchSample

/-!
# ejr_batch_ceiling

Topic: social_choice   Node: 1a436fa7c582

Provenance: helper lemma. OP-22, IN-3649. Multiple prefixes in the prepaid approach to two sizes, arXiv:2007.01795 Section 7.1 Question 2. See experiments 95620 and 95628. Use a sample of size the ceiling of one ninety-second of the family size. This leaves at least half the expected surplus after repeated mass. Check families of size at most one directly.

S(B) sums positive parts of fresh demand masses minus n. W(B) counts fresh mass with multiplicity beyond one. Suppose every fresh voter belongs to at most two members of B and 32 W(B) ≤ 33·44 S(B). If every subfamily Q of B satisfies S(Q) ≤ W(Q)+X, then S(B) ≤ 185 X.
-/

namespace EJRBatch

-- At this sample size the repeated mass consumes at most half of the
-- expected surplus. Keep the factors separate to avoid division.
private lemma ceilingHalf {l m W S : ℕ}
    (sizes : 2*l*(33*44) ≤ 32*m) (cost : 32*W ≤ 33*44*S) :
    2*l*W ≤ m*S := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 32 by omega)
  calc
    32*(2*l*W) = 2*l*(32*W) := by ring
    _ ≤ 2*l*(33*44*S) := Nat.mul_le_mul_left _ cost
    _ = 2*l*(33*44)*S := by ring
    _ ≤ 32*m*S := Nat.mul_le_mul_right _ sizes
    _ = 32*(m*S) := by ring

private lemma ceilingCancel {j m k l S W s w X : ℕ} (hm : 0 < m)
    (sample : k*m*S + j*m*w ≤ k*l*W + j*m*s)
    (half : 2*l*W ≤ m*S) (cap : s ≤ w + X) :
    k*S ≤ 2*j*X := by
  have h := Nat.mul_le_mul_left k half
  have c := Nat.mul_le_mul_left (j*m) cap
  apply Nat.le_of_mul_le_mul_left _ hm
  linarith only [sample, h, c]

end EJRBatch

open EJRBatch Finset

theorem ejr_batch_ceiling {n a X : ℕ} {D : Finset (Fin n)}
    {B : Finset (Finset (Fin n))}
    (d : twice D B) (low : 32*ovr D B a ≤ 33*44*surplus D B a)
    (bound : ∀ Q ⊆ B, surplus D Q a ≤ ovr D Q a + X) :
    surplus D B a ≤ 185*X := by
  by_cases few : B.card ≤ 1
  · have z : ovr D B a = 0 := by
      rw [over_points]
      exact sum_eq_zero (fun i _ => by
        have h := (card_le_card (filter_subset (fun G => i ∈ G) B)).trans few
        rw [Nat.sub_eq_zero_of_le h,zero_mul])
    have := bound B Subset.rfl
    omega
  let k := (B.card+91)/92
  have lower : B.card ≤ 92*k := by dsimp [k]; omega
  have upper : 92*(k-1) ≤ B.card-1 := by dsimp [k]; omega
  have kp : 0 < k := by omega
  have fit : k ≤ B.card := by omega
  have sizes : 2*(k-1)*(33*44) ≤ 32*(B.card-1) := by omega
  have ratio : 2*B.card ≤ k*185 := by omega
  obtain ⟨Q,sub,_,sample⟩ := ejr_batch_sample (a := a) d kp fit
  have half := EJRBatch.ceilingHalf sizes low
  have num := EJRBatch.ceilingCancel (show 0 < B.card-1 by omega)
    sample half (bound Q sub)
  apply Nat.le_of_mul_le_mul_left _ kp
  calc
    k*surplus D B a ≤ 2*B.card*X := num
    _ ≤ k*185*X := Nat.mul_le_mul_right _ ratio
    _ = k*(185*X) := by ring
