import AFTD.Prelude

/-!
# hitting_splice_abstract_decomposition

Topic: graphs   Node: 34afa45d312f

Provenance: helper lemma. Finite-sum decomposition of a pendant-arm splice toward OP-2435, arXiv:2611.34295.

For arbitrary core potentials and arm lengths, the difference between the displayed abstract merged-arm and two-arm index sums equals the sum of the core potential gains plus the branch gain. The formula is a purely algebraic identity; identifying it with graph hitting-time indices is a separate step.
-/

open Finset

private lemma hs_hsum (n : ℕ) : (∑ i ∈ Finset.range n, ((i+1 : ℕ) : ℚ)) =
    (n : ℚ)*((n : ℚ)+1)/2 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ,ih]; push_cast; ring

private lemma hs_isum (n : ℕ) : (∑ i ∈ Finset.range n, (i : ℚ)) =
    (n : ℚ)*((n : ℚ)-1)/2 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ,ih]; push_cast; ring

private lemma hs_dsum (n : ℕ) :
    (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, ((j : ℚ)-(i : ℚ))) =
      (n : ℚ)*((n : ℚ)-1)*((n : ℚ)+1)/6 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,hs_isum]
    push_cast
    ring

private lemma hs_xsum (a b : ℕ) :
    (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b,
      (((i+1 : ℕ) : ℚ)+((j+1 : ℕ) : ℚ))) =
      (a : ℚ)*(b : ℚ)*((a : ℚ)+(b : ℚ)+2)/2 := by
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul, hs_hsum]
  ring

private lemma hs_abstract_arithmetic (a b p : ℕ) (M : ℚ) (z : Fin p → ℚ)
    (Qa Qb Qt : ℕ → ℚ) :
    ((∑ v : Fin p, ∑ i ∈ Finset.range (a+b), (M*((i+1 : ℕ) : ℚ)+|z v-Qt i|)) +
      M*(∑ j ∈ Finset.range (a+b), ∑ i ∈ Finset.range j, ((j : ℚ)-(i : ℚ)))) -
    ((∑ v : Fin p, ∑ i ∈ Finset.range a, (M*((i+1 : ℕ) : ℚ)+|z v-Qa i|)) +
      (∑ v : Fin p, ∑ i ∈ Finset.range b, (M*((i+1 : ℕ) : ℚ)+|z v-Qb i|)) +
      M*((∑ j ∈ Finset.range a, ∑ i ∈ Finset.range j, ((j : ℚ)-(i : ℚ))) +
        (∑ j ∈ Finset.range b, ∑ i ∈ Finset.range j, ((j : ℚ)-(i : ℚ))) +
        (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b,
          (((i+1 : ℕ) : ℚ)+((j+1 : ℕ) : ℚ))))) =
    (∑ v : Fin p, (M*(a : ℚ)*(b : ℚ) +
      (∑ i ∈ Finset.range (a+b), |z v-Qt i|) -
      (∑ i ∈ Finset.range a, |z v-Qa i|) -
      (∑ i ∈ Finset.range b, |z v-Qb i|))) - M*(a : ℚ)*(b : ℚ) := by
  have hp (v : Fin p) :
      (∑ i ∈ Finset.range (a+b), (M*((i+1 : ℕ) : ℚ)+|z v-Qt i|)) -
      (∑ i ∈ Finset.range a, (M*((i+1 : ℕ) : ℚ)+|z v-Qa i|)) -
      (∑ i ∈ Finset.range b, (M*((i+1 : ℕ) : ℚ)+|z v-Qb i|)) =
      M*(a : ℚ)*(b : ℚ) + (∑ i ∈ Finset.range (a+b), |z v-Qt i|) -
        (∑ i ∈ Finset.range a, |z v-Qa i|) - (∑ i ∈ Finset.range b, |z v-Qb i|) := by
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,hs_hsum]
    push_cast
    ring
  have hc :
      (∑ v : Fin p, ∑ i ∈ Finset.range (a+b), (M*((i+1 : ℕ) : ℚ)+|z v-Qt i|)) -
      (∑ v : Fin p, ∑ i ∈ Finset.range a, (M*((i+1 : ℕ) : ℚ)+|z v-Qa i|)) -
      (∑ v : Fin p, ∑ i ∈ Finset.range b, (M*((i+1 : ℕ) : ℚ)+|z v-Qb i|)) =
      ∑ v : Fin p, (M*(a : ℚ)*(b : ℚ) + (∑ i ∈ Finset.range (a+b), |z v-Qt i|) -
        (∑ i ∈ Finset.range a, |z v-Qa i|) - (∑ i ∈ Finset.range b, |z v-Qb i|)) := by
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun v _ => hp v)
  have hd : (∑ j ∈ Finset.range (a+b), ∑ i ∈ Finset.range j, ((j : ℚ)-(i : ℚ))) -
      ((∑ j ∈ Finset.range a, ∑ i ∈ Finset.range j, ((j : ℚ)-(i : ℚ))) +
        (∑ j ∈ Finset.range b, ∑ i ∈ Finset.range j, ((j : ℚ)-(i : ℚ))) +
        (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b,
          (((i+1 : ℕ) : ℚ)+((j+1 : ℕ) : ℚ)))) = -(a : ℚ)*(b : ℚ) := by
    rw [hs_dsum,hs_dsum,hs_dsum,hs_xsum]
    push_cast
    ring
  have hMD := congrArg (fun x : ℚ => M*x) hd
  nlinarith [hc,hMD]

theorem hitting_splice_abstract_decomposition :
  ∀ (a b p m0 : ℕ) (z : Fin p → ℚ),
    let t := a+b
    let M : ℚ := (m0+t : ℕ)
    let Q := fun s i : ℕ => ((i+1 : ℕ) : ℚ)*(M-2*(s : ℚ)+((i+1 : ℕ) : ℚ))
    let C := fun v : Fin p => M*(a : ℚ)*(b : ℚ) +
      (∑ i ∈ Finset.range t, |z v-Q t i|) -
      (∑ i ∈ Finset.range a, |z v-Q a i|) -
      (∑ i ∈ Finset.range b, |z v-Q b i|)
    let D := fun s : ℕ => ∑ j ∈ Finset.range s, ∑ i ∈ Finset.range j, |Q s j-Q s i|
    let X := (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, |Q a i-Q b j|)
    let S := fun s : ℕ => ∑ j ∈ Finset.range s, ∑ i ∈ Finset.range j, ((j : ℚ)-(i : ℚ))
    let cross := (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b,
      (((i+1 : ℕ) : ℚ)+((j+1 : ℕ) : ℚ)))
    let core := fun s : ℕ => ∑ v : Fin p, ∑ i ∈ Finset.range s,
      (M*((i+1 : ℕ) : ℚ)+|z v-Q s i|)
    (core t+M*S t+D t)-(core a+core b+M*(S a+S b+cross)+D a+D b+X) =
      (∑ v : Fin p, C v)+(-M*(a : ℚ)*(b : ℚ)+D t-D a-D b-X) := by
  intro a b p m0 z
  dsimp only
  let t := a+b
  let M : ℚ := (m0+t : ℕ)
  let Q := fun s i : ℕ => ((i+1 : ℕ) : ℚ)*(M-2*(s : ℚ)+((i+1 : ℕ) : ℚ))
  let C := fun v : Fin p => M*(a : ℚ)*(b : ℚ) +
    (∑ i ∈ Finset.range t, |z v-Q t i|) -
    (∑ i ∈ Finset.range a, |z v-Q a i|) -
    (∑ i ∈ Finset.range b, |z v-Q b i|)
  let D := fun s : ℕ => ∑ j ∈ Finset.range s, ∑ i ∈ Finset.range j, |Q s j-Q s i|
  let X := (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, |Q a i-Q b j|)
  let S := fun s : ℕ => ∑ j ∈ Finset.range s, ∑ i ∈ Finset.range j, ((j : ℚ)-(i : ℚ))
  let cross := (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b,
    (((i+1 : ℕ) : ℚ)+((j+1 : ℕ) : ℚ)))
  let core := fun s : ℕ => ∑ v : Fin p, ∑ i ∈ Finset.range s,
    (M*((i+1 : ℕ) : ℚ)+|z v-Q s i|)
  change (core t+M*S t+D t)-(core a+core b+M*(S a+S b+cross)+D a+D b+X) =
    (∑ v : Fin p, C v)+(-M*(a : ℚ)*(b : ℚ)+D t-D a-D b-X)
  have h := hs_abstract_arithmetic a b p M z (Q a) (Q b) (Q t)
  change (core t+M*S t)-(core a+core b+M*(S a+S b+cross)) =
    (∑ v : Fin p, C v)-M*(a : ℚ)*(b : ℚ) at h
  linarith
