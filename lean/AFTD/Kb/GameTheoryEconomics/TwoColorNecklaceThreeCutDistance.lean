import AFTD.Prelude

/-!
# two_color_necklace_three_cut_distance

Topic: fair_division   Node: 8c91a25cbc54

Provenance: formalization of a published result. Source: arXiv:2612.09956, Section 4.7

The minimum number of flips needed to walk from some fair bisection of an open two-color necklace to its complement through fair bisections with at most three cuts, or infinity if no such walk exists.
-/

/-- The minimum length of a flip walk from some fair bisection of an open two-color necklace to its complement with at most three cuts, or infinity if no walk exists. -/
noncomputable def two_color_necklace_three_cut_distance {n : ℕ} (N : Fin n → Bool) : WithTop ℕ :=
  let cutsCount {n : ℕ} (B : Fin n → Bool) : ℕ :=
    match n with
    | 0 => 0
    | n + 1 => (Finset.univ.filter (fun (i : Fin n) => B i.castSucc ≠ B i.succ)).card
  let isFair {n : ℕ} (N : Fin n → Bool) (B : Fin n → Bool) : Prop :=
    ∀ c : Bool,
      2 * (Finset.univ.filter (fun (i : Fin n) => N i = c ∧ B i = false)).card =
        (Finset.univ.filter (fun (i : Fin n) => N i = c)).card
  let isFlip {n : ℕ} (N : Fin n → Bool) (B B' : Fin n → Bool) : Prop :=
    ∃ i j : Fin n, i ≠ j ∧ N i = N j ∧ B i ≠ B j ∧
      B' i = B j ∧ B' j = B i ∧
      ∀ k : Fin n, k ≠ i → k ≠ j → B' k = B k
  let isWalk (L : ℕ) (W : Fin (L + 1) → (Fin n → Bool)) : Prop :=
    isFair N (W 0) ∧
    cutsCount (W 0) ≤ 3 ∧
    (∀ i : Fin n, W (Fin.last L) i = ! (W 0 i)) ∧
    (∀ m : Fin L,
      isFair N (W m.castSucc) ∧
      cutsCount (W m.castSucc) ≤ 3 ∧
      isFlip N (W m.castSucc) (W m.succ)) ∧
    cutsCount (W (Fin.last L)) ≤ 3 ∧
    isFair N (W (Fin.last L))
  sInf { (m : WithTop ℕ) | ∃ (L : ℕ), m = L ∧ ∃ (W : Fin (L + 1) → (Fin n → Bool)), isWalk L W }
