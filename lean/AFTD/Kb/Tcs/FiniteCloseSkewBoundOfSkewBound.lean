import AFTD.Prelude
import AFTD.Kb.Tcs.HammingCloseSkewBoundOfGeneralSkewBound

/-!
# finite_close_skew_bound_of_skew_bound

Topic: combinatorics   Node: 7e403dd371c9

Provenance: helper lemma. Helper for OP-2853; relation-general form of hamming_close_skew_bound_of_general_skew_bound.

For any symmetric relation R, a close-skew system of k pairs has k≤2^r if every ordinary skew system for R has at most 2^(r+1) pairs; close-skew means pairwise related first elements, unrelated diagonal pairs, and related earlier-first to later-second pairs.
-/

namespace GenericCloseSkew

theorem half_of_skew_bound {V : Type} (R : V → V → Prop)
    (hsym : ∀ x y, R x y → R y x) (r k : ℕ) (v w : Fin k → V)
    (hclose : ∀ i j, R (v i) (v j))
    (hfar : ∀ i, ¬ R (v i) (w i))
    (hcross : ∀ i j, i < j → R (v i) (w j))
    (hGeneral : ∀ (m : ℕ) (a b : Fin m → V),
      (∀ i, ¬ R (a i) (b i)) →
      (∀ i j, i < j → R (a i) (b j)) → m ≤ 2^(r+1)) :
    k ≤ 2^r := by
  classical
  let a : Fin (k+k) → V := Fin.append v (fun i => w i.rev)
  let b : Fin (k+k) → V := Fin.append w (fun i => v i.rev)
  have hdiag : ∀ i, ¬ R (a i) (b i) := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa [a,b] using hfar j
    · intro j
      have heq : j.addNat k = Fin.natAdd k j := by ext; simp [Nat.add_comm]
      simp only [a,b,heq,Fin.append_right]
      intro h
      exact hfar j.rev (hsym _ _ h)
  have hskew : ∀ i j, i < j → R (a i) (b j) := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro i j
      refine Fin.addCases ?_ ?_ j
      · intro j hij
        have hij' : i < j := by simpa only [Fin.lt_def,Fin.val_castAdd] using hij
        simpa [a,b] using hcross i j hij'
      · intro j hij
        have heq : j.addNat k = Fin.natAdd k j := by ext; simp [Nat.add_comm]
        simpa only [a,b,heq,Fin.append_left,Fin.append_right] using hclose i j.rev
    · intro i j
      refine Fin.addCases ?_ ?_ j
      · intro j hij
        exfalso
        have hi := i.isLt
        have hj := j.isLt
        simp only [Fin.lt_def,Fin.val_natAdd,Fin.val_castAdd] at hij
        omega
      · intro j hij
        have hij' : i < j := by
          simp only [Fin.lt_def,Fin.val_natAdd] at hij ⊢
          omega
        have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij'
        have heqi : i.addNat k = Fin.natAdd k i := by ext; simp [Nat.add_comm]
        have heqj : j.addNat k = Fin.natAdd k j := by ext; simp [Nat.add_comm]
        have hh := hsym _ _ (hcross j.rev i.rev hrev)
        simpa only [a,b,heqi,heqj,Fin.append_right] using hh
  have hb := hGeneral (k+k) a b hdiag hskew
  rw [pow_succ] at hb
  omega

end GenericCloseSkew

theorem finite_close_skew_bound_of_skew_bound {V : Type} (R : V → V → Prop) (hsym : ∀ x y, R x y → R y x) (r k : ℕ) (v w : Fin k → V) (hclose : ∀ i j, R (v i) (v j)) (hfar : ∀ i, ¬ R (v i) (w i)) (hcross : ∀ i j, i < j → R (v i) (w j)) (hGeneral : ∀ (m : ℕ) (a b : Fin m → V), (∀ i, ¬ R (a i) (b i)) → (∀ i j, i < j → R (a i) (b j)) → m ≤ 2^(r+1)) : k ≤ 2^r := by
  exact GenericCloseSkew.half_of_skew_bound R hsym r k v w hclose hfar hcross hGeneral
