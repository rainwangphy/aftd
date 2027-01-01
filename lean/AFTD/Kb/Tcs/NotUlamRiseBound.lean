import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# not_ulam_rise_bound

Topic: combinatorics   Node: 3fd714419fbe

Provenance: helper lemma. IN-3731, helper for ulam_anticode_conjecture. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 §6 Problem 2. Necessary rise condition from reversing contiguous pieces of an order. Experiments 97397, 97402 and 97404.

The Ulam size bound would be false with the common subsequence condition weakened to requiring at least n−d−1 consecutive rises when any member is read in the order of any other member.
-/

namespace URuns
open Finset UBound

abbrev I := Fin 32
abbrev Letter := Fin 6

-- First the 26 words of the ball, then six nontrivial rotations of prefixes.
private def direct (i : I) : ℕ :=
  ([0x2c688, 0x25688, 0x2b888, 0x1d888, 0x23a88,
   0x2c4c8, 0x2a8c8, 0x158c8, 0x2b508, 0x23548,
   0x2c650, 0x2c2d0, 0x298d0, 0xd8d0, 0x2c458,
   0x2b460, 0x23468, 0x2c681, 0x2c611, 0x2c0d1,
   0x288d1, 0x58d1, 0x2c642, 0x2c443, 0x2b444,
   0x23445, 0x2a223, 0x2911a, 0x2c21a, 0x1a22c,
   0x11163, 0x8b1a] : List ℕ)[i.val]?.getD 0
private def back (i : I) : ℕ :=
  ([0x2c688, 0x25688, 0x2b888, 0x23a88, 0x1d888,
   0x2c4c8, 0x2b508, 0x23548, 0x2a8c8, 0x158c8,
   0x2c650, 0x2c458, 0x2b460, 0x23468, 0x2c2d0,
   0x298d0, 0xd8d0, 0x2c681, 0x2c642, 0x2c443,
   0x2b444, 0x23445, 0x2c611, 0x2c0d1, 0x288d1,
   0x58d1, 0x2911a, 0x2a223, 0x2c21a, 0x8b1a,
   0x11163, 0x1a22c] : List ℕ)[i.val]?.getD 0

private def read (n : ℕ) (x : Letter) : Letter :=
  ⟨(n >>> (3 * x.val)) % 8 % 6, by omega⟩

def row (i : I) : Word 6 where
  toFun := read (direct i)
  invFun := read (back i)
  left_inv := (by decide +kernel : ∀ j : I, ∀ x : Letter, read (back j) (read (direct j) x) = x) i
  right_inv := (by decide +kernel : ∀ j : I, ∀ x : Letter, read (direct j) (read (back j) x) = x) i

lemma inj : Function.Injective row := by
  have h : ∀ i j : I, (∀ x : Letter, read (direct i) x = read (direct j) x) → i = j := by
    decide +kernel
  intro i j eq
  exact h i j fun x => DFunLike.congr_fun eq x

lemma rises (i j : I) :
    3 ≤ (univ.filter fun k : Fin 5 =>
      (row i).symm (row j k.castSucc) < (row i).symm (row j k.succ)).card := by
  revert i j
  decide +kernel

end URuns

open UBound Finset URuns

theorem not_ulam_rise_bound :
    ¬ (∀ (m d : ℕ) (hd : d ≤ m) (G : Fam (m+1)),
      (∀ a ∈ G, ∀ b ∈ G, m - d ≤
        (univ.filter fun i : Fin m => a.symm (b i.castSucc) < a.symm (b i.succ)).card) →
        G.card ≤ (m+1).descFactorial d) := by
  intro h
  have H := h 5 2 (by decide) (univ.image row) (by
    intro a ha b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact rises i j)
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at H
  exact (by decide : ¬ (32 ≤ Nat.descFactorial 6 2)) H
