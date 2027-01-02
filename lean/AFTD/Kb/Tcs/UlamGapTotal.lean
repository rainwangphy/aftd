import AFTD.Prelude
import AFTD.Kb.Tcs.UlamThreeRigidityReduction
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamThreeMissingTraces

/-!
# ulam_gap_total

Topic: combinatorics   Node: ffcaeee980ca

Provenance: helper lemma. OP-4544, IN-4026. For the common-length-three case of Conjecture 1 of arXiv:2403.02276 and the question in arXiv:2612.40620 Section 6. See state/campaigns/ulam_three_anticode/strip-search.md and gap-cuts.md.

For n at least three and distinct labels x,y, sum the positive part of the position of y minus the position of x over all permutations. The sum is (n+1)n!/6.
-/

open UBound Finset

theorem ulam_gap_total {n : ℕ} (hn : 3 ≤ n) {x y : Fin n} (xy : x ≠ y) :
    (∑ w : Word n, (pos w y - pos w x)) = (n+1)*n.descFactorial (n-3) := by
  classical
  let S : Pool n := univ \ {x,y}
  have size : S.card = n-2 := by
    unfold S
    rw [card_sdiff_of_subset (subset_univ _)]
    simp [xy]
  have miss (z) (hz : z ∈ S) : x ≠ z ∧ y ≠ z := by
    simp [S,ne_comm] at hz
    exact hz
  let mid (a b c : Fin n) (w : Word n) : ℕ :=
    if pos w a < pos w b ∧ pos w b < pos w c then 1 else 0
  have mass (a b c : Fin n) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
      (∑ w, mid a b c w) = n.descFactorial (n-3) := by
    simpa [mid, sum_boole, UAlts.tri] using UAlts.tri_size a b c ab ac bc hn
  have step (w : Word n) :
      pos w y - pos w x = (if pos w x < pos w y then 1 else 0) + ∑ z ∈ S, mid x z y w := by
    have h : (S.filter fun z => pos w x < pos w z ∧ pos w z < pos w y).card =
        (Ioo (pos w x) (pos w y)).card := by
      refine card_bij (fun z _ => pos w z) (fun z hz => mem_Ioo.mpr (mem_filter.mp hz).2)
        (fun _ _ _ _ e => w.symm.injective (Fin.ext e)) ?_
      intro i hi
      obtain ⟨a,b⟩ := mem_Ioo.mp hi
      let j : Fin n := ⟨i, b.trans (w.symm y).isLt⟩
      have e : pos w (w j) = i := by simp [pos,j]
      refine ⟨w j, mem_filter.mpr ⟨?_, by rw [e]; exact ⟨a,b⟩⟩, e⟩
      have ex : w j ≠ x := fun d => by rw [d] at e; omega
      have ey : w j ≠ y := fun d => by rw [d] at e; omega
      simp [S,ex,ey]
    simp only [mid,sum_boole,Nat.cast_id,h,Nat.card_Ioo]
    split <;> omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨xz,yz⟩ := miss z hz
  have orient (w : Word n) :
      (if pos w x < pos w y then 1 else 0) = mid z x y w + mid x z y w + mid x y z w := by
    have a : pos w x ≠ pos w z := fun e => xz (w.symm.injective (Fin.ext e))
    have b : pos w y ≠ pos w z := fun e => yz (w.symm.injective (Fin.ext e))
    simp only [mid]
    split_ifs <;> omega
  have m : (∑ w, ∑ i ∈ S, mid x i y w) = (n-2)*n.descFactorial (n-3) := by
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ S, n.descFactorial (n-3) := sum_congr rfl fun i hi =>
        mass x i y (miss i hi).1 xy (miss i hi).2.symm
      _ = _ := by rw [sum_const,nsmul_eq_mul,size,Nat.cast_id]
  simp only [step,orient,sum_add_distrib,m,mass z x y xz.symm yz.symm xy,
    mass x z y xz xy yz.symm,mass x y z xy xz yz]
  rw [show n+1 = 3+(n-2) by omega,add_mul]
  ring
