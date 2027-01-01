import AFTD.Prelude
import AFTD.Kb.Tcs.UlamPowerParameters
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# not_ulam_three_exact_meet

Topic: combinatorics   Node: 4f9d139fd790

Provenance: helper lemma. IN-3898, OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Theorem 1.2 and Section 6. Helper for ulam_anticode_conjecture. Tests the fixed-length specialization of the last comparison in ulam_uniform_concentration and ulam_uniform_cylinder. See state/campaigns/ulam_anticode_conjecture/threshold.md.

For every pair of natural numbers j ≥ 1 and w ≤ 3, the exact meeting condition UFinal.Meet at n=5, common length 3, extra budget j, spread w, diameter 2 and zero loss fails.
-/

set_option maxHeartbeats 1200000
namespace UMeetGap
open UBound USlice Finset

def loc : Bool → Fin 3 → Fin 5 → Fin 5
  | false => ![![0,3,4,1,2], ![1,3,4,0,2], ![2,3,4,0,1]]
  | true => ![![0,1,2,3,4], ![0,1,3,2,4], ![0,1,4,2,3]]

lemma bij (b : Bool) (i : Fin 3) : Function.Bijective (loc b i) := by
  have h : ∀ c : Bool, ∀ j : Fin 3, ∀ x y : Fin 5,
      loc c j x = loc c j y → x = y := by decide +kernel
  exact Finite.injective_iff_bijective.mp fun x y => h b i x y

noncomputable def wrd (b : Bool) (i : Fin 3) : Word 5 :=
  (Equiv.ofBijective (loc b i) (bij b i)).symm

noncomputable def rows (b : Bool) : Fam 5 := univ.image (wrd b)

def sideSet (b : Bool) : Pool 5 := univ \ {if b then 2 else 0}

lemma entry_mem (b : Bool) : wrd b 0 ∈ rows b :=
  mem_image_of_mem (wrd b) (mem_univ 0)

lemma count (b : Bool) : (rows b).card = 3 := by
  have uniq : ∀ c : Bool, ∀ i j : Fin 3,
      loc c i (if c then 2 else 0) = loc c j (if c then 2 else 0) → i = j := by
    decide +kernel
  have inj : Function.Injective (wrd b) := by
    intro i j eq
    exact uniq b i j (congrArg (fun a : Word 5 => a.symm (if b then 2 else 0)) eq)
  unfold rows
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]

lemma width (b : Bool) : (sideSet b).card = 4 := by
  cases b <;> decide +kernel

lemma sideFixed (b : Bool) : Uniform (rows b) (sideSet b) := by
  have h : ∀ c : Bool, ∀ i j : Fin 3, Same (wrd c i) (wrd c j) (sideSet c) := by
    unfold Same
    decide +kernel
  intro a ha d hd
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hd
  exact h b i j

lemma dispersed (b : Bool) {w : ℕ} (hw : w ≤ 3) : Spread (rows b) (sideSet b) w := by
  intro G hg T dis uni
  by_cases te : T = ∅
  · simpa [te] using card_le_card hg
  have tt := card_pos.mpr (nonempty_iff_ne_empty.mpr te)
  have sz := card_union_of_disjoint dis
  rw [width] at sz
  have le := card_le_univ (sideSet b ∪ T)
  rw [Fintype.card_fin] at le
  have one : T.card = 1 := by omega
  have full : sideSet b ∪ T = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,Fintype.card_fin]
    omega
  have small : G.card ≤ 1 := by
    by_cases ne : G.Nonempty
    · obtain ⟨a,ha⟩ := ne
      have sub : G ⊆ cylinder a ∅ := by
        intro z hz
        apply mem_cylinder.mpr
        simpa only [full,sdiff_empty] using uni z hz a ha
      have bound := card_le_card sub
      simpa only [card_cylinder,card_empty,Nat.descFactorial_zero] using bound
    · simp [not_nonempty_iff_eq_empty.mp ne]
  rw [one,pow_one,UMeetGap.count]
  exact (Nat.mul_le_mul_left w small).trans (by simpa using hw)

lemma anti : Anti (rows false ∪ rows true) 2 := by
  have h : ∀ b : Bool, ∀ i : Fin 3, Same (wrd b i) (wrd true 0) (univ \ {3,4}) := by
    unfold Same
    decide +kernel
  have both (a : Word 5) (ha : a ∈ rows false ∪ rows true) :
      Same a (wrd true 0) (univ \ {3,4}) := by
    rcases mem_union.mp ha with hf | ht
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hf
      exact h false i
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact h true i
  intro a ha c hc
  have le := UBound.dist_le ((both a ha).trans (both c hc).symm)
  rw [dist_univ,show ({3,4} : Pool 5).card = 2 by decide +kernel] at le
  omega

end UMeetGap

open UBound USlice Finset UMeetGap

theorem not_ulam_three_exact_meet (j w : ℕ) (hj : 1 ≤ j) (hw : w ≤ 3) :
    ¬ UFinal.Meet 5 3 j w 2 0 := by
  intro meet
  have cap (b : Bool) : (sideSet b).card ≤ 3+j := by rw [width]; omega
  have density (b : Bool) : (5:ℕ).descFactorial (5-(sideSet b).card) ≤ 2^j*(rows b).card := by
    rw [width,UMeetGap.count]
    exact le_trans (by decide : (5:ℕ).descFactorial (5-4) ≤ 2^1*3)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj))
  have size : (sideSet false ∩ sideSet true).card = 3 := by decide +kernel
  obtain ⟨L,sub,large,same⟩ := meet _ UMeetGap.anti (sideSet false) (sideSet true)
    _ _ _ _ (entry_mem false) (entry_mem true) subset_union_left subset_union_right
    (cap false) (cap true) size.ge (sideFixed false) (sideFixed true)
    (dispersed false hw) (dispersed true hw) (density false) (density true)
  have eq := eq_of_subset_of_card_le sub (by omega)
  rw [eq] at same
  have impossible : ¬ Same (wrd false 0) (wrd true 0) (sideSet false ∩ sideSet true) := by
    unfold Same
    decide +kernel
  exact impossible same
