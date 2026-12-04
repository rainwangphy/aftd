import AFTD.Prelude

/-!
# finite_deletion_power_induction

Topic: combinatorics   Node: b1dd4e82f995

Provenance: helper lemma. Deficit induction reduction toward arXiv:2612.00371, Conjecture 8.2.

A nonnegative base and a strict deletion rule charging weight loss to the drop in a natural-valued deficit imply the corresponding power lower bound for every finite set.
-/

theorem finite_deletion_power_induction {α : Type*} [DecidableEq α]
    (p : ℝ) (hp : 0≤p) (w : Finset α → ℝ) (d : Finset α → ℕ)
    (hzero : d ∅=0 ∧ 1≤w ∅)
    (hstep : ∀ F : Finset α, F.Nonempty → ∃ B : Finset α,
      B⊆F ∧ B.Nonempty ∧ d (F\B) ≤ d F ∧
      p^(d F-d (F\B)) * w (F\B) ≤ w F)
    (F : Finset α) : p^(d F) ≤ w F := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases hF : F=∅
    · subst F
      simpa [hzero.1] using hzero.2
    · have hn : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF
      obtain ⟨B,hsub,hne,hd,hbound⟩ := hstep F hn
      have hlt : F\B ⊂ F := Finset.sdiff_ssubset hsub hne
      have hsmall := ih (F\B) hlt
      calc
        p^(d F) = p^(d F-d (F\B))*p^(d (F\B)) := by
          rw [←pow_add,Nat.sub_add_cancel hd]
        _ ≤ p^(d F-d (F\B))*w (F\B) :=
          mul_le_mul_of_nonneg_left hsmall (pow_nonneg hp _)
        _ ≤ w F := hbound
