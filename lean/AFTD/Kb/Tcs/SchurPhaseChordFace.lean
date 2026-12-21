import AFTD.Prelude
import AFTD.Kb.Tcs.SchurPhaseChordMoments
import AFTD.Kb.Tcs.SchurPhaseChordSeparation
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G

/-!
# schur_phase_chord_face

Topic: quantum   Node: 557462e3e267

Provenance: helper lemma. Helper for OP-4043 on unique finite phase decompositions under tensor powers. Compare arXiv:2003.14405, Section 5.

In the chord construction with unit twists and distinct conjugate cross products, the polynomial (h−1)(h−2) in the number h of selected slots is a linear functional of the phase projector. For each chosen singleton or pair with specified branch there is a linear functional equal to its point indicator on these two layers.
-/

set_option maxHeartbeats 1800000
open Finset
open scoped ComplexConjugate
namespace SC4043
noncomputable section
variable {J : Type} [Fintype J] [DecidableEq J]
def penalty (a : Label J) : ℂ := ((a.2.card:ℂ)-1) * ((a.2.card:ℂ)-2)

lemma sum_hits (a : Label J) : ∑ j, hit j a = (a.2.card:ℂ) := by
  simp [hit,← sum_filter]

lemma cost_ge (S : Finset J) : 0 ≤ ((S.card:ℝ)-1) * ((S.card:ℝ)-2) := by
  rcases lt_or_ge S.card 2 with h|h
  · have e : (S.card:ℝ) ≤ 1 := by exact_mod_cast (show S.card ≤ 1 by omega)
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have e : (2:ℝ) ≤ S.card := by exact_mod_cast h
    exact mul_nonneg (by linarith) (by linarith)

lemma cost_zero (a : Face J) : penalty (liftLabel a) = 0 := by
  rcases a.2.property with h|h <;> simp [penalty,liftLabel,h]

lemma lift_inj : Function.Injective (liftLabel (J:=J)) := by
  rintro ⟨b,S,hS⟩ ⟨d,T,hT⟩ e
  simp [liftLabel] at e
  simp [e.1,e.2]

lemma penalty_feature (u : J → ℂ) (hu : ∀ j, ‖u j‖=1)
    (ht : ∀ i j, i ≠ j → u i * conj (u j) ≠ u j * conj (u i)) :
    penalty ∈ features (word u) := by
  let F := features (word u)
  have one : (1 : Label J → ℂ) ∈ F := by
    have h := add_mem (side_feature u true) (side_feature u false)
    convert h using 1
    funext a
    rcases a with ⟨b,S⟩
    cases b <;> simp [side]
  have lit (i : J) : hit i ∈ F := by
    have h := add_mem (first_feature u hu true i) (first_feature u hu false i)
    convert h using 1
    funext a
    rcases a with ⟨b,S⟩
    cases b <;> simp [side]
  have pair (i j : J) : (fun a => hit i a * hit j a) ∈ F := by
    have h := add_mem (schur_phase_chord_moments u hu ht true i j)
      (schur_phase_chord_moments u hu ht false i j)
    convert h using 1
    funext a
    rcases a with ⟨b,S⟩
    cases b <;> simp [side]
  have h := add_mem (sub_mem (F.sum_mem (t:=univ) (fun i _ =>
    F.sum_mem (t:=univ) (fun j _ => pair i j)))
    (F.smul_mem (3:ℂ) (F.sum_mem (t:=univ) (fun i _ => lit i)))) (F.smul_mem (2:ℂ) one)
  convert h using 1
  funext a
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,
    Finset.sum_apply,← mul_sum,← sum_mul,sum_hits,penalty]
  ring

lemma key_feature (u : J → ℂ) (hu : ∀ j, ‖u j‖=1)
    (ht : ∀ i j, i ≠ j → u i * conj (u j) ≠ u j * conj (u i))
    (a : Face J) :
    ∃ f ∈ features (word u), ∀ b : Face J, f (liftLabel b) = if a=b then 1 else 0 := by
  let F := features (word u)
  rcases a with ⟨d,⟨S,hS⟩⟩
  rcases hS with hS|hS
  · obtain ⟨i,rfl⟩ := card_eq_one.mp hS
    let f := fun a => side d a * hit i a
    have h : f ∈ F := first_feature u hu d i
    have g : (fun a => f a * (a.2.card:ℂ)) ∈ F := by
      have l := F.sum_mem (t:=univ) (fun j _ => schur_phase_chord_moments u hu ht d i j)
      convert l using 1
      funext a
      simp only [Finset.sum_apply,← mul_sum,sum_hits,f]
    refine ⟨_, sub_mem (F.smul_mem (2:ℂ) h) g, ?_⟩
    rintro ⟨e,⟨T,hT⟩⟩
    rcases hT with hT|hT
    · obtain ⟨j,rfl⟩ := card_eq_one.mp hT
      by_cases p : d=e <;> by_cases q : i=j <;>
        simp [f,side,hit,liftLabel,p,q,Ne.symm,eq_comm] <;> ring
    · have ne : ({i} : Finset J) ≠ T := fun e => by rw [← e] at hT; simp at hT
      simp [liftLabel,hT,ne] <;> ring
  · obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp hS
    refine ⟨_, schur_phase_chord_moments u hu ht d i j, ?_⟩
    rintro ⟨e,⟨T,hT⟩⟩
    have eq : ({i,j} : Finset J) = T ↔ i ∈ T ∧ j ∈ T := by
      constructor
      · rintro rfl; simp
      rintro ⟨hi,hj⟩
      apply eq_of_subset_of_card_le
      · exact insert_subset hi (singleton_subset_iff.mpr hj)
      · simp [ne]; omega
    simp only [side,hit,liftLabel,Prod.mk.injEq,Subtype.mk.injEq,eq]
    by_cases p : d=e
    · subst e; by_cases h : i ∈ T <;> by_cases k : j ∈ T <;> simp [h,k]
    · simp [p,Ne.symm p]
end
end SC4043
open SC4043
open scoped ComplexConjugate

theorem schur_phase_chord_face {J : Type} [Fintype J] [DecidableEq J]
    (u : J → ℂ) (hu : ∀ j, ‖u j‖=1)
    (ht : ∀ i j, i ≠ j → u i * conj (u j) ≠ u j * conj (u i)) :
    penalty ∈ features (word u) ∧ ∀ a : Face J, ∃ f ∈ features (word u),
      ∀ b : Face J, f (liftLabel b) = if a=b then 1 else 0 := by exact ⟨penalty_feature u hu ht, key_feature u hu ht⟩
