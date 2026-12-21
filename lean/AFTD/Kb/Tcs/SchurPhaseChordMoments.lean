import AFTD.Prelude
import AFTD.Kb.Tcs.SchurPhaseChordRange
import AFTD.Kb.Tcs.SchurPhaseChordSeparation
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.F

/-!
# schur_phase_chord_moments

Topic: quantum   Node: c03cbf180ab2

Provenance: helper lemma. Helper for OP-4043 on unique finite phase decompositions under tensor powers. Compare arXiv:2003.14405, Section 5.

For unit twists with distinct ratios from their conjugates between different slots, the branch indicator times any pair of slot indicators is a complex linear combination of entries of the chord phase projectors.
-/

set_option maxHeartbeats 1800000
open Finset
open scoped ComplexConjugate
namespace SC4043
noncomputable section
variable {N L : Type} [Fintype N]

def letters (U : L → N → ℂ) : Submodule ℂ (L → ℂ) where
  carrier := {f | ∃ w : N → ℂ, ∀ a, (∑ i, w i * U a i) = f a}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro f g ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p+q, by simp [add_mul,sum_add_distrib,hp,hq]⟩
  smul_mem' := by
    rintro c f ⟨p,hp⟩
    exact ⟨c • p, by simp [mul_assoc,← mul_sum,hp]⟩

def features (U : L → N → ℂ) : Submodule ℂ (L → ℂ) where
  carrier := {f | ∃ K : N → N → ℂ, ∀ a, (∑ i, ∑ j, K i j * (U a i * star (U a j))) = f a}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro f g ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p+q, by intro a; simp only [Pi.add_apply,add_mul,sum_add_distrib,hp,hq]⟩
  smul_mem' := by
    rintro c f ⟨p,hp⟩
    refine ⟨c • p,fun a => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul, mul_assoc,← mul_sum,hp]

lemma letter (U : L → N → ℂ) (j : N) : (fun a => U a j) ∈ letters U := by
  classical
  exact ⟨fun i => if i=j then 1 else 0, by simp⟩

lemma prod_feature {U : L → N → ℂ} {f g : L → ℂ}
    (hf : f ∈ letters U) (hg : g ∈ letters U) :
    (fun a => f a * conj (g a)) ∈ features U := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨fun i j => p i * conj (q j),fun a => ?_⟩
  dsimp only
  rw [← hp,← hq,map_sum,sum_mul]
  simp only [mul_sum,map_mul,Complex.star_def]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

variable {J : Type} [Fintype J] [DecidableEq J]
def side (b : Bool) (a : Label J) : ℂ := if a.1=b then 1 else 0
def hit (i : J) (a : Label J) : ℂ := if i ∈ a.2 then 1 else 0
def imageBit (u : J → ℂ) (j : J) (a : Label J) := twist u a.1 j * hit j a

lemma side_letter (u : J → ℂ) (b : Bool) : side (J:=J) b ∈ letters (word u) := by
  have h := (letters (word u)).smul_mem ((2:ℂ)⁻¹)
    (add_mem (letter (word u) anchor) ((letters (word u)).smul_mem (branch b) (letter (word u) ctrl)))
  convert h using 1
  funext a
  rcases a with ⟨d,S⟩
  cases b <;> cases d <;> norm_num [side,anchor,ctrl,word,branch]

lemma bit_letter (u : J → ℂ) (j : J) : imageBit u j ∈ letters (word u) := by
  let F := letters (word u)
  have e : (fun a : Label J => twist u a.1 j) ∈ F := by
    have h := add_mem (side_letter u false) (F.smul_mem (u j) (side_letter u true))
    convert h using 1
    funext a
    rcases a with ⟨d,S⟩
    cases d <;> norm_num [side,twist]
  have h := F.smul_mem ((8*Complex.I/5)⁻¹)
    (sub_mem (letter (word u) (slot j false)) (F.smul_mem (chord false false) e))
  convert h using 1
  funext a
  have n : (8*Complex.I/5) ≠ 0 := by exact div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (by norm_num)
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,imageBit,slot,word]
  apply mul_left_cancel₀ n
  rw [mul_inv_cancel_left₀ n]
  by_cases g : j ∈ a.2 <;> simp [hit,chord,g] <;> ring

lemma side_feature (u : J → ℂ) (b : Bool) : side (J:=J) b ∈ features (word u) := by
  have h := prod_feature (side_letter u b) (letter (word u) anchor)
  simpa [word,anchor] using h

lemma first_feature (u : J → ℂ) (hu : ∀ j, ‖u j‖=1) (b : Bool) (j : J) :
    (fun a => side b a * hit j a) ∈ features (word u) := by
  have h := prod_feature (bit_letter u j) (side_letter u b)
  have hh := (features (word u)).smul_mem (twist u b j)⁻¹ h
  convert hh using 1
  funext a
  by_cases e : a.1=b
  · simp [imageBit,e,side,← mul_assoc,tw_ne u hu]
  · simp [imageBit,side,e]
end
end SC4043
open SC4043
open scoped ComplexConjugate

theorem schur_phase_chord_moments {J : Type} [Fintype J] [DecidableEq J]
    (u : J → ℂ) (hu : ∀ j, ‖u j‖=1)
    (ht : ∀ i j, i ≠ j → u i * conj (u j) ≠ u j * conj (u i))
    (b : Bool) (i j : J) :
    (fun a => side b a * hit i a * hit j a) ∈ features (word u) := by
  by_cases e : i=j
  · subst j
    convert first_feature u hu b i using 1
    funext a
    by_cases h : i ∈ a.2 <;> simp [hit,h]
  let F := features (word u)
  let p := fun a => imageBit u i a * conj (imageBit u j a)
  let q := fun a => imageBit u j a * conj (imageBit u i a)
  have hp : p ∈ F := prod_feature (bit_letter u i) (bit_letter u j)
  have hq : q ∈ F := prod_feature (bit_letter u j) (bit_letter u i)
  let x := u i * conj (u j)
  let y := u j * conj (u i)
  have n : x-y ≠ 0 := sub_ne_zero.mpr (ht i j e)
  have he : (fun a => side true a * hit i a * hit j a) ∈ F := by
    have h := F.smul_mem (x-y)⁻¹ (sub_mem hp hq)
    convert h using 1
    funext a
    simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
    apply mul_left_cancel₀ n
    rw [mul_inv_cancel_left₀ n]
    rcases a with ⟨d,S⟩
    cases d <;> by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp [p,q,x,y,imageBit,hit,twist,side,hi,hj] <;> ring
  cases b
  · have h := sub_mem hp (F.smul_mem x he)
    convert h using 1
    funext a
    rcases a with ⟨d,S⟩
    cases d <;> by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp [p,x,imageBit,hit,twist,side,hi,hj] <;> ring
  · exact he
