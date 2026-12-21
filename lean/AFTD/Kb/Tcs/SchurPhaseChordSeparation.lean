import AFTD.Prelude

/-!
# schur_phase_chord_separation

Topic: quantum   Node: 4da45ae633fd

Provenance: helper lemma. Helper for OP-4043 on unique finite phase decompositions under tensor powers. Compare arXiv:2003.14405, Section 5.

For arbitrary unit twists in the binary chord frame, two distinct normalized phase words have at least three different coordinatewise ratios. The control has two letters and after fixing it each other coordinate has at most two possible values.
-/

set_option maxHeartbeats 1800000
open scoped ComplexConjugate
namespace SC4043
noncomputable section

abbrev Row (J : Type) := Unit ⊕ Bool ⊕ (J × Bool)
abbrev Label (J : Type) := Bool × Finset J
abbrev Face (J : Type) := Bool × {s : Finset J // s.card = 1 ∨ s.card = 2}
variable {J : Type}
def anchor : Row J := .inl ()
def ctrl : Row J := .inr (.inl false)
def checkB : Row J := .inr (.inl true)
def slot (j : J) (b : Bool) : Row J := .inr (.inr (j,b))
def liftLabel (a : Face J) : Label J := (a.1,a.2.val)
def branch (b : Bool) : ℂ := if b then -1 else 1
def twist (u : J → ℂ) (b : Bool) (j : J) : ℂ := if b then u j else 1
def chord (b s : Bool) : ℂ :=
  ((if b then (3:ℂ) else -3) + (if s then (4:ℂ) else -4) * Complex.I) / 5
def testB (b : Bool) : ℂ := (3 + 4 * Complex.I * branch b) / 5
def word [DecidableEq J] (u : J → ℂ) (a : Label J) : Row J → ℂ
  | .inl _ => 1
  | .inr (.inl false) => branch a.1
  | .inr (.inl true) => testB a.1
  | .inr (.inr (j,b)) => twist u a.1 j * chord b (decide (j ∈ a.2))

lemma tw_ne (u : J → ℂ) (hu : ∀ j, ‖u j‖ = 1) (b : Bool) (j : J) : twist u b j ≠ 0 := by
  have h : u j ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  cases b <;> simp [twist,h]

lemma ctrl_sep (b d : Bool) (z : ℂ)
    (h : branch b = branch d ∨ branch b = z * branch d)
    (g : testB b = testB d ∨ testB b = z * testB d) : b = d := by
  cases b <;> cases d <;> try rfl
  · have e : z = -1 := by
      rcases h with h|h <;> norm_num [branch] at h <;> first | exact h.symm | linear_combination h | linear_combination -h
    subst z
    rcases g with g|g
    · have f := congrArg Complex.im g; norm_num [testB,branch] at f
    · have f := congrArg Complex.re g; norm_num [testB,branch] at f
  · have e : z = -1 := by
      rcases h with h|h <;> norm_num [branch] at h <;> first | exact h.symm | linear_combination h | linear_combination -h
    subst z
    rcases g with g|g
    · have f := congrArg Complex.im g; norm_num [testB,branch] at f
    · have f := congrArg Complex.re g; norm_num [testB,branch] at f

lemma bit_sep (b d : Bool) (z : ℂ)
    (h : ∀ a, chord a b = chord a d ∨ chord a b = z * chord a d) : b = d := by
  by_contra ne
  have e (a) : chord a b = z * chord a d := by
    rcases h a with hz|hz
    · have f := congrArg Complex.im hz
      cases a <;> cases b <;> cases d <;> (first | contradiction | norm_num [chord] at f)
    · exact hz
  have f : chord false b * chord true d = chord true b * chord false d := by
    rw [e false,e true]
    ring
  have g := congrArg Complex.im f
  cases b <;> cases d <;> (first | contradiction | norm_num [chord] at g)
end
end SC4043

open SC4043

theorem schur_phase_chord_separation {J : Type} [DecidableEq J] (u : J → ℂ)
    (hu : ∀ j, ‖u j‖ = 1) :
    (∀ a b z, (∀ j, word u a j = word u b j ∨ word u a j = z * word u b j) → a=b) ∧
    (∀ i a, ∃ d, ∀ b, (i=ctrl ∨ word u b ctrl = word u a ctrl) →
      word u b i = word u a i ∨ word u b i = d) := by
  constructor
  · rintro ⟨b,S⟩ ⟨d,T⟩ z h
    have e : b = d := ctrl_sep b d z (h ctrl) (h checkB)
    subst d
    suffices hs : S = T by rw [hs]
    ext j
    have g : decide (j ∈ S) = decide (j ∈ T) := by
      apply bit_sep _ _ z
      intro a
      have f := h (slot j a)
      change twist u b j * chord a (decide (j ∈ S)) = twist u b j * chord a (decide (j ∈ T)) ∨
          twist u b j * chord a (decide (j ∈ S)) = z * (twist u b j * chord a (decide (j ∈ T))) at f
      rw [mul_left_comm z] at f
      exact f.imp (mul_left_cancel₀ (tw_ne u hu b j)) (mul_left_cancel₀ (tw_ne u hu b j))
    simpa using g
  · rintro (x | (d | ⟨j,d⟩)) ⟨b,S⟩
    · exact ⟨1, fun _ _ => Or.inl rfl⟩
    · cases d
      · refine ⟨branch (!b), ?_⟩
        rintro ⟨f,T⟩ _
        cases b <;> cases f <;> simp [word]
      · refine ⟨0, ?_⟩
        rintro ⟨f,T⟩ h
        cases b <;> cases f <;> (first | exact Or.inl rfl | norm_num [ctrl,word,branch] at h)
    · refine ⟨twist u b j * chord d (!decide (j ∈ S)), ?_⟩
      rintro ⟨f,T⟩ h
      have e : f=b := by cases f <;> cases b <;> (first | rfl | (norm_num [ctrl,word,branch] at h; cases h))
      subst f
      simp only [word]
      cases decide (j ∈ S) <;> cases decide (j ∈ T) <;> simp
