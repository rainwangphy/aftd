import AFTD.Prelude

/-!
# affine_and_gate_restriction_two_points

Topic: circuits   Node: ca65c68e0bba

Provenance: helper lemma. arXiv:2612.22834 Lemma 3.4

Let $A, B \colon \mathbb{F}_2^n \to \mathbb{F}_2$ be affine functions and $a, b \in \mathbb{F}_2^n$. There exists an affine function $\ell \colon \mathbb{F}_2^n \to \mathbb{F}_2$, an affine function $L \colon \mathbb{F}_2^n \to \mathbb{F}_2$, and a constant $c \in \mathbb{F}_2$ such that $\ell(a) = c$, $\ell(b) = c$, and for all $x \in \mathbb{F}_2^n$ with $\ell(x) = c$, $A(x)B(x) = L(x)$.
-/

lemma affine_and_gate_restriction_two_points_sq (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

lemma affine_and_gate_restriction_two_points_mul_of_add_eq_one (x y : ZMod 2) (h : x + y = 1) : x * y = 0 := by
  revert x y h
  decide

lemma affine_and_gate_restriction_two_points_four_cases (u1 v1 u2 v2 : ZMod 2) :
    (u1 = u2) ∨
    (v1 = v2) ∨
    (u1 = v1 ∧ u2 = v2) ∨
    (u1 + v1 = 1 ∧ u2 + v2 = 1) := by
  revert u1 v1 u2 v2
  decide

/-- For any two affine forms and two points, there is an affine hyperplane containing both points on which their product is affine. -/
lemma affine_and_gate_restriction_two_points
    {n : ℕ} (A B : (Fin n → ZMod 2) →ᵃ[ZMod 2] ZMod 2) (a b : Fin n → ZMod 2) :
    ∃ (ℓ L : (Fin n → ZMod 2) →ᵃ[ZMod 2] ZMod 2) (c : ZMod 2),
      ℓ a = c ∧ ℓ b = c ∧
      ∀ x, ℓ x = c → A x * B x = L x := by
  rcases affine_and_gate_restriction_two_points_four_cases (A a) (B a) (A b) (B b) with
    h1 | h2 | ⟨h3a, h3b⟩ | ⟨h4a, h4b⟩
  · refine ⟨A, (A a) • B, A a, rfl, h1.symm, ?_⟩
    intro x hx
    simp [hx]
  · refine ⟨B, (B a) • A, B a, rfl, h2.symm, ?_⟩
    intro x hx
    simp [hx, mul_comm]
  · refine ⟨A - B, A, 0, ?_, ?_, ?_⟩
    · simp [h3a]
    · simp [h3b]
    · intro x hx
      simp at hx
      have : A x = B x := sub_eq_zero.mp hx
      rw [← this, affine_and_gate_restriction_two_points_sq]
  · refine ⟨A + B, 0, 1, ?_, ?_, ?_⟩
    · simp [h4a]
    · simp [h4b]
    · intro x hx
      simp at hx
      simp [affine_and_gate_restriction_two_points_mul_of_add_eq_one _ _ hx]
