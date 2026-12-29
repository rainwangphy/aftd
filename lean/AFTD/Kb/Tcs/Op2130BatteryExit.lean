import AFTD.Prelude

/-!
# op2130_battery_exit

Topic: online_algorithms   Node: 8216508873bd

Provenance: helper lemma. OP-2130, nested path schedules with repeated requests. Related work arXiv:2609.21348, Theorem 1.1 (deterministic greedy bound) and arXiv:2611.00388, Theorem 1.2 (a different randomized algorithm).

Suppose an operator on payoffs implements a lazy walk with two fair unit steps on the good states of mass s between −L and L, up to a loss of one in lower payoff comparisons of size at most 5L². Under the stated positivity and linearity conditions and an initial functional giving weight at least p to good states of mass zero, a nonnegative payoff at least one on the good states of mass L has expectation at least p/(25L²) at some fixed time at most 5L².
-/

/-- A fixed observation time for a lazy walk with losses at each interior transition. -/
theorem op2130_battery_exit {α : Type} (P : (α → ℝ) → α → ℝ)
    (Good : α → ℤ → Prop) (L : ℕ) (hL : 2 ≤ L) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hwin : ∀ x, Good x (L : ℤ) → 1 ≤ f x)
    (hshape : ∀ x s, Good x s → s = -(L : ℤ) ∨ s = (L : ℤ) ∨
      (-(L : ℤ) + 2 ≤ s ∧ s ≤ (L : ℤ) - 2))
    (hpos : ∀ F : α → ℝ, (∀ y, 0 ≤ F y) → ∀ x, 0 ≤ P F x)
    (hadd : ∀ (F G : α → ℝ) x, P (fun y => F y + G y) x = P F x + P G x)
    (hscale : ∀ (F : α → ℝ) x,
      P (fun y => 5 * (L : ℝ)^2 * F y) x = 5 * (L : ℝ)^2 * P F x)
    (hstep : ∀ x s, Good x s → -(L : ℤ) + 2 ≤ s → s ≤ (L : ℤ) - 2 →
      ∀ (F : α → ℝ) (g : ℤ → ℝ), (∀ y, 0 ≤ F y) →
      (∀ z, |z| ≤ (L : ℤ) → g z ≤ 5 * (L : ℝ)^2) →
      (∀ y z, |z| ≤ (L : ℤ) → Good y z → g z ≤ F y) →
      (g (s - 2) + 2 * g s + g (s + 2)) / 4 - 1 ≤ P F x)
    (Q : (α → ℝ) → ℝ)
    (qadd : ∀ F G, Q (fun x => F x + G x) = Q F + Q G)
    (qscale : ∀ F, Q (fun x => 5 * (L : ℝ)^2 * F x) = 5 * (L : ℝ)^2 * Q F)
    (p : ℝ) (qinit : ∀ F, (∀ x, 0 ≤ F x) → (∀ x, Good x 0 → (L : ℝ)^2 ≤ F x) →
      (L : ℝ)^2 * p ≤ Q F) :
    ∃ t : ℕ, t ≤ 5 * L^2 ∧ p ≤ 25 * (L : ℝ)^2 * Q (P^[t] f) := by
  let A : ℕ → α → ℝ := Nat.rec (motive := fun _ => α → ℝ)
    (fun _ => 0) (fun _ B x => 5 * (L : ℝ)^2 * f x + P B x)
  have arec (k : ℕ) (x : α) : A (k + 1) x = 5 * (L : ℝ)^2 * f x + P (A k) x := rfl
  have apos (k : ℕ) : ∀ x, 0 ≤ A k x := by
    induction k with
    | zero => exact fun _ => le_rfl
    | succ k ih =>
      intro x
      rw [arec]
      exact add_nonneg (mul_nonneg (by positivity) (hf x)) (hpos _ ih x)
  let g (k : ℕ) (s : ℤ) : ℝ := (s : ℝ)^2 + 3 * (L : ℝ) * s + k - 4 * (L : ℝ)^2
  have gb (k : ℕ) (s : ℤ) (hs : |s| ≤ (L : ℤ)) : g k s ≤ (k : ℝ) := by
    obtain ⟨hl, hr⟩ := abs_le.mp hs
    have ha : -(L : ℝ) ≤ (s : ℝ) := by exact_mod_cast hl
    have hb : (s : ℝ) ≤ (L : ℝ) := by exact_mod_cast hr
    have hc := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ha)
    have hd := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) L)
    unfold g
    linarith only [hc, hd]
  have gl (k : ℕ) (hk : k ≤ 5 * L^2) : ∀ x s, Good x s → g k s ≤ A k x := by
    induction k with
    | zero =>
      intro x s hs
      have h : |s| ≤ (L : ℤ) := by
        rw [abs_le]
        rcases hshape x s hs with h | h | h <;> omega
      have h0 := gb 0 s h
      rw [Nat.cast_zero] at h0
      exact h0.trans (apos 0 x)
    | succ k ih =>
      intro x s hs
      have ht : ((k + 1 : ℕ) : ℝ) ≤ 5 * (L : ℝ)^2 := by exact_mod_cast hk
      rcases hshape x s hs with h | h | ⟨hl, hr⟩
      · subst s
        apply le_trans _ (apos (k+1) x)
        unfold g
        push_cast at ht ⊢
        linarith only [ht, sq_nonneg (L : ℝ)]
      · subst s
        have h1 := mul_le_mul_of_nonneg_left (hwin x hs)
          (show 0 ≤ 5 * (L : ℝ)^2 by positivity)
        have h2 := hpos _ (apos k) x
        rw [arec]
        unfold g
        push_cast at ht ⊢
        linarith only [ht, h1, h2]
      · have hk' : k ≤ 5 * L^2 := by omega
        have hbound : ∀ z, |z| ≤ (L : ℤ) → g k z ≤ 5 * (L : ℝ)^2 :=
          fun z hz => (gb k z hz).trans (by exact_mod_cast hk')
        have hp := hstep x s hs hl hr (A k) (g k) (apos k) hbound
          (fun y z _ hy => ih hk' y z hy)
        have hq := mul_nonneg (show 0 ≤ 5 * (L : ℝ)^2 by positivity) (hf x)
        rw [arec]
        unfold g at hp ⊢
        push_cast at hp ⊢
        linarith only [hp, hq]
  have lower : (L : ℝ)^2 * p ≤ Q (A (5 * L^2)) := by
    apply qinit _ (apos _)
    intro x hx
    have h := gl (5 * L^2) le_rfl x 0 hx
    unfold g at h
    push_cast at h
    linarith only [h]
  have da (k : ℕ) : ∀ x, A (k+1) x = A k x + 5 * (L : ℝ)^2 * (P^[k] f) x := by
    induction k with
    | zero =>
      intro x
      have h := hadd (fun _ => 0) (fun _ => 0) x
      simp only [add_zero] at h
      rw [arec]
      change 5 * (L : ℝ)^2 * f x + P (fun _ => 0) x = 0 + 5 * (L : ℝ)^2 * f x
      linarith only [h]
    | succ k ih =>
      intro x
      have h : P (A (k+1)) x = P (A k) x + 5 * (L : ℝ)^2 * (P^[k.succ] f) x := by
        rw [funext ih, hadd, hscale, Function.iterate_succ_apply']
      rw [arec (k+1), h, arec k]
      ring
  have dq (k : ℕ) : Q (A (k+1)) = Q (A k) + 5 * (L : ℝ)^2 * Q (P^[k] f) := by
    rw [funext (da k), qadd, qscale]
  by_contra hbad
  push Not at hbad
  have upper (k : ℕ) (hk : k ≤ 5 * L^2) : k = 0 ∨ 5 * Q (A k) < (k : ℝ) * p := by
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      right
      have hk' : k ≤ 5 * L^2 := by omega
      have hu : 5 * Q (A k) ≤ (k : ℝ) * p := by
        rcases ih hk' with h | h
        · subst k
          have hz := qadd (fun _ => 0) (fun _ => 0)
          simp only [add_zero] at hz
          rw [Nat.cast_zero, zero_mul]
          change 5 * Q (fun _ => 0) ≤ 0
          linarith only [hz]
        · exact h.le
      rw [dq, Nat.cast_succ]
      linarith only [hu, hbad k hk']
  have hn : 5 * L^2 ≠ 0 := by
    have : 0 < L := by omega
    positivity
  have h := (upper (5 * L^2) le_rfl).resolve_left hn
  push_cast at h
  linarith only [h, lower]
