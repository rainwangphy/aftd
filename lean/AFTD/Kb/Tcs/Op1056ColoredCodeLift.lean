import AFTD.Prelude

/-!
# op1056_colored_code_lift

Topic: combinatorics   Node: ffcd80ee1399

Provenance: helper lemma. The coloring lift in https://arxiv.org/html/2611.03956, Lemma 5.10.

A maximal radius-r code whose pairs at distance r+1 receive distinct labels lifts to a maximal radius-(r+1) code after adjoining one complete-graph coordinate; the two displayed conditions state separation and covering.
-/

theorem op1056_colored_code_lift (V : Type*) (dist : V → V → ℕ) (C : Set V) (r q : ℕ) (f : V → Fin q)
    (hsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → r < dist x y)
    (hcover : ∀ x, ∃ y ∈ C, dist x y ≤ r)
    (hcolor : ∀ x ∈ C, ∀ y ∈ C, dist x y = r + 1 → f x ≠ f y) :
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → r + 1 < dist x y + (if f x = f y then 0 else 1)) ∧
    (∀ x, ∀ z : Fin q, ∃ y ∈ C, dist x y + (if z = f y then 0 else 1) ≤ r + 1) := by
  refine ⟨fun x hx y hy hne => ?_, fun x z => ?_⟩
  · have hlt := hsep x hx y hy hne
    by_cases heq : dist x y = r + 1
    · have hfne := hcolor x hx y hy heq
      simp [hfne, heq]
    · split_ifs <;> omega
  · obtain ⟨y, hyC, hydist⟩ := hcover x
    refine ⟨y, hyC, ?_⟩
    split_ifs <;> omega
