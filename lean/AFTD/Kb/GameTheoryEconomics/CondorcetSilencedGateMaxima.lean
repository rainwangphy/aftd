import AFTD.Prelude

/-!
# condorcet_silenced_gate_maxima

Topic: social_choice   Node: fea92f43c11b

Provenance: helper lemma. OP-4157, IN-2563. Helper on the shared-branch route to the finite election problem at https://hexagonmath.org/pdf/2611.00898v1. The full proposed argument is in state/campaigns/condorcet_four_tools/pruned_gates.md.

In a finite acyclic graph directed from each vertex to its children, compare original natural scores A with scores B obtained by silencing the queried vertices below each gate. Assume that a change at a vertex is bounded by the largest change in a child, counting the whole score A for any silenced child. Then the maximum original score queried is at most the size of the query times the maximum recomputed score. In the other direction the factor is at most two.
-/

open Finset
set_option maxHeartbeats 2400000

theorem condorcet_silenced_gate_maxima
    {X : Type} (V Q : Finset X) (child : X → Finset X) (A B : X → ℕ)
    (sub : Q ⊆ V) (closed : ∀ x ∈ V, child x ⊆ V)
    (dag : ∀ W : Finset X, W ⊆ V → W.Nonempty →
      ∃ z ∈ W, ∀ x ∈ W, z ∉ child x)
    (step : ∀ x ∈ V, ∀ K : ℕ, (∀ y ∈ child x, y ∈ Q → A y ≤ K) →
      (∀ y ∈ child x, y ∉ Q → Nat.dist (A y) (B y) ≤ K) →
      Nat.dist (A x) (B x) ≤ K) :
    Q.sup A ≤ Q.card * Q.sup B ∧ Q.sup B ≤ 2 * Q.sup A := by
  classical
  suffices aux : Q.sup A ≤ Q.card * Q.sup B ∧
      ∀ x ∈ V, Nat.dist (A x) (B x) ≤ Q.sup A by
    refine ⟨aux.1, Finset.sup_le fun x hx => ?_⟩
    have h := aux.2 x (sub hx)
    have hx' : A x ≤ Q.sup A := Finset.le_sup hx
    unfold Nat.dist at h
    omega
  induction V using Finset.strongInductionOn generalizing Q with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with hV|hV
    · subst V
      have q : Q = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => Finset.notMem_empty x (sub hx)
      simp [q]
    obtain ⟨z,hz,top⟩ := dag V (Finset.Subset.refl _) hV
    have down (x) (hx : x ∈ V) : child x ⊆ V.erase z := by
      intro y hy
      exact mem_erase.mpr ⟨fun e => top x hx (e ▸ hy),closed x hx hy⟩
    have peel : Q.erase z ⊆ V.erase z := by
      intro x hx
      exact mem_erase.mpr ⟨(mem_erase.mp hx).1,sub (mem_erase.mp hx).2⟩
    have lift (x) (hx : x ∈ V) (K : ℕ)
        (h₁ : ∀ y ∈ child x, y ∈ Q.erase z → A y ≤ K)
        (h₂ : ∀ y ∈ child x, y ∉ Q.erase z → Nat.dist (A y) (B y) ≤ K) :
        Nat.dist (A x) (B x) ≤ K := by
      apply step x hx K
      · exact fun y hy h => h₁ y hy (mem_erase.mpr ⟨(mem_erase.mp (down x hx hy)).1,h⟩)
      · exact fun y hy h => h₂ y hy (fun e => h (mem_erase.mp e).2)
    obtain ⟨prev,dist⟩ := ih (V.erase z) (erase_ssubset hz) (Q.erase z) peel
      (fun x hx => down x (mem_erase.mp hx).2)
      (fun W h hne => dag W (h.trans (erase_subset _ _)) hne)
      (fun x hx => lift x (mem_erase.mp hx).2)
    have bound (x) (hx : x ∈ V) : Nat.dist (A x) (B x) ≤ (Q.erase z).sup A :=
      lift x hx _ (fun _ _ hy => Finset.le_sup hy) (fun y hy _ => dist y (down x hx hy))
    have up (f : X → ℕ) : (Q.erase z).sup f ≤ Q.sup f :=
      Finset.sup_le fun _ hy => Finset.le_sup (mem_erase.mp hy).2
    refine ⟨?_,fun x hx => (bound x hx).trans (up A)⟩
    have small : (Q.erase z).sup A ≤ (Q.erase z).card * Q.sup B :=
      prev.trans (Nat.mul_le_mul_left _ (up B))
    apply Finset.sup_le
    intro x hx
    by_cases h : x = z
    · subst x
      have eq : Q.card = (Q.erase z).card + 1 := (card_erase_add_one hx).symm
      have d := bound z hz
      have u : B z ≤ Q.sup B := Finset.le_sup hx
      rw [eq,Nat.add_mul,Nat.one_mul]
      unfold Nat.dist at d
      omega
    · have h' : A x ≤ (Q.erase z).sup A := Finset.le_sup (mem_erase.mpr ⟨h,hx⟩)
      exact (h'.trans small).trans (Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _)))
