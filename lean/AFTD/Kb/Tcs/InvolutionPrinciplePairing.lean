import AFTD.Prelude
import AFTD.Kb.Tcs.InvolutionPrincipleUniqueStep
import AFTD.Kb.Tcs.InvolutionPrincipleTermination
import AFTD.Kb.Tcs.InvolutionPrincipleReversal
import AFTD.Kb.Tcs.InvolutionPrincipleEndpointsNe

/-!
# involution_principle_pairing

Topic: combinatorics   Node: d89a6fdab44d

Provenance: formalization of a published result. Source: arXiv:2612.39290 Lemma 2.1 (Explicit bijections of Ramanujan congruences based on rank and crank)

Let α be a finite type. Let U : α → α be a fixed-point-free involution, let domV be a subset of α, and let V : α → α map domV to domV as a fixed-point-free involution on domV. Then: (1) for every x ∉ domV, there exists a unique y such that for some k : ℕ, the iterate (U ∘ V)^[k] (U x) lies outside domV while all earlier iterates (U ∘ V)^[j] (U x) for j < k lie in domV, and y = (U ∘ V)^[k] (U x); and (2) there exists a fixed-point-free involution f on the subtype {x // x ∉ domV} sending each x to this terminating element (U ∘ V)^[k] (U x.1).
-/

/-- Involution principle pairing for involutions and partial involutions. -/
theorem involution_principle_pairing
    {α : Type*} [Fintype α]
    (U : α → α) (hU_inv : Function.Involutive U) (hU_fpf : ∀ x, U x ≠ x)
    (domV : Set α)
    (V : α → α) (hV_maps : ∀ x ∈ domV, V x ∈ domV)
    (hV_inv : ∀ x ∈ domV, V (V x) = x) (hV_fpf : ∀ x ∈ domV, V x ≠ x) :
    (∀ x, x ∉ domV → ∃! y, ∃ k : ℕ,
      (∀ j < k, (U ∘ V)^[j] (U x) ∈ domV) ∧
      (U ∘ V)^[k] (U x) ∉ domV ∧
      y = (U ∘ V)^[k] (U x)) ∧
    ∃ f : {x // x ∉ domV} → {x // x ∉ domV},
      Function.Involutive f ∧
      (∀ x, f x ≠ x) ∧
      ∀ x : {x // x ∉ domV}, ∃ k : ℕ,
        (∀ j < k, (U ∘ V)^[j] (U x.1) ∈ domV) ∧
        (f x).1 = (U ∘ V)^[k] (U x.1) := by
  constructor
  · intro x hx
    rcases involution_principle_termination U hU_inv hU_fpf domV V hV_maps hV_inv hV_fpf x hx with ⟨k, hj, hend⟩
    refine ⟨(U ∘ V)^[k] (U x), ⟨k, hj, hend, rfl⟩, ?_⟩
    intro y' hy'
    rcases hy' with ⟨k', hj', hend', rfl⟩
    have h_eq := involution_principle_unique_step U domV V x k' k hj' hend' hj hend
    exact h_eq.2
  · have hterm : ∀ x : {x // x ∉ domV}, ∃ k : ℕ,
        (∀ j < k, (U ∘ V)^[j] (U x.1) ∈ domV) ∧ (U ∘ V)^[k] (U x.1) ∉ domV :=
      fun x => involution_principle_termination U hU_inv hU_fpf domV V hV_maps hV_inv hV_fpf x.1 x.2
    let k_of : {x // x ∉ domV} → ℕ := fun x => Classical.choose (hterm x)
    have hk_prop : ∀ x : {x // x ∉ domV},
        (∀ j < k_of x, (U ∘ V)^[j] (U x.1) ∈ domV) ∧ (U ∘ V)^[k_of x] (U x.1) ∉ domV :=
      fun x => Classical.choose_spec (hterm x)
    let f : {x // x ∉ domV} → {x // x ∉ domV} :=
      fun x => ⟨(U ∘ V)^[k_of x] (U x.1), (hk_prop x).2⟩
    refine ⟨f, ?_, ?_, ?_⟩
    · intro x
      apply Subtype.ext
      have hrev := involution_principle_reversal U hU_inv domV V hV_maps hV_inv x.1 x.2
        (k_of x) (hk_prop x).1 (hk_prop x).2
      have hy_end : (U ∘ V)^[k_of x] (U (f x).1) ∉ domV := by
        rw [hrev.2]
        exact x.2
      have huniq := involution_principle_unique_step U domV V (f x).1
        (k_of (f x)) (k_of x)
        (hk_prop (f x)).1 (hk_prop (f x)).2
        hrev.1 hy_end
      change (U ∘ V)^[k_of (f x)] (U (f x).1) = x.1
      rw [huniq.2, hrev.2]
    · intro x hfx
      have hval : (f x).1 = x.1 := congrArg Subtype.val hfx
      have hne := involution_principle_endpoints_ne U hU_inv hU_fpf domV V hV_maps hV_inv hV_fpf x.1 x.2
        (k_of x) (hk_prop x).1 (hk_prop x).2
      exact hne hval
    · intro x
      exact ⟨k_of x, (hk_prop x).1, rfl⟩
