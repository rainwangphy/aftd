import AFTD.Prelude
import AFTD.Kb.Tcs.AffineRestrictionTwoPoints
import AFTD.Kb.Tcs.HasMultiplicativeComplexityLe

/-!
# affine_restriction_two_points_exact_dimension

Topic: circuits   Node: a70fd30cb87c

Provenance: formalization of a published result. Source: arXiv:2612.22834, Lemma 3.4. Use the at-least-k restriction and explicitly take a k-dimensional affine subspace through the two points.

For natural numbers n, d and k with 1 ≤ k ≤ n, let T from F₂ⁿ to F₂ᵈ have multiplicative complexity at most n − k. For every two points a and b in F₂ⁿ there is an affine subspace V of dimension exactly k containing both and an affine map A from F₂ⁿ to F₂ᵈ with T(x) = A(x) for every x in V.
-/

namespace TwoPointGates

lemma grow {n k : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (S : Submodule (ZMod 2) (Fin n → ZMod 2)) (s : S ≤ W)
    (lo : Module.finrank (ZMod 2) S ≤ k) (hi : k ≤ Module.finrank (ZMod 2) W) :
    ∃ U : Submodule (ZMod 2) (Fin n → ZMod 2), S ≤ U ∧ U ≤ W ∧ Module.finrank (ZMod 2) U = k := by
  induction k,lo using Nat.le_induction with
  | base => exact ⟨S,le_rfl,s,rfl⟩
  | succ k _ ih =>
    obtain ⟨U,su,uw,r⟩ := ih (by omega)
    have ne : ¬ W ≤ U := by
      intro h
      have := Submodule.finrank_mono h
      omega
    obtain ⟨v,hv,hvu⟩ := SetLike.not_le_iff_exists.mp ne
    refine ⟨U ⊔ Submodule.span (ZMod 2) {v}, su.trans le_sup_left,
      sup_le uw ((Submodule.span_singleton_le_iff_mem _ _).mpr hv),?_⟩
    rw [Submodule.finrank_sup_span_singleton hvu,r]

end TwoPointGates

theorem affine_restriction_two_points_exact_dimension {n d k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (T : (Fin n → ZMod 2) → Fin d → ZMod 2)
    (hT : has_multiplicative_complexity_le T (n - k)) (a b : Fin n → ZMod 2) :
    ∃ (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) (A : (Fin n → ZMod 2) →ᵃ[ZMod 2] Fin d → ZMod 2),
      a ∈ V ∧ b ∈ V ∧ Module.finrank (ZMod 2) ↥V.direction = k ∧ ∀ x ∈ V, T x = A x := by
  obtain ⟨V,A,ha,hb,dim,eq⟩ := affine_restriction_two_points (k:=k) (by omega) T hT a b
  let S := Submodule.span (ZMod 2) {b-a}
  have hS : S ≤ V.direction := (Submodule.span_singleton_le_iff_mem _ _).mpr (V.vsub_mem_direction hb ha)
  have small : Module.finrank (ZMod 2) S ≤ k := by
    exact le_trans (finrank_span_le_card {b-a}) (by simpa using hk)
  obtain ⟨U,su,uv,r⟩ := TwoPointGates.grow V.direction S hS small dim
  refine ⟨AffineSubspace.mk' a U,A,AffineSubspace.self_mem_mk' _ _,
    AffineSubspace.mem_mk'.mpr (su (Submodule.subset_span (Set.mem_singleton _))),
    by rw [AffineSubspace.direction_mk',r],fun x hx => eq x ?_⟩
  have sub := (AffineSubspace.mk'_le_mk'_iff a).mpr uv
  rw [AffineSubspace.mk'_eq ha] at sub
  exact sub hx
