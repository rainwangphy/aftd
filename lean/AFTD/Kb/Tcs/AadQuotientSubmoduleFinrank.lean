import AFTD.Prelude
import AFTD.Kb.Tcs.IsPartialSpread

/-!
# aad_quotient_submodule_finrank

Topic: combinatorics   Node: 3e7baa7174fb

Provenance: helper lemma. arXiv:2612.03583 Lemma 2.1 (i)

Let F be a field, V a vector space over F, and ℱ a partial k-spread in V. If U, W ∈ ℱ and U ≠ W, then the image of W in the quotient space V ⧸ U under the canonical projection has dimension k.
-/

/-- Projection modulo one member of a partial k-spread preserves dimension of disjoint members. -/
theorem aad_quotient_submodule_finrank
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (k : ℕ) (ℱ : Finset (Submodule F V))
    (hspread : is_partial_spread k ℱ)
    (U W : Submodule F V) (hU : U ∈ ℱ) (hW : W ∈ ℱ) (hne : U ≠ W) :
    Module.finrank F (Submodule.map U.mkQ W) = k := by
  obtain ⟨hfin, hdisj⟩ := hspread
  have hDW : Disjoint U W := hdisj U hU W hW hne
  have hinj : Function.Injective ⇑(U.mkQ.comp W.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hxU : (x : V) ∈ U := by
      have h : U.mkQ (x : V) = 0 := hx
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
    have hmem : (x : V) ∈ U ⊓ W := Submodule.mem_inf.mpr ⟨hxU, x.2⟩
    rw [hDW.eq_bot] at hmem
    exact Subtype.ext (by simpa using hmem)
  have hmap : Submodule.map U.mkQ W = (U.mkQ.comp W.subtype).range := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [hmap, LinearMap.finrank_range_of_inj hinj]
  exact hfin W hW
