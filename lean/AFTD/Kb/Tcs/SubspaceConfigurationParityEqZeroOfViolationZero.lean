import AFTD.Prelude
import AFTD.Kb.Tcs.SubspaceConfigurationViolation
import AFTD.Kb.Tcs.SubspaceConfiguration

/-!
# subspace_configuration_parity_eq_zero_of_violation_zero

Topic: information   Node: f47aaf7bc5a1

Provenance: formalization of a published result. Source: arXiv:2612.07556, Lemma 3(b)

For every subspace configuration on a finite-dimensional vector space V, if the violation V_viol = 0, then the parity subspace P has dimension 0.
-/

/-- Part (b) of the parity bound: if V = 0 then P = 0. -/
theorem subspace_configuration_parity_eq_zero_of_violation_zero {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] (C : SubspaceConfiguration F V) (hV : subspace_configuration_violation C = 0) : Module.finrank F C.P = 0 := by
  simp only [subspace_configuration_violation] at hV
  have h1 : Module.finrank F ↥((↑C.M * ↑C.T - ↑C.T ^ 2 * ↑C.M : Module.End F V)).range = 0 := by omega
  have h3 : Module.finrank F ↥C.P - Module.finrank F ↥(C.P ⊓ Submodule.comap ((↑C.T : Module.End F V) ^ 2) C.P) = 0 := by omega
  have h5 : Module.finrank F ↥(C.P ⊓ Submodule.map (↑C.T : Module.End F V) C.P) = 0 := by omega
  have hMT : (↑C.M : Module.End F V) * ↑C.T = (↑C.T : Module.End F V) ^ 2 * ↑C.M := by
    have hz : ((↑C.M * ↑C.T - ↑C.T ^ 2 * ↑C.M : Module.End F V)) = 0 := by
      have := (Submodule.finrank_eq_zero (R := F)).mp h1
      rwa [LinearMap.range_eq_bot] at this
    exact sub_eq_zero.mp hz
  have hmin : minpoly F ((↑C.T : Module.End F V) ^ 2) = minpoly F (↑C.T : Module.End F V) := by
    have hconj : (C.M.conjAlgEquiv F) (↑C.T : Module.End F V) = (↑C.T : Module.End F V) ^ 2 := by
      rw [LinearEquiv.conjAlgEquiv_apply]
      ext x
      simp only [LinearMap.comp_apply]
      have h := congrArg (fun f : Module.End F V => f (C.M.symm x)) hMT
      simp only [Module.End.mul_apply] at h
      simpa using h
    rw [← hconj, minpoly.algEquiv_eq]
  have hTmem : (↑C.T : Module.End F V) ∈
      Submodule.span F (Set.range (fun i : ℕ => ((↑C.T : Module.End F V) ^ 2) ^ i)) := by
    have hfin : ∀ (x : Module.End F V),
        Module.finrank F (Submodule.span F (Set.range (fun i : ℕ => x ^ i))) = (minpoly F x).natDegree := by
      intro x
      rw [show Submodule.span F (Set.range (fun i : ℕ => x ^ i))
          = Submodule.span F (Set.range (fun i : Fin (minpoly F x).natDegree => x ^ (i : ℕ))) from by
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨k, rfl⟩
          exact IsIntegral.mem_span_pow (IsIntegral.of_finite F x) ⟨Polynomial.X ^ k, by simp⟩
        · rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          exact Submodule.subset_span ⟨(i : ℕ), rfl⟩]
      rw [finrank_span_eq_card (linearIndependent_pow (K := F) x), Fintype.card_fin]
    have hBA : Submodule.span F (Set.range (fun i : ℕ => (((↑C.T : Module.End F V)) ^ 2) ^ i))
        ≤ Submodule.span F (Set.range (fun i : ℕ => (↑C.T : Module.End F V) ^ i)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨2 * i, pow_mul (↑C.T : Module.End F V) 2 i⟩
    have hfr : Module.finrank F (Submodule.span F (Set.range (fun i : ℕ => (((↑C.T : Module.End F V)) ^ 2) ^ i)))
        = Module.finrank F (Submodule.span F (Set.range (fun i : ℕ => (↑C.T : Module.End F V) ^ i))) := by
      rw [hfin, hfin, hmin]
    have hEq : Submodule.span F (Set.range (fun i : ℕ => (((↑C.T : Module.End F V)) ^ 2) ^ i))
        = Submodule.span F (Set.range (fun i : ℕ => (↑C.T : Module.End F V) ^ i)) :=
      Submodule.eq_of_le_of_finrank_eq hBA hfr
    rw [hEq]
    exact Submodule.subset_span ⟨1, by simp⟩
  have hle : Module.finrank F ↥C.P ≤ Module.finrank F ↥(C.P ⊓ Submodule.comap ((↑C.T : Module.End F V) ^ 2) C.P) := by
    rw [← Nat.sub_eq_zero_iff_le]; exact h3
  have hmono : Module.finrank F ↥(C.P ⊓ Submodule.comap ((↑C.T : Module.End F V) ^ 2) C.P) ≤ Module.finrank F ↥C.P :=
    Submodule.finrank_mono inf_le_left
  have hinf : C.P ⊓ Submodule.comap ((↑C.T : Module.End F V) ^ 2) C.P = C.P :=
    Submodule.eq_of_le_of_finrank_eq inf_le_left (le_antisymm hmono hle)
  have hT2P : C.P ≤ Submodule.comap ((↑C.T : Module.End F V) ^ 2) C.P := inf_eq_left.mp hinf
  have hPres : ∀ i : ℕ, ∀ x ∈ C.P, ((((↑C.T : Module.End F V)) ^ 2) ^ i) x ∈ C.P := by
    intro i
    induction i with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
        intro x hx
        have h1' : ((((↑C.T : Module.End F V)) ^ 2) ^ n) x ∈
            Submodule.comap (((↑C.T : Module.End F V)) ^ 2) C.P := hT2P (ih x hx)
        simpa [pow_succ'] using h1'
  have hPres' : ∀ f ∈ Submodule.span F (Set.range (fun i : ℕ => (((↑C.T : Module.End F V)) ^ 2) ^ i)),
      ∀ x ∈ C.P, f x ∈ C.P := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
        obtain ⟨i, rfl⟩ := hf
        exact hPres i
    | zero => intro x hx; simp
    | add f g hf hg ihf ihg =>
        intro x hx
        simpa using Submodule.add_mem C.P (ihf x hx) (ihg x hx)
    | smul a f hf ih =>
        intro x hx
        simpa using Submodule.smul_mem C.P a (ih x hx)
  have hMapLe : Submodule.map (↑C.T : Module.End F V) C.P ≤ C.P := by
    rintro _ ⟨x, hx, rfl⟩
    exact hPres' _ hTmem x hx
  rw [inf_eq_right.mpr hMapLe] at h5
  rw [← LinearEquiv.finrank_map_eq C.T C.P]
  exact h5
