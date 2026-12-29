import AFTD.Prelude

/-!
# wenger_moment_grid_coordinates

Topic: graphs   Node: dad0a605a125

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1. Passage from the incidence equations to coordinate lines.

For a field F with exactly n+1 elements, there is a bijection from label vectors indexed by Fin (n+1) to words with coordinates indexed by F such that two labels lie on the same line of direction t, meaning t times each entry minus the following entry agrees in the two labels, if and only if the words agree outside t.
-/

open Matrix

theorem wenger_moment_grid_coordinates (F : Type*) [Field F] [Fintype F]
    (n : ℕ) (hf : Fintype.card F = n+1) :
    ∃ T : (Fin (n+1) → F) ≃ (F → F),
      ∀ (X Z : Fin (n+1) → F) (t : F),
        (∀ j : Fin n, t * X j.castSucc - X j.succ = t * Z j.castSucc - Z j.succ) ↔
        ∀ s, s ≠ t → T X s = T Z s := by
  classical
  let e := Fintype.equivFinOfCardEq hf
  let A := vandermonde e.symm
  have unit : IsUnit A.det := isUnit_iff_ne_zero.mpr
    (det_vandermonde_ne_zero_iff.mpr e.symm.injective)
  let T : (Fin (n+1) → F) ≃ (F → F) :=
    { toFun := fun v s => (v ᵥ* A⁻¹) (e s)
      invFun := fun v => (v ∘ e.symm) ᵥ* A
      left_inv := by
        intro v
        change ((fun s => (v ᵥ* A⁻¹) (e s)) ∘ e.symm) ᵥ* A = v
        rw [show ((fun s => (v ᵥ* A⁻¹) (e s)) ∘ e.symm) = v ᵥ* A⁻¹ by
          funext j; simp, vecMul_vecMul,nonsing_inv_mul A unit,vecMul_one]
      right_inv := by
        intro v
        funext s
        change ((v ∘ e.symm) ᵥ* A ᵥ* A⁻¹) (e s) = v s
        rw [vecMul_vecMul,mul_nonsing_inv A unit,vecMul_one]
        simp }
  refine ⟨T,fun X Z t => ?_⟩
  have row (a : F) (j : Fin (n+1)) : (Pi.single (e t) a ᵥ* A) j = a * t ^ j.val := by
    rw [single_vecMul,Pi.smul_apply,smul_eq_mul,row_apply]
    simp [A,vandermonde_apply]
  constructor
  · intro h s ne
    have he : X-Z = Pi.single (e t) (X 0-Z 0) ᵥ* A := by
      funext j
      rw [Pi.sub_apply,row]
      induction j using Fin.induction with
      | zero => simp
      | succ j ih =>
        rw [Fin.val_succ,pow_succ]
        rw [Fin.val_castSucc] at ih
        linear_combination t * ih - h j
    change (X ᵥ* A⁻¹) (e s) = (Z ᵥ* A⁻¹) (e s)
    apply sub_eq_zero.mp
    rw [← Pi.sub_apply, ← sub_vecMul,he,vecMul_vecMul,mul_nonsing_inv A unit,vecMul_one]
    exact Pi.single_eq_of_ne (e.injective.ne ne) _
  · intro h j
    let a := T X t - T Z t
    have he : (X-Z) ᵥ* A⁻¹ = Pi.single (e t) a := by
      funext m
      obtain ⟨s,rfl⟩ := e.surjective m
      rw [sub_vecMul,Pi.sub_apply,Pi.single_apply]
      change T X s - T Z s = _
      by_cases hs : s=t
      · subst s; simp [a]
      rw [if_neg (e.injective.ne hs),h _ hs,sub_self]
    have d (j : Fin (n+1)) : X j - Z j = a * t ^ j.val := by
      have eq := congrArg (fun u => u ᵥ* A) he
      rw [vecMul_vecMul,nonsing_inv_mul A unit,vecMul_one] at eq
      rw [← Pi.sub_apply,eq,row]
    have ds := d j.succ
    rw [Fin.val_succ,pow_succ] at ds
    have dc := d j.castSucc
    rw [Fin.val_castSucc] at dc
    linear_combination t * dc - ds
