import AFTD.Prelude
import AFTD.Kb.Tcs.RainbowCayleyPaths

/-!
# not_rainbow_cayley_path_abelianization_necessary

Topic: combinatorics   Node: e274be0be313

Provenance: original. Related work: refutes `rainbow_cayley_path_abelianization_necessary`

The statement `rainbow_cayley_path_abelianization_necessary` is false: The statement is mathematically false as stated. The definition of `rainbow_cayley_paths` only specifies that `Finset.image (fun i : Fin m => (p i.castSucc)⁻¹ * p i.succ) Finset.univ = C`, without requiring the edge differences to be distinct (i.e., it does not enforce `C.card = m`). Consequently, if a path uses duplicate colors, C has fewer than m elements. For example, for G = Z/2Z, m = 2, x = y = 0, and the path (0, 1, 0), the edge transitions are both 1, so C = {1}. Then ∏ c ∈ C, of c = of 1 ≠ 0 = (-x) + y.
-/

theorem not_rainbow_cayley_path_abelianization_necessary : ¬ (∀ {G : Type*} [Group G] [DecidableEq G] [Fintype G]
    (x y : G) (V C : Finset G) (m : ℕ) (hm : m ≥ 1)
    (p : Fin (m + 1) → G) (hp : p ∈ rainbow_cayley_paths x y V C m), ∏ c ∈ C, Abelianization.of c = (Abelianization.of x)⁻¹ * Abelianization.of y) := by
  intro h
  let G₀ := Multiplicative (ZMod 2)
  let G := ULift G₀
  let x : G := 1
  let y : G := 1
  let g : G := ULift.up (Multiplicative.ofAdd 1)
  let p : Fin 3 → G
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => g
    | ⟨2, _⟩ => 1
  let V_set : Finset G := Finset.image (fun i : Fin 1 => p ⟨i.val + 1, by omega⟩) Finset.univ
  let C_set : Finset G := Finset.image (fun i : Fin 2 => (p i.castSucc)⁻¹ * p i.succ) Finset.univ
  have hm : 2 ≥ 1 := by decide
  have hp : p ∈ rainbow_cayley_paths x y V_set C_set 2 := by
    change p ∈ Finset.filter _ Finset.univ
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    refine ⟨rfl, rfl, ?_, rfl⟩
    rfl
  have h_eq := h x y V_set C_set 2 hm p hp
  have hp0 : p 0 = 1 := rfl
  have hp1 : p 1 = g := rfl
  have hp2 : p 2 = 1 := rfl
  have hC : C_set = {g} := by
    ext a
    simp only [C_set, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · change (p 0)⁻¹ * p 1 = a at hi
        rw [hp0, hp1, inv_one, one_mul] at hi
        exact hi.symm
      · change (p 1)⁻¹ * p 2 = a at hi
        rw [hp1, hp2, mul_one] at hi
        have : g⁻¹ = g := by
          change ULift.up ((Multiplicative.ofAdd (1 : ZMod 2))⁻¹) = ULift.up (Multiplicative.ofAdd 1)
          decide
        rw [this] at hi
        exact hi.symm
    · rintro rfl
      refine ⟨0, ?_⟩
      change (p 0)⁻¹ * p 1 = g
      rw [hp0, hp1, inv_one, one_mul]
  rw [hC] at h_eq
  simp only [Finset.prod_singleton, x, y, map_one, inv_one, one_mul] at h_eq
  have h_contr : Abelianization.lift MulEquiv.ulift.toMonoidHom (Abelianization.of g) =
                 Abelianization.lift MulEquiv.ulift.toMonoidHom (1 : Abelianization G) := by
    rw [h_eq]
  rw [Abelianization.lift_apply_of, map_one] at h_contr
  revert h_contr
  decide
