import AFTD.Prelude

/-!
# oa_ten_three_group_bound

Topic: combinatorics   Node: fbad5d6b3c2c

Provenance: helper lemma. OP-4505, restriction on the 3-part of the order of a group preserving individual columns.

A finite 3-group acting on ten points in which each nonidentity element fixes at most one point has order at most nine.
-/

theorem oa_ten_three_group_bound {P : Type} [Group P] [Fintype P] (hp : IsPGroup 3 P)
    (u : P →* Equiv.Perm (Fin 10))
    (unique : ∀ g : P, g ≠ 1 → ∀ a b : Fin 10, u g a = a → u g b = b → a = b) :
    Fintype.card P ≤ 9 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : MulAction P (Fin 10) := MulAction.compHom _ u
  obtain ⟨a, ha⟩ := hp.nonempty_fixed_point_of_prime_not_dvd_card (Fin 10)
    (by norm_num [Nat.card_eq_fintype_card])
  have fixed : ∀ g : P, g • a = a := MulAction.mem_fixedPoints.mp ha
  obtain ⟨b, hba⟩ := exists_ne a
  -- The orbit of b avoids a and has trivial stabilizer.
  have inj : Function.Injective (fun g : P => g • b) := by
    intro g h he
    change g • b = h • b at he
    apply inv_mul_eq_one.mp
    by_contra hn
    have hb : (g⁻¹ * h) • b = b := by rw [mul_smul, ← he, inv_smul_smul]
    exact hba (unique _ hn b a hb (fixed _))
  have miss : ¬ Function.Surjective (fun g : P => g • b) := by
    intro hs
    obtain ⟨g, hg⟩ := hs a
    change g • b = a at hg
    exact hba ((u g).injective (hg.trans (fixed g).symm))
  have hlt := Fintype.card_lt_of_injective_not_surjective _ inj miss
  rw [Fintype.card_fin] at hlt
  omega
