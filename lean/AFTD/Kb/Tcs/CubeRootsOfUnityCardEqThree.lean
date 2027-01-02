import AFTD.Prelude
import AFTD.Kb.Tcs.CubeRootsOfUnity

/-!
# cube_roots_of_unity_card_eq_three

Topic: combinatorics   Node: 290fbd444577

Provenance: helper lemma. arXiv:2612.50041 Section 2

If F is a finite field whose cardinality is congruent to 1 modulo 3, then the finset of cube roots of unity in F has cardinality 3.
-/

private def cube_roots_of_unity_card_eq_three_equiv (F : Type*) [Field F] :
    {a : F // a ^ 3 = 1} ≃ ↥(powMonoidHom 3 : Fˣ →* Fˣ).ker where
  toFun a := ⟨Units.mk0 a.1 (by
    intro h
    have : (0 : F) ^ 3 = 1 := by rw [← h, a.2]
    norm_num at this), by
    rw [MonoidHom.mem_ker]
    exact Units.ext a.2⟩
  invFun u := ⟨u.1.1, by
    have hu := u.2
    rw [MonoidHom.mem_ker] at hu
    have hu' : ((u.1 ^ 3 : Fˣ) : F) = (1 : Fˣ) := congrArg Units.val hu
    exact hu'⟩
  left_inv := by intro a; ext; rfl
  right_inv := by intro u; ext; rfl

/-- In a finite field whose cardinality is 1 mod 3, there are exactly 3 cube roots of unity. -/
theorem cube_roots_of_unity_card_eq_three
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F ≡ 1 [MOD 3]) :
    (cube_roots_of_unity F).card = 3 := by
  have h1 : (cube_roots_of_unity F).card = Fintype.card {a : F // a ^ 3 = 1} := by
    change (Finset.filter (fun a => a ^ 3 = 1) Finset.univ).card = _
    rw [Fintype.card_subtype]
  have h2 : Fintype.card {a : F // a ^ 3 = 1} = Nat.card {a : F // a ^ 3 = 1} :=
    Nat.card_eq_fintype_card.symm
  have h3 : Nat.card {a : F // a ^ 3 = 1} = Nat.card ↥(powMonoidHom 3 : Fˣ →* Fˣ).ker :=
    Nat.card_congr (cube_roots_of_unity_card_eq_three_equiv F)
  have h4 : Nat.card ↥(powMonoidHom 3 : Fˣ →* Fˣ).ker = (Nat.card Fˣ).gcd 3 :=
    IsCyclic.card_powMonoidHom_ker Fˣ 3
  have h5 : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_units, Nat.card_eq_fintype_card]
  have h6 : (Fintype.card F - 1).gcd 3 = 3 :=
    Nat.gcd_eq_right hq.symm.dvd'
  rw [h1, h2, h3, h4, h5, h6]
