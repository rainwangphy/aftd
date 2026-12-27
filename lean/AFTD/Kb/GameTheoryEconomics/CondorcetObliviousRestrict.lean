import AFTD.Prelude

/-!
# condorcet_oblivious_restrict

Topic: social_choice   Node: ea7209005957

Provenance: helper lemma. OP-4157, IN-2930. Step for the one-voter sampling question in state/campaigns/condorcet_oblivious_sampling_ceiling.md. Used for condorcet_oblivious_three_shared.

Suppose n ≥ 5 and g maps the support of r independent uniform draws on Fin n to a uniform rank for each r from 1 to 4, meaning n times each fiber size equals n^r. Then a function G on finite subsets of Fin n fixes every singleton and has uniform output for the image of any fixed nonempty subset of the four indices of a uniform draw vector, tested by all real functions.
-/

open Finset
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem condorcet_oblivious_restrict (n : ℕ) (hn : 5 ≤ n)
    (g : Finset (Fin n) → Fin n)
    (hg : ∀ r : ℕ, 1 ≤ r → r ≤ 4 → ∀ a : Fin n,
      n * #((univ : Finset (Fin r → Fin n)).filter (fun x => g (univ.image x) = a)) = n ^ r) :
    ∃ G : Finset (Fin n) → Fin n, (∀ a, G {a} = a) ∧
      ∀ S : Finset (Fin 4), S.Nonempty → ∀ f : Fin n → ℝ,
        (𝔼 x : Fin 4 → Fin n, f (G (S.image x))) = 𝔼 a, f a := by
  classical
  have hn0 : 0 < n := by omega
  letI : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hsurj : Function.Surjective (fun a : Fin n => g {a}) := by
    intro a
    have h := hg 1 le_rfl (by decide) a
    rw [pow_one] at h
    have hpos : 0 < #((univ : Finset (Fin 1 → Fin n)).filter
        (fun x => g (univ.image x) = a)) := by
      by_contra! he
      rw [Nat.eq_zero_of_le_zero he, mul_zero] at h
      omega
    obtain ⟨x, hx⟩ := card_pos.mp hpos
    have he := (mem_filter.mp hx).2
    rw [univ_eq_singleton_of_card_one (0 : Fin 1) (by simp), image_singleton] at he
    exact ⟨x 0, he⟩
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective _ (Finite.surjective_iff_bijective.mp hsurj)
  let G (W : Finset (Fin n)) := σ.symm (g W)
  refine ⟨G, fun a => σ.symm_apply_apply a, ?_⟩
  intro S hS f
  have hsize : #S ≤ 4 := by simpa using card_le_univ S
  have avg (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 4) (F : Fin n → ℝ) :
      (𝔼 x : Fin r → Fin n, F (g (univ.image x))) = 𝔼 a, F a := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
    simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    rw [← Finset.sum_fiberwise' (univ : Finset (Fin r → Fin n))
      (fun x => g (univ.image x)) F, sum_mul, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    have ha : (n : ℝ) * (#((univ : Finset (Fin r → Fin n)).filter
        (fun x => g (univ.image x) = a)) : ℝ) = (n : ℝ)^r := by
      exact_mod_cast hg r hr hr' a
    rw [sum_const, nsmul_eq_mul, ← ha]
    ring
  let e : (Fin 4 → Fin n) ≃ (Fin (#S) → Fin n) × ({i : Fin 4 // i ∉ S} → Fin n) :=
    (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => Fin n)).trans
      (Equiv.prodCongr (Equiv.arrowCongr S.equivFin (Equiv.refl _)) (Equiv.refl _))
  have him (x : Fin 4 → Fin n) : S.image x = univ.image (e x).1 := by
    change S.image x = univ.image (fun i : Fin (#S) => x (S.equivFin.symm i).val)
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      refine mem_image.mpr ⟨S.equivFin ⟨i,hi⟩, mem_univ _, ?_⟩
      simp
    · intro hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨_, (S.equivFin.symm i).property, rfl⟩
  calc
    (𝔼 x : Fin 4 → Fin n, f (G (S.image x))) =
        𝔼 z : (Fin (#S) → Fin n) × ({i : Fin 4 // i ∉ S} → Fin n),
          f (G (univ.image z.1)) :=
      Fintype.expect_equiv e _ _ (fun x => by rw [him x])
    _ = 𝔼 x : Fin (#S) → Fin n, f (G (univ.image x)) := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      simp only [Fintype.expect_const]
    _ = 𝔼 a, f (σ.symm a) := avg _ (card_pos.mpr hS) hsize (fun a => f (σ.symm a))
    _ = 𝔼 a, f a := Fintype.expect_equiv σ.symm _ _ (fun _ => rfl)
