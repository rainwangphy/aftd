import AFTD.Prelude

/-!
# odd_cofactor_dyadic_representations

Topic: graphs   Node: 56b2ab92146a

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. The normalized model tests the cofactor demands of two prime groups at every scale.

Let u and v be positive integer families on two arbitrary types. Suppose the map ((i,j),k) ↦ u(i)v(j)(2k+1)−1 is a bijection onto the natural numbers. For the exponents A and B of powers of two occurring in u and v respectively, every natural n is a sum r+s for r in A and s in B, with r unique.
-/

theorem odd_cofactor_dyadic_representations {ι κ : Type} (u : ι → ℕ) (v : κ → ℕ)
    (h : Function.Bijective (fun z : (ι × κ) × ℕ => u z.1.1 * v z.1.2 * (2*z.2+1) - 1))
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) :
    let A (r : ℕ) := ∃ i, u i = 2^r
    let B (s : ℕ) := ∃ j, v j = 2^s
    (∀ n : ℕ, ∃ r s, A r ∧ B s ∧ r+s = n) ∧
      ∀ r s a b, A r → B s → A a → B b → r+s = a+b → r = a := by
  intro A B
  constructor
  · intro n
    obtain ⟨⟨⟨i,j⟩,k⟩, he⟩ := h.2 (2^n-1)
    change u i * v j * (2*k+1) - 1 = 2^n-1 at he
    have hpos := Nat.mul_pos (Nat.mul_pos (hu i) (hv j)) (show 0 < 2*k+1 by omega)
    have hp : 0 < (2:ℕ)^n := pow_pos (by decide) _
    have heq : u i * v j * (2*k+1) = 2^n := by omega
    have hd : 2*k+1 ∣ 2^n := heq ▸ dvd_mul_left _ _
    have hcop : Nat.Coprime (2*k+1) 2 := Nat.coprime_two_right.mpr ⟨k,rfl⟩
    have hk := Nat.eq_one_of_dvd_coprimes (hcop.pow_right n) dvd_rfl hd
    rw [hk,mul_one] at heq
    obtain ⟨r,_,hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show u i ∣ 2^n by rw [← heq]; exact dvd_mul_right _ _)
    obtain ⟨s,_,hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show v j ∣ 2^n by rw [← heq]; exact dvd_mul_left _ _)
    refine ⟨r,s,⟨i,hr⟩,⟨j,hs⟩,?_⟩
    apply (pow_right_strictMono₀ (show (1:ℕ) < 2 by decide)).injective
    change (2:ℕ)^(r+s) = 2^n
    rw [pow_add,← hr,← hs,heq]
  rintro r s a b ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ ⟨l,hl⟩ he
  have heq : ((i,j),(0:ℕ)) = ((k,l),0) := by
    apply h.1
    dsimp only
    rw [hi,hj,hk,hl,← pow_add,← pow_add,he]
  have hik : i = k := congrArg (fun z => z.1.1) heq
  subst k
  exact (pow_right_strictMono₀ (show (1:ℕ) < 2 by decide)).injective (hi.symm.trans hk)
