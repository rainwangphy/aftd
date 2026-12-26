import AFTD.Prelude
import AFTD.Kb.Tcs.IsSphericalMomentDesign
import AFTD.Kb.Tcs.Op3583ProjectiveEvenLadder
import AFTD.Kb.Tcs.Op3853ProjectiveCountOffCenter

/-!
# antipodal_distance_potential_projective_rigidity

Topic: combinatorics   Node: f5a5139853c2

Provenance: original. Related work: AFTD follow-up to OP-3583 and OP-3727. Related work includes T. Khandhawit, arXiv:2612.17520, Section 4.4 and Conjecture 4.3, and Y. Lyubich, arXiv:math/0703569, on projective cubature. The stronger count for antipodal even orders is proposed here.

For natural numbers d,p,N with d≥2 and p≥2, put q=⌊p/2⌋ and D=binomial(d+q−1,q). Let a be an indexed list of N vectors in real Euclidean d-space, repetitions allowed, with at least one nonzero vector. Suppose R is a positive real number and the sum over i of ‖x−a_i‖^(2p)+‖x+a_i‖^(2p) has a single constant real value for all x with ‖x‖=R. Then at least D indices have a_i≠0. If N=D, there exists a real b>0 with ‖a_i‖=b for every i, and the list obtained by appending the negatives of the vectors b⁻¹ a_i to the vectors b⁻¹ a_i satisfies is_spherical_moment_design at strength 2q+1. That is, the doubled list consists of distinct unit vectors and every directional moment sum of orders 1 through 2q+1 is independent of the unit test direction.
-/

open Finset in
lemma op3853_remove_centers (d p N : ℕ) (_hd : 2 ≤ d) (_hp : 2 ≤ p)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) (R : ℝ) (_hR : 0 < R) (ha : ∃ i, a i ≠ 0)
    (hc : ∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = R →
      (∑ i, (‖x - a i‖ ^ (2*p) + ‖x + a i‖ ^ (2*p))) = K)
    (core : ∀ {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin d)),
      (∃ i, u i ≠ 0) → (∀ i, u i ≠ 0) →
      (∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = R →
        (∑ i, (‖x - u i‖ ^ (2*p) + ‖x + u i‖ ^ (2*p))) = K) →
      let D := Nat.choose (d+p/2-1) (p/2)
      D ≤ n ∧ (n = D → ∃ b : ℝ, 0 < b ∧ (∀ i, ‖u i‖ = b) ∧
        is_spherical_moment_design (2*(p/2)+1)
          (Fin.append (fun i : Fin n => b⁻¹ • u i) (fun i : Fin n => -(b⁻¹ • u i))))) :
    let q := p / 2
    let D := Nat.choose (d+q-1) q
    D ≤ {i : Fin N | a i ≠ 0}.ncard ∧
      (N = D → ∃ b : ℝ, 0 < b ∧ (∀ i, ‖a i‖ = b) ∧
        is_spherical_moment_design (2*q+1)
          (Fin.append (fun i : Fin N => b⁻¹ • a i) (fun i : Fin N => -(b⁻¹ • a i)))) := by
  classical
  intro q D
  let P := fun i => a i ≠ 0
  let e := (Fintype.equivFin (Subtype P)).symm
  let u := fun i => a (e i)
  have hu (i) : u i ≠ 0 := (e i).property
  have hu' : ∃ i, u i ≠ 0 := by
    obtain ⟨j, hj⟩ := ha
    exact ⟨e.symm ⟨j, hj⟩, hu _⟩
  have hc' : ∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = R →
      (∑ i, (‖x - u i‖ ^ (2*p) + ‖x + u i‖ ^ (2*p))) = K := by
    obtain ⟨K, hK⟩ := hc
    refine ⟨K - ∑ _i : {i // ¬P i}, (R^(2*p) + R^(2*p)), fun x hx => ?_⟩
    have reindex := Equiv.sum_comp e (fun j : Subtype P =>
      ‖x - a j‖ ^ (2*p) + ‖x + a j‖ ^ (2*p))
    rw [eq_sub_iff_add_eq, ← hK x hx, ← Fintype.sum_subtype_add_sum_subtype P]
    refine congrArg₂ (· + ·) reindex ?_
    apply sum_congr rfl
    intro i _
    have hi : a i = 0 := by simpa [P] using i.property
    rw [hi, sub_zero, add_zero, hx]
  have hn : D ≤ {i : Fin N | a i ≠ 0}.ncard := by
    rw [← Set.fintypeCard_eq_ncard]
    exact (core u hu' hu hc').1
  refine ⟨hn, fun hN => ?_⟩
  have he : ∀ i, a i ≠ 0 := by
    rw [Set.ncard_eq_toFinset_card'] at hn
    have hs := eq_univ_of_card {i : Fin N | a i ≠ 0}.toFinset
      (le_antisymm (card_le_univ _) (by rw [Fintype.card_fin]; omega))
    intro i
    have hi : i ∈ {i : Fin N | a i ≠ 0}.toFinset := by rw [hs]; exact mem_univ _
    simpa using hi
  exact (core a ha he hc).2 hN

theorem antipodal_distance_potential_projective_rigidity (d p N : ℕ) (hd : 2 ≤ d) (hp : 2 ≤ p)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) (R : ℝ) (hR : 0 < R) (ha : ∃ i, a i ≠ 0)
    (hc : ∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = R →
      (∑ i, (‖x - a i‖ ^ (2*p) + ‖x + a i‖ ^ (2*p))) = K) :
    let q := p / 2
    let D := Nat.choose (d+q-1) q
    D ≤ {i : Fin N | a i ≠ 0}.ncard ∧
      (N = D → ∃ b : ℝ, 0 < b ∧ (∀ i, ‖a i‖ = b) ∧
        is_spherical_moment_design (2*q+1)
          (Fin.append (fun i : Fin N => b⁻¹ • a i) (fun i : Fin N => -(b⁻¹ • a i)))) := by
  apply op3853_remove_centers d p N hd hp a R hR ha hc
  intro n u hu hne hk
  exact op3853_projective_count_off_center hd hp u R hR hu hne hk
