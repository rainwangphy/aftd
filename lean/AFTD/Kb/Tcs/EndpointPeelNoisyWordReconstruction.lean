import AFTD.Prelude
import AFTD.Kb.Tcs.EndpointPeelWordMass
import AFTD.Kb.Tcs.EndpointPeelMomentReconstruction
import AFTD.Kb.Tcs.EndpointPeelLinearProbeOrientation
import AFTD.Kb.Tcs.EndpointPeelFullMixed
import AFTD.Kb.Tcs.PermutationObservationTwoMoments
import AFTD.Kb.Tcs.EndpointPeelRead
import AFTD.Kb.Tcs.EndpointPeelMarginal
import AFTD.Kb.Tcs.EndpointPeelMixed

/-!
# endpoint_peel_noisy_word_reconstruction

Topic: graphs   Node: 93c7b9e59974

Provenance: helper lemma. Auxiliary argument for fixed-core reconstruction, arXiv:2612.02091v1, Corollary 4.6 and Theorem G.4.

For any path length n and any finite alphabet, let each position have its own probability vector for an independently emitted character. Repeatedly choose the left or right endpoint with equal probability, emit once from that position and remove it. Equal complete word laws imply that the entire sequence of row distributions agrees up to reversal, even when distributions coincide or have overlapping support. Algebraically the theorem permits any real normalized rows.
-/

open Finset

theorem endpoint_peel_order_read (n : ℕ) (S : Finset ℕ) (x : ℕ → ℝ) (i : Fin n) :
    x (endpoint_peel_order n S i).val =
      endpoint_peel_read x (fun j => x (n-1-j)) S i.val := by
  change x (if i.val ∈ S then (range i.val ∩ S).card else n-1-(range i.val \ S).card) = _
  by_cases h : i.val ∈ S <;> simp [endpoint_peel_read,h]

theorem endpoint_peel_word_transform {n : ℕ} {A : Type*} [Fintype A]
    (p : Fin n → A → ℝ) (F : Fin n → A → ℝ) :
    permutation_observation_polynomial (range n).powerset (endpoint_peel_order n) p F =
      ∑ w : Fin n → A, (∏ i, F i (w i)) * endpoint_peel_word_mass p w := by
  classical
  unfold permutation_observation_polynomial endpoint_peel_word_mass
  simp_rw [Fintype.prod_sum]
  rw [sum_comm (s := (range n).powerset) (t := univ)]
  apply sum_congr rfl
  intro w _
  rw [mul_sum]
  apply sum_congr rfl
  intro S _
  exact prod_mul_distrib

open Finset in
theorem endpoint_peel_noisy_word_reconstruction {n : ℕ} {A : Type*} [Fintype A]
    (p q : Fin n → A → ℝ) (hp : ∀ i, ∑ z, p i z = 1) (hq : ∀ i, ∑ z, q i z = 1)
    (he : ∀ w : Fin n → A, endpoint_peel_word_mass p w = endpoint_peel_word_mass q w) :
    (∀ i, p i = q i) ∨ (∀ i, p i = q i.rev) := by
  classical
  let a : ℕ → A → ℝ := fun j => if h : j<n then p ⟨j,h⟩ else 0
  let b : ℕ → A → ℝ := fun j => if h : j<n then q ⟨j,h⟩ else 0
  have hpoly (F : Fin n → A → ℝ) :
      permutation_observation_polynomial (range n).powerset (endpoint_peel_order n) p F =
      permutation_observation_polynomial (range n).powerset (endpoint_peel_order n) q F := by
    rw [endpoint_peel_word_transform,endpoint_peel_word_transform]
    simp_rw [he]
  have response (f : A → ℝ) :
      let X := fun j => ∑ z, f z * a j z
      let U := fun j => ∑ z, f z * b j z
      (∀ i < n, X i = U i ∧ X (n-1-i) = U (n-1-i)) ∨
      (∀ i < n, X i = U (n-1-i) ∧ X (n-1-i) = U i) := by
    let X := fun j => ∑ z, f z * a j z
    let U := fun j => ∑ z, f z * b j z
    let Y := fun j => X (n-1-j)
    let V := fun j => U (n-1-j)
    have ha (S : Finset ℕ) (i : Fin n) :
        ∑ z, f z * p (endpoint_peel_order n S i) z = endpoint_peel_read X Y S i := by
      rw [← endpoint_peel_order_read]
      simp [X,a]
    have hb (S : Finset ℕ) (i : Fin n) :
        ∑ z, f z * q (endpoint_peel_order n S i) z = endpoint_peel_read U V S i := by
      rw [← endpoint_peel_order_read]
      simp [U,b]
    obtain ⟨h1,h2⟩ := permutation_observation_two_moments (range n).powerset
      (by exact ⟨∅,mem_powerset.mpr (empty_subset _)⟩) (endpoint_peel_order n) p q hp hq hpoly f
    have hfirst (i : Fin n) :
        ∑ S ∈ (range n).powerset, endpoint_peel_read X Y S i =
          ∑ S ∈ (range n).powerset, endpoint_peel_read U V S i := by
      simpa only [ha,hb] using h1 i
    have hpair (i j : Fin n) :
        ∑ S ∈ (range n).powerset, endpoint_peel_read X Y S i * endpoint_peel_read X Y S j =
          ∑ S ∈ (range n).powerset, endpoint_peel_read U V S i * endpoint_peel_read U V S j := by
      simpa only [ha,hb] using h2 i j
    apply endpoint_peel_moment_reconstruction n X Y U V
    · intro t ht
      apply mul_left_cancel₀ (pow_ne_zero (n-(t+1)) (by norm_num : (2:ℝ) ≠ 0))
      rw [← endpoint_peel_full_marginal _ _ ht,← endpoint_peel_full_marginal _ _ ht]
      exact hfirst ⟨t,ht⟩
    · intro t ht
      apply mul_left_cancel₀ (pow_ne_zero (n-(t+1)) (by norm_num : (2:ℝ) ≠ 0))
      rw [← endpoint_peel_full_marginal _ _ ht,← endpoint_peel_full_marginal _ _ ht]
      simpa only [pow_two] using hpair ⟨t,ht⟩ ⟨t,ht⟩
    · intro t ht r hr
      apply mul_left_cancel₀ (pow_ne_zero (n-(t+1)) (by norm_num : (2:ℝ) ≠ 0))
      rw [← endpoint_peel_full_mixed _ _ _ ht hr,← endpoint_peel_full_mixed _ _ _ ht hr]
      exact hpair ⟨r,hr.trans ht⟩ ⟨t,ht⟩
  have H := endpoint_peel_linear_probe_orientation n a (fun j => a (n-1-j)) b (fun j => b (n-1-j))
    (fun f => by
      rcases response f with h|h
      · exact Or.inl ⟨fun i hi => (h i hi).1,fun i hi => (h i hi).2⟩
      · exact Or.inr ⟨fun i hi => (h i hi).1,fun i hi => (h i hi).2⟩)
  rcases H with h|h
  · left
    intro i
    simpa [a,b] using (h i i.isLt).1
  · right
    intro i
    have hi : n-1-i.val<n := by omega
    have hv : (⟨n-1-i.val,hi⟩ : Fin n) = i.rev := by
      apply Fin.ext
      simp only [Fin.rev,Fin.val_mk]
      omega
    simpa [a,b,hi,hv] using (h i i.isLt).1
