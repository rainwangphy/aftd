import AFTD.Prelude
import AFTD.Kb.Tcs.TerminalBlockConvexParametrization
import AFTD.Kb.Tcs.EndpointPeelNoisyWordReconstruction
import AFTD.Kb.Tcs.EndpointPeelWordMass
import AFTD.Kb.Tcs.EndpointWordOrderSum
import AFTD.Kb.Tcs.PermutationObservationTwoMoments

/-!
# terminal_block_inventory_reconstruction

Topic: graphs   Node: b76ef3cac249

Provenance: helper lemma. Auxiliary argument for fixed-core reconstruction, arXiv:2612.02091v1, Corollary 4.6 and Theorem G.4.

On a positive-length path with equal nonempty finite groups of terminals, retain permutations whose block-boundary suffixes are full intervals of groups. Observe one prescribed slot per group block. If all product-test sums agree for two terminal symbol arrays, their per-site empirical symbol distributions agree in a single orientation.
-/

open Finset

theorem uniform_permutation_sample_sum {T : Type*} [Fintype T] [DecidableEq T] [Nonempty T] (a : T) (f : T → ℝ) :
    (∑ p : Equiv.Perm T, f (p a)) = Fintype.card (Equiv.Perm T) *
      ((∑ z, f z) / (Fintype.card T : ℝ)) := by
  classical
  have same (b : T) : ∑ p : Equiv.Perm T, f (p a) = ∑ p : Equiv.Perm T, f (p b) := by
    let swap := Equiv.swap a b
    let E : Equiv.Perm (Equiv.Perm T) :=
      { toFun := fun p => swap.trans p
        invFun := fun p => swap.symm.trans p
        left_inv := by intro p; ext; simp
        right_inv := by intro p; ext; simp }
    have hh := Equiv.sum_comp E (fun p => f (p a))
    change (∑ p : Equiv.Perm T, f (p (swap a))) = ∑ p : Equiv.Perm T, f (p a) at hh
    simpa [swap] using hh.symm
  have hc : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ht : (Fintype.card T : ℝ) * (∑ p : Equiv.Perm T, f (p a)) =
      Fintype.card (Equiv.Perm T) * ∑ z, f z := by
    calc
      _ = ∑ _b : T, ∑ p : Equiv.Perm T, f (p a) := by simp
      _ = ∑ b : T, ∑ p : Equiv.Perm T, f (p b) := sum_congr rfl fun b _ => same b
      _ = ∑ p : Equiv.Perm T, ∑ b, f (p b) := sum_comm
      _ = _ := by simp_rw [Equiv.sum_comp _ f]; simp
  rw [←mul_div_assoc,eq_div_iff hc]
  linarith

noncomputable def terminal_symbol_row {I T A : Type*} [Fintype T] [DecidableEq A]
    (v : I → T → A) (i : I) (z : A) : ℝ :=
  (∑ j, if v i j = z then (1:ℝ) else 0) / Fintype.card T

theorem terminal_symbol_test {I T A : Type*} [Fintype T] [Fintype A] [DecidableEq A]
    (v : I → T → A) (i : I) (f : A → ℝ) :
    (∑ z, f z * terminal_symbol_row v i z) = (∑ j, f (v i j)) / Fintype.card T := by
  simp only [terminal_symbol_row,←mul_div_assoc,←sum_div,mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp [mul_ite]

theorem terminal_symbol_normalized {I T A : Type*} [Fintype T] [DecidableEq T] [Nonempty T] [Fintype A] [DecidableEq A]
    (v : I → T → A) (i : I) : ∑ z, terminal_symbol_row v i z = 1 := by
  have hh := terminal_symbol_test v i (fun _ => 1)
  simpa [Fintype.card_ne_zero] using hh

theorem terminal_block_test_factor {n : ℕ} {T A : Type*} [Fintype T] [DecidableEq T] [Nonempty T]
    [Fintype A] [DecidableEq A] (e : Equiv.Perm (Fin n)) (slot : Fin n → T)
    (v : Fin n → T → A) (F : Fin n → A → ℝ) :
    ∑ s : Fin n → Equiv.Perm T, ∏ i, F i (v (e i) (s i (slot i))) =
      (Fintype.card (Equiv.Perm T) : ℝ)^n * ∏ i, ∑ z, F i z * terminal_symbol_row v (e i) z := by
  classical
  rw [← Fintype.prod_sum (fun i (p : Equiv.Perm T) => F i (v (e i) (p (slot i))))]
  have hh (i : Fin n) : ∑ p : Equiv.Perm T, F i (v (e i) (p (slot i))) =
      Fintype.card (Equiv.Perm T) * ∑ z, F i z * terminal_symbol_row v (e i) z := by
    rw [terminal_symbol_test]
    exact uniform_permutation_sample_sum (slot i) (fun x => F i (v (e i) x))
  simp_rw [hh]
  rw [prod_mul_distrib]
  simp

noncomputable def terminal_block_test_sum {n : ℕ} {T A : Type*} [Fintype T] [DecidableEq T]
    (v : Fin n → T → A) (slot : Fin n → T) (F : Fin n → A → ℝ) : ℝ := by
  classical
  exact ∑ p ∈ univ.filter (terminal_block_convex (n := n) (T := T)),
    ∏ i : Fin n, F i (v (p.symm (i,slot i)).1 (p.symm (i,slot i)).2)

theorem terminal_block_observation_factorization {n : ℕ} (hn : 0<n) {T A : Type*}
    [Fintype T] [DecidableEq T] [Nonempty T] [Fintype A] [DecidableEq A]
    (v : Fin n → T → A) (slot : Fin n → T) (F : Fin n → A → ℝ) :
    2 * terminal_block_test_sum v slot F = (Fintype.card (Equiv.Perm T) : ℝ)^n *
      permutation_observation_polynomial (range n).powerset (endpoint_peel_order n) (terminal_symbol_row v) F := by
  classical
  let P := (path_peel_orders n) ×ˢ (univ : Finset (Fin n → Equiv.Perm T))
  let pack := fun z : (Equiv.Perm (Fin n)) × (Fin n → Equiv.Perm T) => terminal_block_permutation z.1 z.2
  have hset : (univ.filter (terminal_block_convex (n := n) (T := T))) = P.image pack := by
    ext p
    simp only [mem_filter,mem_univ,true_and,terminal_block_convex_parametrization,mem_image, P]
    constructor
    · rintro ⟨e,h,s,rfl⟩
      exact ⟨(e,s),mem_product.mpr ⟨h,mem_univ _⟩,rfl⟩
    · rintro ⟨⟨e,s⟩,h,rfl⟩
      exact ⟨e,(mem_product.mp h).1,s,rfl⟩
  unfold terminal_block_test_sum permutation_observation_polynomial
  rw [hset,sum_image (fun _ _ _ _ h => terminal_block_permutation_injective h)]
  change 2 * ∑ z ∈ (path_peel_orders n) ×ˢ (univ : Finset (Fin n → Equiv.Perm T)),
    (∏ i, F i (v (z.1 i) (z.2 i (slot i)))) = _
  rw [sum_product]
  simp_rw [terminal_block_test_factor]
  rw [←mul_sum,endpoint_word_order_sum hn (fun e => ∏ i, ∑ z, F i z * terminal_symbol_row v (e i) z)]
  ring

open Finset in
theorem terminal_block_inventory_reconstruction {n : ℕ} (hn : 0<n) {T A : Type*}
    [Fintype T] [DecidableEq T] [Nonempty T] [Fintype A] [DecidableEq A]
    (v w : Fin n → T → A) (slot : Fin n → T)
    (hlaw : ∀ F, terminal_block_test_sum v slot F = terminal_block_test_sum w slot F) :
    (∀ i, terminal_symbol_row v i = terminal_symbol_row w i) ∨
      (∀ i, terminal_symbol_row v i = terminal_symbol_row w i.rev) := by
  classical
  apply endpoint_peel_noisy_word_reconstruction _ _ (terminal_symbol_normalized v) (terminal_symbol_normalized w)
  intro z
  let F : Fin n → A → ℝ := fun i a => if a = z i then 1 else 0
  have coeff (v' : Fin n → T → A) :
      permutation_observation_polynomial (range n).powerset (endpoint_peel_order n) (terminal_symbol_row v') F =
        endpoint_peel_word_mass (terminal_symbol_row v') z := by
    unfold permutation_observation_polynomial endpoint_peel_word_mass
    apply sum_congr rfl
    intro S _
    apply prod_congr rfl
    intro i _
    simp [F,ite_mul]
  have h := congrArg (fun a : ℝ => 2*a) (hlaw F)
  change 2 * terminal_block_test_sum v slot F = 2 * terminal_block_test_sum w slot F at h
  rw [terminal_block_observation_factorization hn,terminal_block_observation_factorization hn,coeff,coeff] at h
  exact mul_left_cancel₀ (pow_ne_zero n (by exact_mod_cast (Fintype.card_ne_zero (α := Equiv.Perm T)) : (Fintype.card (Equiv.Perm T) : ℝ) ≠ 0)) h
