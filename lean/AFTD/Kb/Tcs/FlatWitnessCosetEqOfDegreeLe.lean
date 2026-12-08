import AFTD.Prelude
import AFTD.Kb.Tcs.FlatWitness
import AFTD.Kb.Tcs.LinearKSubspaces
import AFTD.Kb.Tcs.VectorialHasDegreeLe
import AFTD.Kb.Tcs.FlatWitnessZeroOfDegreeLt
import AFTD.Kb.Tcs.BooleanDerivative
import AFTD.Kb.Tcs.HasDegreeLe
import AFTD.Kb.Tcs.BooleanDerivativeHasDegreeLePred
import AFTD.Kb.Tcs.AffineKFlats

/-!
# flat_witness_coset_eq_of_degree_le

Topic: cryptography   Node: 29c63edaf8de

Provenance: helper lemma. arXiv:2612.07480, Proposition 2.1(2)(i)

Let 1 ≤ k ≤ n. If F : (Fin n → ZMod 2) → (Fin m → ZMod 2) satisfies vectorial_has_degree_le F k, then for every linear k-subspace U in linear_k_subspaces n k and every vector a : Fin n → ZMod 2, flat_witness F ((fun x => a + x) '' (U : Set (Fin n → ZMod 2))) = flat_witness F (U : Set (Fin n → ZMod 2)).
-/

/-- If F has algebraic degree at most k, then the witness of any affine coset a + U equals the witness of U for every linear k-subspace U. -/
theorem flat_witness_coset_eq_of_degree_le {n m k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (hdeg : vectorial_has_degree_le F k) (U : Submodule (ZMod 2) (Fin n → ZMod 2)) (hU : U ∈ linear_k_subspaces n k) (a : Fin n → ZMod 2) : flat_witness F ((fun x => a + x) '' (U : Set (Fin n → ZMod 2))) = flat_witness F (U : Set (Fin n → ZMod 2)) := by
  classical
  have hdeg_G : vectorial_has_degree_le (fun x => F (a + x) + F x) (k - 1) := by
    intro j
    have hk : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
    have hfj : has_degree_le (fun x => F x j) ((k - 1) + 1) := by
      rw [← hk]
      exact hdeg j
    have hder : has_degree_le (boolean_derivative a (fun x => F x j)) (k - 1) :=
      boolean_derivative_has_degree_le_pred (fun x => F x j) a hfj
    have h_eq : (fun x => (F (a + x) + F x) j) = boolean_derivative a (fun x => F x j) := by
      ext x
      dsimp [boolean_derivative]
      rw [add_comm (F x j), add_comm a x]
    rw [h_eq]
    exact hder
  have hA : U.toAffineSubspace ∈ affine_k_flats n k := by
    have hrank : Module.finrank (ZMod 2) ↥U = k := by simpa [linear_k_subspaces] using hU
    have hne : (U.toAffineSubspace : Set (Fin n → ZMod 2)).Nonempty := ⟨0, Submodule.zero_mem U⟩
    have hne_bot : U.toAffineSubspace ≠ ⊥ := (AffineSubspace.nonempty_iff_ne_bot U.toAffineSubspace).1 hne
    have hdir : Module.finrank (ZMod 2) ↥U.toAffineSubspace.direction = k := by
      rw [Submodule.toAffineSubspace_direction]
      exact hrank
    simp [affine_k_flats, hne_bot, hdir]
  have h_zero : flat_witness (fun x => F (a + x) + F x) (U : Set (Fin n → ZMod 2)) = 0 :=
    flat_witness_zero_of_degree_lt hk1 hkn (fun x => F (a + x) + F x) hdeg_G U.toAffineSubspace hA
  have h_add : flat_witness (fun x => F (a + x) + F x) (U : Set (Fin n → ZMod 2)) =
      flat_witness F ((fun x => a + x) '' (U : Set (Fin n → ZMod 2))) +
      flat_witness F (U : Set (Fin n → ZMod 2)) := by
    dsimp [flat_witness]
    rw [Finset.sum_add_distrib]
    congr 1
    have hinj : Function.Injective (fun x : Fin n → ZMod 2 => a + x) := by
      intro x y h
      exact add_left_cancel h
    have h_finset : ((fun x => a + x) '' (U : Set (Fin n → ZMod 2))).toFinite.toFinset =
        (U : Set (Fin n → ZMod 2)).toFinite.toFinset.image (fun x => a + x) := by
      ext y
      simp
    rw [h_finset, Finset.sum_image (by intros x _ y _ h; exact hinj h)]
  rw [h_add] at h_zero
  funext j
  have hj : (flat_witness F ((fun x => a + x) '' (U : Set (Fin n → ZMod 2))) +
      flat_witness F (U : Set (Fin n → ZMod 2))) j = 0 := by
    rw [h_zero]
    rfl
  dsimp at hj
  let X := flat_witness F ((fun x => a + x) '' (U : Set (Fin n → ZMod 2))) j
  let Y := flat_witness F (U : Set (Fin n → ZMod 2)) j
  change X = Y
  calc X = X + 0 := by rw [add_zero]
       _ = X + (X + Y) := by rw [hj]
       _ = (X + X) + Y := by rw [add_assoc]
       _ = 0 + Y := by rw [CharTwo.add_self_eq_zero X]
       _ = Y := by rw [zero_add]
