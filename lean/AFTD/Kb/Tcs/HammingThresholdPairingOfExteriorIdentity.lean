import AFTD.Prelude
import AFTD.Kb.Tcs.ExteriorAlgebraCommutativeInCharacteristicTwo
import AFTD.Kb.Tcs.CharacteristicTwoSquareZeroProductXor
import AFTD.Kb.Tcs.HammingGenericInjectionFractionFieldThreshold

/-!
# hamming_threshold_pairing_of_exterior_identity

Topic: combinatorics   Node: 181c5a674120

Provenance: helper lemma. Conditional threshold-pairing construction following https://arxiv.org/html/2607.17261v1, Section 3

If the generic exterior product has the asserted injection-sum top coefficient for every coordinate subset, then binary words admit the exact Hamming-threshold bilinear pairing in the stated finite-dimensional space.
-/

namespace HammingPairingBridge

abbrev In1359Field (n d : ℕ) :=
  FractionRing (MvPolynomial (Fin n × Fin d) (ZMod 2))

abbrev In1359Algebra (n d : ℕ) :=
  ExteriorAlgebra (In1359Field n d) (Fin d → In1359Field n d)

noncomputable def in1359_exterior_basis (n d : ℕ) :
    Module.Basis (Finset (Fin d)) (In1359Field n d) (In1359Algebra n d) :=
  (Pi.basisFun (In1359Field n d) (Fin d)).ExteriorAlgebra

noncomputable def in1359_coordinates (n d : ℕ) :
    In1359Algebra n d ≃ₗ[In1359Field n d]
      (Finset (Fin d) → In1359Field n d) :=
  (in1359_exterior_basis n d).repr.trans
    (Finsupp.linearEquivFunOnFinite (In1359Field n d) (In1359Field n d) _)

noncomputable def in1359_top_pair (n d : ℕ) :
    LinearMap.BilinForm (In1359Field n d) (Finset (Fin d) → In1359Field n d) :=
  let E := (in1359_coordinates n d).symm.toLinearMap
  let top := (in1359_exterior_basis n d).coord Finset.univ
  ((LinearMap.mul (In1359Field n d) (In1359Algebra n d)).compl₁₂ E E).compr₂ top

noncomputable def in1359_word_encoding (n d : ℕ) (v : Fin n → Bool) : In1359Algebra n d :=
  ((List.finRange n).map fun i =>
    if v i then 1 + ExteriorAlgebra.ι (In1359Field n d) (fun j =>
      algebraMap (MvPolynomial (Fin n × Fin d) (ZMod 2)) (In1359Field n d)
        (MvPolynomial.X (i, j))) else 1).prod

noncomputable def in1359_word_coordinates (n d : ℕ) (v : Fin n → Bool) :
    Finset (Fin d) → In1359Field n d :=
  in1359_coordinates n d (in1359_word_encoding n d v)

noncomputable def in1359_subset_encoding (n d : ℕ) (W : Finset (Fin n)) : In1359Algebra n d :=
  ((List.finRange n).map fun i =>
    if i ∈ W then 1 + ExteriorAlgebra.ι (In1359Field n d) (fun j =>
      algebraMap (MvPolynomial (Fin n × Fin d) (ZMod 2)) (In1359Field n d)
        (MvPolynomial.X (i, j))) else 1).prod

noncomputable def in1359_injection_sum (n d : ℕ) (W : Finset (Fin n)) : In1359Field n d :=
  ∑ f : (Fin d ↪ W), ∏ j : Fin d,
    algebraMap (MvPolynomial (Fin n × Fin d) (ZMod 2)) (In1359Field n d)
      (MvPolynomial.X ((f j).val, j))

def in1359_top_coefficient_claim (n d : ℕ) (W : Finset (Fin n)) : Prop :=
  (in1359_exterior_basis n d).coord Finset.univ (in1359_subset_encoding n d W) =
    in1359_injection_sum n d W

end HammingPairingBridge

open HammingPairingBridge

theorem hamming_threshold_pairing_of_exterior_identity
    (n r : ℕ) (hCoeff : ∀ W : Finset (Fin n),
      in1359_top_coefficient_claim n (r + 1) W) :
    let K := In1359Field n (r + 1)
    ∃ (P : (Fin n → Bool) → (Finset (Fin (r + 1)) → K))
      (B : LinearMap.BilinForm K (Finset (Fin (r + 1)) → K)),
      ∀ x y, B (P x) (P y) = 0 ↔ hammingDist x y ≤ r := by
  classical
  let A := In1359Algebra n (r + 1)
  let K := In1359Field n (r + 1)
  letI : CommRing A := { (inferInstance : Ring A) with
    mul_comm := fun a b => (exterior_algebra_commutative_in_characteristic_two K _ a b).eq }
  letI : CharP A 2 :=
    charP_of_injective_algebraMap (ExteriorAlgebra.algebraMap_leftInverse
      (R := K) (Fin (r + 1) → K)).injective 2
  refine ⟨in1359_word_coordinates n (r + 1), in1359_top_pair n (r + 1), ?_⟩
  intro x y
  let W : Finset (Fin n) := Finset.univ.filter fun i => x i ≠ y i
  have hW : W.card = hammingDist x y := rfl
  let u : Fin n → A := fun i => ExteriorAlgebra.ι K (fun j =>
    algebraMap (MvPolynomial (Fin n × Fin (r + 1)) (ZMod 2)) K
      (MvPolynomial.X (i, j)))
  have hu : ∀ i, u i * u i = 0 := by
    intro i
    exact ExteriorAlgebra.ι_sq_zero _
  have hp : in1359_word_encoding n (r + 1) x * in1359_word_encoding n (r + 1) y =
      in1359_subset_encoding n (r + 1) W := by
    have hc := characteristic_two_square_zero_product_xor A (Fin n) u hu x y
    have hx : in1359_word_encoding n (r + 1) x =
        ∏ i, if x i then 1 + u i else 1 := by
      unfold in1359_word_encoding
      exact (Fin.prod_univ_def _).symm
    have hy : in1359_word_encoding n (r + 1) y =
        ∏ i, if y i then 1 + u i else 1 := by
      unfold in1359_word_encoding
      exact (Fin.prod_univ_def _).symm
    have hw : in1359_subset_encoding n (r + 1) W =
        ∏ i, if i ∈ W then 1 + u i else 1 := by
      unfold in1359_subset_encoding
      exact (Fin.prod_univ_def _).symm
    rw [hx, hy, hw]
    simpa [W] using hc
  change in1359_top_pair n (r + 1)
      (in1359_word_coordinates n (r + 1) x) (in1359_word_coordinates n (r + 1) y) = 0 ↔ _
  rw [show in1359_top_pair n (r + 1)
        (in1359_word_coordinates n (r + 1) x) (in1359_word_coordinates n (r + 1) y) =
      (in1359_exterior_basis n (r + 1)).coord Finset.univ
        (in1359_word_encoding n (r + 1) x * in1359_word_encoding n (r + 1) y) by
    simp [in1359_top_pair, in1359_word_coordinates, LinearMap.compr₂_apply,
      LinearMap.compl₁₂_apply]]
  rw [hp]
  rw [show (in1359_exterior_basis n (r + 1)).coord Finset.univ
      (in1359_subset_encoding n (r + 1) W) = in1359_injection_sum n (r + 1) W from
    hCoeff W]
  have hthreshold : in1359_injection_sum n (r + 1) W = 0 ↔ W.card < r + 1 := by
    simpa [in1359_injection_sum, In1359Field] using
      hamming_generic_injection_fraction_field_threshold n (r + 1) W
  rw [hthreshold, hW]
  omega
