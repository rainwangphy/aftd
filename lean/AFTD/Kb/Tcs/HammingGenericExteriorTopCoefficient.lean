import AFTD.Prelude
import AFTD.Kb.Tcs.HammingGenericFullCoefficientThreshold
import AFTD.Kb.Tcs.ExteriorAlgebraCommutativeInCharacteristicTwo
import AFTD.Kb.Tcs.CharacteristicTwoSquareZeroProductXor
import AFTD.Kb.Tcs.ExteriorBasisSingletonMulCharacteristicTwo
import AFTD.Kb.Tcs.ExteriorSingletonMulCoefficientCharacteristicTwo
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Weight

/-!
# hamming_generic_exterior_top_coefficient

Topic: combinatorics   Node: f482eaad80ec

Provenance: helper lemma. https://arxiv.org/html/2607.17261v1, Section 3, binary generic top coefficient

The top-degree coefficient of the generic square-zero exterior product over a finite coordinate set is the sum, over injections of generators into the set, of the corresponding monomials.
-/

abbrev In1359Field (n d : ℕ) :=
  FractionRing (MvPolynomial (Fin n × Fin d) (ZMod 2))

abbrev In1359Algebra (n d : ℕ) :=
  ExteriorAlgebra (In1359Field n d) (Fin d → In1359Field n d)

noncomputable def in1359_exterior_basis (n d : ℕ) :
    Module.Basis (Finset (Fin d)) (In1359Field n d) (In1359Algebra n d) :=
  (Pi.basisFun (In1359Field n d) (Fin d)).ExteriorAlgebra


noncomputable def in1359_subset_encoding (n d : ℕ) (W : Finset (Fin n)) : In1359Algebra n d :=
  ((List.finRange n).map fun i =>
    if i ∈ W then 1 + ExteriorAlgebra.ι (In1359Field n d) (fun j =>
      algebraMap (MvPolynomial (Fin n × Fin d) (ZMod 2)) (In1359Field n d)
        (MvPolynomial.X (i, j))) else 1).prod

noncomputable def in1359_injection_sum (n d : ℕ) (W : Finset (Fin n)) : In1359Field n d :=
  ∑ f : (Fin d ↪ W), ∏ j : Fin d,
    algebraMap (MvPolynomial (Fin n × Fin d) (ZMod 2)) (In1359Field n d)
      (MvPolynomial.X ((f j).val, j))

namespace HammingExpansion

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

private def extendUnused {W : Finset I} (i : I) {T : Finset J} (f : T ↪ W) :
    T ↪ (insert i W : Finset I) :=
  { toFun := fun k => ⟨(f k).val, Finset.mem_insert_of_mem (f k).prop⟩
    inj' := fun a b h => f.injective (Subtype.ext (congrArg (fun z : (insert i W : Finset I) => z.val) h)) }

private def extendUsed {W : Finset I} {i : I} (hi : i ∉ W) {T : Finset J}
    (j : T) (f : (T.erase j.val : Finset J) ↪ W) : T ↪ (insert i W : Finset I) where
  toFun k := if h : k.val = j.val then ⟨i, Finset.mem_insert_self ..⟩ else
    ⟨(f ⟨k.val, Finset.mem_erase.mpr ⟨h, k.prop⟩⟩).val, Finset.mem_insert_of_mem (f _).prop⟩
  inj' := by
    intro a b e
    have hv := congrArg Subtype.val e
    by_cases ha : a.val = j.val <;> by_cases hb : b.val = j.val <;>
      simp only [ha, hb, dite_true, dite_false] at hv
    · exact Subtype.ext (ha.trans hb.symm)
    · exact False.elim (hi (hv.symm ▸ (f ⟨b.val, Finset.mem_erase.mpr ⟨hb,b.prop⟩⟩).prop))
    · exact False.elim (hi (hv ▸ (f ⟨a.val, Finset.mem_erase.mpr ⟨ha,a.prop⟩⟩).prop))
    · have eab : f ⟨a.val, Finset.mem_erase.mpr ⟨ha,a.prop⟩⟩ = f ⟨b.val, Finset.mem_erase.mpr ⟨hb,b.prop⟩⟩ := Subtype.ext hv
      exact Subtype.ext (congrArg (fun z : (T.erase j.val : Finset J) => z.val) (f.injective eab))

private theorem extendUsed_miss {W : Finset I} {i : I} (hi : i ∉ W) {T : Finset J}
    (j : T) (f : (T.erase j.val : Finset J) ↪ W) (k : T) (hn : k.val ≠ j.val) :
    (extendUsed hi j f k).val = (f ⟨k.val,Finset.mem_erase.mpr ⟨hn,k.prop⟩⟩).val := by
  change (if h : k.val = j.val then (⟨i,Finset.mem_insert_self ..⟩ : (insert i W : Finset I))
    else ⟨(f ⟨k.val,Finset.mem_erase.mpr ⟨h,k.prop⟩⟩).val, Finset.mem_insert_of_mem (f _).prop⟩).val = _
  rw [dif_neg hn]

private abbrev Split (T : Finset J) (W : Finset I) :=
  (T ↪ W) ⊕ (Σ j : T, (T.erase j.val : Finset J) ↪ W)

private def extend {T : Finset J} {W : Finset I} {i : I} (hi : i ∉ W) :
    Split T W → (T ↪ (insert i W : Finset I))
  | .inl f => extendUnused i f
  | .inr ⟨j, f⟩ => extendUsed hi j f

private theorem extendUsed_hit {T : Finset J} {W : Finset I} {i : I} (hi : i ∉ W)
    (j : T) (f : (T.erase j.val : Finset J) ↪ W) (k : T) :
    (extendUsed hi j f k).val = i ↔ k = j := by
  by_cases h : k.val = j.val
  · simp [extendUsed, h, Subtype.ext h]
  · have hne (x : W) : x.val ≠ i := fun e => hi (e ▸ x.prop)
    simp [extendUsed, h, hne, show k ≠ j from fun e => h (congrArg Subtype.val e)]

private theorem extend_bijective {T : Finset J} {W : Finset I} {i : I} (hi : i ∉ W) :
    Function.Bijective (extend (T := T) hi) := by
  classical
  constructor
  · rintro (a | ⟨j, a⟩) (b | ⟨k, b⟩) e
    · congr 1
      ext x
      exact congrArg (fun z : (insert i W : Finset I) => z.val) (DFunLike.congr_fun e x)
    · have h := congrArg Subtype.val (DFunLike.congr_fun e k)
      have hit := (extendUsed_hit hi k b k).mpr rfl
      exact False.elim (hi ((h.trans hit) ▸ (a k).prop))
    · have h := congrArg Subtype.val (DFunLike.congr_fun e j)
      have hit := (extendUsed_hit hi j a j).mpr rfl
      exact False.elim (hi ((h.symm.trans hit) ▸ (b j).prop))
    · have h := congrArg Subtype.val (DFunLike.congr_fun e j)
      have ejk := (extendUsed_hit hi k b j).mp
        (h.symm.trans ((extendUsed_hit hi j a j).mpr rfl))
      subst k
      have eab : a = b := by
        ext x
        let y : T := ⟨x.val, Finset.mem_of_mem_erase x.prop⟩
        have eqv := congrArg Subtype.val (DFunLike.congr_fun e y)
        have hn : y.val ≠ j.val := Finset.ne_of_mem_erase x.prop
        change (extendUsed hi j a y).val = (extendUsed hi j b y).val at eqv
        rwa [extendUsed_miss hi j a y hn, extendUsed_miss hi j b y hn] at eqv
      rw [eab]
  · intro f
    by_cases hit : ∃ j : T, (f j).val = i
    · obtain ⟨j, hj⟩ := hit
      let g : (T.erase j.val : Finset J) ↪ W := {
        toFun := fun x => by
          let y : T := ⟨x.val, Finset.mem_of_mem_erase x.prop⟩
          refine ⟨(f y).val, (Finset.mem_insert.mp (f y).prop).resolve_left ?_⟩
          intro e
          have eqy := f.injective (Subtype.ext (e.trans hj.symm))
          exact Finset.ne_of_mem_erase x.prop (congrArg Subtype.val eqy)
        inj' := by
          intro a b e
          let q (x : (T.erase j.val : Finset J)) : T := ⟨x.val, Finset.mem_of_mem_erase x.prop⟩
          have ee : f (q a) = f (q b) := Subtype.ext (congrArg (fun z : W => z.val) e)
          exact Subtype.ext (congrArg (fun z : T => z.val) (f.injective ee)) }
      refine ⟨.inr ⟨j, g⟩, ?_⟩
      ext k
      by_cases h : k.val = j.val
      · have hk : k = j := Subtype.ext h
        subst k
        simp [extend, extendUsed, hj]
      · simp only [extend, extendUsed, Function.Embedding.coeFn_mk, dif_neg h, g]
        rfl
    · let g : T ↪ W := {
        toFun := fun x => ⟨(f x).val, (Finset.mem_insert.mp (f x).prop).resolve_left
          (fun hx => hit ⟨x, hx⟩)⟩
        inj' := fun _ _ h => f.injective (Subtype.ext (congrArg (fun z : W => z.val) h)) }
      exact ⟨.inl g, by ext; rfl⟩

end HammingExpansion

namespace HammingExpansion

variable {I J K : Type*} [DecidableEq I] [DecidableEq J] [CommSemiring K]

private def weight (u : I → J → K) {T : Finset J} {W : Finset I} (f : T ↪ W) : K :=
  ∏ j : T, u (f j).val j.val

private noncomputable def coeffSum (u : I → J → K) (T : Finset J) (W : Finset I) : K :=
  ∑ f : T ↪ W, weight u f

private theorem weight_used (u : I → J → K) {T : Finset J} {W : Finset I} {i : I}
    (hi : i ∉ W) (j : T) (f : (T.erase j.val : Finset J) ↪ W) :
    weight u (extendUsed hi j f) = u i j.val * weight u f := by
  classical
  let w (k : J) := if h : k ∈ T then u (extendUsed hi j f ⟨k,h⟩).val k else 1
  have h1 : weight u (extendUsed hi j f) = ∏ k ∈ T, w k := by
    rw [← Finset.prod_coe_sort]
    exact Finset.prod_congr rfl (fun k _ => by simp [w, k.prop])
  have h2 : weight u f = ∏ k ∈ T.erase j.val, w k := by
    rw [← Finset.prod_coe_sort]
    exact Finset.prod_congr rfl (fun k _ => by
      simp only [w, dif_pos (Finset.mem_of_mem_erase k.prop)]
      rw [extendUsed_miss hi j f _ (Finset.ne_of_mem_erase k.prop)])
  rw [h1, h2, ← Finset.mul_prod_erase T w j.prop]
  simp [w, j.prop, extendUsed]

private theorem coeffSum_insert (u : I → J → K) (T : Finset J) {W : Finset I} {i : I}
    (hi : i ∉ W) : coeffSum u T (insert i W) =
      coeffSum u T W + ∑ j : T, u i j.val * coeffSum u (T.erase j.val) W := by
  classical
  unfold coeffSum
  rw [← (extend_bijective (T := T) hi).sum_comp (weight u)]
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  exact weight_used u hi j f

private theorem coeffSum_empty (u : I → J → K) (T : Finset J) :
    coeffSum u T ∅ = if T = ∅ then 1 else 0 := by
  classical
  by_cases h : T = ∅
  · subst T
    simp [coeffSum, weight]
  · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr h
    letI : IsEmpty (T ↪ (∅ : Finset I)) := ⟨fun f => (Finset.notMem_empty _ (f ⟨a,ha⟩).prop).elim⟩
    simp [coeffSum, h]

end HammingExpansion

namespace HammingExpansion

private theorem singleton_generator (K : Type*) [Field K] (d : ℕ) (j : Fin d) :
    (Pi.basisFun K (Fin d)).ExteriorAlgebra {j} =
      ExteriorAlgebra.ι K ((Pi.basisFun K (Fin d)) j) := by
  classical
  rw [ExteriorAlgebra.basis_apply_ofCard _ (show ({j} : Finset (Fin d)).card = 1 by simp)]
  simp only [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply, mul_one, Function.comp_apply]
  simp [Set.powersetCard.ofFinEmbEquiv_symm_apply, Finset.orderEmbOfFin_singleton]

private theorem coord_factor (K : Type*) [Field K] [CharP K 2] (d : ℕ)
    (u : Fin d → K) (T : Finset (Fin d)) (x : ExteriorAlgebra K (Fin d → K)) :
    ((Pi.basisFun K (Fin d)).ExteriorAlgebra.coord T) ((1 + ExteriorAlgebra.ι K u) * x) =
      ((Pi.basisFun K (Fin d)).ExteriorAlgebra.coord T) x +
      ∑ j : T, u j.val * ((Pi.basisFun K (Fin d)).ExteriorAlgebra.coord (T.erase j.val)) x := by
  classical
  let b := (Pi.basisFun K (Fin d)).ExteriorAlgebra
  have hu : ExteriorAlgebra.ι K u = ∑ j, u j • b {j} := by
    conv_lhs => rw [← (Pi.basisFun K (Fin d)).sum_repr u]
    simp [b, singleton_generator, map_sum]
  change b.coord T ((1 + ExteriorAlgebra.ι K u) * x) = _
  rw [add_mul, one_mul, map_add, hu, Finset.sum_mul, map_sum]
  congr 1
  simp only [smul_mul_assoc, map_smul, smul_eq_mul, b, exterior_singleton_mul_coefficient_characteristic_two]
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_mem_eq]
  exact (Finset.sum_coe_sort T (fun j => u j * ((Pi.basisFun K (Fin d)).ExteriorAlgebra.coord (T.erase j)) x)).symm

private theorem coord_one (K : Type*) [Field K] (d : ℕ) (T : Finset (Fin d)) :
    ((Pi.basisFun K (Fin d)).ExteriorAlgebra.coord T) 1 = if T = ∅ then 1 else 0 := by
  classical
  have he : (Pi.basisFun K (Fin d)).ExteriorAlgebra ∅ = 1 := by
    rw [ExteriorAlgebra.basis_apply]
    simp only [Finset.card_empty, ExteriorAlgebra.ιMulti_family]
    exact ExteriorAlgebra.ιMulti_zero_apply _
  rw [← he]
  simp [Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]

private theorem all_coeff (K : Type*) [Field K] [CharP K 2] (n d : ℕ)
    (u : Fin n → Fin d → K) (W : Finset (Fin n)) (T : Finset (Fin d)) :
    ((Pi.basisFun K (Fin d)).ExteriorAlgebra.coord T)
      (((List.finRange n).map fun i => if i ∈ W then 1 + ExteriorAlgebra.ι K (u i) else 1).prod)
      = coeffSum u T W := by
  classical
  let A := ExteriorAlgebra K (Fin d → K)
  letI : CommRing A := { (inferInstance : Ring A) with
    mul_comm := fun a b => (exterior_algebra_commutative_in_characteristic_two K _ a b).eq }
  have hp : ((List.finRange n).map (fun i => if i ∈ W then 1 + ExteriorAlgebra.ι K (u i) else 1)).prod =
      ∏ i ∈ W, (1 + ExteriorAlgebra.ι K (u i) : A) := by
    rw [← Finset.prod_ite_mem_eq W]
    exact (Fin.prod_univ_def _).symm
  rw [hp]
  clear hp
  induction W using Finset.induction_on generalizing T with
  | empty => rw [Finset.prod_empty, coord_one, coeffSum_empty]
  | @insert i W hi ih =>
    rw [Finset.prod_insert hi, coord_factor K d, coeffSum_insert u T hi, ih]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [ih]

private theorem coeffSum_univ (K : Type*) [Field K] (n d : ℕ)
    (u : Fin n → Fin d → K) (W : Finset (Fin n)) :
    coeffSum u Finset.univ W = ∑ f : Fin d ↪ W, ∏ j, u (f j).val j := by
  classical
  let e : (Finset.univ : Finset (Fin d)) ≃ Fin d := Equiv.subtypeUnivEquiv Finset.mem_univ
  let E : ((Finset.univ : Finset (Fin d)) ↪ W) ≃ (Fin d ↪ W) := Equiv.embeddingCongr e (Equiv.refl W)
  apply Fintype.sum_equiv E
  intro f
  apply Fintype.prod_equiv e
  intro j
  simp [E, e, Equiv.embeddingCongr, weight]

end HammingExpansion

theorem hamming_generic_exterior_top_coefficient (n d : ℕ) (W : Finset (Fin n)) : (in1359_exterior_basis n d).coord Finset.univ (in1359_subset_encoding n d W) = in1359_injection_sum n d W := by
  let K := In1359Field n d
  let u (i : Fin n) (j : Fin d) : K := algebraMap _ K
    (MvPolynomial.X (R := ZMod 2) (i,j))
  exact (HammingExpansion.all_coeff K n d u W Finset.univ).trans
    (HammingExpansion.coeffSum_univ K n d u W)
