import AFTD.Prelude
import AFTD.Kb.Tcs.HammingGenericExteriorTopCoefficient
import AFTD.Kb.Tcs.HammingGenericInjectionFractionFieldThreshold
import AFTD.Kb.Tcs.ExteriorAlgebraCommutativeInCharacteristicTwo
import AFTD.Kb.Tcs.ExteriorSingletonMulCoefficientCharacteristicTwo
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Weight

/-!
# hamming_product_skew_pair_bound

Topic: combinatorics   Node: d0fa50354b40

Provenance: formalization of a published result. Source: arXiv:2607.17261 Theorem 2.2: the unequal finite coordinate alphabets are embedded into a common alphabet; the Lean statement includes the vacuous empty-coordinate case.

For r<n and finite coordinate alphabets of sizes q(i), an ordered collection of m pairs of product words whose diagonal pairs have Hamming distance at least r+1 and whose earlier-first to later-second distances are at most r has at most 2^(r+1) pairs.
-/

namespace ProductWeightedPoly

lemma injection_polynomial_ne_zero {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (d : ℕ) (w : I → K) (hw : ∀ i, w i ≠ 0) (f₀ : Fin d ↪ I) :
    (∑ f : (Fin d ↪ I), ∏ j : Fin d,
      MvPolynomial.C (w (f j)) * MvPolynomial.X (f j, j) : MvPolynomial (I × Fin d) K) ≠ 0 := by
  classical
  let t : I × Fin d → K := fun p => if p.1 = f₀ p.2 then (w p.1)⁻¹ else 0
  have heval : MvPolynomial.eval t
      (∑ f : (Fin d ↪ I), ∏ j : Fin d,
        MvPolynomial.C (w (f j)) * MvPolynomial.X (f j, j) : MvPolynomial (I × Fin d) K) = 1 := by
    simp only [map_sum, map_prod, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    change (∑ f : (Fin d ↪ I), ∏ j : Fin d,
      w (f j) * (if f j = f₀ j then (w (f j))⁻¹ else 0)) = 1
    have heq : (∏ j : Fin d, w (f₀ j) * (if f₀ j = f₀ j then (w (f₀ j))⁻¹ else 0)) = 1 := by
      simp [hw]
    conv_rhs => rw [← heq]
    apply Finset.sum_eq_single f₀
    · intro f hf hdiff
      have hex : ∃ j, f j ≠ f₀ j := by
        by_contra h
        apply hdiff
        ext j
        by_contra hj
        exact h ⟨j,hj⟩
      obtain ⟨j,hj⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    · intro h
      exact (h (Finset.mem_univ f₀)).elim
  intro hzero
  have h := congrArg (MvPolynomial.eval t) hzero
  rw [heval,map_zero] at h
  exact one_ne_zero h

theorem injection_polynomial_zero_iff {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (d : ℕ) (w : I → K) (hw : ∀ i, w i ≠ 0) :
    (∑ f : (Fin d ↪ I), ∏ j : Fin d,
      MvPolynomial.C (w (f j)) * MvPolynomial.X (f j, j) : MvPolynomial (I × Fin d) K) = 0 ↔
      Fintype.card I < d := by
  classical
  constructor
  · intro hz
    by_contra hcard
    have hle : Fintype.card (Fin d) ≤ Fintype.card I := by
      simpa using Nat.le_of_not_gt hcard
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hle
    exact injection_polynomial_ne_zero d w hw f hz
  · intro hcard
    apply Finset.sum_eq_zero
    intro f hf
    have hle := Fintype.card_le_of_embedding f
    simp only [Fintype.card_fin] at hle
    omega

theorem injection_fraction_threshold {K0 : Type*} [Field K0]
    (n d : ℕ) (W : Finset (Fin n)) (w : Fin n → K0) (hw : ∀ i ∈ W, w i ≠ 0) :
    (∑ f : (Fin d ↪ W), ∏ j : Fin d,
      algebraMap (MvPolynomial (Fin n × Fin d) K0)
        (FractionRing (MvPolynomial (Fin n × Fin d) K0))
        (MvPolynomial.C (w (f j).val) * MvPolynomial.X ((f j).val,j))) = 0 ↔ W.card < d := by
  classical
  let K := FractionRing (MvPolynomial (Fin n × Fin d) K0)
  let S : K := ∑ f : (Fin d ↪ W), ∏ j : Fin d,
    algebraMap (MvPolynomial (Fin n × Fin d) K0) K
      (MvPolynomial.C (w (f j).val) * MvPolynomial.X ((f j).val,j))
  have hne (hW : d ≤ W.card) : S ≠ 0 := by
    let q : MvPolynomial (W × Fin d) K0 :=
      ∑ f : (Fin d ↪ W), ∏ j : Fin d, MvPolynomial.C (w (f j).val) * MvPolynomial.X (f j,j)
    have hq : q ≠ 0 := by
      intro hz
      have hw' : ∀ i : W, w i.val ≠ 0 := fun i => hw i.val i.prop
      have hc := (injection_polynomial_zero_iff d (fun i : W => w i.val) hw').mp hz
      simp only [Fintype.card_coe] at hc
      omega
    let vmap : W × Fin d → Fin n × Fin d := fun p => (p.1.val,p.2)
    have hvmap : Function.Injective vmap := by
      rintro ⟨a,b⟩ ⟨c,e⟩ h
      simp only [vmap,Prod.mk.injEq] at h
      cases h with
      | intro h₁ h₂ =>
        have ha : a = c := Subtype.ext h₁
        cases ha
        cases h₂
        rfl
    let mapped : MvPolynomial (Fin n × Fin d) K0 := MvPolynomial.rename vmap q
    have hmapped : mapped ≠ 0 := by
      intro hz
      apply hq
      apply MvPolynomial.rename_injective vmap hvmap
      simpa [mapped] using hz
    have hinj := IsFractionRing.injective (MvPolynomial (Fin n × Fin d) K0) K
    have hfield : algebraMap (MvPolynomial (Fin n × Fin d) K0) K mapped ≠ 0 := by
      intro hz
      apply hmapped
      apply hinj
      simpa using hz
    simpa [S,mapped,q,vmap,map_sum,map_prod,map_mul,MvPolynomial.rename_X] using hfield
  change S = 0 ↔ W.card < d
  constructor
  · intro hz
    by_contra h
    exact hne (Nat.le_of_not_gt h) hz
  · intro h
    dsimp [S]
    apply Finset.sum_eq_zero
    intro f hf
    have hle := Fintype.card_le_of_embedding f
    simp only [Fintype.card_fin,Fintype.card_coe] at hle
    omega

end ProductWeightedPoly



namespace ProductAlphabetTags

abbrev Vars (n : ℕ) (q : Fin n → ℕ) := Σ i : Fin n, Fin (q i)
abbrev Poly (n : ℕ) (q : Fin n → ℕ) := MvPolynomial (Vars n q) (ZMod 2)
abbrev Field (n : ℕ) (q : Fin n → ℕ) := FractionRing (Poly n q)

noncomputable def tag (n : ℕ) (q : Fin n → ℕ) (i : Fin n) (a : Fin (q i)) : Field n q :=
  algebraMap (Poly n q) (Field n q) (MvPolynomial.X ⟨i,a⟩)

theorem tag_injective (n : ℕ) (q : Fin n → ℕ) (i : Fin n) :
    Function.Injective (tag n q i) := by
  intro a b h
  have hinj := IsFractionRing.injective (Poly n q) (Field n q)
  have hh : (⟨i,a⟩ : Vars n q) = ⟨i,b⟩ := MvPolynomial.X_injective (hinj h)
  cases hh
  rfl

theorem tag_add_ne_zero (n : ℕ) (q : Fin n → ℕ) (i : Fin n) {a b : Fin (q i)} (h : a ≠ b) :
    tag n q i a + tag n q i b ≠ 0 := by
  intro hz
  have heq := (add_eq_zero_iff_eq_neg.mp hz)
  rw [CharTwo.neg_eq] at heq
  exact h (tag_injective n q i heq)

end ProductAlphabetTags



namespace ProductSquareZero

lemma factor {A : Type*} [CommRing A] (c e u : A) (hu : u*u = 0) :
    (1+c*u)*(1+e*u) = 1+(c+e)*u := by
  calc
    (1+c*u)*(1+e*u) = 1+(c+e)*u+(c*e)*(u*u) := by ring
    _ = 1+(c+e)*u := by rw [hu,mul_zero,add_zero]

theorem product {A : Type*} [CommRing A] (n : ℕ) (u c e : Fin n → A)
    (hu : ∀ i, u i * u i = 0) :
    (∏ i, (1+c i*u i)) * (∏ i, (1+e i*u i)) =
      ∏ i, (1+(c i+e i)*u i) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  exact factor (c i) (e i) (u i) (hu i)

end ProductSquareZero



namespace ProductExpansion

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

end ProductExpansion

namespace ProductExpansion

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

end ProductExpansion

namespace ProductExpansion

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

end ProductExpansion


theorem product_exterior_top_coefficient (K : Type*) [Field K] [CharP K 2]
    (n d : ℕ) (u : Fin n → Fin d → K) (W : Finset (Fin n)) :
    ((Pi.basisFun K (Fin d)).ExteriorAlgebra.coord Finset.univ)
      (((List.finRange n).map fun i => if i ∈ W then 1 + ExteriorAlgebra.ι K (u i) else 1).prod)
      = ∑ f : Fin d ↪ W, ∏ j, u (f j).val j := by
  exact (ProductExpansion.all_coeff K n d u W Finset.univ).trans
    (ProductExpansion.coeffSum_univ K n d u W)



namespace ProductPairing

abbrev Base (n : ℕ) (q : Fin n → ℕ) := ProductAlphabetTags.Field n q
abbrev Poly (n d : ℕ) (q : Fin n → ℕ) := MvPolynomial (Fin n × Fin d) (Base n q)
abbrev Field (n d : ℕ) (q : Fin n → ℕ) := FractionRing (Poly n d q)
abbrev Algebra (n d : ℕ) (q : Fin n → ℕ) := ExteriorAlgebra (Field n d q) (Fin d → Field n d q)

noncomputable def basis (n d : ℕ) (q : Fin n → ℕ) :
    Module.Basis (Finset (Fin d)) (Field n d q) (Algebra n d q) :=
  (Pi.basisFun (Field n d q) (Fin d)).ExteriorAlgebra

noncomputable def coordinates (n d : ℕ) (q : Fin n → ℕ) :
    Algebra n d q ≃ₗ[Field n d q] (Finset (Fin d) → Field n d q) :=
  (basis n d q).repr.trans (Finsupp.linearEquivFunOnFinite (Field n d q) (Field n d q) _)

noncomputable def pair (n d : ℕ) (q : Fin n → ℕ) :
    LinearMap.BilinForm (Field n d q) (Finset (Fin d) → Field n d q) :=
  let E := (coordinates n d q).symm.toLinearMap
  let top := (basis n d q).coord Finset.univ
  ((LinearMap.mul (Field n d q) (Algebra n d q)).compl₁₂ E E).compr₂ top

noncomputable def scalar (n d : ℕ) (q : Fin n → ℕ) (i : Fin n) (a : Fin (q i)) : Field n d q :=
  algebraMap (Poly n d q) (Field n d q) (MvPolynomial.C (ProductAlphabetTags.tag n q i a))

noncomputable def vector (n d : ℕ) (q : Fin n → ℕ) (i : Fin n) : Fin d → Field n d q :=
  fun j => algebraMap (Poly n d q) (Field n d q) (MvPolynomial.X (i,j))

noncomputable def encoding (n d : ℕ) (q : Fin n → ℕ) (x : (i : Fin n) → Fin (q i)) :
    Algebra n d q :=
  ((List.finRange n).map fun i =>
    1 + algebraMap (Field n d q) (Algebra n d q) (scalar n d q i (x i)) *
      ExteriorAlgebra.ι (Field n d q) (vector n d q i)).prod

noncomputable def word_coordinates (n d : ℕ) (q : Fin n → ℕ) (x : (i : Fin n) → Fin (q i)) :
    Finset (Fin d) → Field n d q := coordinates n d q (encoding n d q x)

end ProductPairing

namespace ProductPairing

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma encoding_product (n d : ℕ) (q : Fin n → ℕ)
    (x y : (i : Fin n) → Fin (q i)) :
    let W : Finset (Fin n) := Finset.univ.filter (fun i => x i ≠ y i)
    let w : Fin n → Base n q := fun i => ProductAlphabetTags.tag n q i (x i) + ProductAlphabetTags.tag n q i (y i)
    encoding n d q x * encoding n d q y =
      ((List.finRange n).map fun i => if i ∈ W then 1 + ExteriorAlgebra.ι (Field n d q)
        (fun j => algebraMap (Poly n d q) (Field n d q)
          (MvPolynomial.C (w i) * MvPolynomial.X (i,j))) else 1).prod := by
  classical
  let K := Field n d q
  let A := Algebra n d q
  letI : CommRing A := { (inferInstance : Ring A) with
    mul_comm := fun a b => (exterior_algebra_commutative_in_characteristic_two K _ a b).eq }
  letI : CharP A 2 := charP_of_injective_algebraMap
    (ExteriorAlgebra.algebraMap_leftInverse (R := K) (Fin d → K)).injective 2
  let W : Finset (Fin n) := Finset.univ.filter (fun i => x i ≠ y i)
  let w : Fin n → Base n q := fun i => ProductAlphabetTags.tag n q i (x i) + ProductAlphabetTags.tag n q i (y i)
  let g (i : Fin n) : A := ExteriorAlgebra.ι K (vector n d q i)
  let c (z : (i : Fin n) → Fin (q i)) (i : Fin n) : A := algebraMap K A (scalar n d q i (z i))
  let weighted (i : Fin n) (j : Fin d) : K :=
    algebraMap (Poly n d q) K (MvPolynomial.C (w i) * MvPolynomial.X (i,j))
  have hg : ∀ i, g i * g i = 0 := by
    intro i
    exact ExteriorAlgebra.ι_sq_zero _
  have hcast (i : Fin n) : c x i + c y i =
      algebraMap K A (algebraMap (Poly n d q) K (MvPolynomial.C (w i))) := by
    simp [c,scalar,w,map_add,K]
  have hvector (i : Fin n) : weighted i =
      (algebraMap (Poly n d q) K (MvPolynomial.C (w i))) • vector n d q i := by
    funext j
    simp [weighted,vector,Pi.smul_apply,smul_eq_mul,map_mul,K]
  have hgen (i : Fin n) : ExteriorAlgebra.ι K (weighted i) =
      algebraMap K A (algebraMap (Poly n d q) K (MvPolynomial.C (w i))) * g i := by
    rw [hvector, map_smul]
    rw [Algebra.smul_def]
  have hx : encoding n d q x = ∏ i, (1+c x i*g i) := by
    unfold encoding
    exact (Fin.prod_univ_def _).symm
  have hy : encoding n d q y = ∏ i, (1+c y i*g i) := by
    unfold encoding
    exact (Fin.prod_univ_def _).symm
  have hw : ((List.finRange n).map fun i => if i ∈ W then 1 + ExteriorAlgebra.ι K (weighted i) else 1).prod =
      ∏ i, (if i ∈ W then 1 + ExteriorAlgebra.ι K (weighted i) else 1) := by
    exact (Fin.prod_univ_def _).symm
  change encoding n d q x * encoding n d q y =
    ((List.finRange n).map fun i => if i ∈ W then 1 + ExteriorAlgebra.ι K (weighted i) else 1).prod
  rw [hx,hy,hw,ProductSquareZero.product n g (c x) (c y) hg]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hxy : x i = y i
  · have hwi : w i = 0 := by simp [w,hxy,CharTwo.add_self_eq_zero]
    have hiW : i ∉ W := by simp [W,hxy]
    rw [if_neg hiW,hcast,hwi]
    simp
  · have hiW : i ∈ W := by simp [W,hxy]
    rw [if_pos hiW,hcast,← hgen]

end ProductPairing

namespace ProductPairing

theorem threshold_pairing (n r : ℕ) (q : Fin n → ℕ) :
    let K := Field n (r+1) q
    ∃ (P : ((i : Fin n) → Fin (q i)) → (Finset (Fin (r+1)) → K))
      (B : LinearMap.BilinForm K (Finset (Fin (r+1)) → K)),
      ∀ x y, B (P x) (P y) = 0 ↔ hammingDist x y ≤ r := by
  classical
  let K := Field n (r+1) q
  let A := Algebra n (r+1) q
  letI : CommRing A := { (inferInstance : Ring A) with
    mul_comm := fun a b => (exterior_algebra_commutative_in_characteristic_two K _ a b).eq }
  letI : CharP A 2 := charP_of_injective_algebraMap
    (ExteriorAlgebra.algebraMap_leftInverse (R := K) (Fin (r+1) → K)).injective 2
  refine ⟨word_coordinates n (r+1) q, pair n (r+1) q, ?_⟩
  intro x y
  let W : Finset (Fin n) := Finset.univ.filter (fun i => x i ≠ y i)
  let w : Fin n → Base n q := fun i => ProductAlphabetTags.tag n q i (x i) + ProductAlphabetTags.tag n q i (y i)
  let u : Fin n → Fin (r+1) → K := fun i j =>
    algebraMap (Poly n (r+1) q) K (MvPolynomial.C (w i) * MvPolynomial.X (i,j))
  have hw : ∀ i ∈ W, w i ≠ 0 := by
    intro i hi
    have hne : x i ≠ y i := (Finset.mem_filter.mp hi).2
    exact ProductAlphabetTags.tag_add_ne_zero n q i hne
  have hW : W.card = hammingDist x y := rfl
  change pair n (r+1) q (word_coordinates n (r+1) q x) (word_coordinates n (r+1) q y) = 0 ↔ _
  rw [show pair n (r+1) q (word_coordinates n (r+1) q x) (word_coordinates n (r+1) q y) =
      (basis n (r+1) q).coord Finset.univ (encoding n (r+1) q x * encoding n (r+1) q y) by
    simp [pair,word_coordinates,LinearMap.compr₂_apply,LinearMap.compl₁₂_apply]]
  rw [encoding_product]
  change ((Pi.basisFun K (Fin (r+1))).ExteriorAlgebra.coord Finset.univ)
    (((List.finRange n).map fun i => if i ∈ W then 1 + ExteriorAlgebra.ι K (u i) else 1).prod) = 0 ↔ _
  rw [product_exterior_top_coefficient K n (r+1) u W]
  have hthreshold := ProductWeightedPoly.injection_fraction_threshold n (r+1) W w hw
  change (∑ f : Fin (r+1) ↪ W, ∏ j : Fin (r+1),
    algebraMap (Poly n (r+1) q) K (MvPolynomial.C (w (f j).val) * MvPolynomial.X ((f j).val,j))) = 0 ↔ _
  rw [hthreshold,hW]
  omega

end ProductPairing


namespace ProductRankProof

private theorem rank_bound (K : Type*) [Field K] (s k : ℕ)
    (A C : Fin k → Finset (Fin s) → K)
    (B : LinearMap.BilinForm K (Finset (Fin s) → K))
    (hnz : ∀ i, B (A i) (C i) ≠ 0) (hz : ∀ i j, i < j → B (A i) (C j) = 0) :
    k ≤ 2 ^ s := by
  classical
  have hi : LinearIndependent K A := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    by_contra hne
    let S := Finset.univ.filter (fun x => c x ≠ 0)
    have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩⟩
    let j := S.max' hS
    have hj : c j ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hS)).2
    have hzero := congrArg (B.flip (C j)) hc
    simp only [map_sum, map_smul, map_zero, smul_eq_mul, LinearMap.flip_apply] at hzero
    change (∑ l, c l * B (A l) (C j)) = 0 at hzero
    rw [Finset.sum_eq_single j] at hzero
    · exact (mul_ne_zero hj (hnz j)) hzero
    · intro l _ hlj
      by_cases hlt : l < j
      · rw [hz l j hlt, mul_zero]
      · have hl : c l = 0 := by
          by_contra h
          have hm : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
          exact hlj (le_antisymm (S.le_max' l hm) (le_of_not_gt hlt))
        rw [hl, zero_mul]
    · simp
  simpa [Module.finrank_pi_fintype] using hi.fintype_card_le_finrank

end ProductRankProof


theorem product_skew_pair_bound (n r m : ℕ) (q : Fin n → ℕ) (hr : r < n)
    (a b : Fin m → (i : Fin n) → Fin (q i))
    (hfar : ∀ i, r+1 ≤ hammingDist (a i) (b i))
    (hcross : ∀ i j, i < j → hammingDist (a i) (b j) ≤ r) : m ≤ 2^(r+1) := by
  let K := ProductPairing.Field n (r+1) q
  obtain ⟨P,B,h⟩ := ProductPairing.threshold_pairing n r q
  exact ProductRankProof.rank_bound K (r+1) m (fun i => P (a i)) (fun i => P (b i)) B
    (fun i hz => (Nat.not_le_of_lt (hfar i)) ((h _ _).mp hz))
    (fun i j hij => (h _ _).mpr (hcross i j hij))

theorem hamming_product_skew_pair_bound (n r m : ℕ) (q : Fin n → ℕ) (hr : r < n) (a b : Fin m → (i : Fin n) → Fin (q i)) (hfar : ∀ i, r+1 ≤ hammingDist (a i) (b i)) (hcross : ∀ i j, i < j → hammingDist (a i) (b j) ≤ r) : m ≤ 2^(r+1) := by
  exact product_skew_pair_bound n r m q hr a b hfar hcross
