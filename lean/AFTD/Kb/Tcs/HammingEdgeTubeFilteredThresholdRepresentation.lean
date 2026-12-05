import AFTD.Prelude
import AFTD.Kb.Tcs.HammingProductSkewPairBound
import AFTD.Kb.Tcs.ExteriorAlgebraCommutativeInCharacteristicTwo
import AFTD.Kb.Tcs.ExteriorSingletonMulCoefficientCharacteristicTwo
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# hamming_edge_tube_filtered_threshold_representation

Topic: combinatorics   Node: 6ea8303a41d4

Provenance: helper lemma. AFTD follow-up OP-2958 on finite Hamming products, building on arXiv:2607.17261 Theorem 2.2 and arXiv:2212.05871 Lemma 2.2.

For all product dimensions, alphabets and radii k, all words have a common encoding over a field of characteristic two with one coefficient slot (T,e) for each subset of k+1 labels and each degree e between zero and |T|. For every pair of centers at distance at most one a linear functional of that encoding vanishes precisely on their radius-k tube. The row vector is independent of the centers.
-/

open Finset
namespace HammingTubeTags
open ProductAlphabetTags
abbrev Word {n : ℕ} (q : Fin n → ℕ) := (i : Fin n) → Fin (q i)
noncomputable def parameter {n : ℕ} {q : Fin n → ℕ} (u v : Word q) : Field n q :=
  ∑ i, (tag n q i (u i) + tag n q i (v i))
def recode {K : Type*} [CommRing K] (s a : K) := a^2+s*a

theorem only_change {n : ℕ} {q : Fin n → ℕ} {u v : Word q}
    (hadj : hammingDist u v ≤ 1) {i j : Fin n} (hi : u i ≠ v i) (hj : u j ≠ v j) : i=j := by
  exact Finset.card_le_one.mp hadj i (mem_filter.mpr ⟨mem_univ _,hi⟩) j (mem_filter.mpr ⟨mem_univ _,hj⟩)

theorem parameter_at {n : ℕ} {q : Fin n → ℕ} {u v : Word q}
    (hadj : hammingDist u v ≤ 1) (i : Fin n) (hi : u i ≠ v i) :
    parameter u v = tag n q i (u i)+tag n q i (v i) := by
  unfold parameter
  apply sum_eq_single i
  · intro j _ hji
    have he : u j = v j := by by_contra h; exact hji (only_change hadj h hi)
    rw [he,CharTwo.add_self_eq_zero]
  · simp

theorem recode_eq {K : Type*} [Field K] [CharP K 2] (s a b : K) :
    recode s a = recode s b ↔ a=b ∨ a+b=s := by
  have hzero (c e : K) : c+e=0 ↔ c=e := by rw [add_eq_zero_iff_eq_neg,CharTwo.neg_eq]
  have he : (a+b)*(a+b+s)=recode s a+recode s b := by
    have h : (2:K)=0 := CharP.cast_eq_zero K 2
    dsimp [recode]; linear_combination a*b*h
  rw [← hzero,← he,mul_eq_zero,hzero,hzero]

theorem parameter_ne {n : ℕ} {q : Fin n → ℕ} (u v : Word q) (i : Fin n) (a : Fin (q i))
    (ha : a ≠ u i) (hb : a ≠ v i) : tag n q i a+tag n q i (u i) ≠ parameter u v := by
  intro he
  let key : Vars n q := ⟨i,a⟩
  let ev (z : Vars n q) : ZMod 2 := if z=key then 1 else 0
  let xu (j : Fin n) : Vars n q := ⟨j,u j⟩
  let xv (j : Fin n) : Vars n q := ⟨j,v j⟩
  have hu (j : Fin n) : xu j ≠ key := by
    intro h
    have hj : j=i := congrArg Sigma.fst h
    subst j
    exact ha (Sigma.mk.inj_iff.mp h).2.eq.symm
  have hv (j : Fin n) : xv j ≠ key := by
    intro h
    have hj : j=i := congrArg Sigma.fst h
    subst j
    exact hb (Sigma.mk.inj_iff.mp h).2.eq.symm
  have hp : ((MvPolynomial.X key + MvPolynomial.X (xu i) : Poly n q)) =
      ∑ j, (MvPolynomial.X (xu j)+MvPolynomial.X (xv j)) := by
    apply IsFractionRing.injective (Poly n q) (Field n q)
    simpa only [map_sum,map_add,parameter,tag,key,xu,xv] using he
  have hz := congrArg (MvPolynomial.eval ev) hp
  simp [ev,hu,hv] at hz

theorem letter_eq {n : ℕ} {q : Fin n → ℕ} {u v : Word q}
    (hadj : hammingDist u v ≤ 1) (i : Fin n) (a : Fin (q i)) :
    recode (parameter u v) (tag n q i a) = recode (parameter u v) (tag n q i (u i)) ↔
      a=u i ∨ a=v i := by
  rw [recode_eq]
  constructor
  · rintro (h|h)
    · exact Or.inl (tag_injective n q i h)
    · by_contra! hn; exact parameter_ne u v i a hn.1 hn.2 h
  · rintro (h|h)
    · rw [h]; exact Or.inl rfl
    · subst a
      by_cases hi : u i=v i
      · exact Or.inl (congrArg _ hi.symm)
      · exact Or.inr ((add_comm ..).trans (parameter_at hadj i hi).symm)

theorem both_count {n : ℕ} {q : Fin n → ℕ} (x u v : Word q) (ha : hammingDist u v ≤ 1) (k : ℕ) :
    (univ.filter fun i => x i ≠ u i ∧ x i ≠ v i).card ≤ k ↔
      hammingDist u x ≤ k ∨ hammingDist v x ≤ k := by
  classical
  by_cases h : ∃ i, u i ≠ v i ∧ x i = v i
  · obtain ⟨i,hi,hx⟩ := h
    have he : (univ.filter fun j => x j ≠ u j ∧ x j ≠ v j) = univ.filter (fun j => v j ≠ x j) := by
      ext j
      simp only [mem_filter,mem_univ,true_and]
      by_cases hj : u j=v j
      · simp [hj,ne_comm]
      · have := only_change ha hj hi; subst j; simp [hx]
    rw [he]
    change hammingDist v x ≤ k ↔ _
    have hsub : hammingDist v x ≤ hammingDist u x := by
      apply card_le_card
      rw [← he]
      exact fun j hj => mem_filter.mpr ⟨mem_univ _, Ne.symm (mem_filter.mp hj).2.1⟩
    exact ⟨Or.inr,fun h => h.elim (fun hu => hsub.trans hu) id⟩
  · have he : (univ.filter fun j => x j ≠ u j ∧ x j ≠ v j) = univ.filter (fun j => u j ≠ x j) := by
      ext j
      simp only [mem_filter,mem_univ,true_and]
      constructor
      · exact fun hh => Ne.symm hh.1
      · intro hh
        refine ⟨Ne.symm hh,fun he => ?_⟩
        exact h ⟨j,fun hj => hh (hj.trans he.symm),he⟩
    rw [he]
    change hammingDist u x ≤ k ↔ _
    have hsub : hammingDist u x ≤ hammingDist v x := by
      apply card_le_card
      rw [← he]
      exact fun j hj => mem_filter.mpr ⟨mem_univ _,Ne.symm (mem_filter.mp hj).2.2⟩
    exact ⟨Or.inl,fun h => h.elim id (fun hv => hsub.trans hv)⟩
end HammingTubeTags

open Finset
namespace HammingTubeFeatures
open Polynomial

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

theorem row_polynomials {I K : Type*} [Field K] [CharP K 2] (d : ℕ)
    (g : I → Fin d → Polynomial K) (hdeg : ∀ i j, (g i j).natDegree ≤ 1) (l : List I) :
    ∃ c : Finset (Fin d) → Polynomial K,
      (∀ T, (c T).natDegree ≤ T.card) ∧
      ∀ (s : K) T, ((Pi.basisFun K (Fin d)).ExteriorAlgebra.coord T)
        ((l.map fun i => 1 + ExteriorAlgebra.ι K (fun j => (g i j).eval s)).prod) = (c T).eval s := by
  classical
  induction l with
  | nil =>
    refine ⟨fun T => if T=∅ then 1 else 0, ?_, ?_⟩
    · intro T; dsimp only; split_ifs <;> simp
    · intro s T
      simp only [List.map_nil,List.prod_nil,coord_one]
      split_ifs <;> simp
  | cons i l ih =>
    obtain ⟨c,hc,he⟩ := ih
    let c' (T : Finset (Fin d)) := c T+∑ j : T, g i j.val * c (T.erase j.val)
    refine ⟨c',?_,?_⟩
    · intro T
      apply Polynomial.natDegree_add_le_of_degree_le (hc T)
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro j hj
      refine (Polynomial.natDegree_mul_le ..).trans ?_
      have ha := hdeg i j.val
      have hb := hc (T.erase j.val)
      have hdel := Finset.card_erase_add_one j.prop
      omega
    · intro s T
      simp only [List.map_cons,List.prod_cons,coord_factor,he,c',eval_add,eval_finsetSum,eval_mul]

abbrev Slot (d : ℕ) := Σ T : Finset (Fin d), Fin (T.card+1)

noncomputable def specialize (K : Type*) [Field K] (d : ℕ) (s : K) :
    (Slot d → K) →ₗ[K] (Finset (Fin d) → K) where
  toFun f T := ∑ e : Fin (T.card+1), f ⟨T,e⟩ * s^e.val
  map_add' f g := by ext T; simp [add_mul,Finset.sum_add_distrib]
  map_smul' a f := by ext T; simp [Finset.mul_sum,mul_assoc]

theorem specialize_coeff {K : Type*} [Field K] (d : ℕ) (s : K)
    (c : Finset (Fin d) → Polynomial K) (hc : ∀ T, (c T).natDegree ≤ T.card) :
    specialize K d s (fun a => (c a.1).coeff a.2.val) = fun T => (c T).eval s := by
  funext T
  change (∑ e : Fin (T.card+1), (c T).coeff e.val*s^e.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun e => (c T).coeff e*s^e) (T.card+1)]
  exact (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hc T)) s).symm

theorem slot_card (k : ℕ) : Fintype.card (Slot (k+1)) = (k+3)*2^k := by
  classical
  have hcomp : (∑ T : Finset (Fin (k+1)), Tᶜ.card) = ∑ T : Finset (Fin (k+1)), T.card := by
    exact Fintype.sum_equiv (Function.Involutive.toPerm _ (compl_compl : Function.Involutive (fun T : Finset (Fin (k+1)) => Tᶜ))) _ _ (fun _ => rfl)
  have htotal : (∑ T : Finset (Fin (k+1)), (T.card+Tᶜ.card)) =
      2^(k+1)*(k+1) := by
    simp [Finset.card_add_card_compl]
  rw [sum_add_distrib,hcomp] at htotal
  simp only [Slot,Fintype.card_sigma,Fintype.card_fin,sum_add_distrib,sum_const,card_univ,
    Fintype.card_finset,nsmul_eq_mul,mul_one,pow_succ] at *
  simp only [Nat.cast_id] at *
  ring_nf at htotal ⊢
  omega

theorem triangular {K S : Type*} [Field K] [Fintype S] (m : ℕ)
    (a : Fin m → S → K) (b : Fin m → (S → K) →ₗ[K] K)
    (hnz : ∀ i, b i (a i) ≠ 0) (hz : ∀ i j, i < j → b j (a i) = 0) :
    m ≤ Fintype.card S := by
  classical
  have hi : LinearIndependent K a := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    by_contra hne
    let U := univ.filter (fun x => c x ≠ 0)
    have hU : U.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _,hne⟩⟩
    let j := U.max' hU
    have hj : c j ≠ 0 := (mem_filter.mp (U.max'_mem hU)).2
    have he := congrArg (b j) hc
    simp only [map_sum,map_smul,map_zero,smul_eq_mul] at he
    rw [sum_eq_single j] at he
    · exact (mul_ne_zero hj (hnz j)) he
    · intro l _ hlj
      by_cases hl : l < j
      · rw [hz l j hl,mul_zero]
      · have hcl : c l = 0 := by
          by_contra hn
          have hmem : l ∈ U := mem_filter.mpr ⟨mem_univ _,hn⟩
          exact hlj (le_antisymm (U.le_max' l hmem) (le_of_not_gt hl))
        rw [hcl,zero_mul]
    · simp
  simpa [Module.finrank_pi_fintype] using hi.fintype_card_le_finrank
end HammingTubeFeatures

open Finset
namespace HammingTubePair
open HammingTubeTags ProductPairing
variable {n : ℕ} (q : Fin n → ℕ) (d : ℕ)

noncomputable def liftBase : Base n q →+* ProductPairing.Field n d q :=
  (algebraMap (Poly n d q) (ProductPairing.Field n d q)).comp MvPolynomial.C

noncomputable def weighted (a : Base n q) (i : Fin n) (j : Fin d) : ProductPairing.Field n d q :=
  algebraMap (Poly n d q) (ProductPairing.Field n d q)
    (MvPolynomial.C a * MvPolynomial.X (i,j))
noncomputable def enc (a : Fin n → Base n q) : ProductPairing.Algebra n d q :=
  ((List.finRange n).map fun i => 1 + ExteriorAlgebra.ι (ProductPairing.Field n d q) (weighted q d (a i) i)).prod

theorem weighted_split (a : Base n q) (i : Fin n) (j : Fin d) :
    weighted q d a i j = liftBase q d a * vector n d q i j := by simp [weighted,liftBase,vector]

set_option synthInstance.maxHeartbeats 200000 in
theorem eval_pair (a b : Fin n → Base n q) :
    pair n d q (coordinates n d q (enc q d a)) (coordinates n d q (enc q d b)) = 0 ↔
      (univ.filter fun i => a i ≠ b i).card < d := by
  classical
  let K := ProductPairing.Field n d q
  let A := ProductPairing.Algebra n d q
  letI : CommRing A := { (inferInstance : Ring A) with
    mul_comm := fun x y => (exterior_algebra_commutative_in_characteristic_two K _ x y).eq }
  let W := univ.filter (fun i => a i ≠ b i)
  let w (i : Fin n) := a i+b i
  let g (i : Fin n) : A := ExteriorAlgebra.ι K (vector n d q i)
  let c (x : Fin n → Base n q) (i : Fin n) : A := algebraMap K A (liftBase q d (x i))
  have hg (x : Fin n → Base n q) (i : Fin n) :
      ExteriorAlgebra.ι K (weighted q d (x i) i) = c x i*g i := by
    have he : weighted q d (x i) i = (liftBase q d (x i)) • (vector n d q i) := by
      funext j; exact weighted_split .. 
    rw [he,map_smul,Algebra.smul_def]
  have henc x : enc q d x = ∏ i, (1+c x i*g i) := by
    unfold enc
    simp_rw [hg x]
    exact (Fin.prod_univ_def _).symm
  have hw : ∀ i ∈ W, w i ≠ 0 := by
    intro i hi; exact fun h => (mem_filter.mp hi).2 (by simpa [w,add_eq_zero_iff_eq_neg,CharTwo.neg_eq] using h)
  have he : enc q d a * enc q d b =
      ((List.finRange n).map fun i => if i ∈ W then 1 + ExteriorAlgebra.ι K (weighted q d (w i) i) else 1).prod := by
    rw [henc,henc,ProductSquareZero.product n g (c a) (c b) (fun i => ExteriorAlgebra.ι_sq_zero _)]
    rw [← Fin.prod_univ_def]
    apply prod_congr rfl; intro i _
    have hc : c a i+c b i = c w i := (((algebraMap K A).comp (liftBase q d)).map_add (a i) (b i)).symm
    rw [hc]
    by_cases hi : i ∈ W
    · rw [if_pos hi,hg w]
    · have hab : a i = b i := by simpa [W] using hi
      simp [hi,c,w,hab,CharTwo.add_self_eq_zero]
  change pair n d q (coordinates n d q (enc q d a)) (coordinates n d q (enc q d b)) = 0 ↔ W.card < d
  rw [show pair n d q (coordinates n d q (enc q d a)) (coordinates n d q (enc q d b)) =
      (basis n d q).coord univ (enc q d a*enc q d b) by
        simp [pair,LinearMap.compr₂_apply,LinearMap.compl₁₂_apply]]
  rw [he]
  change ((Pi.basisFun K (Fin d)).ExteriorAlgebra.coord univ)
    (((List.finRange n).map fun i => if i ∈ W then 1 + ExteriorAlgebra.ι K (weighted q d (w i) i) else 1).prod) = 0 ↔ _
  rw [product_exterior_top_coefficient K n d]
  exact ProductWeightedPoly.injection_fraction_threshold n d W w hw

noncomputable def rowInput (x : Word q) (i : Fin n) (j : Fin d) : Polynomial (ProductPairing.Field n d q) :=
  let a := liftBase q d (ProductAlphabetTags.tag n q i (x i))
  Polynomial.C (vector n d q i j) * (Polynomial.C (a^2) + Polynomial.C a * Polynomial.X)

theorem rowInput_degree (x : Word q) (i : Fin n) (j : Fin d) : (rowInput q d x i j).natDegree ≤ 1 := by
  unfold rowInput
  apply (Polynomial.natDegree_mul_le ..).trans
  rw [Polynomial.natDegree_C,zero_add]
  apply Polynomial.natDegree_add_le_of_degree_le (by simp)
  exact (Polynomial.natDegree_mul_le ..).trans (by simp)

theorem rowInput_eval (x : Word q) (s : Base n q) (i : Fin n) (j : Fin d) :
    (rowInput q d x i j).eval (liftBase q d s) =
      weighted q d (recode s (ProductAlphabetTags.tag n q i (x i))) i j := by
  rw [weighted_split]
  simp [rowInput,recode,map_add,map_mul,map_pow]
  ring

theorem encoding_values (x : Word q) :
    ∃ r : HammingTubeFeatures.Slot d → ProductPairing.Field n d q, ∀ s : Base n q,
      HammingTubeFeatures.specialize (ProductPairing.Field n d q) d (liftBase q d s) r =
      coordinates n d q (enc q d (fun i => recode s (ProductAlphabetTags.tag n q i (x i)))) := by
  obtain ⟨c,hc,he⟩ := HammingTubeFeatures.row_polynomials d (rowInput q d x) (rowInput_degree q d x) (List.finRange n)
  refine ⟨fun a => (c a.1).coeff a.2.val,fun s => ?_⟩
  rw [HammingTubeFeatures.specialize_coeff _ _ c hc]
  funext T
  rw [← he]
  change _ = ((Pi.basisFun (ProductPairing.Field n d q) (Fin d)).ExteriorAlgebra.coord T) _
  simp only [rowInput_eval,enc]

end HammingTubePair
open HammingTubeTags HammingTubeFeatures HammingTubePair

theorem hamming_edge_tube_filtered_threshold_representation (n k : ℕ) (q : Fin n → ℕ) :
    let K := ProductPairing.Field n (k+1) q
    ∃ (P : Word q → Slot (k+1) → K)
      (L : Word q → Word q → (Slot (k+1) → K) →ₗ[K] K),
      ∀ u v, hammingDist u v ≤ 1 → ∀ x,
        L u v (P x) = 0 ↔ hammingDist u x ≤ k ∨ hammingDist v x ≤ k := by
  classical
  dsimp only
  let d := k+1
  let K := ProductPairing.Field n d q
  choose P hP using encoding_values q d
  let A (s : ProductPairing.Base n q) (x : Word q) (i : Fin n) := recode s (ProductAlphabetTags.tag n q i (x i))
  let L (u v : Word q) : (Slot d → K) →ₗ[K] K :=
    ((ProductPairing.pair n d q).flip (ProductPairing.coordinates n d q (enc q d (A (parameter u v) u)))).comp
      (specialize K d (liftBase q d (parameter u v)))
  refine ⟨P,L,?_⟩
  intro u v huv x
  dsimp only [L,LinearMap.comp_apply,LinearMap.flip_apply]
  rw [hP]
  change ProductPairing.pair n d q (ProductPairing.coordinates n d q (enc q d (A (parameter u v) x)))
    (ProductPairing.coordinates n d q (enc q d (A (parameter u v) u))) = 0 ↔ _
  rw [eval_pair]
  have he : (univ.filter fun i => A (parameter u v) x i ≠ A (parameter u v) u i) =
      univ.filter (fun i => x i ≠ u i ∧ x i ≠ v i) := by
    ext i
    simp only [mem_filter,mem_univ,true_and,A,ne_eq,letter_eq huv,not_or]
  change (univ.filter fun i => A (parameter u v) x i ≠ A (parameter u v) u i).card < k+1 ↔ _
  rw [he,Nat.lt_succ_iff,both_count x u v huv]
