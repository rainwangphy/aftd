import AFTD.Prelude

/-!
# rips_masked_threshold_pairing

Topic: combinatorics   Node: 0586dc42c61c

Provenance: helper lemma. Proposed here for OP-4251. See state/campaigns/hypercube_rips_top_parity_basis/specialization.md.

For binary words encoded by finite subsets of J, prescribe which entries of the generic columns are allowed. The complementary-coefficient pairing of the two vectors over the rational function field in characteristic two is nonzero exactly when the row set I can be matched to the symmetric difference along allowed entries.
-/

section
open scoped Classical symmDiff
noncomputable section
namespace RipsThreshold
open Finset
abbrev V (F I : Type*) := Finset I → F
abbrev Pol (J I : Type*) := MvPolynomial (J × I) (ZMod 2)
abbrev Fr (J I : Type*) := FractionRing (Pol J I)
variable {F I J : Type*} [Field F] [DecidableEq I]
def delta (F : Type*) [Field F] (S : Finset I) : V F I := fun T => if T = S then 1 else 0

def shift (F : Type*) [Field F] (i : I) : Module.End F (V F I) where
  toFun x S := if i ∈ S then x (S.erase i) else 0
  map_add' x y := by ext S; by_cases hi : i ∈ S <;> simp [hi]
  map_smul' c x := by ext S; by_cases hi : i ∈ S <;> simp [hi]

lemma shift_apply (i : I) (x : V F I) (S : Finset I) :
    shift F i x S = if i ∈ S then x (S.erase i) else 0 := rfl

lemma shift_comm (F : Type*) [Field F] (i k : I) : Commute (shift F i) (shift F k) := by
  change shift F i * shift F k = shift F k * shift F i
  ext x S
  by_cases h : i = k
  · subst k; rfl
  by_cases hi : i ∈ S <;> by_cases hk : k ∈ S <;>
    simp [Module.End.mul_apply, shift_apply, hi, hk, h, Ne.symm h, Finset.erase_right_comm]

lemma shift_sq (F : Type*) [Field F] (i : I) : shift F i * shift F i = 0 := by
  ext x S
  simp [Module.End.mul_apply, shift_apply]

variable [Fintype I]

def factor (a : I → F) : Module.End F (V F I) := 1 + ∑ i, a i • shift F i

lemma factor_comm (a b : I → F) : Commute (factor a) (factor b) := by
  unfold factor
  refine (Commute.one_left _).add_left ((Commute.one_right _).add_right ?_)
  exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun k _ =>
    ((shift_comm F i k).smul_left (a i)).smul_right (b k)

private lemma twice [CharP F 2] (v : Module.End F (V F I)) : v + v = 0 := by
  apply LinearMap.ext
  intro x
  funext S
  exact CharTwo.add_self_eq_zero (v x S)

private lemma partial_sq [CharP F 2] (a : I → F) (U : Finset I) :
    (∑ i ∈ U, a i • shift F i) * (∑ i ∈ U, a i • shift F i) = 0 := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    have hc : Commute (a i • shift F i) (∑ k ∈ U, a k • shift F k) :=
      Commute.sum_right _ _ _ fun k _ =>
        ((shift_comm F i k).smul_left (a i)).smul_right (a k)
    rw [sum_insert hi, add_mul, mul_add, mul_add, hc.eq, ih, smul_mul_assoc, mul_smul_comm,
      shift_sq, smul_zero, smul_zero, zero_add, add_zero, twice]

lemma factor_sq [CharP F 2] (a : I → F) : factor a * factor a = 1 := by
  unfold factor
  rw [add_mul, one_mul, mul_add, mul_one, partial_sq, add_zero, add_assoc, twice, add_zero]

def prodOp (a : J → I → F) (W : Finset J) : Module.End F (V F I) :=
  W.noncommProd (fun j => factor (a j)) fun _ _ _ _ _ => factor_comm _ _

def word (a : J → I → F) (W : Finset J) : V F I := prodOp a W (delta F ∅)

@[simp] lemma prodOp_empty (a : J → I → F) : prodOp a ∅ = 1 := rfl
@[simp] lemma word_empty (a : J → I → F) : word a ∅ = delta F ∅ := rfl

variable [DecidableEq J]

lemma prodOp_insert (a : J → I → F) {W : Finset J} {j : J} (hj : j ∉ W) :
    prodOp a (insert j W) = factor (a j) * prodOp a W := by
  exact Finset.noncommProd_insert_of_notMem W j (fun k => factor (a k))
    (fun _ _ _ _ _ => factor_comm _ _) hj

lemma prodOp_insert' (a : J → I → F) {W : Finset J} {j : J} (hj : j ∉ W) :
    prodOp a (insert j W) = prodOp a W * factor (a j) := by
  exact Finset.noncommProd_insert_of_notMem' W j (fun k => factor (a k))
    (fun _ _ _ _ _ => factor_comm _ _) hj

lemma word_insert (a : J → I → F) {W : Finset J} {j : J} (hj : j ∉ W) :
    word a (insert j W) = word a W + ∑ i, a j i • shift F i (word a W) := by
  simp only [word, prodOp_insert a hj, Module.End.mul_apply, factor, LinearMap.add_apply,
    Module.End.one_apply, LinearMap.sum_apply, LinearMap.smul_apply]

lemma word_insert_apply (a : J → I → F) {W : Finset J} {j : J} (hj : j ∉ W) (S : Finset I) :
    word a (insert j W) S =
      word a W S + ∑ i, a j i * (if i ∈ S then word a W (S.erase i) else 0) := by
  simp only [word_insert a hj, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    shift_apply]

@[simp] lemma word_const (a : J → I → F) (W : Finset J) : word a W ∅ = 1 := by
  induction W using Finset.induction_on with
  | empty => simp [delta]
  | @insert j W hj ih => simp [word_insert_apply a hj, ih]

lemma word_singleton (a : J → I → F) (W : Finset J) (i : I) :
    word a W {i} = ∑ j ∈ W, a j i := by
  induction W using Finset.induction_on with
  | empty => simp [delta]
  | @insert j W hj ih =>
    rw [word_insert_apply a hj, ih, sum_insert hj, add_comm]
    congr 1
    rw [sum_eq_single i]
    · simp
    · intro x _ h; simp [h]
    · simp

lemma prodOp_xor [CharP F 2] (a : J → I → F) (U W : Finset J) :
    prodOp a U * prodOp a W = prodOp a (U ∆ W) := by
  induction U using Finset.induction_on generalizing W with
  | empty =>
    rw [prodOp_empty, one_mul, show (∅ : Finset J) ∆ W = W by ext; simp [mem_symmDiff]]
  | @insert j U hj ih =>
    by_cases h : j ∈ W
    · have eq : insert j U ∆ W = U ∆ (W.erase j) := by
        ext x
        by_cases hx : x = j
        · subst x; simp [mem_symmDiff, h, hj]
        · simp [mem_symmDiff, hx]
      have he : prodOp a W = factor (a j) * prodOp a (W.erase j) := by
        simpa only [insert_erase h] using prodOp_insert a (notMem_erase j W)
      rw [eq, prodOp_insert' a hj, he, mul_assoc, ← mul_assoc (factor _), factor_sq,
        one_mul, ih]
    · have eq : insert j U ∆ W = insert j (U ∆ W) := by
        ext x
        by_cases hx : x = j
        · subst x; simp [mem_symmDiff, h, hj]
        · simp [mem_symmDiff, hx]
      rw [eq, prodOp_insert a hj, prodOp_insert a (show j ∉ U ∆ W by simp [mem_symmDiff,h,hj]),
        mul_assoc, ih]

def pair (F I : Type*) [Field F] [Fintype I] [DecidableEq I] :
    LinearMap.BilinForm F (V F I) :=
  LinearMap.mk₂ F (fun x y => ∑ S : Finset I, x S * y Sᶜ)
    (by intros; simp [add_mul, sum_add_distrib])
    (by intros; simp [mul_sum, mul_assoc])
    (by intros; simp [mul_add, sum_add_distrib])
    (by intros; simp [mul_sum, mul_left_comm])

lemma pair_apply (x y : V F I) : pair F I x y = ∑ S : Finset I, x S * y Sᶜ := rfl

lemma pair_symm (x y : V F I) : pair F I x y = pair F I y x := by
  let e : Finset I ≃ Finset I := ⟨compl, compl, compl_compl, compl_compl⟩
  rw [pair_apply, pair_apply, ← Equiv.sum_comp e (fun S => y S * x Sᶜ)]
  apply sum_congr rfl
  intro S _
  change x S * y Sᶜ = y Sᶜ * x Sᶜᶜ
  rw [compl_compl, mul_comm]

@[simp] lemma pair_delta (S : Finset I) (x : V F I) : pair F I (delta F S) x = x Sᶜ := by
  rw [pair_apply, sum_eq_single S]
  · simp [delta]
  · intro T _ h; simp [delta,h]
  · simp

lemma pair_nondegenerate (F I : Type*) [Field F] [Fintype I] [DecidableEq I] :
    (pair F I).Nondegenerate := by
  constructor
  · intro x hx
    ext S
    simpa only [pair_delta, compl_compl, Pi.zero_apply] using
      (pair_symm (delta F Sᶜ) x).trans (hx (delta F Sᶜ))
  · intro x hx
    ext S
    simpa only [pair_delta, compl_compl, Pi.zero_apply] using hx (delta F Sᶜ)

lemma pair_shift (i : I) (x y : V F I) : pair F I (shift F i x) y = pair F I x (shift F i y) := by
  let t : Finset I → Finset I := fun S => if i ∈ S then S.erase i else insert i S
  have ht : Function.Involutive t := by
    intro S
    by_cases hi : i ∈ S
    · simp [t, hi, insert_erase hi]
    · simp [t, hi]
  let e : Finset I ≃ Finset I := ⟨t,t,ht,ht⟩
  rw [pair_apply, pair_apply, ← Equiv.sum_comp e (fun S => x S * shift F i y Sᶜ)]
  apply sum_congr rfl
  intro S _
  change shift F i x S * y Sᶜ = x (t S) * shift F i y (t S)ᶜ
  by_cases hi : i ∈ S
  · simp [shift_apply, t, hi]
  · simp [shift_apply, t, hi]

lemma pair_factor (a : I → F) (x y : V F I) :
    pair F I (factor a x) y = pair F I x (factor a y) := by
  simp only [factor, LinearMap.add_apply, Module.End.one_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, map_add, map_sum, map_smul, pair_shift]

lemma pair_prodOp (a : J → I → F) (W : Finset J) (x y : V F I) :
    pair F I (prodOp a W x) y = pair F I x (prodOp a W y) := by
  induction W using Finset.induction_on generalizing y with
  | empty => simp
  | @insert j W hj ih =>
    rw [prodOp_insert a hj, Module.End.mul_apply, pair_factor, ih, ← Module.End.mul_apply,
      ← prodOp_insert' a hj, ← prodOp_insert a hj]

lemma pair_word [CharP F 2] (a : J → I → F) (U W : Finset J) :
    pair F I (word a U) (word a W) = word a (U ∆ W) univ := by
  unfold word
  rw [pair_prodOp, ← Module.End.mul_apply, prodOp_xor, pair_delta, compl_empty]


def tag (j : J) (i : I) : Fr J I :=
  algebraMap (Pol J I) (Fr J I) (MvPolynomial.X (j,i))

def coeff (A : J → I → Prop) (j : J) (i : I) : Fr J I :=
  if A j i then tag j i else 0

omit [DecidableEq I] [Fintype I] [DecidableEq J] in
lemma tag_ne_zero (j : J) (i : I) : tag j i ≠ 0 := by
  intro h
  exact MvPolynomial.X_ne_zero (j,i) (IsFractionRing.injective (Pol J I) (Fr J I)
    (h.trans (map_zero _).symm))

private def transPol (j : J) (i : I) : Pol J I ≃+* Pol J I :=
  let f : Pol J I →ₐ[ZMod 2] Pol J I :=
    MvPolynomial.aeval fun p => MvPolynomial.X p + if p = (j,i) then 1 else 0
  have h : f.comp f = AlgHom.id (ZMod 2) (Pol J I) := by
    ext p
    by_cases hp : p = (j,i)
    · simp [f,hp,add_assoc,CharTwo.add_self_eq_zero]
    · simp [f,hp]
  (AlgEquiv.ofAlgHom f f h h).toRingEquiv

def trans (j : J) (i : I) : Fr J I ≃+* Fr J I :=
  IsFractionRing.ringEquivOfRingEquiv (transPol j i)

omit [Fintype I] in
lemma trans_tag (j k : J) (i l : I) :
    trans j i (tag k l) = tag k l + if k = j ∧ l = i then 1 else 0 := by
  unfold trans tag
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  have hp : transPol j i (MvPolynomial.X (k,l)) =
      MvPolynomial.X (k,l) + if (k,l) = (j,i) then 1 else 0 := by
    change MvPolynomial.aeval (R := ZMod 2) (fun p : J × I =>
      (MvPolynomial.X p : Pol J I) + if p = (j,i) then 1 else 0) (MvPolynomial.X (k,l)) = _
    rw [MvPolynomial.aeval_X]
  rw [hp, map_add]
  simp [apply_ite]

lemma trans_coeff (A : J → I → Prop) (j k : J) (i l : I) :
    trans j i (coeff A k l) = coeff A k l + if k = j ∧ l = i ∧ A k l then 1 else 0 := by
  by_cases h : A k l <;> simp [coeff,h,trans_tag]

lemma trans_word_off (A : J → I → Prop) {j : J} (i : I) {W : Finset J} (hj : j ∉ W) (S : Finset I) :
    trans j i (word (coeff A) W S) = word (coeff A) W S := by
  induction W using Finset.induction_on generalizing S with
  | empty => by_cases h : S = ∅ <;> simp [delta,h]
  | @insert k W hk ih =>
    have hkj : k ≠ j := fun h => hj (mem_insert.mpr (Or.inl h.symm))
    have hjW : j ∉ W := fun h => hj (mem_insert_of_mem h)
    rw [word_insert_apply _ hk, map_add, ih hjW, map_sum]
    congr 1
    apply sum_congr rfl
    intro l _
    by_cases hl : l ∈ S <;> simp [hl, trans_coeff,hkj,ih hjW]

lemma trans_word_on (A : J → I → Prop) {j : J} {i : I} (ha : A j i)
    {W : Finset J} (hj : j ∉ W) (S : Finset I) :
    trans j i (word (coeff A) (insert j W) S) =
      word (coeff A) (insert j W) S + shift (Fr J I) i (word (coeff A) W) S := by
  rw [word_insert_apply _ hj, map_add, trans_word_off _ _ hj, map_sum, add_assoc]
  congr 1
  have hsum : ∀ l : I, trans j i (coeff A j l *
      (if l ∈ S then word (coeff A) W (S.erase l) else 0)) =
      coeff A j l * (if l ∈ S then word (coeff A) W (S.erase l) else 0) +
      (if l = i then shift (Fr J I) i (word (coeff A) W) S else 0) := by
    intro l
    by_cases h : l = i
    · subst l; by_cases hi : i ∈ S <;>
        simp [hi, trans_coeff, ha, trans_word_off A i hj, add_mul, shift_apply]
    · by_cases hl : l ∈ S <;> simp [hl,h,trans_coeff,trans_word_off A i hj]
  simp_rw [hsum]
  rw [sum_add_distrib]
  simp

lemma trans_word (A : J → I → Prop) {j : J} {i : I} (ha : A j i)
    {W : Finset J} (hj : j ∈ W) (S : Finset I) :
    trans j i (word (coeff A) W S) =
      word (coeff A) W S + shift (Fr J I) i (word (coeff A) (W.erase j)) S := by
  simpa only [insert_erase hj] using trans_word_on A ha (notMem_erase j W) S

lemma coeff_insert_eq_zero (A : J → I → Prop) {j : J} {W : Finset J} (hj : j ∉ W)
    (S : Finset I) :
    word (coeff A) (insert j W) S = 0 ↔
      word (coeff A) W S = 0 ∧ ∀ i ∈ S, A j i → word (coeff A) W (S.erase i) = 0 := by
  have eq (h : ∀ i ∈ S, A j i → word (coeff A) W (S.erase i) = 0) :
      word (coeff A) (insert j W) S = word (coeff A) W S := by
    rw [word_insert_apply _ hj, sum_eq_zero, add_zero]
    intro i _
    by_cases hi : i ∈ S
    · by_cases ha : A j i
      · simp [hi,h i hi ha]
      · simp [coeff,ha]
    · simp [hi]
  constructor
  · intro hz
    have hr (i : I) (hi : i ∈ S) (ha : A j i) : word (coeff A) W (S.erase i) = 0 := by
      have hm := trans_word_on A ha hj S
      rw [hz, map_zero, zero_add, shift_apply, if_pos hi] at hm
      exact hm.symm
    exact ⟨(eq hr).symm.trans hz,hr⟩
  · rintro ⟨h,h'⟩
    exact (eq h').trans h


def matching (A : J → I → Prop) (W : Finset J) (S : Finset I) : Prop :=
  ∃ f : S ↪ W, ∀ i, A (f i) i

omit [DecidableEq I] [Fintype I] [DecidableEq J] in
lemma matching_empty (A : J → I → Prop) (S : Finset I) : matching A ∅ S ↔ S = ∅ := by
  constructor
  · rintro ⟨f,_⟩
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    exact notMem_empty _ (f ⟨i,hi⟩).property
  · rintro rfl
    exact ⟨⟨fun i => False.elim (notMem_empty _ i.property),
      fun i _ _ => False.elim (notMem_empty _ i.property)⟩,
      fun i => False.elim (notMem_empty _ i.property)⟩

lemma matching_insert (A : J → I → Prop) {j : J} {W : Finset J} (hj : j ∉ W)
    (S : Finset I) :
    matching A (insert j W) S ↔
      matching A W S ∨ ∃ i ∈ S, A j i ∧ matching A W (S.erase i) := by
  constructor
  · rintro ⟨f,hf⟩
    by_cases h : ∃ i, (f i).val = j
    · obtain ⟨i,hi⟩ := h
      right
      refine ⟨i,i.property,hi ▸ hf i,?_⟩
      let g : ↥(S.erase i.val) → ↥S := fun a => ⟨a, mem_of_mem_erase a.property⟩
      have hg (a : ↥(S.erase i.val)) : (f (g a)).val ∈ W := by
        rcases mem_insert.mp (f (g a)).property with he|he
        · have hgi : g a = i := f.injective (Subtype.ext (he.trans hi.symm))
          exact False.elim ((mem_erase.mp a.property).1 (congrArg Subtype.val hgi))
        · exact he
      exact ⟨⟨fun a => ⟨(f (g a)).val, hg a⟩, fun a b he =>
        Subtype.ext (congrArg (fun z : ↥S => z.val)
          (show g a = g b from f.injective (Subtype.ext
            (congrArg (fun z : ↥W => z.val) he))))⟩,
        fun a => hf (g a)⟩
    · left
      have hg (a) : (f a).val ∈ W :=
        (mem_insert.mp (f a).property).resolve_left (fun he => h ⟨a,he⟩)
      exact ⟨⟨fun a => ⟨(f a).val,hg a⟩, fun _ _ he =>
        f.injective (Subtype.ext (congrArg (fun z : ↥W => z.val) he))⟩,hf⟩
  · rintro (⟨f,hf⟩|⟨i,hi,ha,f,hf⟩)
    · exact ⟨⟨fun a => ⟨(f a).val,mem_insert_of_mem (f a).property⟩, fun _ _ he =>
        f.injective (Subtype.ext (congrArg (fun z : ↥(insert j W) => z.val) he))⟩,hf⟩
    · let g : ↥S → ↥(insert j W) := fun a =>
        if h : a.val = i then ⟨j, mem_insert_self _ _⟩ else
          ⟨(f ⟨a,mem_erase.mpr ⟨h,a.property⟩⟩).val,mem_insert_of_mem (f _).property⟩
      have hg : Function.Injective g := by
        intro a b he
        have hev := congrArg Subtype.val he
        by_cases ha' : a.val = i <;> by_cases hb' : b.val = i <;>
          simp only [g,ha',hb',dite_true,dite_false] at hev
        · exact Subtype.ext (ha'.trans hb'.symm)
        · exact False.elim (hj (hev.symm ▸ (f ⟨b,mem_erase.mpr ⟨hb',b.property⟩⟩).property))
        · exact False.elim (hj (hev ▸ (f ⟨a,mem_erase.mpr ⟨ha',a.property⟩⟩).property))
        · exact Subtype.ext (congrArg (fun z : ↥(S.erase i) => z.val)
            (f.injective (Subtype.ext hev)))
      refine ⟨⟨g,hg⟩,?_⟩
      intro a
      change A (g a).val a.val
      by_cases h : a.val = i
      · simp [g,h,ha]
      · simpa only [g,h,dite_false] using hf ⟨a,mem_erase.mpr ⟨h,a.property⟩⟩

lemma word_ne_iff (A : J → I → Prop) (W : Finset J) (S : Finset I) :
    word (coeff A) W S ≠ 0 ↔ matching A W S := by
  induction W using Finset.induction_on generalizing S with
  | empty => simp [delta,matching_empty]
  | @insert j W hj ih =>
    rw [Ne, coeff_insert_eq_zero A hj, matching_insert A hj]
    rw [not_and_or]
    simp only [not_forall, exists_prop, ih]

lemma pair_ne_iff (A : J → I → Prop) (U W : Finset J) :
    pair (Fr J I) I (word (coeff A) U) (word (coeff A) W) ≠ 0 ↔
      ∃ f : I ↪ ↥(U ∆ W), ∀ i, A (f i) i := by
  rw [pair_word, word_ne_iff]
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨⟨fun i => f ⟨i,mem_univ i⟩, fun _ _ h =>
      congrArg Subtype.val (f.injective h)⟩,fun i => hf ⟨i,mem_univ i⟩⟩
  · rintro ⟨f,hf⟩
    exact ⟨⟨fun i => f i, fun _ _ h => Subtype.ext (f.injective h)⟩, fun i => hf i⟩

end RipsThreshold
end
end

open RipsThreshold in
open scoped Classical symmDiff in
theorem rips_masked_threshold_pairing {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]
    (A : J → I → Prop) (U W : Finset J) :
    pair (Fr J I) I (word (coeff A) U) (word (coeff A) W) ≠ 0 ↔
      ∃ f : I ↪ ↥(U ∆ W), ∀ i, A (f i) i := by
  exact RipsThreshold.pair_ne_iff A U W
