import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges

/-!
# matching_retention_one_mixed

Topic: combinatorics   Node: 6ef080aa9aa0

Provenance: original. Related work: OP-4566. Partial bound toward arXiv:1801.05471 Conjecture 3, using the disjoint occurrence inequality of Lemma 6 as formalized in matching_retention_pair_contraction. Compare Theorem 4 there and arXiv:2603.18948 Theorem 1.2. Experiment 87859 tests an extension.

Let H be a finite hypergraph with nonempty edges and let W contain no packing of p+1 edges. Fix p pairwise disjoint blocks in W, each containing an edge. Count subsets of W containing p pairwise disjoint edges of H from which one edge can be distinguished so that every other edge lies wholly in some block. This count times 2^p is at most 2^|W|. The blocks may leave points of W uncovered. For p equal to zero the distinguished edge condition gives count zero.
-/

set_option maxHeartbeats 1000000

namespace Retain.Pure
open Finset

variable {V : Type} [DecidableEq V] {ι : Type} [DecidableEq ι]
  {H : Finset (Finset V)} {B : ι → Finset V} {I : Finset ι} {X W : Finset V}

def haveAll (H : Finset (Finset V)) (B : ι → Finset V) (I : Finset ι) (X : Finset V) : Prop :=
  ∀ i ∈ I, Pack H (X ∩ B i) 1

lemma pack_all (hne : ∀ a ∈ H, a.Nonempty)
    (hsep : Pairwise (fun i j => Disjoint (B i) (B j)))
    (h : haveAll H B I X) : Pack H X I.card := by
  induction I using Finset.induction_on generalizing X with
  | empty => exact pack_zero
  | @insert i I hi ih =>
    have hr : haveAll H B I (X \ B i) := by
      intro j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      refine grow (h j (mem_insert_of_mem hj)) ?_
      intro v hv
      obtain ⟨hx,hb⟩ := mem_inter.mp hv
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨hx, disjoint_left.mp (hsep hji) hb⟩,hb⟩
    have hd : Disjoint (X \ B i) (X ∩ B i) := by
      exact disjoint_left.mpr fun _ hv hw => (mem_sdiff.mp hv).2 (mem_inter.mp hw).2
    rw [card_insert_of_notMem hi]
    exact grow (join_pack hne (ih (X := X \ B i) hr) (h i (mem_insert_self i I)) hd)
      (union_subset sdiff_subset inter_subset_left)

variable [Fintype ι]

lemma exclusive (hne : ∀ a ∈ H, a.Nonempty)
    (hsep : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hB : ∀ i, B i ⊆ W) (hwin : ∀ i, Pack H (B i) 1)
    (hp : ¬Pack H W (Fintype.card ι + 1)) (i : ι) (X : Finset V)
    (ha : Pack H (X ∩ B i) 1) : ¬Pack H (B i \ X) 1 := by
  intro hb
  have hr : haveAll H B univ (W \ (B i \ X)) := by
    intro j _
    by_cases hji : j = i
    · subst j
      refine grow ha ?_
      intro v hv
      obtain ⟨hx,hi⟩ := mem_inter.mp hv
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨hB i hi,fun hv' => (mem_sdiff.mp hv').2 hx⟩,hi⟩
    · refine grow (hwin j) ?_
      intro v hv
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨hB j hv,
        fun hv' => disjoint_left.mp (hsep hji) hv (mem_sdiff.mp hv').1⟩,hv⟩
  have hk := pack_all hne hsep hr
  rw [card_univ] at hk
  have hd : Disjoint (W \ (B i \ X)) (B i \ X) := by
    exact disjoint_left.mpr fun _ hv => (mem_sdiff.mp hv).2
  exact hp (grow (join_pack hne hk hb hd)
    (union_subset sdiff_subset (fun _ hv => hB i (mem_sdiff.mp hv).1)))

/-- A packing with one distinguished edge and all remaining edges inside blocks. -/
lemma split_mixed (hne : ∀ a ∈ H, a.Nonempty)
    (hsep : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hB : ∀ i, B i ⊆ W) (hwin : ∀ i, Pack H (B i) 1)
    (hp : ¬Pack H W (Fintype.card ι + 1))
    {M : Finset (Finset V)} {e : Finset V}
    (hX : X ⊆ W) (hc : Fintype.card ι ≤ M.card)
    (hm : ∀ a ∈ M, a ∈ H ∧ a ⊆ X)
    (hd : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b)
    (he : e ∈ M) (hpure : ∀ a ∈ M.erase e, ∃ i, a ⊆ B i) :
    ∃ i, ∃ Y ⊆ X, haveAll H B (univ.erase i) Y ∧ Pack H (X \ Y) 1 := by
  have hbound : M.card ≤ Fintype.card ι := by
    by_contra! h
    exact hp (pack_iff.mpr ⟨M,Nat.succ_le_of_lt h,
      fun a ha => ⟨(hm a ha).1,(hm a ha).2.trans hX⟩,hd⟩)
  have : Nonempty ι :=
    Fintype.card_pos_iff.mp (lt_of_lt_of_le (card_pos.mpr ⟨e,he⟩) hbound)
  have one : ∀ a ∈ M, Pack H a 1 := by
    intro a ha
    have h := (hm a ha).1
    exact extend h (hne a h) (Subset.refl _) pack_zero
  choose! f hf using hpure
  have hinj : Set.InjOn f (↑(M.erase e) : Set (Finset V)) := by
    intro a ha b hb hab
    change a ∈ M.erase e at ha
    change b ∈ M.erase e at hb
    have ha' : a ∈ M := mem_of_mem_erase ha
    have hb' : b ∈ M := mem_of_mem_erase hb
    by_contra hne'
    have h1 : Pack H (a ∩ B (f a)) 1 :=
      grow (one a ha') (subset_inter (Subset.refl _) (hf a ha))
    have hbB : b ⊆ B (f a) := by
      rw [hab]
      exact hf b hb
    exact exclusive hne hsep hB hwin hp (f a) a h1
      (grow (one b hb') (subset_sdiff.mpr ⟨hbB,hd b hb' a ha' (Ne.symm hne')⟩))
  let J := (M.erase e).image f
  have hcard : J.card + 1 = (univ : Finset ι).card := by
    rw [show J.card = (M.erase e).card from card_image_iff.mpr hinj,
      card_erase_add_one he, card_univ]
    exact le_antisymm hbound hc
  obtain ⟨i,hi,hi'⟩ := exists_mem_notMem_of_card_lt_card
    (show J.card < (univ : Finset ι).card by omega)
  have hj : J = univ.erase i := by
    apply eq_of_subset_of_card_le
    · intro j h
      exact mem_erase.mpr ⟨fun e' => hi' (e' ▸ h),mem_univ _⟩
    · have := card_erase_add_one hi
      omega
  refine ⟨i,X \ e,sdiff_subset,?_,?_⟩
  · rw [← hj]
    intro j h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨hne',ha'⟩ := mem_erase.mp ha
    exact grow (one a ha') (subset_inter
      (subset_sdiff.mpr ⟨(hm a ha').2,hd a ha' e he hne'⟩) (hf a ha))
  · rw [Finset.sdiff_sdiff_eq_self (hm e he).2]
    exact one e he

end Retain.Pure


namespace Retain.Pure
open Finset
variable {V : Type} [DecidableEq V] {W T S X : Finset V}

def flip (T X : Finset V) := (X \ T) ∪ (T \ X)

@[simp] lemma flip_flip : flip T (flip T X) = X := by
  ext x
  by_cases h : x ∈ T <;> simp [flip, h]

@[simp] lemma flip_on : flip T X ∩ T = T \ X := by
  ext x
  by_cases h : x ∈ T <;> simp [flip, h]

lemma flip_off (hd : Disjoint T S) : flip T X ∩ S = X ∩ S := by
  ext x
  by_cases h : x ∈ S
  · have ht : x ∉ T := fun hx => disjoint_left.mp hd hx h
    simp [flip, h, ht]
  · simp [h]

lemma flip_sdiff (hd : Disjoint T S) : S \ flip T X = S \ X := by
  ext x
  by_cases h : x ∈ S
  · have ht : x ∉ T := fun hx => disjoint_left.mp hd hx h
    simp [flip, h, ht]
  · simp [h]

lemma flip_count (D : Finset (Finset V))
    (hclosed : ∀ X ∈ D, flip T X ∈ D) (P : Finset V → Prop) [DecidablePred P]
    (he : ∀ X, P X → ¬ P (flip T X)) :
    2 * (D.filter P).card + (D.filter fun X => ¬ P X ∧ ¬ P (flip T X)).card = D.card := by
  have hp : (D.filter P).card = (D.filter fun X => ¬ P X ∧ P (flip T X)).card := by
    refine card_bij' (fun X _ => flip T X) (fun X _ => flip T X) ?_ ?_
      (fun _ _ => flip_flip) (fun _ _ => flip_flip)
    · intro X hX
      obtain ⟨hx, h⟩ := mem_filter.mp hX
      exact mem_filter.mpr ⟨hclosed X hx, he X h, by simpa only [flip_flip] using h⟩
    · intro X hX
      obtain ⟨hx, _, h⟩ := mem_filter.mp hX
      exact mem_filter.mpr ⟨hclosed X hx, h⟩
  have h₁ := card_filter_add_card_filter_not (s := D) P
  have h₂ := card_filter_add_card_filter_not (s := D.filter fun X => ¬ P X)
    (fun X => P (flip T X))
  simp only [filter_filter] at h₂
  omega

end Retain.Pure

namespace Retain.Pure

open Finset
variable {V ι : Type} [DecidableEq V] [DecidableEq ι]
  {H : Finset (Finset V)} {W : Finset V} {B : ι → Finset V}

variable [Fintype ι]

def good (H : Finset (Finset V)) (B : ι → Finset V) (W : Finset V) (I : Finset ι) :=
  W.powerset.filter fun X => ∀ i ∈ I, Pack H (X ∩ B i) 1

def blank (H : Finset (Finset V)) (B : ι → Finset V) (W : Finset V) (I : Finset ι)
    (j : ι) :=
  (good H B W (I.erase j)).filter fun X =>
    ¬ Pack H (X ∩ B j) 1 ∧ ¬ Pack H (B j \ X) 1

lemma flip_closed (hB : ∀ i, B i ⊆ W) (hsep : Pairwise fun i j => Disjoint (B i) (B j))
    {I : Finset ι} {j : ι} (hj : j ∉ I) :
    ∀ X ∈ good H B W I, flip (B j) X ∈ good H B W I := by
  intro X hx
  obtain ⟨hs,h⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset
    (sdiff_subset.trans (mem_powerset.mp hs)) (sdiff_subset.trans (hB j))),?_⟩
  intro i hi
  rw [flip_off (hsep (show j ≠ i from fun e => hj (e ▸ hi)))]
  exact h i hi

lemma separate_count (hB : ∀ i, B i ⊆ W) (hsep : Pairwise fun i j => Disjoint (B i) (B j))
    (hex : ∀ i X, Pack H (X ∩ B i) 1 → ¬ Pack H (B i \ X) 1)
    (I : Finset ι) {j : ι} (hj : j ∈ I) :
    2*(good H B W I).card + (blank H B W I j).card =
      (good H B W (I.erase j)).card := by
  have h := flip_count (good H B W (I.erase j))
    (flip_closed hB hsep (notMem_erase j I)) (fun X => Pack H (X ∩ B j) 1)
    (by intro X hx; rw [flip_on]; exact hex j X hx)
  have eq : ((good H B W (I.erase j)).filter fun X => Pack H (X ∩ B j) 1) =
      good H B W I := by
    ext X
    simp only [good,mem_filter]
    constructor
    · rintro ⟨⟨hx,h⟩,hy⟩
      refine ⟨hx,?_⟩
      intro i hi
      by_cases he : i = j
      · subst i; exact hy
      · exact h i (mem_erase.mpr ⟨he,hi⟩)
    · rintro ⟨hx,h⟩
      exact ⟨⟨hx,fun i hi => h i (mem_of_mem_erase hi)⟩,h j hj⟩
  simp only [eq,flip_on] at h
  exact h

lemma blank_step (hB : ∀ i, B i ⊆ W) (hsep : Pairwise fun i j => Disjoint (B i) (B j))
    (hex : ∀ i X, Pack H (X ∩ B i) 1 → ¬ Pack H (B i \ X) 1)
    {I : Finset ι} {j : ι} (hj : j ∉ I) (i : ι) (hi : i ∈ I) :
    2*(blank H B W (insert j I) i).card ≤ (blank H B W I i).card := by
  have hji : j ≠ i := fun e => hj (e ▸ hi)
  have hclosed : ∀ X ∈ blank H B W I i, flip (B j) X ∈ blank H B W I i := by
    intro X hx
    obtain ⟨hx,h1,h2⟩ := mem_filter.mp hx
    have hj' : j ∉ I.erase i := fun h => hj (mem_of_mem_erase h)
    refine mem_filter.mpr ⟨flip_closed hB hsep hj' X hx,?_⟩
    rw [flip_off (hsep hji),flip_sdiff (hsep hji)]
    exact ⟨h1,h2⟩
  have h := flip_count (blank H B W I i)
    hclosed (fun X => Pack H (X ∩ B j) 1)
    (by intro X hx; rw [flip_on]; exact hex j X hx)
  refine le_trans (Nat.mul_le_mul_left 2 (card_le_card ?_)) (Nat.le.intro h)
  intro X hx
  obtain ⟨hx,hb⟩ := mem_filter.mp hx
  obtain ⟨hw,hh⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hw,?_⟩,hb⟩,
    hh j (mem_erase.mpr ⟨hji,mem_insert_self _ _⟩)⟩
  intro a ha
  obtain ⟨hai,ha⟩ := mem_erase.mp ha
  exact hh a (mem_erase.mpr ⟨hai,mem_insert_of_mem ha⟩)

lemma weight_bound (hB : ∀ i, B i ⊆ W) (hsep : Pairwise fun i j => Disjoint (B i) (B j))
    (hex : ∀ i X, Pack H (X ∩ B i) 1 → ¬ Pack H (B i \ X) 1)
    (I : Finset ι) :
    2^I.card * (2*(good H B W I).card + ∑ i ∈ I, (blank H B W I i).card) ≤
      2 * 2^W.card := by
  induction I using Finset.induction_on with
  | empty => simp [good,card_powerset]
  | @insert j I hj ih =>
    have h1 := separate_count hB hsep hex (insert j I) (mem_insert_self j I)
    rw [erase_insert hj] at h1
    have h2 := sum_le_sum (s := I) (blank_step hB hsep hex hj)
    rw [← Finset.mul_sum] at h2
    rw [card_insert_of_notMem hj,pow_succ,Nat.mul_assoc,Finset.sum_insert hj]
    refine le_trans (Nat.mul_le_mul_left _ ?_) ih
    omega

def avoidsOne (H : Finset (Finset V)) (B : ι → Finset V) (W : Finset V) (i : ι) :=
  W.powerset.filter fun X => ∃ Y ∈ X.powerset,
    (∀ j ∈ univ.erase i, Pack H (Y ∩ B j) 1) ∧ Pack H (X \ Y) 1

lemma mem_avoids {X : Finset V} {i : ι} :
    X ∈ avoidsOne H B W i ↔ X ∈ W.powerset ∧ ∃ Y ∈ X.powerset,
      (∀ j ∈ univ.erase i, Pack H (Y ∩ B j) 1) ∧ Pack H (X \ Y) 1 :=
  mem_filter

lemma has_top (hne : ∀ a ∈ H, a.Nonempty) (hsep : Pairwise fun i j => Disjoint (B i) (B j))
    {i : ι} {X : Finset V} (hx : X ∈ avoidsOne H B W i) :
    Pack H X (Fintype.card ι) := by
  obtain ⟨_,Y,hy,ha,hb⟩ := mem_filter.mp hx
  have he := pack_all (I := univ.erase i) (X := Y) hne hsep ha
  have hp := join_pack hne he hb disjoint_sdiff_self_right
  rw [card_erase_add_one (mem_univ _),card_univ] at hp
  exact grow hp (union_subset (mem_powerset.mp hy) sdiff_subset)

lemma all_good (hsep : Pairwise fun i j => Disjoint (B i) (B j)) (i : ι) :
    good H B W univ ⊆ avoidsOne H B W i := by
  intro X hx
  obtain ⟨hs,h⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hs,X \ B i,mem_powerset.mpr sdiff_subset,?_,?_⟩
  · intro j hj
    apply grow (h j (mem_univ _))
    intro a ha
    obtain ⟨hx,hj'⟩ := mem_inter.mp ha
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨hx,disjoint_left.mp
      (hsep (mem_erase.mp hj).1) hj'⟩,hj'⟩
  · apply grow (h i (mem_univ _))
    intro a ha
    obtain ⟨hx,hi⟩ := mem_inter.mp ha
    exact mem_sdiff.mpr ⟨hx,fun hm => (mem_sdiff.mp hm).2 hi⟩


lemma outside_pair (hne : ∀ a ∈ H, a.Nonempty)
    (hsep : Pairwise fun i j => Disjoint (B i) (B j)) (hB : ∀ i, B i ⊆ W)
    (hwin : ∀ i, Pack H (B i) 1) (hp : ¬ Pack H W (Fintype.card ι + 1)) (i : ι)
    (F : Finset (Finset V)) (hF : good H B W univ ⊆ F)
    (hsub : F ⊆ good H B W (univ.erase i))
    (ht : ∀ X ∈ F, Pack H X (Fintype.card ι)) :
    (F \ good H B W univ).card + (avoidsOne H B W i \ good H B W univ).card ≤ (blank H B W univ i).card := by
  let A (X : Finset V) := ∀ j ∈ univ.erase i, Pack H (X ∩ B j) 1
  let P (X : Finset V) := Pack H X 1
  have hA : ∀ ⦃X Y⦄, X ⊆ Y → A X → A Y := by
    intro X Y hs hx j hj
    exact grow (hx j hj) (inter_subset_inter hs (Subset.refl _))
  have h1 : (avoidsOne H B W i).card ≤ cnt W (fun X => A X ∧ P (W \ X)) :=
    cube W A P hA (fun _ _ h hp' => grow hp' h)
  have h2 : F.card ≤ cnt W (fun X => A X ∧ ¬P (W \ X)) := by
    apply card_le_card
    intro X hx
    have htop := ht X hx
    obtain ⟨hw,ha⟩ := mem_filter.mp (hsub hx)
    refine mem_filter.mpr ⟨hw,ha,?_⟩
    intro h
    exact hp (grow (join_pack hne htop h disjoint_sdiff_self_right)
      (union_subset (mem_powerset.mp hw) sdiff_subset))
  have hc : (avoidsOne H B W i).card + F.card ≤
      (good H B W (univ.erase i)).card :=
    (Nat.add_le_add h1 h2).trans_eq (cnt_split W A (fun X => P (W \ X)))
  have hs := separate_count hB hsep (exclusive hne hsep hB hwin hp) univ (mem_univ i)
  have hd := card_sdiff_add_card_eq_card (all_good (H := H) (W := W) hsep i)
  have hd' := card_sdiff_add_card_eq_card hF
  omega


lemma row_cover (S T : Finset (Finset V)) (R : ι → Finset (Finset V))
    (F : ι → Finset (Finset V)) (hf : ∀ i, S ∩ R i ⊆ F i) :
    S.card ≤ T.card + (∑ i, (F i \ T).card) + (S \ univ.biUnion R).card := by
  have hsub : S ⊆ T ∪ univ.biUnion (fun i => F i \ T) ∪ (S \ univ.biUnion R) := by
    intro X hx
    by_cases ht : X ∈ T
    · exact mem_union_left _ (mem_union_left _ ht)
    by_cases hr : X ∈ univ.biUnion R
    · obtain ⟨i,hi,hh⟩ := mem_biUnion.mp hr
      exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨i,hi,mem_sdiff.mpr ⟨hf i (mem_inter.mpr ⟨hx,hh⟩),ht⟩⟩))
    exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hr⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _)) _))

lemma top_charge (hne : ∀ a ∈ H, a.Nonempty)
    (hsep : Pairwise fun i j => Disjoint (B i) (B j)) (hB : ∀ i, B i ⊆ W)
    (hwin : ∀ i, Pack H (B i) 1) (hp : ¬ Pack H W (Fintype.card ι + 1)) :
    let A := W.powerset.filter fun X => Pack H X (Fintype.card ι)
    let Z := A \ univ.biUnion (avoidsOne H B W)
    let J := A \ univ.biUnion (fun i : ι => good H B W (univ.erase i))
    2*A.card ≤ 2*(good H B W univ).card + (∑ i, (blank H B W univ i).card) +
      Z.card + J.card := by
  intro A Z J
  let T := good H B W univ
  let D (i : ι) := good H B W (univ.erase i)
  let F (i : ι) := A ∩ D i
  let C := avoidsOne H B W
  have hT : ∀ i, T ⊆ F i := by
    intro i X hx
    obtain ⟨hw,h⟩ := mem_filter.mp hx
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hw,has_top hne hsep (all_good hsep i hx)⟩,
      mem_filter.mpr ⟨hw,fun j hj => h j (mem_of_mem_erase hj)⟩⟩
  have hC := row_cover A T C C (fun _ => inter_subset_right)
  have hF := row_cover A T D F (fun _ => Subset.refl _)
  have hq : ∑ i, ((F i \ T).card + (C i \ T).card) ≤
      ∑ i, (blank H B W univ i).card :=
    sum_le_sum fun i _ => outside_pair hne hsep hB hwin hp i (F i) (hT i)
      inter_subset_right (fun _ h => (mem_filter.mp (mem_inter.mp h).1).2)
  rw [Finset.sum_add_distrib] at hq
  change 2*A.card ≤ 2*T.card + (∑ i, (blank H B W univ i).card) +
    (A \ univ.biUnion C).card + (A \ univ.biUnion D).card
  omega

lemma outside_count (hne : ∀ a ∈ H, a.Nonempty)
    (hsep : Pairwise fun i j => Disjoint (B i) (B j)) (hB : ∀ i, B i ⊆ W)
    (hwin : ∀ i, Pack H (B i) 1) (hp : ¬ Pack H W (Fintype.card ι + 1)) (i : ι) :
    2*(avoidsOne H B W i \ good H B W univ).card ≤ (blank H B W univ i).card := by
  rw [two_mul]
  refine outside_pair hne hsep hB hwin hp i _ (all_good hsep i) ?_
    (fun _ h => has_top hne hsep h)
  intro X hx
  obtain ⟨hw,Y,hy,ha,_⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hw,fun j hj => grow (ha j hj)
    (inter_subset_inter (mem_powerset.mp hy) (Subset.refl _))⟩

lemma count (hne : ∀ a ∈ H, a.Nonempty)
    (hsep : Pairwise fun i j => Disjoint (B i) (B j)) (hB : ∀ i, B i ⊆ W)
    (hwin : ∀ i, Pack H (B i) 1) (hp : ¬ Pack H W (Fintype.card ι + 1))
    (S : Finset (Finset V)) (hs : ∀ X ∈ S, ∃ i, X ∈ avoidsOne H B W i) :
    2^Fintype.card ι * S.card ≤ 2^W.card := by
  let T := good H B W univ
  let R (i : ι) := avoidsOne H B W i \ T
  have hsub : S ⊆ T ∪ univ.biUnion R := by
    intro X hx
    obtain ⟨i,hi⟩ := hs X hx
    by_cases ht : X ∈ T
    · exact mem_union_left _ ht
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr ⟨hi,ht⟩⟩)
  have hn : S.card ≤ T.card + ∑ i, (R i).card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
  have hq : ∑ i, 2*(R i).card ≤ ∑ i, (blank H B W univ i).card :=
    sum_le_sum (fun i _ => outside_count hne hsep hB hwin hp i)
  rw [← Finset.mul_sum] at hq
  have hw := weight_bound hB hsep (exclusive hne hsep hB hwin hp) univ
  rw [card_univ] at hw
  apply le_of_mul_le_mul_left _ (show 0 < 2 by decide)
  rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ Fintype.card ι),Nat.mul_assoc]
  refine le_trans (Nat.mul_le_mul_left _ ?_) hw
  exact (Nat.mul_le_mul_left 2 hn).trans (by rw [Nat.mul_add]; exact Nat.add_le_add_left hq _)

end Retain.Pure

open Finset Retain Retain.Pure in
lemma Retain.Pure.bound_of_blocks {V : Type} [DecidableEq V] (p : ℕ)
    (H : Finset (Finset V)) (W : Finset V)
    (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1))
    (hb :
    ∃ B : Fin p → Finset V, (Pairwise fun i j => Disjoint (B i) (B j)) ∧
      (∀ i, B i ⊆ W) ∧ (∀ v ∈ W, ∃ i, v ∈ B i) ∧ (∀ i, Pack H (B i) 1) ∧
      let A := W.powerset.filter fun X => Pack H X p
      let Z := A \ univ.biUnion (avoidsOne H B W)
      let J := A \ univ.biUnion (fun i : Fin p => good H B W (univ.erase i))
      2^p * (2*(good H B W univ).card + (∑ i, (blank H B W univ i).card) +
        Z.card + J.card) ≤ 2*2^W.card ) :
    2^p * total H W p ≤ 2^W.card := by
  obtain ⟨B,hsep,hB,_,hwin,hb⟩ := hb
  have hq := top_charge hne hsep hB hwin
    (show ¬ Pack H W (Fintype.card (Fin p) + 1) by simpa using hp)
  rw [Fintype.card_fin] at hq
  apply le_of_mul_le_mul_left _ (show 0 < 2 by decide)
  rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ p),Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ hq).trans hb

open Finset Retain in
theorem matching_retention_one_mixed {V : Type} [DecidableEq V] (p : ℕ)
    (H : Finset (Finset V)) (W : Finset V) (B : Fin p → Finset V)
    (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1))
    (hsep : Pairwise fun i j => Disjoint (B i) (B j)) (hB : ∀ i, B i ⊆ W)
    (hwin : ∀ i, Pack H (B i) 1) :
    2^p * (W.powerset.filter (fun X => ∃ M ∈ H.powerset, M.card = p ∧
      (∀ a ∈ M, a ⊆ X) ∧ (∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b) ∧
      ∃ e ∈ M, ∀ a ∈ M.erase e, ∃ i, a ⊆ B i)).card ≤ 2^W.card := by
  have hp' : ¬ Pack H W (Fintype.card (Fin p) + 1) := by simpa using hp
  have bound := Pure.count hne hsep hB hwin hp'
  rw [Fintype.card_fin] at bound
  apply bound
  intro X hx
  obtain ⟨hw,M,hm,hc,hx,hd,e,he,ha⟩ := mem_filter.mp hx
  have hcard : Fintype.card (Fin p) ≤ M.card := by rw [Fintype.card_fin,hc]
  obtain ⟨i,Y,hy,h1,h2⟩ := Pure.split_mixed hne hsep hB hwin hp' (mem_powerset.mp hw)
    hcard (fun a h => ⟨mem_powerset.mp hm h,hx a h⟩) hd he ha
  exact ⟨i,Pure.mem_avoids.mpr ⟨hw,Y,mem_powerset.mpr hy,h1,h2⟩⟩
