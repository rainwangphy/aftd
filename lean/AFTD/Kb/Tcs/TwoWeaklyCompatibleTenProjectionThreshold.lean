import AFTD.Prelude
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTenUniformDeletionObstruction
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTenEdgeBound
import AFTD.Kb.Tcs.SplitSidesPeripheralCard
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.SplitSidesProjectionLossAndSquares
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTenDoubleDeletionObstruction
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTenRegularProjections
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTenCompatibilityCertificate

/-!
# two_weakly_compatible_ten_projection_threshold

Topic: combinatorics   Node: 69eb7d03a838

Provenance: original. Related work: OP-3554. The forbidden configuration is from arXiv:2612.01710 §2. Uses the puncture method of Appendix A and the AFTD technique note 2026-12-13-op-2807-3 on sharp cardinalities. Experiments 79689, 79825, 79828, 79897 and 79899. Strengthens two_weakly_compatible_ten_double_deletion_obstruction by lowering its largest one-label projection from 80 to 79 and proving the matching 103 upper bound with that projection cap. This rules out one entire branch in searching for the unrestricted maximum.

Both the following assertions hold. Count the empty split throughout. For every family S of subsets of Fin 10, assume all members omit 0, split_sides_two_weakly_compatible S, and that for every subset B of size zero, one or two (including the empty set) either B or its complement is in S. If S has size at least 104, some label x has, for every r different from x, at least 80 distinct images of its members after complementing exactly the members that contain r and erasing x. There also exists a family of size 103 satisfying the same normalization, compatibility and small-split assumptions. In this family the analogous image has size exactly 79 for every choice of x and surviving root r. For all x < y and r distinct from both, after orienting away from r and erasing x and then y, the number of distinct images is at most 59.
-/

namespace SplitGrid
open Finset SplitPuncture
variable {S : Fam} {B : Set10}

def both (S : Fam) := S ∪ S.image (fun A => Aᶜ)
lemma mem_both : B ∈ both S ↔ B ∈ S ∨ Bᶜ ∈ S := by
  rw [both,mem_union,mem_image]
  constructor
  · rintro (b|⟨A,m,rfl⟩)
    · exact Or.inl b
    · exact Or.inr (by rwa [compl_compl])
  exact Or.imp_right (fun m => ⟨_,m,compl_compl _⟩)

lemma both_good (h : split_sides_two_weakly_compatible S) : Good (both S) := by
  refine ⟨fun A => by rw [mem_both,mem_both,compl_compl,or_comm],?_⟩
  rintro ⟨x,y,Q,u,v,w,e,t⟩
  apply h
  refine ⟨x,y,Q,u,v,w,e,?_⟩
  intro i hi
  obtain ⟨A,m,a,b⟩ := t i hi
  rcases mem_both.mp m with g|g
  · exact ⟨A,g,a,b⟩
  refine ⟨Aᶜ,g,by simpa only [mem_compl,not_iff_not] using a,?_⟩
  exact fun j hj => by simpa only [mem_compl,not_iff_not] using b j hj

lemma both_size (h : ∀ A ∈ S, (0 : Fin 10) ∉ A) (sz : S.card = 104) :
    (both S).card = 208 := by
  have d : Disjoint S (S.image fun A => Aᶜ) := by
    refine disjoint_left.mpr ?_
    intro A a m
    obtain ⟨B,b,rfl⟩ := mem_image.mp m
    exact h _ a (mem_compl.mpr (h _ b))
  rw [both,card_union_of_disjoint d,card_image_of_injective _ compl_injective,sz]

def proj (x r : Fin 10) (B : Set10) := (if r ∈ B then Bᶜ else B).erase x

lemma double_del (S : Fam) (x r : Fin 10) :
    (del (both S) x).card ≤ 2 * (S.image (proj x r)).card := by
  let T := S.image (proj x r)
  let f := fun C : Set10 => univ.erase x \ C
  have alt (A : Set10) : f (A.erase x) = (Aᶜ).erase x := by
    ext k
    by_cases kx : k = x <;> simp [f,kx]
  have sub : del (both S) x ⊆ T ∪ T.image f := by
    intro B m
    obtain ⟨A,a,rfl⟩ := mem_image.mp m
    rcases mem_both.mp a with z|z
    · have t : proj x r A ∈ T := mem_image_of_mem _ z
      by_cases b : r ∈ A
      · simp only [proj,if_pos b] at t
        exact mem_union.mpr (Or.inr (mem_image.mpr ⟨_,t,by rw [alt,compl_compl]⟩))
      exact mem_union.mpr (Or.inl (by simpa [proj,b] using t))
    · have t : proj x r Aᶜ ∈ T := mem_image_of_mem _ z
      by_cases b : r ∈ A
      · have j : (Aᶜ).erase x ∈ T := by simpa [proj,b] using t
        exact mem_union.mpr (Or.inr (mem_image.mpr ⟨_,j,by rw [alt,compl_compl]⟩))
      exact mem_union.mpr (Or.inl (by simpa [proj,b] using t))
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add le_rfl card_image_le))

lemma exact_bound (norm : ∀ A ∈ S, (0 : Fin 10) ∉ A)
    (ok : split_sides_two_weakly_compatible S)
    (hp : ∀ B : Set10, B.card ≤ 2 → B ∈ S ∨ Bᶜ ∈ S) (sz : S.card = 104) :
    ∃ x, ∀ r, r ≠ x → 80 ≤ (S.image (proj x r)).card := by
  have s := both_size norm sz
  by_contra! h
  apply no_expensive (both_good ok) (fun A a => mem_both.mpr (hp A a)) s
  intro x
  obtain ⟨r,_,w⟩ := h x
  have t := double_del S x r
  have v := SplitPuncture.partition (both S) x
  omega

lemma restrict_bound (norm : ∀ A ∈ S, (0 : Fin 10) ∉ A)
    (ok : split_sides_two_weakly_compatible S)
    (hp : ∀ B : Set10, B.card ≤ 2 → B ∈ S ∨ Bᶜ ∈ S) (sz : 104 ≤ S.card) :
    ∃ x, ∀ r, r ≠ x → 80 ≤ (S.image (proj x r)).card := by
  let L := S.filter fun B => B.card ≤ 2 ∨ 8 ≤ B.card
  have size : L.card ≤ 104 := by
    have bound := split_sides_peripheral_card 10 (by decide)
    refine (card_le_card ?_).trans (bound.le.trans (by decide))
    intro B m
    obtain ⟨a,b⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨mem_powerset.mpr (fun i hi =>
      mem_erase.mpr ⟨fun e => norm B a (by subst i; exact hi),mem_univ i⟩),b⟩
  obtain ⟨T,lt,ts,n⟩ := exists_subsuperset_card_eq (show L ⊆ S from filter_subset _ _) size sz
  have t : split_sides_two_weakly_compatible T := by
    rintro ⟨x,y,Q,u,v,w,e,f⟩
    apply ok
    refine ⟨x,y,Q,u,v,w,e,?_⟩
    intro i hi
    obtain ⟨A,m,a,b⟩ := f i hi
    exact ⟨A,ts m,a,b⟩
  have full (B : Set10) (c : B.card ≤ 2) : B ∈ T ∨ Bᶜ ∈ T := by
    rcases hp B c with b|b
    · exact Or.inl (lt (mem_filter.mpr ⟨b,Or.inl c⟩))
    have v := card_compl_add_card B
    rw [Fintype.card_fin] at v
    exact Or.inr (lt (mem_filter.mpr ⟨b,Or.inr (by omega)⟩))
  obtain ⟨x,hx⟩ := exact_bound (fun A a => norm A (ts a)) t full n
  exact ⟨x,fun r hr => (hx r hr).trans (card_le_card (image_mono (proj x r) ts))⟩

open SplitRegularTen
set_option maxHeartbeats 3000000 in
lemma small : (∅ : Set10) ∈ fam ∧
    (∀ i : Fin 10, {i} ∈ fam ∨ ({i} : Set10)ᶜ ∈ fam) ∧
    (∀ i j : Fin 10, {i,j} ∈ fam ∨ ({i,j} : Set10)ᶜ ∈ fam) := by decide +kernel

lemma all_small (B : Set10) (h : B.card ≤ 2) : B ∈ fam ∨ Bᶜ ∈ fam := by
  rcases (show B.card = 0 ∨ B.card = 1 ∨ B.card = 2 by omega) with a|a|a
  · rw [card_eq_zero.mp a]
    exact Or.inl small.1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp a
    exact small.2.1 i
  obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp a
  exact small.2.2 i j

end SplitGrid

theorem two_weakly_compatible_ten_projection_threshold :
    (∀ S : Finset (Finset (Fin 10)), (∀ B ∈ S, (0 : Fin 10) ∉ B) →
      split_sides_two_weakly_compatible S →
      (∀ B : Finset (Fin 10), B.card ≤ 2 → B ∈ S ∨ Bᶜ ∈ S) → 104 ≤ S.card →
      ∃ x : Fin 10, ∀ r : Fin 10, r ≠ x →
        80 ≤ (S.image (fun B => (if r ∈ B then Bᶜ else B).erase x)).card) ∧
    (∃ S : Finset (Finset (Fin 10)), S.card = 103 ∧ (∀ B ∈ S, (0 : Fin 10) ∉ B) ∧
      split_sides_two_weakly_compatible S ∧
      (∀ B : Finset (Fin 10), B.card ≤ 2 → B ∈ S ∨ Bᶜ ∈ S) ∧
      (∀ x r : Fin 10, r ≠ x →
        (S.image (fun B => (if r ∈ B then Bᶜ else B).erase x)).card = 79) ∧
      (∀ x y r : Fin 10, x < y → r ≠ x → r ≠ y →
        (S.image (fun B => ((if r ∈ B then Bᶜ else B).erase x).erase y)).card ≤ 59)) := by
  exact ⟨fun _ => SplitGrid.restrict_bound,SplitRegularTen.fam,SplitRegularTen.size,
    SplitRegularTen.normed,SplitRegularTen.works,SplitGrid.all_small,
    SplitRegularTen.all_drops,SplitRegularTen.double_bound⟩
