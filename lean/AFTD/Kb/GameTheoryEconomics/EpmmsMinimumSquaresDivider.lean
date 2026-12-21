import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.PairwiseMaximinShare
import AFTD.Kb.Tcs.G

/-!
# epmms_minimum_squares_divider

Topic: fair_division   Node: 7959ae3f7137

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515, Section 6. Compare arXiv:2612.28336, Sections 2–4.

From a partition, freeze any chosen slots and put a common utility lower bound on all unfrozen slots already satisfying it. One can repartition the unfrozen slots preserving that bound and making every unfrozen part pairwise maximin satisfactory toward all other unfrozen parts.
-/

set_option maxHeartbeats 2000000
open Finset E3130
namespace E3130
variable {m n : ℕ}

lemma worth_add (v : Fin m → ℝ) {A B : Goods m} (h : Disjoint A B) :
    worth v (A ∪ B) = worth v A + worth v B := sum_union h

lemma worth_diff (v : Fin m → ℝ) {A B : Goods m} (h : A ⊆ B) :
    worth v (B \ A) + worth v A = worth v B := sum_sdiff h

lemma worth_mon (v : Fin m → ℝ) (hv : ∀ j, 0 ≤ v j) {A B : Goods m} (h : A ⊆ B) :
    worth v A ≤ worth v B := sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hv i)

lemma own (v : Fin m → ℝ) (hv : ∀ j, 0 ≤ v j) (A : Goods m) : ok v A A := by
  unfold ok pairwise_maximin_share
  rw [union_idempotent]
  haveI : Nonempty {T : Goods m // T ⊆ A} := ⟨⟨∅,empty_subset _⟩⟩
  exact ciSup_le fun t => (min_le_left _ _).trans (worth_mon v hv t.property)

lemma break_ok {v : Fin m → ℝ} {A B : Goods m} (h : ¬ ok v A B) :
    ∃ Y ⊆ A ∪ B, worth v A < worth v Y ∧ worth v A < worth v ((A ∪ B) \ Y) := by
  by_contra! g
  apply h
  unfold ok pairwise_maximin_share
  haveI : Nonempty {T : Goods m // T ⊆ A ∪ B} := ⟨⟨∅,empty_subset _⟩⟩
  apply ciSup_le
  intro T
  by_cases hi : worth v A < worth v T.val
  · exact (min_le_right _ _).trans (g _ T.property hi)
  · exact (min_le_left _ _).trans (le_of_not_gt hi)

def swapParts (x : Fin n → Goods m) (a b : Fin n) (Y Z : Goods m) (j : Fin n) :=
  if j = a then Y else if j = b then Z else x j

lemma swap_part {x : Fin n → Goods m} (hx : part x) {a b} (ne : a ≠ b)
    {Y Z : Goods m} (h : Y ∪ Z = x a ∪ x b) (d : Disjoint Y Z) :
    part (swapParts x a b Y Z) := by
  have cert (i) (ia : i ≠ a) (ib : i ≠ b) : Disjoint Y (x i) ∧ Disjoint Z (x i) := by
    rw [← disjoint_union_left,h,disjoint_union_left]
    exact ⟨hx.1 a i ia.symm,hx.1 b i ib.symm⟩
  constructor
  · intro i j ij
    by_cases ia : i=a
    · subst i
      by_cases jb : j=b
      · subst j; simpa [swapParts,ne.symm] using d
      simpa [swapParts,ij.symm,jb] using (cert j ij.symm jb).1
    by_cases ib : i=b
    · subst i
      by_cases ja : j=a
      · subst j; simpa [swapParts,ne.symm] using d.symm
      simpa [swapParts,ia,ja,ij.symm] using (cert j ja ij.symm).2
    have w := cert i ia ib
    by_cases ja : j=a
    · subst j; simpa [swapParts,ia,ib] using w.1.symm
    by_cases jb : j=b
    · subst j; simpa [swapParts,ia,ib,ne.symm] using w.2.symm
    simpa [swapParts,ia,ib,ja,jb] using hx.1 i j ij
  · apply eq_univ_of_forall
    intro g
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (show g ∈ univ.biUnion x by rw [hx.2];simp)
    by_cases sub : g ∈ x a ∪ x b
    · rw [← h] at sub
      rcases mem_union.mp sub with hy|hz
      · exact mem_biUnion.mpr ⟨a,mem_univ _,by simpa [swapParts] using hy⟩
      · exact mem_biUnion.mpr ⟨b,mem_univ _,by simpa [swapParts,ne.symm] using hz⟩
    have ia : i ≠ a := by rintro rfl; exact sub (mem_union_left _ hi)
    have ib : i ≠ b := by rintro rfl; exact sub (mem_union_right _ hi)
    exact mem_biUnion.mpr ⟨i,mem_univ _,by simpa [swapParts,ia,ib] using hi⟩

lemma decrease (p q Y Z : ℝ) (h : p+q = Y+Z) (e : p < Y) (f : p < Z) :
    Y^2 + Z^2 < p^2 + q^2 := by
  have ht : q = Y + Z - p := by linarith
  rw [ht]
  nlinarith [mul_pos (sub_pos.mpr e) (sub_pos.mpr f)]

end E3130

theorem epmms_minimum_squares_divider {m n : ℕ} (v : Fin m → ℝ) (hv : ∀ j, 0 ≤ v j)
    (x : Fin n → Goods m) (hx : part x) (F : Finset (Fin n)) (t : ℝ)
    (ht : ∀ j, j ∉ F → t ≤ worth v (x j)) :
    ∃ y : Fin n → Goods m, part y ∧ (∀ j ∈ F, y j = x j) ∧
      (∀ j, j ∉ F → t ≤ worth v (y j)) ∧
      ∀ a, a ∉ F → ∀ b, b ∉ F → ok v (y a) (y b) := by
  classical
  let P := univ.filter fun y : Fin n → Goods m =>
    part y ∧ (∀ j ∈ F, y j = x j) ∧ (∀ j, j ∉ F → t ≤ worth v (y j))
  let cost := fun z : Fin n → Goods m => ∑ i, (worth v (z i))^2
  have init : x ∈ P := mem_filter.mpr ⟨mem_univ _,hx,fun _ _ => rfl,ht⟩
  obtain ⟨y,yp,least⟩ := exists_min_image P cost ⟨x,init⟩
  obtain ⟨hy,fy,ty⟩ := (mem_filter.mp yp).2
  refine ⟨y,hy,fy,ty,?_⟩
  intro a af b bf
  by_cases e : a=b
  · subst b; exact own v hv _
  by_contra bad
  obtain ⟨Y,sub,g,h⟩ := break_ok bad
  let Z := (y a ∪ y b) \ Y
  let z := swapParts y a b Y Z
  have eg : Y ∪ Z = y a ∪ y b := by rw [union_comm];exact sdiff_union_of_subset sub
  have eq (i) (ia : i ≠ a) (ib : i ≠ b) : z i = y i := by simp [z,swapParts,ia,ib]
  have za : z a = Y := by simp [z,swapParts]
  have zb : z b = Z := by simp [z,swapParts,(Ne.symm e)]
  have zp : z ∈ P := by
    refine mem_filter.mpr ⟨mem_univ _,swap_part hy e eg disjoint_sdiff,?_,?_⟩
    · intro j jf
      rw [eq j (by rintro rfl; contradiction) (by rintro rfl; contradiction)]
      exact fy _ jf
    intro j jf
    by_cases ja : j=a
    · rw [ja,za]; exact (ty a af).trans g.le
    by_cases jb : j=b
    · rw [jb,zb]; exact (ty a af).trans h.le
    rw [eq j ja jb]; exact ty j jf
  have tot : worth v (y a) + worth v (y b) = worth v Y + worth v Z := by
    rw [← worth_add v (hy.1 a b e),← eg,worth_add v disjoint_sdiff]
  have dec := decrease _ _ _ _ tot g h
  have mn := least z zp
  unfold cost at mn
  let W := (univ.erase a).erase b
  have left : (∑ i ∈ W, (worth v (z i))^2) = ∑ i ∈ W, (worth v (y i))^2 := by
    apply sum_congr rfl
    intro i hi
    rw [eq i (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1]
  have bmem : b ∈ univ.erase a := mem_erase.mpr ⟨(Ne.symm e),mem_univ _⟩
  rw [← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ _ bmem,
    ← add_sum_erase univ (fun i => (worth v (z i))^2) (mem_univ a),
    ← add_sum_erase _ (fun i => (worth v (z i))^2) bmem,za,zb,left] at mn
  linarith
