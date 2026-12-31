import AFTD.Prelude
import AFTD.Kb.Tcs.DyadicCubeHighOdd
import AFTD.Kb.Tcs.DyadicCubeLinkCard
import AFTD.Kb.Tcs.DyadicCubeSymmetricDiff
import AFTD.Kb.Tcs.DyadicCubeShiftDiff

/-!
# long_wagner_three_cube_bound

Topic: combinatorics   Node: c2dd9201c850

Provenance: formalization of a published result. Source: Long and Wagner, arXiv:1810.01225, Conjecture 5.1, upper bound as stated by Žarko Ranđelović, 3-Cube-Free Sets in Cyclic Groups, arXiv:2611.23559, introduction and Proposition 2.

For each positive integer n and each subset A of the cyclic group of order 2^n, if no triple x,y,z has all seven nonempty subsums in A, then 8 times the cardinality of A is at most 5 times 2^n. The generators may repeat and the sums need not be distinct.
-/

open Finset DyadLayer
open scoped Pointwise

theorem long_wagner_three_cube_bound (n : ℕ) (hn : 1 ≤ n)
    (A : Finset (ZMod (2 ^ n)))
    (h : ∀ x y z : ZMod (2 ^ n), x ∈ A → y ∈ A → z ∈ A →
      x + y ∈ A → x + z ∈ A → y + z ∈ A → x + y + z ∉ A) :
    8 * A.card ≤ 5 * 2 ^ n := by
  by_cases hb : 2^n < 3 * (A.filter fun x => x.val % 2 = 1).card
  · exact dyadic_cube_high_odd n hn A h hb
  replace hb := le_of_not_gt hb
  by_contra! size
  let J := A.filter fun u => u + u ∈ A
  let T := J.image fun u => u+u+u
  let S := insert 0 (T ∪ T.image (fun u => -u))
  have diff : ∀ x ∈ S, ∀ y ∈ S, x-y ∉ A := by
    apply dyadic_cube_shift_diff _ A h
    · rwa [ZMod.card]
    · rw [ZMod.card]
      exact dyadic_cube_link_card n hn A h hb
  have hz : (0 : ZMod (2^n)) ∈ S := mem_insert_self _ _
  have hd : Disjoint (S - S) A := by
    refine disjoint_left.mpr ?_
    intro z hdiff
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hdiff
    exact diff x hx y hy
  have dcard := card_le_univ ((S - S) ∪ A)
  rw [card_union_of_disjoint hd, ZMod.card] at dcard
  let E := A.filter fun x => x.val % 2 = 0
  have split := card_split A
  change E.card + _ = A.card at split
  have hs : A.card + 2 * E.card ≤ 2^n + S.card := by
    let P := univ.filter fun x : ZMod (2^n) => x+x ∈ A
    have hp : P.card = 2 * E.card := card_double hn A
    have hi : A ∩ P = J := by ext x; simp [J, P]
    have hu := card_le_univ (A ∪ P)
    rw [ZMod.card] at hu
    have hcount := card_union_add_card_inter A P
    rw [hi, hp] at hcount
    have ht : T ⊆ S := fun _ hx => mem_insert_of_mem (mem_union_left _ hx)
    have hc := card_le_card ht
    have heq : T.card = J.card := card_image_of_injective _ (triple_injective n)
    omega
  have odd : ∃ p ∈ S, p.val % 2 = 1 := by
    by_contra! ev
    have hd' : Disjoint S E := by
      refine disjoint_left.mpr ?_
      intro x hx he
      exact diff x hx 0 hz (by rw [sub_zero]; exact (mem_filter.mp he).1)
    have hsub : S ∪ E ⊆ univ.filter fun x => x.val % 2 = 0 := by
      intro x hx
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_union.mp hx with hs'|he
      · have := ev x hs'
        omega
      · exact (mem_filter.mp he).2
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hd'] at hc
    have := card_even hn
    omega
  obtain ⟨p, hp, ho⟩ := odd
  have hm : -p ∈ S := by
    rcases mem_insert.mp hp with rfl|ht
    · simpa using hz
    apply mem_insert_of_mem
    rcases mem_union.mp ht with ht|hneg
    · exact mem_union_right _ (mem_image_of_mem _ ht)
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hneg
      rw [neg_neg]
      exact mem_union_left _ hx
  have hbig := dyadic_cube_symmetric_diff n S hz p hp hm ho (by omega)
  omega
