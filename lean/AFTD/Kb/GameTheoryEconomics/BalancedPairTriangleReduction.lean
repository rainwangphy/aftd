import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedPairSpareLimit

/-!
# balanced_pair_triangle_reduction

Topic: fair_division   Node: f67ef81ac7fb

Provenance: helper lemma. IN-3256, OP-3985, Balanced Fair Division, arXiv:2612.29275 §7, Appendix B. Reduction for balanced_pair_single_bad. The earlier optimal triple proof and experiments 88543 and 88558 use floors of triangles.

For positive n and n symmetric real pair scores on 3n items there exist smaller or equal symmetric scores such that every edge between distinct items belongs to a triangle where both other edges score at least as high for that observer. On every triangle and for each observer the minimum score is unchanged. Every placement with one pair safe for all spares and at most one unsafe spare per pair for the reduced scores also has these properties for the original scores. A spare at a pair is unsafe if some observer strictly prefers every edge of that triangle to its own assigned pair.
-/

open Finset Limit3145

theorem balanced_pair_triangle_reduction (n : ℕ) (hn : 0 < n)
    (v : Fin n → X n → X n → ℝ) (sym : ∀ i x y, v i x y = v i y x) :
    ∃ w : Fin n → X n → X n → ℝ,
      (∀ i x y, w i x y = w i y x) ∧ (∀ i x y, w i x y ≤ v i x y) ∧
      (∀ i x y, x ≠ y → ∃ z, z ≠ x ∧ z ≠ y ∧ w i x y ≤ w i x z ∧ w i x y ≤ w i y z) ∧
      (∀ i (p : Equiv.Perm (X n)) j d, triangle (w i) p j d = triangle (v i) p j d) ∧
      ∀ p : Equiv.Perm (X n),
        ((∃ j, ∀ d i, triangle (w i) p j d ≤ pair (w i) p i) ∧
          ∀ j d e, (∃ i, pair (w i) p i < triangle (w i) p j d) →
            (∃ i, pair (w i) p i < triangle (w i) p j e) → d = e) →
        ((∃ j, ∀ d i, triangle (v i) p j d ≤ pair (v i) p i) ∧
          ∀ j d e, (∃ i, pair (v i) p i < triangle (v i) p j d) →
            (∃ i, pair (v i) p i < triangle (v i) p j e) → d = e) := by
  classical
  let r := fun (i : Fin n) (x y z : X n) => min (v i x y) (min (v i x z) (v i y z))
  have pick (i : Fin n) (x y : X n) :
      ∃ z, z ≠ x ∧ z ≠ y ∧ ∀ u, u ≠ x → u ≠ y → r i x y u ≤ r i x y z := by
    have low : ({x,y} : Finset (X n)).card < (univ : Finset (X n)).card := by
      have sz : (univ : Finset (X n)).card = n + (n+n) := by
        simp [X,Fintype.card_sum]
      have small : ({x,y} : Finset (X n)).card ≤ 2 := by
        simpa using card_insert_le x ({y} : Finset (X n))
      omega
    obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card low
    simp at ha
    obtain ⟨z,hz,mx⟩ := exists_max_image (univ.filter fun z => z ≠ x ∧ z ≠ y) (r i x y)
      ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
    exact ⟨z,(mem_filter.mp hz).2.1,(mem_filter.mp hz).2.2,
      fun u ux uy => mx u (mem_filter.mpr ⟨mem_univ _,ux,uy⟩)⟩
  choose z hz using pick
  let w := fun i x y => r i x y (z i x y)
  have lo (i x y) : w i x y ≤ v i x y := min_le_left _ _
  have rev (i x y) : w i x y ≤ w i y x := by
    have le := (hz i y x).2.2 (z i x y) (hz i x y).2.1 (hz i x y).1
    unfold w r
    unfold r at le
    rw [sym i x y,min_comm (v i x (z i x y)) (v i y (z i x y))]
    exact le
  have keep (i x y u) (xy : x ≠ y) (xu : x ≠ u) (yu : y ≠ u) :
      min (w i x y) (min (w i x u) (w i y u)) = r i x y u := by
    apply le_antisymm (min_le_min (lo i x y) (min_le_min (lo i x u) (lo i y u)))
    refine le_min ((hz i x y).2.2 _ xu.symm yu.symm) (le_min ?_ ?_)
    · apply le_trans _ ((hz i x u).2.2 y xy.symm yu)
      unfold r
      rw [sym i u y]
      exact le_of_eq (by ac_rfl)
    · apply le_trans _ ((hz i y u).2.2 x xy xu)
      unfold r
      rw [sym i y x,sym i u x]
      exact le_of_eq (by ac_rfl)
  have eq (i) (p : Equiv.Perm (X n)) (j d) :
      triangle (w i) p j d = triangle (v i) p j d := by
    exact keep i (p (first j)) (p (second j)) (p (spare d))
      (by simp [first,second]) (by simp [first,spare]) (by simp [second,spare])
  have base (i) (p : Equiv.Perm (X n)) : pair (w i) p i ≤ pair (v i) p i := lo _ _ _
  refine ⟨w,fun i x y => le_antisymm (rev i x y) (rev i y x),lo,?_,eq,?_⟩
  · intro i x y xy
    obtain ⟨zx,zy,_⟩ := hz i x y
    refine ⟨z i x y,zx,zy,?_⟩
    have s := (le_min_iff.mp (keep i x y _ xy zx.symm zy.symm).ge).2
    exact le_min_iff.mp s
  · rintro p ⟨⟨j,safe⟩,good⟩
    refine ⟨⟨j,fun d i => ?_⟩,?_⟩
    · rw [← eq i p j d]
      exact (safe d i).trans (base i p)
    rintro a d e ⟨i,hi⟩ ⟨l,hl⟩
    rw [← eq i p a d] at hi
    rw [← eq l p a e] at hl
    exact good a d e ⟨i,lt_of_le_of_lt (base i p) hi⟩ ⟨l,lt_of_le_of_lt (base l p) hl⟩
