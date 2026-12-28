import AFTD.Prelude

/-!
# bipartite_no_lateral_coloring_ten

Topic: graphs   Node: 29775cb47cd6

Provenance: erratum. Corrects: Electronic Journal of Graph Theory and Applications 3 (2015), 191–196, Definition 3.1 and Theorem 5.1, https://www.ejgta.org/index.php/ejgta/article/download/108/pdf_4#page=5 . A1 forces each color to index a zero in its row. A2 forces each column to use every color in the opposite half. These necessary conditions already fail for every column permutation of the matrix or its transpose. The proof on page 195 infers an edge partition into triangles from local triangle coverage. This correction concerns Theorem 5.1 only. The example admits the decomposition in Corollary 5.1.

There is a symmetric ten by ten Boolean matrix A with exactly five true entries in every row and every column and the following obstruction. It is impossible to choose B equal to A or its transpose, a permutation p of the ten columns and a function c from row and column positions to column positions so that both conditions hold. For every true entry B(r,p(i)), the entry B(r,p(c(r,i))) must be false. For every ordered pair i,j of positions in opposite halves (positions 0 through 4 versus 5 through 9), there must be a row r with B(r,p(i)) true and c(r,i) equal to j. Nevertheless A has a tiling into alternating rectangles. Precisely, there are row and column partner functions at every cell, each move is an involution and flips the bit, and moving in either direction preserves the other partner index.
-/

namespace LateralTen

open Finset

def bits : Fin 10 → Fin 10 → Bool :=
  ![![true,true,true,true,false,false,true,false,false,false],
    ![true,true,false,false,true,true,false,true,false,false],
    ![true,false,false,false,false,false,true,true,true,true],
    ![true,false,false,false,false,false,true,true,true,true],
    ![false,true,false,false,false,false,true,true,true,true],
    ![false,true,false,false,false,false,true,true,true,true],
    ![true,false,true,true,true,true,false,false,false,false],
    ![false,true,true,true,true,true,false,false,false,false],
    ![false,false,true,true,true,true,false,false,true,false],
    ![false,false,true,true,true,true,false,false,false,true]]

def row : Fin 10 → Fin 10 → Fin 10 :=
  ![![8,2,4,2,8,8,8,4,2,2],
    ![5,8,8,8,3,3,5,8,3,3],
    ![9,0,7,0,9,9,7,9,0,0],
    ![7,7,6,7,1,1,6,7,1,1],
    ![6,6,0,9,6,6,9,0,6,6],
    ![1,9,9,6,7,7,1,6,7,7],
    ![4,4,3,5,4,4,3,5,4,4],
    ![3,3,2,3,5,5,2,3,5,5],
    ![0,1,1,1,0,0,0,1,9,9],
    ![2,5,5,4,2,2,4,2,8,8]]

def col : Fin 10 → Fin 10 → Fin 10 :=
  ![![5,8,7,9,6,0,4,2,1,3],
    ![6,3,7,1,8,9,0,2,4,5],
    ![4,8,6,9,0,7,2,5,1,3],
    ![1,0,6,7,8,9,2,3,4,5],
    ![9,4,7,6,1,8,3,2,5,0],
    ![6,2,1,7,8,9,0,3,4,5],
    ![9,4,6,7,1,8,2,3,5,0],
    ![1,0,6,7,8,9,2,3,4,5],
    ![5,3,7,1,6,0,4,2,9,8],
    ![4,2,1,6,0,7,3,5,9,8]]

def group : Finset (Fin 10) := univ.filter fun i => 6 ≤ i.val
def outside : Finset (Fin 10) := univ.filter fun r => r.val < 2 ∨ 6 ≤ r.val
def supply (i : Fin 10) := outside.filter fun r => bits r i = true
def half (k : Fin 10) := decide (k.val < 5)

theorem blocked (p : Equiv.Perm (Fin 10)) (c : Fin 10 → Fin 10 → Fin 10)
    (zero : ∀ r i, bits r (p i) = true → bits r (p (c r i)) = false)
    (across : ∀ i j, half i ≠ half j → ∃ r, bits r (p i) = true ∧ c r i = j) :
    False := by
  let side := fun i => half (p.symm i)
  let part := fun b : Bool => group.filter fun j => side j = b
  have cap (i : Fin 10) (b : Bool) (diff : side i ≠ b) :
      (part b).card ≤ (supply i).card := by
    apply card_le_card_of_surjOn (fun r => p (c r (p.symm i)))
    intro j hj
    obtain ⟨jg, js⟩ := mem_filter.mp (show j ∈ part b from hj)
    have sep : half (p.symm i) ≠ half (p.symm j) := by
      change side i ≠ side j
      rw [js]
      exact diff
    obtain ⟨r, h, hr⟩ := across _ _ sep
    have z := zero r (p.symm i) h
    rw [hr, p.apply_symm_apply] at z
    rw [p.apply_symm_apply] at h
    have core : ∀ (k t : Fin 10), k ∈ group → bits t k = false → t ∈ outside :=
      by decide +kernel
    refine ⟨r, mem_filter.mpr ⟨core j r jg z, h⟩, ?_⟩
    exact (congrArg p hr).trans (p.apply_symm_apply j)
  have four : group.card = 4 := by decide +kernel
  obtain ⟨b, hb⟩ : ∃ b, 2 ≤ (part b).card := by
    have h := card_filter_add_card_filter_not (s := group) (fun j => side j = true)
    simp only [Bool.not_eq_true] at h
    change (part true).card + (part false).card = group.card at h
    by_cases h' : 2 ≤ (part true).card
    · exact ⟨true, h'⟩
    · exact ⟨false, by omega⟩
  have allgroup : group ⊆ part b := by
    intro i hi
    refine mem_filter.mpr ⟨hi, ?_⟩
    by_contra hn
    have one : ∀ t ∈ group, (supply t).card ≤ 1 := by decide +kernel
    exact (by decide : ¬ (2 : ℕ) ≤ 1) (hb.trans ((cap i b hn).trans (one i hi)))
  have big : 4 ≤ (part b).card := by rw [← four]; exact card_le_card allgroup
  have same : ∀ i ∈ outside, side i = b := by
    intro i hi
    by_contra hn
    have three : ∀ t ∈ outside, (supply t).card ≤ 3 := by decide +kernel
    exact (by decide : ¬ (4 : ℕ) ≤ 3) (big.trans ((cap i b hn).trans (three i hi)))
  have bound : outside.card ≤ (univ.filter fun i => half i = b).card := by
    apply card_le_card_of_injOn p.symm
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _, same i hi⟩
    · exact p.symm.injective.injOn
  have count : ∀ t : Bool, (univ.filter fun i => half i = t).card = 5 := by decide +kernel
  rw [count b, show outside.card = 6 by decide +kernel] at bound
  omega

end LateralTen

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem bipartite_no_lateral_coloring_ten :
    ∃ A : Fin 10 → Fin 10 → Bool,
      (∀ i j, A i j = A j i) ∧
      (∀ i, (Finset.univ.filter (fun j => A i j = true)).card = 5) ∧
      (∀ j, (Finset.univ.filter (fun i => A i j = true)).card = 5) ∧
      (¬ ∃ (B : Fin 10 → Fin 10 → Bool) (p : Equiv.Perm (Fin 10))
          (c : Fin 10 → Fin 10 → Fin 10),
        (B = A ∨ B = fun i j => A j i) ∧
        (∀ r i, B r (p i) = true → B r (p (c r i)) = false) ∧
        (∀ i j, (i.val < 5 ↔ 5 ≤ j.val) → ∃ r, B r (p i) = true ∧ c r i = j)) ∧
      (∃ (r : Fin 10 → Fin 10 → Fin 10) (c : Fin 10 → Fin 10 → Fin 10), ∀ i j,
        r (r i j) j = i ∧ c i (c i j) = j ∧
        r i (c i j) = r i j ∧ c (r i j) j = c i j ∧
        A (r i j) j ≠ A i j ∧ A i (c i j) ≠ A i j) := by
  have sym : ∀ i j, LateralTen.bits i j = LateralTen.bits j i := by decide +kernel
  refine ⟨LateralTen.bits, sym, ?_, ?_, ?_, LateralTen.row, LateralTen.col, ?_⟩
  · decide +kernel
  · decide +kernel
  · rintro ⟨B, p, c, hB, hz, hc⟩
    have h : B = LateralTen.bits := by
      rcases hB with h | h
      · exact h
      · rw [h]
        funext i j
        exact sym j i
    subst B
    apply LateralTen.blocked p c hz
    intro i j hne
    apply hc
    have side : ∀ k l, LateralTen.half k ≠ LateralTen.half l →
        (k.val < 5 ↔ 5 ≤ l.val) := by decide +kernel
    exact side i j hne
  · decide +kernel
