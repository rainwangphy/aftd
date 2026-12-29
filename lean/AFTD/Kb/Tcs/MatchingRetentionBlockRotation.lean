import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionOneMixed

/-!
# matching_retention_block_rotation

Topic: combinatorics   Node: c63fc9349785

Provenance: helper lemma. IN-3269. OP-4566, arXiv:1801.05471 Conjecture 3. The cancellation in the partition budget for 3k vertices. Experiment 88930 checks its role in the nine-vertex case, and 88936 checks the coefficients.

Let H be a finite hypergraph, k a natural number and W a set of 3k vertices. Let L(Y) be one if Y contains no edge of H and zero otherwise. Sum over all subsets B of W of size k+1 and ordered pairs A,U of k-sets with A inside B and U inside W minus B. The sum of L(W minus (A union U)) times (L(A) plus L(U)) equals twice the sum over B of the product of the number of edge-free k-subsets of B and the number of edge-free k-subsets of W minus B.
-/

namespace Retain.Rotate
open Finset
variable {V : Type} [DecidableEq V] {k : ℕ} {W : Finset V}

def pairs (W : Finset V) (k : ℕ) :=
  ((W.powersetCard k) ×ˢ (W.powersetCard k)).filter fun p => Disjoint p.1 p.2

def rest (W : Finset V) (p : Finset V × Finset V) := W \ (p.1 ∪ p.2)

lemma parts {p : Finset V × Finset V} (h : p ∈ pairs W k) :
    (p.1 ⊆ W ∧ p.1.card = k) ∧ (p.2 ⊆ W ∧ p.2.card = k) ∧ Disjoint p.1 p.2 := by
  simpa only [pairs,mem_filter,mem_product,mem_powersetCard,and_assoc] using h

lemma rem_size (hw : W.card = 3*k) {p : Finset V × Finset V} (h : p ∈ pairs W k) :
    (rest W p).card = k := by
  obtain ⟨⟨aw,ac⟩,⟨uw,uc⟩,d⟩ := parts h
  rw [rest,card_sdiff_of_subset (union_subset aw uw),card_union_of_disjoint d]
  omega

lemma mult (hw : W.card = 3*k) {p : Finset V × Finset V} (h : p ∈ pairs W k) :
    ((W.powersetCard (k+1)).filter fun B => p.1 ⊆ B ∧ p.2 ⊆ W \ B).card = k := by
  obtain ⟨⟨aw,ac⟩,⟨uw,_⟩,d⟩ := parts h
  have same : ((W.powersetCard (k+1)).filter fun B => p.1 ⊆ B ∧ p.2 ⊆ W \ B) =
      (rest W p).image fun v => insert v p.1 := by
    ext B
    simp only [mem_image,mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨bw,bc⟩,ab,ub⟩
      obtain ⟨v,vb,va⟩ := exists_mem_notMem_of_card_lt_card (show p.1.card < B.card by omega)
      refine ⟨v,mem_sdiff.mpr ⟨bw vb,?_⟩,eq_of_subset_of_card_le (insert_subset vb ab) ?_⟩
      · exact fun hv => (mem_union.mp hv).elim va (fun vu => (mem_sdiff.mp (ub vu)).2 vb)
      rw [card_insert_of_notMem va,ac,bc]
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨vw,n⟩ := mem_sdiff.mp hv
      have va : v ∉ p.1 := fun x => n (mem_union_left _ x)
      refine ⟨⟨insert_subset vw aw,by rw [card_insert_of_notMem va,ac]⟩,subset_insert _ _,?_⟩
      intro i hi
      refine mem_sdiff.mpr ⟨uw hi,?_⟩
      intro hv
      rcases mem_insert.mp hv with rfl|ha
      · exact n (mem_union_right _ hi)
      exact disjoint_left.mp d ha hi
  rw [same,card_image_of_injOn,rem_size hw h]
  intro i hi j _ eq
  change insert i p.1 = insert j p.1 at eq
  have hi' : i ∈ insert j p.1 := by rw [← eq]; exact mem_insert_self i p.1
  exact (mem_insert.mp hi').resolve_right fun a =>
    (mem_sdiff.mp (show i ∈ rest W p from hi)).2 (mem_union_left _ a)

lemma change_pair (hw : W.card = 3*k) {p : Finset V × Finset V} (h : p ∈ pairs W k) :
    (p.1,rest W p) ∈ pairs W k ∧ rest W (p.1,rest W p) = p.2 := by
  obtain ⟨⟨aw,ac⟩,⟨uw,_⟩,d⟩ := parts h
  constructor
  · refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨aw,ac⟩,
        mem_powersetCard.mpr ⟨sdiff_subset,rem_size hw h⟩⟩,?_⟩
    exact disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 (mem_union_left _ a)
  ext i
  simp only [rest,mem_sdiff,mem_union]
  by_cases u : i ∈ p.2
  · simp [u,uw u,show i ∉ p.1 from fun a => disjoint_left.mp d a u]
  tauto

lemma all_frames (hw : W.card = 3*k) (g : Finset V × Finset V → ℕ) :
    (∑ B ∈ W.powersetCard (k+1), ∑ p ∈ (B.powersetCard k) ×ˢ ((W \ B).powersetCard k), g p)
    = k * ∑ p ∈ pairs W k, g p := by
  have expand (B : Finset V) (bw : B ⊆ W) :
      (B.powersetCard k) ×ˢ ((W \ B).powersetCard k) =
      (pairs W k).filter fun p => p.1 ⊆ B ∧ p.2 ⊆ W \ B := by
    ext p
    simp only [mem_product,mem_powersetCard,pairs,mem_filter]
    constructor
    · rintro ⟨⟨a,ac⟩,⟨b,bc⟩⟩
      exact ⟨⟨⟨⟨a.trans bw,ac⟩,⟨b.trans sdiff_subset,bc⟩⟩,
        Disjoint.mono a b disjoint_sdiff_self_right⟩,a,b⟩
    rintro ⟨⟨⟨⟨_,ac⟩,⟨_,bc⟩⟩,_⟩,a,b⟩
    exact ⟨⟨a,ac⟩,⟨b,bc⟩⟩
  calc
    _ = ∑ B ∈ W.powersetCard (k+1), ∑ p ∈ pairs W k,
        if p.1 ⊆ B ∧ p.2 ⊆ W \ B then g p else 0 := by
      refine sum_congr rfl ?_
      intro B hB
      rw [expand B (mem_powersetCard.mp hB).1,sum_filter]
    _ = _ := by
      rw [sum_comm,mul_sum]
      refine sum_congr rfl ?_
      intro p hp
      rw [← sum_filter,sum_const,mult hw hp,smul_eq_mul]

lemma cycle (hw : W.card = 3*k) (L : Finset V → ℕ) :
    (∑ p ∈ pairs W k, L (rest W p) * (L p.1 + L p.2)) =
      2 * ∑ p ∈ pairs W k, L p.1 * L p.2 := by
  have one : (∑ p ∈ pairs W k, L (rest W p) * L p.1) =
      ∑ p ∈ pairs W k, L p.1 * L p.2 := by
    refine sum_bij' (fun p _ => (p.1,rest W p)) (fun p _ => (p.1,rest W p))
      (fun _ h => (change_pair hw h).1) (fun _ h => (change_pair hw h).1) ?_ ?_ ?_
    · intro p h
      exact Prod.ext rfl (change_pair hw h).2
    · intro p h
      exact Prod.ext rfl (change_pair hw h).2
    exact fun _ _ => mul_comm _ _
  have swap (p) (h : p ∈ pairs W k) : (p.2,p.1) ∈ pairs W k := by
    obtain ⟨a,b,d⟩ := parts h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr b,mem_powersetCard.mpr a⟩,d.symm⟩
  have two : (∑ p ∈ pairs W k, L (rest W p) * L p.2) =
      ∑ p ∈ pairs W k, L (rest W p) * L p.1 := by
    refine sum_bij' (fun p _ => (p.2,p.1)) (fun p _ => (p.2,p.1)) swap swap
      (fun _ _ => rfl) (fun _ _ => rfl) ?_
    intro p _
    simp only [rest,union_comm p.2 p.1]
  simp only [mul_add,sum_add_distrib,two,one,two_mul]

end Retain.Rotate

open Finset Retain Retain.Rotate

theorem matching_retention_block_rotation {V : Type} [DecidableEq V]
    (H : Finset (Finset V)) (W : Finset V) (k : ℕ) (hw : W.card = 3*k) :
    let L (Y : Finset V) := if Pack H Y 1 then 0 else 1
    (∑ B ∈ W.powersetCard (k+1),
       ∑ p ∈ (B.powersetCard k) ×ˢ ((W \ B).powersetCard k),
         L (W \ (p.1 ∪ p.2)) * (L p.1 + L p.2)) =
    2 * ∑ B ∈ W.powersetCard (k+1),
      ((B.powersetCard k).filter fun A => ¬ Pack H A 1).card *
      (((W \ B).powersetCard k).filter fun U => ¬ Pack H U 1).card := by
  let L (Y : Finset V) := if Pack H Y 1 then 0 else 1
  have count (D : Finset V) :
      ((D.powersetCard k).filter fun A => ¬ Pack H A 1).card = ∑ A ∈ D.powersetCard k, L A := by
    rw [card_filter]
    simp only [ite_not,L]
  have prod (B : Finset V) :
      ((B.powersetCard k).filter fun A => ¬ Pack H A 1).card *
      (((W \ B).powersetCard k).filter fun U => ¬ Pack H U 1).card =
      ∑ p ∈ (B.powersetCard k) ×ˢ ((W \ B).powersetCard k), L p.1 * L p.2 := by
    rw [count,count,sum_product,sum_mul]
    simp_rw [mul_sum]
  dsimp only
  simp_rw [prod]
  refine Eq.trans (all_frames hw (fun p => L (rest W p) * (L p.1 + L p.2))) ?_
  rw [all_frames hw (fun p => L p.1 * L p.2),cycle hw L]
  exact mul_left_comm _ _ _
