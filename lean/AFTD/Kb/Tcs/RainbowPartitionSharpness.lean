import AFTD.Prelude

/-!
# rainbow_partition_sharpness

Topic: combinatorics   Node: 8f998966f9d4

Provenance: helper lemma. Lower witness in AFTD OP-4569, based on Example 1 of https://arxiv.org/pdf/1706.00215#page=2 applied to the cut construction for Question 21 of https://arxiv.org/pdf/2610.06125#page=22 .

The lower construction of OP-4569. For every m at least two, B bipartitions can fail to contain any rainbow partition. Here B is the sum of binomial coefficients of order m−1 with lower index from k+1 to 2k+1, where k is the integer part of (m−1)/3.
-/

namespace RainbowCuts
open Finset

/-- Enumerate the admissible sides of the cuts that avoid the pivot. -/
lemma enumerate {m k : ℕ} (v : Fin m) :
    ∃ g : Fin (∑ j ∈ Icc (k+1) (2*k+1), Nat.choose (m-1) j) → Finset (Fin m),
      Function.Injective g ∧ ∀ i, v ∉ g i ∧ k+1 ≤ (g i).card ∧ (g i).card ≤ 2*k+1 := by
  classical
  let A := univ.erase v
  let I := Icc (k+1) (2*k+1)
  let H := I.biUnion (fun j => powersetCard j A)
  have size : A.card = m-1 := by
    unfold A
    rw [card_erase_of_mem (mem_univ v),card_univ,Fintype.card_fin]
  have dis : (I : Set ℕ).PairwiseDisjoint (fun j => powersetCard j A) := by
    intro i _ j _ ne
    exact A.pairwise_disjoint_powersetCard ne
  have count : Fintype.card ↥H = ∑ j ∈ I, Nat.choose (m-1) j := by
    rw [Fintype.card_coe]
    unfold H
    rw [card_biUnion dis]
    simp only [card_powersetCard,size]
  let e := Fintype.equivFinOfCardEq count
  refine ⟨fun i => (e.symm i).val,?_,?_⟩
  · intro i j eq
    exact e.symm.injective (Subtype.ext eq)
  intro i
  have hi : (e.symm i).val ∈ I.biUnion (fun j => powersetCard j A) := (e.symm i).property
  obtain ⟨j,hj,layer⟩ := mem_biUnion.mp hi
  obtain ⟨sub,card⟩ := mem_powersetCard.mp layer
  refine ⟨fun hv => (mem_erase.mp (sub hv)).1 rfl,?_⟩
  rw [card]
  exact mem_Icc.mp hj

end RainbowCuts

namespace RainbowCuts
open Finset

/-- For cuts with their side away from v in the middle range, a proposed
rainbow partition needs the same row on both sides of its pivot block. -/
lemma blocks {m n k : ℕ} (v : Fin m) (g : Fin n → Finset (Fin m))
    (inj : Function.Injective g)
    (sz : ∀ i, v ∉ g i ∧ k+1 ≤ (g i).card ∧ (g i).card ≤ 2*k+1) :
    ∃ P : Fin n → Finpartition (⊤ : Finset (Fin m)),
      (∀ i, (P i).parts = {g i, (g i)ᶜ}) ∧
      ¬ (∃ Q : Finpartition (⊤ : Finset (Fin m)), ∃ f : ↥Q.parts → Fin n,
        Function.Injective f ∧ ∀ b : ↥Q.parts, b.val ∈ (P (f b)).parts) := by
  classical
  have pos (i) : (g i).Nonempty :=
    card_pos.mp ((Nat.succ_pos k).trans_le (sz i).2.1)
  have other (i) : (g i)ᶜ ≠ ⊥ :=
    (show ((g i)ᶜ).Nonempty from ⟨v,mem_compl.mpr (sz i).1⟩).ne_empty
  let P (i : Fin n) : Finpartition (⊤ : Finset (Fin m)) :=
    (Finpartition.indiscrete (other i)).extend (pos i).ne_empty
      disjoint_compl_left compl_sup_eq_top
  have parts (i) : (P i).parts = {g i, (g i)ᶜ} := rfl
  refine ⟨P,parts,?_⟩
  rintro ⟨Q,f,hf,own⟩
  have cut (b : ↥Q.parts) : b.val = g (f b) ∨ b.val = (g (f b))ᶜ := by
    have h := own b
    rwa [parts,mem_insert,mem_singleton] at h
  obtain ⟨A,hA,hv⟩ := Q.exists_mem (a := v) (mem_univ _)
  let a : ↥Q.parts := ⟨A,hA⟩
  have av : v ∈ a.val := hv
  have pivot : a.val = (g (f a))ᶜ :=
    (cut a).resolve_left fun e => (sz (f a)).1 (e ▸ av)
  have plain (b : ↥Q.parts) (ne : b ≠ a) : b.val = g (f b) := by
    apply (cut b).resolve_right
    intro e
    have bv : v ∈ b.val := by
      rw [e]
      exact mem_compl.mpr (sz (f b)).1
    exact ne (Subtype.ext (Q.eq_of_mem_parts b.property a.property bv av))
  have fits (b : ↥Q.parts) (ne : b ≠ a) : b.val ⊆ g (f a) := by
    have d : Disjoint a.val b.val :=
      Q.disjoint a.property b.property (fun e => ne (Subtype.ext e.symm))
    rw [pivot] at d
    exact disjoint_compl_left_iff.mp d
  have unique (b c : ↥Q.parts) (nb : b ≠ a) (nc : c ≠ a) : b = c := by
    by_contra ne
    have d : Disjoint b.val c.val :=
      Q.disjoint b.property c.property (fun e => ne (Subtype.ext e))
    have cap := card_le_card (union_subset (fits b nb) (fits c nc))
    rw [card_union_of_disjoint d,plain b nb,plain c nc] at cap
    have lb := (sz (f b)).2.1
    have lc := (sz (f c)).2.1
    have up := (sz (f a)).2.2
    omega
  have cover (x) (hx : x ∈ g (f a)) : ∃ b : ↥Q.parts, b ≠ a ∧ x ∈ b.val := by
    obtain ⟨B,hB,hxB⟩ := Q.exists_mem (a := x) (mem_univ _)
    refine ⟨⟨B,hB⟩,?_,hxB⟩
    intro e
    have eq : B = a.val := congrArg Subtype.val e
    rw [eq,pivot] at hxB
    exact mem_compl.mp hxB hx
  obtain ⟨x,hx⟩ := pos (f a)
  obtain ⟨b,nb,_⟩ := cover x hx
  have eq : b.val = g (f a) := by
    apply Finset.Subset.antisymm (fits b nb)
    intro y hy
    obtain ⟨c,nc,hc⟩ := cover y hy
    exact (unique c b nc nb) ▸ hc
  exact nb (hf (inj ((plain b nb).symm.trans eq)))

end RainbowCuts

theorem rainbow_partition_sharpness (m : ℕ) (hm : 2 ≤ m) :
    let k := (m-1) / 3
    let n := ∑ j ∈ Finset.Icc (k+1) (2*k+1), Nat.choose (m-1) j
    ∃ P : Fin n → Finpartition (⊤ : Finset (Fin m)), (∀ i, (P i).parts.card = 2) ∧
      ¬ (∃ Q : Finpartition (⊤ : Finset (Fin m)),
        ∃ f : ↥Q.parts → Fin n, Function.Injective f ∧
          ∀ b : ↥Q.parts, b.val ∈ (P (f b)).parts) := by
  let v : Fin m := ⟨0,by omega⟩
  obtain ⟨g,inj,sz⟩ := RainbowCuts.enumerate (k := (m-1)/3) v
  obtain ⟨P,h,no⟩ := RainbowCuts.blocks v g inj sz
  refine ⟨P,?_,no⟩
  intro i
  have ne : g i ≠ (g i)ᶜ := by
    intro eq
    have z := Finset.mem_compl.mpr (sz i).1
    rw [← eq] at z
    exact (sz i).1 z
  rw [h,Finset.card_pair ne]
