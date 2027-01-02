import AFTD.Prelude
import AFTD.Kb.Tcs.UlamThreeWitnessTransfer
import AFTD.Kb.Tcs.UlamForwardTriple
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_critical_triangle

Topic: combinatorics   Node: 20e6b2a5183a

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276, Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/kernel-4048.md

In the stated sunflower with base A inside W, core C and petals indexed by I, the supports P i and Q i within W lie inside A union Z i. Given an order agreement of size at least t inside W for every pair p i,q j of distinct indices using P i and Q j, the displayed size bound supplies a diagonal index i and at least t labels in A union Z i inside W minus i. Their trace on Z i belongs to both diagonal supports and the two corresponding orders agree on that trace.
-/

set_option maxHeartbeats 1150000
open UBound Finset
namespace UKernel
variable {n : ℕ}

lemma middle {B T L C : Pool n} {Z : Fin n → Pool n} (many : (T \ L).card < B.card)
    (inter : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Z i ∩ Z j = C) :
    ∃ i ∈ B, T ∩ (Z i \ C) ⊆ L := by
  classical
  by_contra fail
  have witness (i) (hi : i ∈ B) : ∃ x ∈ T \ L, x ∈ Z i \ C := by
    obtain ⟨x,hx,miss⟩ := not_subset.mp (show ¬ T ∩ (Z i \ C) ⊆ L from fun h => fail ⟨i,hi,h⟩)
    exact ⟨x,mem_sdiff.mpr ⟨(mem_inter.mp hx).1,miss⟩,(mem_inter.mp hx).2⟩
  choose! f good pet using witness
  apply many.not_ge
  refine card_le_card_of_injOn f (fun i hi => good i hi) ?_
  intro i hi j hj e
  obtain ⟨ix,xc⟩ := mem_sdiff.mp (pet i hi)
  have jx := (mem_sdiff.mp (pet j hj)).1
  by_contra ne
  apply xc
  rw [← inter i hi j hj ne]
  exact mem_inter.mpr ⟨ix,e.symm ▸ jx⟩
end UKernel

theorem ulam_critical_triangle {n t k : ℕ} (A W C I : Pool n) (Z : Fin n → Pool n)
    (ac : A.card ≤ t+k) (cc : C.card ≤ 6*k)
    (large : ((2^(6*k)*(6*k+1))+1)^((2^(6*k)*(6*k+1))*(7*k+1)+1) < I.card)
    (pet : ∀ i ∈ I, i ∈ Z i ∧ i ∉ A ∧ C ⊆ Z i ∧ i ∉ C ∧ (Z i).card ≤ 6*k)
    (inter : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Z i ∩ Z j = C)
    (aw : A ⊆ W) (p q : Fin n → Word n) (P Q : Fin n → Pool n)
    (outside : ∀ i ∈ I, ((P i ∪ Q i) ∩ W) \ A ⊆ Z i)
    (cross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∃ U ⊆ (P i ∩ Q j) ∩ W, t ≤ U.card ∧ Same (p i) (q j) U) :
    ∃ i ∈ I, ∃ L ⊆ A ∪ Z i, L ⊆ W.erase i ∧ L ∩ Z i ⊆ P i ∩ Q i ∧
      Same (p i) (q i) (L ∩ Z i) ∧ t ≤ L.card := by
  classical
  choose! U sub size agree using cross
  let T := A ∪ C
  have inT (i) (hi : i ∈ I) (j) (hj : j ∈ I) (ne : i ≠ j) : U i j ⊆ T := by
    intro x hx
    by_cases xa : x ∈ A
    · exact mem_union_left _ xa
    obtain ⟨pq,xw⟩ := mem_inter.mp (sub i hi j hj ne hx)
    obtain ⟨xp,xq⟩ := mem_inter.mp pq
    apply mem_union_right
    rw [← inter i hi j hj ne]
    exact mem_inter.mpr
      ⟨outside i hi (mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_union_left _ xp,xw⟩,xa⟩),
       outside j hj (mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_union_right _ xq,xw⟩,xa⟩)⟩
  let E := C.powerset ×ˢ range (6*k+1)
  let f (i j : Fin n) := (C ∩ U i j, ((T ∩ (Z i \ C)) \ U i j).card)
  have bound : E.card ≤ 2^(6*k)*(6*k+1) := by
    simp only [E,card_product,card_powerset,card_range]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) cc)
  have valid (i) (hi : i ∈ I) (j) (_hj : j ∈ I) (_ne : i ≠ j) : f i j ∈ E := by
    have ss : (T ∩ (Z i \ C)) \ U i j ⊆ Z i :=
      sdiff_subset.trans (inter_subset_right.trans sdiff_subset)
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_left,mem_range.mpr
      (Nat.lt_succ_of_le ((card_le_card ss).trans (pet i hi).2.2.2.2))⟩
  obtain ⟨h,hh,j,hj,hj',B,bs,bc,allB⟩ := ulam_forward_triple _ (7*k) E bound I large f valid
  have many : (T \ U h j).card < B.card := by
    rw [card_sdiff_of_subset (inT h hh j hj hj')]
    have tc : T.card ≤ A.card+C.card := card_union_le _ _
    have sz := size h hh j hj hj'
    omega
  obtain ⟨i,ib,safe⟩ := UKernel.middle (Z:=Z) (C:=C) many
    (fun a ha b hb => inter a (bs ha) b (bs hb))
  have hi := bs ib
  obtain ⟨hi',ij,one,two⟩ := allB i ib
  have h1 := congrArg Prod.fst (one.trans two.symm)
  have h2 := congrArg Prod.fst one
  have h3 := congrArg Prod.snd (one.trans two.symm)
  let L := (U h i ∩ U i j ∩ U h j) ∪ (T \ Z i)
  have sz : t ≤ L.card := (size h hh i hi hi').trans
    (ulam_three_witness_transfer T (Z i) (Z h) C (U h i) (U i j) (U h j)
      (inT h hh i hi hi') (inter i hi h hh hi'.symm) h1 h2 h3 safe)
  have lt : L ⊆ T := union_subset
    (inter_subset_right.trans (inT h hh j hj hj')) sdiff_subset
  obtain ⟨_,ia,ci,ic,_⟩ := pet i hi
  have poly : L ∩ Z i ⊆ U h i ∩ U i j ∩ U h j := by
    intro x hx
    obtain ⟨xl,xz⟩ := mem_inter.mp hx
    exact (mem_union.mp xl).resolve_right (fun bad => (mem_sdiff.mp bad).2 xz)
  have l1 := poly.trans (inter_subset_left.trans inter_subset_left)
  have l2 := poly.trans (inter_subset_left.trans inter_subset_right)
  have l3 := poly.trans inter_subset_right
  refine ⟨i,hi,L,lt.trans (union_subset_union (Subset.refl A) ci),?_,?_,?_,sz⟩
  · intro x hx
    refine mem_erase.mpr ⟨ne_of_mem_of_not_mem (lt hx)
      (show i ∉ T by simp [T,ia,ic]),?_⟩
    rcases mem_union.mp hx with g|g
    · exact (mem_inter.mp (sub h hh j hj hj' (mem_inter.mp g).2)).2
    obtain ⟨xt,xz⟩ := mem_sdiff.mp g
    exact aw ((mem_union.mp xt).resolve_right fun xc => xz (ci xc))
  · exact subset_inter
      (l2.trans ((sub i hi j hj ij).trans (inter_subset_left.trans inter_subset_left)))
      (l1.trans ((sub h hh i hi hi').trans (inter_subset_left.trans inter_subset_right)))
  exact ((agree i hi j hj ij).mono l2).trans
    (((agree h hh j hj hj').symm.mono l3).trans ((agree h hh i hi hi').mono l1))
