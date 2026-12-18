import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiMarkedForestWindow
import AFTD.Kb.Tcs.BonsaiGapHull
import AFTD.Kb.Tcs.BonsaiMarkedOmissionExpansion
import AFTD.Kb.Tcs.BonsaiBoundedBranchWindow
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.BonsaiOmissionIntegral
import AFTD.Kb.Tcs.BonsaiForestOmissions
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiMarkedOmissionRay
import AFTD.Kb.Tcs.G

/-!
# bonsai_subtree_gap_window

Topic: combinatorics   Node: 80f56b7d3dfb

Provenance: original. Related work: OP-3598, arXiv:2612.18870, Conjecture 6.9 via Corollary 7.7. Extension of the AFTD bounded branch window to unbounded branches with a gap in subtree sizes. Experiments 66751 and 66948.

For each natural D there is a natural K at least D such that the following holds for two inclusive rooted ancestor orders A and B on Fin n with n>K and roots r and s. In both orders every nonroot inclusive descendant set has size less than n−K and has size either at most D or strictly greater than K. If the hook moments at orders n−j agree for every j≤K, then the sets of vertices with at most D inclusive descendants have equal cardinality and admit a bijection that preserves and reflects the induced ancestor orders.
-/

namespace BonsaiGap
open Polynomial Finset BonsaiBoundedRoot BonsaiMark
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 4000
variable {n k D : ℕ} {A B : Fin n → Fin n → Prop} {r s : Fin n} {U : Finset (Fin n)}
local notation "R" => Polynomial ℚ

def partialSum (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) (c : ℕ) :=
  bonsai_omission_integral (c+U.card+1) (addMarked c (bonsai_forest_omissions A U))

lemma forward (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) (c : ℕ) :
    (1+X)*partialSum A U c =
      (∑ S ∈ U.powerset, C (((c:ℚ)+(hull A U S).card+1)⁻¹) * X^(U.card-S.card)) *
      (1+X)^(c+1) := by
  have mult (p : R) (f : Polynomial R) (m : ℕ) :
      bonsai_omission_integral m (C p * f) = p * bonsai_omission_integral m f := by
    rw [bonsai_omission_integral,bonsai_omission_integral,mul_sum]
    simp only [coeff_C_mul,mul_assoc]
  rw [partialSum,addMarked,mult,bonsai_marked_omission_expansion,pow_succ]
  ring

lemma sample (ha : is_bonsai_ancestor_order A)
    (U W : Finset (Fin n)) (d : Disjoint U W) (e : U ∪ W = univ)
    (c : ℕ) (cw : W.card = c+1)
    (closed : ∀ x ∈ U, ∀ y, A x y → y ∈ U)
    (big : ∀ x, x ∉ U → k < {y | A x y}.ncard) (j : ℕ) (hj : j ≤ k) :
    ((1+X)*partialSum A U c).coeff j =
      (∑ S ∈ (univ:Finset (Fin n)).powerset, top A S).coeff j := by
  have un {S T : Finset (Fin n)} (s : S ⊆ U) (t : T ⊆ W) :
      (S ∪ T) ∩ U = S ∧ (S ∪ T) ∩ W = T := by
    constructor
    · ext x
      simp only [mem_union,mem_inter]
      exact ⟨fun h => h.1.resolve_right (fun p => disjoint_left.mp d h.2 (t p)),
        fun h => ⟨.inl h,s h⟩⟩
    · ext x
      simp only [mem_union,mem_inter]
      exact ⟨fun h => h.1.resolve_left (fun p => disjoint_left.mp d (s p) h.2),
        fun h => ⟨.inr h,t h⟩⟩
  have nc := card_union_of_disjoint d
  rw [e,card_univ,Fintype.card_fin] at nc
  have pow : (1+X:R)^(c+1) = ∑ T ∈ W.powerset, X^(W.card-T.card) := by
    simpa [cw] using (sum_pow_mul_eq_add_pow (1:R) X W).symm
  rw [forward,pow,sum_mul_sum,←sum_product',←e,finsetSum_coeff,finsetSum_coeff]
  refine sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨s,t⟩ := mem_product.mp hp
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp s) (mem_powerset.mp t))
  · intro p hp q hq he
    obtain ⟨s,t⟩ := mem_product.mp hp
    obtain ⟨u,v⟩ := mem_product.mp hq
    obtain ⟨e,f⟩ := un (mem_powerset.mp s) (mem_powerset.mp t)
    obtain ⟨g,h⟩ := un (mem_powerset.mp u) (mem_powerset.mp v)
    rw [he] at e f
    exact Prod.ext (e.symm.trans g) (f.symm.trans h)
  · intro S hs
    refine ⟨(S ∩ U,S ∩ W),mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩,?_⟩
    exact (inter_union_distrib_left _ _ _).symm.trans (inter_eq_left.mpr (mem_powerset.mp hs))
  · rintro ⟨S,T⟩ hp
    have s : S ⊆ U := mem_powerset.mp (mem_product.mp hp).1
    have t : T ⊆ W := mem_powerset.mp (mem_product.mp hp).2
    have ds : Disjoint S T := d.mono s t
    have l := card_le_card s
    have o := card_le_card t
    have ex : U.card-S.card + (W.card-T.card) = n-(S ∪ T).card := by
      rw [card_union_of_disjoint ds]; omega
    dsimp only
    rw [top,show ∀ (p : R) (a b : ℕ), (p * X^a) * X^b = p * X^(a+b) by
      intros; rw [mul_assoc,←pow_add],ex,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split
    next hj' =>
        rw [bonsai_gap_hull ha U _ k closed big (by omega),(un s t).1,
          show n-U.card = c+1 by omega,Nat.cast_add,Nat.cast_succ,one_div]
        ring
    rfl

lemma read (ha : is_bonsai_ancestor_order A) (hr : ∀ x, A r x)
    (hn : k < n) (small : ∀ x, x ≠ r → {y | A x y}.ncard < n-k)
    (U : Finset (Fin n)) (c : ℕ) (cs : c+U.card+1=n)
    (closed : ∀ x ∈ U, ∀ y, A x y → y ∈ U)
    (big : ∀ x, x ∉ U → k < {y | A x y}.ncard) (j : ℕ) (hj : j ≤ k) :
    ((1+X)*partialSum A U c).coeff j = bonsai_hook_moment A (n-j) := by
  have lt : ∀ x, x ≠ r → {y | A x y}.ncard ≤ n-k-1 := by
    intro x ne; have := small x ne; omega
  have w : (Uᶜ).card = c+1 := by rw [card_compl,Fintype.card_fin]; omega
  rw [sample ha U Uᶜ disjoint_compl_right (by simp) c w closed big j hj,
      ←BonsaiBoundedRoot.read ha hr lt j (by omega),count ha hr,coeff_add,coeff_X_pow,
      if_neg (by omega),add_zero]

def small (A : Fin n → Fin n → Prop) (D : ℕ) :=
  univ.filter fun x => {y | A x y}.ncard ≤ D
lemma structureOf (ha : is_bonsai_ancestor_order A) (hr : ∀ x, A r x)
    (dk : D ≤ k) (hn : k < n) (gap : ∀ x, x ≠ r → {y | A x y}.ncard ≤ D ∨ k < {y | A x y}.ncard) :
    (∃ c, c+(small A D).card+1=n) ∧
    (∀ x ∈ small A D, ∀ y, A x y → y ∈ small A D) ∧
    (∀ x, x ∉ small A D → k < {y | A x y}.ncard) ∧
    (∀ x ∈ small A D, {y | y ∈ small A D ∧ A x y}.ncard ≤ D) := by
  have rt : {y | A r y}.ncard = n := by simp [hr]
  have rn : r ∉ small A D := fun h => by have := (mem_filter.mp h).2; omega
  refine ⟨?_,?_,?_,?_⟩
  · have ln : (small A D).card < n := by
      have le := (insert r (small A D)).card_le_univ
      rw [Fintype.card_fin,card_insert_of_notMem rn] at le
      exact le
    exact ⟨n-(small A D).card-1,by omega⟩
  · intro x hx y p
    refine mem_filter.mpr ⟨mem_univ _,(Set.ncard_le_ncard ?_).trans (mem_filter.mp hx).2⟩
    exact fun z hz => ha.2.2.1 x y z p hz
  · intro x hx
    by_cases e : x=r
    · rwa [e,rt]
    exact (gap x e).resolve_left (fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩))
  exact fun x hx => (Set.ncard_le_ncard fun y hy => hy.2).trans (mem_filter.mp hx).2
end
end BonsaiGap

theorem bonsai_subtree_gap_window (D : ℕ) :
    ∃ K : ℕ, D ≤ K ∧ ∀ {n : ℕ}, K < n → ∀ A B : Fin n → Fin n → Prop,
      is_bonsai_ancestor_order A → is_bonsai_ancestor_order B →
      ∀ r s : Fin n, (∀ x, A r x) → (∀ x, B s x) →
      (∀ x, x ≠ r → {y | A x y}.ncard < n-K) →
      (∀ x, x ≠ s → {y | B x y}.ncard < n-K) →
      (∀ x, x ≠ r → {y | A x y}.ncard ≤ D ∨ K < {y | A x y}.ncard) →
      (∀ x, x ≠ s → {y | B x y}.ncard ≤ D ∨ K < {y | B x y}.ncard) →
      (∀ j ≤ K, bonsai_hook_moment A (n-j) = bonsai_hook_moment B (n-j)) →
      let U : Set (Fin n) := {x | {y | A x y}.ncard ≤ D}
      let V : Set (Fin n) := {x | {y | B x y}.ncard ≤ D}
      U.ncard = V.ncard ∧ ∃ f : Fin n → Fin n, Set.BijOn f U V ∧
        ∀ x ∈ U, ∀ y ∈ U, A x y ↔ B (f x) (f y) := by
  classical
  obtain ⟨l,win⟩ := bonsai_marked_forest_window D
  let K := max l D
  have dk : D ≤ K := le_max_right _ _
  have lk : l ≤ K := le_max_left _ _
  refine ⟨K,dk,?_⟩
  intro n hn A B ha hb r s hr hs sa sb ga gb moments
  obtain ⟨⟨c,cs⟩,cl,ca,cb⟩ := BonsaiGap.structureOf ha hr dk hn ga
  obtain ⟨⟨d,ds⟩,dl,da,db⟩ := BonsaiGap.structureOf hb hs dk hn gb
  let U := BonsaiGap.small A D
  let V := BonsaiGap.small B D
  have eq : c+U.card = d+V.card := Nat.add_right_cancel (cs.trans ds.symm)
  have lo : l ≤ c+U.card := by change c+U.card+1=n at cs; omega
  have p := BonsaiBoundedRoot.unpack (BonsaiGap.partialSum A U c) (BonsaiGap.partialSum B V d)
    K (fun j hj => by rw [BonsaiGap.read ha hr hn sa U c cs cl ca j hj,
      BonsaiGap.read hb hs hn sb V d ds dl da j hj,moments j hj])
  unfold BonsaiGap.partialSum at p
  rw [←eq] at p
  obtain ⟨cd,iso⟩ := win ha hb U V c d eq lo cb db (fun j hj => p j (hj.trans lk))
  have coeA : {x | {y | A x y}.ncard ≤ D} = (↑U : Set (Fin n)) := by ext; simp [U,BonsaiGap.small]
  have coeB : {x | {y | B x y}.ncard ≤ D} = (↑V : Set (Fin n)) := by ext; simp [V,BonsaiGap.small]
  dsimp only
  rw [coeA,coeB,Set.ncard_coe_finset,Set.ncard_coe_finset]
  exact ⟨by omega,iso⟩
