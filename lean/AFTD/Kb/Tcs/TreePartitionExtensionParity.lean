import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticDoubleDeletionCycleParity
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.QuarticTreePairCompletionSum
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C

/-!
# tree_partition_extension_parity

Topic: graphs   Node: a5db22526ca0

Provenance: helper lemma. OP-3798, proposed here for the pinned turn problem. Compare https://www.science.smith.edu/~rhaas/cone/abs/cam-paper.html Theorem 5 on exact vertex degrees and arXiv:2304.05299 Theorem 5.17 on the deleted-vertex tree count.

Let G be a simple graph on n at least two vertices with 2n−2 edges. Write S for the edge subsets whose spanning subgraph and complementary spanning subgraph are both trees. For every edge subset X, the number of members of S containing X, counted in the binary field, equals one if X belongs to S and zero otherwise.
-/

open Finset
set_option maxHeartbeats 3200000
set_option maxRecDepth 3800
namespace Q3798Projection
open Q3798Graph Q3798Fourier
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]

lemma term {E : Type} [Fintype E] [DecidableEq E] (X a b : Finset E) :
    (∑ T : Finset E, if X⊆T ∧ a⊆T ∧ b⊆Tᶜ then (1:F) else 0) =
      if X∪a=bᶜ then 1 else 0 := by
  have e : (univ.filter fun T : Finset E => X⊆T ∧ a⊆T ∧ b⊆Tᶜ) = Icc (X∪a) bᶜ := by
    ext T
    rw [mem_filter_univ,mem_Icc,show b ⊆ Tᶜ ↔ T ⊆ bᶜ from Finset.subset_compl_comm]
    rw [←and_assoc,←union_subset_iff]
  rw [sum_boole,e]
  by_cases h : X∪a⊆bᶜ
  · rw [card_Icc_finset h]
    by_cases k : X∪a=bᶜ
    · simp [k]
    have lt := card_lt_card (show X∪a ⊂ bᶜ from ⟨h,fun g => k (Subset.antisymm h g)⟩)
    rw [if_neg k,Nat.cast_pow,Nat.cast_ofNat,show (2:F)=0 by decide,
      zero_pow (by omega)]
  have he : Icc (X∪a) bᶜ=∅ :=
    eq_empty_iff_forall_notMem.mpr fun T hT => h (le_trans (mem_Icc.mp hT).1 (mem_Icc.mp hT).2)
  simp [he,show X∪a≠bᶜ from fun p => h p.le]

lemma ind [Nonempty I] (size : Fintype.card G.edgeSet+2=2*Fintype.card I)
    (T : Finset G.edgeSet) :
    (if T∈parts G SimpleGraph.IsTree then (1:F) else 0) =
      (Q3798.cnt (family G) T:F)*Q3798.cnt (family G) Tᶜ := by
  have eq : T∈parts G SimpleGraph.IsTree ↔
      Q3798.cnt (family G) T=1 ∧ Q3798.cnt (family G) Tᶜ=1 := by
    rw [parts_mem,trees,trees]
    have c := card_add_card_compl T
    exact ⟨fun h => ⟨h.1.1,h.2.1⟩,fun ⟨a,b⟩ => by
      have p := budget G _ a
      have q := budget G _ b
      exact ⟨⟨a,by omega⟩,b,by omega⟩⟩
  obtain ⟨i,ai⟩ := cnt_power G T
  obtain ⟨j,bj⟩ := cnt_power G Tᶜ
  simp only [eq,ai,bj]
  cases i <;> cases j <;> simp [pow_succ',show (2:F)=0 by decide,
    show ∀ i:ℕ,2*2^i≠1 from fun i => by omega]

lemma expand [Nonempty I] (size : Fintype.card G.edgeSet+2=2*Fintype.card I)
    (X : Finset G.edgeSet) :
    (∑ T ∈ parts G SimpleGraph.IsTree, if X⊆T then (1:F) else 0) =
      ∑ p ∈ family G ×ˢ family G, if X∪p.1=p.2ᶜ then (1:F) else 0 := by
  have f (T : Finset G.edgeSet) :
      (if T∈parts G SimpleGraph.IsTree then if X⊆T then (1:F) else 0 else 0) =
      ∑ p ∈ family G ×ˢ family G, if X⊆T ∧ p.1⊆T ∧ p.2⊆Tᶜ then (1:F) else 0 := by
    by_cases x : X⊆T
    · simp only [x,if_true,true_and,ind G size,sum_boole,Q3798.cnt,
        filter_product (fun c => c⊆T) (fun c => c⊆Tᶜ),card_product,Nat.cast_mul]
    simp [x]
  have aux := congrArg (fun g : Finset G.edgeSet → F => ∑ T, g T) (funext f)
  rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_comm (s:=univ) (t:=family G ×ˢ family G)] at aux
  simp_rw [term] at aux
  exact aux



lemma cancel (X Z : Finset G.edgeSet) (hz : Z∈family G) (ne : Z≠∅) (sub : Z⊆Xᶜ) :
    (∑ p ∈ family G ×ˢ family G, if X∪p.1=p.2ᶜ then (1:F) else 0) = 0 := by
  let s (a : Finset G.edgeSet) := dec (enc a+enc Z)
  have eq (a) : enc (s a) = enc a+enc Z := enc_dec _
  have mem (a) (ha : a∈family G) : s a∈family G := by
    rw [even_mem,eq,bd_add,(even_mem _ _).mp hz,(even_mem _ _).mp ha,zero_add]
  have inv (a) : s (s a)=a := by
    apply enc_inj
    rw [eq,eq,add_assoc,dbl,add_zero]
  have keep (a b : Finset G.edgeSet) (h : X∪a=bᶜ) : X∪s a=(s b)ᶜ := by
    ext i
    have h' : i∈X ∨ i∈a ↔ i∉b := by
      rw [←mem_union,h,mem_compl]
    have d : i∈Z → i∉X := fun t => mem_compl.mp (sub t)
    rw [mem_union,mem_compl,←enc_eq (s a),←enc_eq (s b),eq,eq,Pi.add_apply,Pi.add_apply]
    by_cases u : i∈Z <;> by_cases v : i∈a <;> by_cases w : i∈b <;>
      simp [enc,u,v,w] at h' d ⊢ <;> first | tauto | decide
  apply sum_involution (fun p _ => (s p.1,s p.2))
  · rintro ⟨a,b⟩ _
    have e : X∪s a=(s b)ᶜ ↔ X∪a=bᶜ :=
      ⟨fun h => by simpa only [inv] using keep _ _ h,keep _ _⟩
    simp only [e,dbl]
  · rintro ⟨a,b⟩ _ _ h
    have hc : s a=a := (Prod.mk.inj h).1
    have q := eq a
    rw [hc] at q
    exact ne (enc_inj ((left_eq_add.mp q).trans (by ext;simp [enc])))
  · rintro ⟨a,b⟩ h
    exact mem_product.mpr ⟨mem _ (mem_product.mp h).1,mem _ (mem_product.mp h).2⟩
  · rintro ⟨a,b⟩ _
    simp only [inv]

end
end Q3798Projection

open Q3798Graph Q3798Fourier Q3798Projection in
open scoped Classical in
theorem tree_partition_extension_parity {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (n : 2 ≤ Fintype.card I)
    (size : Fintype.card G.edgeSet+2=2*Fintype.card I) (X : Finset G.edgeSet) :
    (∑ T ∈ parts G SimpleGraph.IsTree, if X⊆T then (1:F) else 0) =
      if X∈parts G SimpleGraph.IsTree then 1 else 0 := by
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  by_cases h : Q3798.cnt (family G) Xᶜ=1
  · have d := budget G _ h
    have c := card_add_card_compl X
    have eq (T) (ht : T∈parts G SimpleGraph.IsTree) : X⊆T ↔ X=T := by
      have b := ((trees G T).mp ((parts_mem _ _ _).mp ht).1).2
      exact ⟨fun s => eq_of_subset_of_card_le s (by omega),fun p => p.le⟩
    rw [sum_congr rfl (fun T ht => if_congr (eq T ht) rfl rfl)]
    simp
  have p : ∃ Z ∈ family G, Z≠∅ ∧ Z⊆Xᶜ := by
    by_contra! k
    apply h
    unfold Q3798.cnt
    apply card_eq_one.mpr
    refine ⟨∅,?_⟩
    ext Z
    rw [mem_filter,mem_singleton]
    refine ⟨fun ⟨a,b⟩ => by by_contra t;exact k _ a (nonempty_iff_ne_empty.mpr t) b,?_⟩
    rintro rfl
    simp [even_mem,bd,enc,funext_iff]
  obtain ⟨Z,hz,ne,sub⟩ := p
  have a : X∉parts G SimpleGraph.IsTree :=
    fun t => h ((trees G Xᶜ).mp ((parts_mem _ _ _).mp t).2).1
  rw [if_neg a,expand G size,cancel G X Z hz ne sub]
