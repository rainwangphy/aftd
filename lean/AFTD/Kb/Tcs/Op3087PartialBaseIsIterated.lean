import AFTD.Prelude
import AFTD.Kb.Tcs.IsPriceEightBase
import AFTD.Kb.Tcs.IsIteratedK35Obstruction
import AFTD.Kb.Tcs.C

/-!
# op_3087_partial_base_is_iterated

Topic: graphs   Node: ecaf40bcfcdf

Provenance: formalization of a published result. Source: arXiv:2611.26556: 'Edge cuts of bounded degree in sparse graphs'

The eight-vertex base obstruction graph satisfies the definition of an iterated K_{3,5} obstruction with zero attachments.
-/

open scoped Classical in
def op_3087_partial_base_is_iterated_equivUniv (V : Type*) [Fintype V] :
    V ≃ { x : V // x ∈ (↑(Finset.univ : Finset V) : Set V) } where
  toFun x := ⟨x, Finset.mem_univ x⟩
  invFun v := v.val
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

open scoped Classical in
lemma op_3087_partial_base_is_iterated_neighborFinset_induce_univ
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : { x : V // x ∈ (↑(Finset.univ : Finset V) : Set V) }) :
    (G.induce (↑(Finset.univ : Finset V) : Set V)).neighborFinset v =
    (G.neighborFinset v.val).map (op_3087_partial_base_is_iterated_equivUniv V).toEmbedding := by
  ext ⟨w, hw⟩
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj, Finset.mem_map_equiv]
  rfl

open scoped Classical in
theorem op_3087_partial_base_is_iterated_is_price_eight_base_induce_univ
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b : V)
    (ha : a ∈ (Finset.univ : Finset V)) (hb : b ∈ (Finset.univ : Finset V))
    (hG : is_price_eight_base G a b) :
    is_price_eight_base (G.induce (↑(Finset.univ : Finset V) : Set V)) ⟨a, ha⟩ ⟨b, hb⟩ := by
  rcases hG with ⟨C, D, hCD, haC, haD, hbC, hbD, hab, hC, hD, huniv, hadj⟩
  let e_emb := (op_3087_partial_base_is_iterated_equivUniv V).toEmbedding
  refine ⟨C.map e_emb, D.map e_emb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [Finset.disjoint_map]
  · intro h; rw [Finset.mem_map_equiv] at h; exact haC h
  · intro h; rw [Finset.mem_map_equiv] at h; exact haD h
  · intro h; rw [Finset.mem_map_equiv] at h; exact hbC h
  · intro h; rw [Finset.mem_map_equiv] at h; exact hbD h
  · intro h; apply hab; exact congr_arg Subtype.val h
  · rw [Finset.card_map]; exact hC
  · rw [Finset.card_map]; exact hD
  · have h := congr_arg (Finset.map e_emb) huniv
    rw [Finset.map_univ_equiv] at h
    rw [Finset.map_insert, Finset.map_insert, Finset.map_union] at h
    exact h
  · rcases hadj with (⟨hadj_a, hadj_b, hadj_C, hadj_D⟩ | ⟨hadj_b, hadj_a, hadj_C, hadj_D⟩)
    · left
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h := op_3087_partial_base_is_iterated_neighborFinset_induce_univ G ⟨a, ha⟩; rw [hadj_a] at h; exact h
      · have h := op_3087_partial_base_is_iterated_neighborFinset_induce_univ G ⟨b, hb⟩; rw [hadj_b] at h; exact h
      · intro c hc
        rw [Finset.mem_map_equiv] at hc
        have h := op_3087_partial_base_is_iterated_neighborFinset_induce_univ G c
        rw [hadj_C c.val hc, Finset.map_insert] at h
        exact h
      · intro d hd
        rw [Finset.mem_map_equiv] at hd
        have h := op_3087_partial_base_is_iterated_neighborFinset_induce_univ G d
        rw [hadj_D d.val hd, Finset.map_insert] at h
        exact h
    · right
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h := op_3087_partial_base_is_iterated_neighborFinset_induce_univ G ⟨b, hb⟩; rw [hadj_b] at h; exact h
      · have h := op_3087_partial_base_is_iterated_neighborFinset_induce_univ G ⟨a, ha⟩; rw [hadj_a] at h; exact h
      · intro c hc
        rw [Finset.mem_map_equiv] at hc
        have h := op_3087_partial_base_is_iterated_neighborFinset_induce_univ G c
        rw [hadj_C c.val hc, Finset.map_insert] at h
        exact h
      · intro d hd
        rw [Finset.mem_map_equiv] at hd
        have h := op_3087_partial_base_is_iterated_neighborFinset_induce_univ G d
        rw [hadj_D d.val hd, Finset.map_insert] at h
        exact h

open scoped Classical in
/-- OP-3087 (partial): The base obstruction graph is an iterated K_{3,5} obstruction with zero attachments. -/
theorem op_3087_partial_base_is_iterated
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b : V)
    (hG : is_price_eight_base G a b) :
    is_iterated_k35_obstruction G a b := by
  have ha : a ∈ (Finset.univ : Finset V) := Finset.mem_univ a
  have hb : b ∈ (Finset.univ : Finset V) := Finset.mem_univ b
  rcases hG with ⟨C, D, hCD, haC, haD, hbC, hbD, hab, hC, hD, huniv, _⟩
  have hcard : (Finset.univ : Finset V).card = 8 := by
    rw [huniv]
    have hbCD : b ∉ C ∪ D := by simp [hbC, hbD]
    have haCD : a ∉ insert b (C ∪ D) := by simp [hab, haC, haD]
    rw [Finset.card_insert_of_notMem haCD]
    rw [Finset.card_insert_of_notMem hbCD]
    rw [Finset.card_union_of_disjoint hCD]
    omega
  have hbase := op_3087_partial_base_is_iterated_is_price_eight_base_induce_univ G a b ha hb ⟨C, D, hCD, haC, haD, hbC, hbD, hab, hC, hD, huniv, by assumption⟩
  refine ⟨Finset.univ, ha, hb, hcard, hbase, ?_, 0, Fin.elim0, Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v _ _ _
    exact Finset.subset_univ _
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i
  · simp
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i
