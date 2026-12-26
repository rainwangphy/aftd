import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered

/-!
# op1058_project_power

Topic: graphs   Node: 42e314e910e8

Provenance: helper lemma. Proof of the counterexample to OP-1058, arXiv:2611.03956 Question 1.1.

If the second graph has distances at most two and every independent set at power d+2 of the product leaves some second coordinate at distance at least two from all its labels, well-coveredness of the first graph at power d implies well-coveredness of the product at power d+2.
-/

theorem op1058_project_power
    {V W : Type*} [Fintype V] [Fintype W]
    (X : SimpleGraph V) (L : SimpleGraph W) (d : ℕ)
    (hdiam : ∀ a b, L.edist a b ≤ 2)
    (hfresh : ∀ s : Finset (V × W),
      (simple_graph_power (X □ L) (d+2)).IsIndepSet (s : Set _) →
      ∃ z : W, ∀ p ∈ s, 2 ≤ L.edist z p.2)
    (hw : simple_graph_is_well_covered (simple_graph_power X d)) :
    simple_graph_is_well_covered (simple_graph_power (X □ L) (d+2)) := by
  classical
  let P := simple_graph_power (X □ L) (d+2)
  let Q := simple_graph_power X d
  have project (s : Finset (V × W))
      (hs : Maximal (fun t : Finset (V × W) => P.IsIndepSet (t : Set _)) s) :
      (s.image Prod.fst).card = s.card ∧
      Maximal (fun t : Finset V => Q.IsIndepSet (t : Set _)) (s.image Prod.fst) := by
    have far (p : V × W) (hp : p ∈ s) (q : V × W) (hq : q ∈ s) (hne : p ≠ q) :
        ¬ X.edist p.1 q.1 ≤ d := by
      intro h
      apply hs.1 hp hq hne
      refine ⟨hne, ?_⟩
      rw [SimpleGraph.edist_boxProd]
      push_cast
      exact add_le_add h (hdiam _ _)
    refine ⟨Finset.card_image_of_injOn ?_, ?_, ?_⟩
    · intro p hp q hq he
      by_contra hn
      exact far p hp q hq hn (by rw [he]; simp)
    · intro x hx y hy hne hadj
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
      exact far p hp q hq (fun e => hne (congrArg Prod.fst e)) hadj.2
    · intro t ht hsub x hx
      by_contra hn
      obtain ⟨z, hz⟩ := hfresh s hs.1
      have noedge (p : V × W) (hp : p ∈ s) : ¬ P.Adj (x,z) p := by
        intro he
        have hmem : p.1 ∈ s.image Prod.fst := Finset.mem_image_of_mem _ hp
        have hne : x ≠ p.1 := by intro e; exact hn (e.symm ▸ hmem)
        apply ht hx (hsub hmem) hne
        refine ⟨hne, ?_⟩
        have h := he.2
        rw [SimpleGraph.edist_boxProd] at h
        push_cast at h
        exact (ENat.add_le_add_iff_right (by norm_num : (2 : ℕ∞) ≠ ⊤)).mp
          ((add_le_add le_rfl (hz p hp)).trans h)
      have hi : P.IsIndepSet (↑(insert (x,z) s) : Set (V × W)) := by
        intro a ha b hb hne he
        simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact hne rfl
        · exact noedge b hb he
        · exact noedge a ha he.symm
        · exact hs.1 ha hb hne he
      have hm : (x,z) ∈ s := hs.2 hi (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)
      exact hn (Finset.mem_image_of_mem Prod.fst hm)
  intro s t hs ht
  obtain ⟨cs, ms⟩ := project s hs
  obtain ⟨ct, mt⟩ := project t ht
  exact cs.symm.trans ((hw _ _ ms mt).trans ct)
