import AFTD.Prelude
import AFTD.Kb.Tcs.Op309TripleStarForestProperties

/-!
# op309_triple_star_forest_degrees

Topic: graphs   Node: be565e6ee204

Provenance: helper lemma. OP-309 girth-nine block-ring construction: helper for op309_girth9_acyclic_source_unbounded_switch_cost (the P3 degrees used by the port-graph validity and the switch-cost bound).

On Fin n with 3 dividing n, if every pair inside a consecutive triple that contains its first element 3t is an edge, then in the forest R of these edges each vertex 3t meets exactly two R-edges and every other vertex exactly one.
-/

theorem op309_triple_star_forest_degrees (n : ℕ) (h3 : 3 ∣ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hstar : ∀ a b : Fin n, a ≠ b → a.val / 3 = b.val / 3 →
      (a.val % 3 = 0 ∨ b.val % 3 = 0) → G.Adj a b)
    (R : Finset G.edgeSet)
    (hR : ∀ e : G.edgeSet, e ∈ R ↔ ∃ a b : Fin n, e.1 = s(a,b) ∧ a ≠ b ∧
      a.val / 3 = b.val / 3 ∧ (a.val % 3 = 0 ∨ b.val % 3 = 0)) (v : Fin n) :
    (R.filter fun e => v ∈ e.1).card = if v.val % 3 = 0 then 2 else 1 := by
  obtain ⟨m, hm⟩ := h3
  have hv := v.isLt
  have mkE : ∀ a b : Fin n, a.val ≠ b.val → a.val / 3 = b.val / 3 →
      (a.val % 3 = 0 ∨ b.val % 3 = 0) → ∃ e ∈ R, e.1 = s(a,b) := by
    intro a b hne h3 h0
    have hne' : a ≠ b := fun h => hne (congrArg Fin.val h)
    exact ⟨⟨s(a,b), hstar a b hne' h3 h0⟩, (hR _).2 ⟨a, b, rfl, hne', h3, h0⟩, rfl⟩
  split_ifs with h0
  · have b1 : v.val + 1 < n := by omega
    have b2 : v.val + 2 < n := by omega
    obtain ⟨E1, hE1, hE11⟩ := mkE v ⟨v.val + 1, b1⟩ (by simp) (by simp; omega) (Or.inl h0)
    obtain ⟨E2, hE2, hE21⟩ := mkE v ⟨v.val + 2, b2⟩ (by simp) (by simp; omega) (Or.inl h0)
    have hne : E1 ≠ E2 := by
      intro h
      have h' := hE11.symm.trans ((congrArg Subtype.val h).trans hE21)
      rcases Sym2.eq_iff.1 h' with ⟨_, h2⟩ | ⟨h1, _⟩
      · have := congrArg Fin.val h2; simp at this
      · have := congrArg Fin.val h1; simp at this
    have heq : (R.filter fun e => v ∈ e.1) = {E1, E2} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hf, hvf⟩
        obtain ⟨x, c, hx, hc, hxc⟩ := in1267_rep hR hf
        rw [hxc] at hvf
        rcases Sym2.mem_iff.1 hvf with rfl | rfl
        · omega
        · have e1 : v = ⟨3 * (x.val / 3), by omega⟩ := Fin.ext hc
          by_cases h1 : x.val % 3 = 1
          · left
            refine Subtype.ext (hxc.trans (Eq.trans ?_ hE11.symm))
            have e2 : x = ⟨v.val + 1, b1⟩ := Fin.ext (by show x.val = v.val + 1; omega)
            rw [e2, Sym2.eq_swap]
          · right
            refine Subtype.ext (hxc.trans (Eq.trans ?_ hE21.symm))
            have e2 : x = ⟨v.val + 2, b2⟩ := Fin.ext (by show x.val = v.val + 2; omega)
            rw [e2, Sym2.eq_swap]
      · rintro (rfl | rfl)
        · exact ⟨hE1, by rw [hE11]; exact Sym2.mem_mk_left _ _⟩
        · exact ⟨hE2, by rw [hE21]; exact Sym2.mem_mk_left _ _⟩
    rw [heq, Finset.card_pair hne]
  · have b0 : 3 * (v.val / 3) < n := by omega
    obtain ⟨E, hE, hE1⟩ := mkE v ⟨3 * (v.val / 3), b0⟩ (by simp; omega) (by simp)
      (Or.inr (by simp))
    rw [Finset.card_eq_one]
    refine ⟨E, ?_⟩
    ext f
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hf, hvf⟩
      obtain ⟨x, c, hx, hc, hxc⟩ := in1267_rep hR hf
      rw [hxc] at hvf
      rcases Sym2.mem_iff.1 hvf with rfl | rfl
      · exact in1267_uniq hc rfl hxc hE1
      · omega
    · rintro rfl
      exact ⟨hE, by rw [hE1]; exact Sym2.mem_mk_left _ _⟩
