import AFTD.Prelude
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.CutThreeTerminalCoreWithBridgedGadgets
import AFTD.Kb.Tcs.RootedExteriorChain
import AFTD.Kb.Tcs.RootedExteriorCost

/-!
# rooted_exterior_chain_best

Topic: graphs   Node: a14da3f802e9

Provenance: helper lemma. Helper for OP-3620, the proposed weighted rooted chain minimum. Uses the rooted graphs and block operations developed for arXiv:2612.00029, Conjecture 1, and the terminal prefix work on OP-2743.

At any real weight and for a≥2 and l≥0, there is a member of the two proposed families minimizing the score over those families.
-/

open CycleCut1491.Word in
theorem rooted_exterior_chain_best (a l : ℕ) (ha : 2 ≤ a) (t : ℝ) :
    ∃ R : CycleCut1491.Word.RootedGraph, rooted_exterior_chain a l R ∧
      ∀ S : CycleCut1491.Word.RootedGraph, rooted_exterior_chain a l S →
        rooted_exterior_cost t R ≤ rooted_exterior_cost t S := by
  classical
  let r := ThreeArm1491.arm a ha l
  let near (b : Fin (a+1)) :=
    if hb : 2 ≤ b.val then
      if hc : 2 ≤ a+1-b.val then close (ThreeArm1491.arm (a+1-b.val) hc l) b.val hb
      else r
    else r
  let opp (k : Fin (a+1)) :=
    if hk : 3 ≤ k.val then
      extend (ThreeArm1491.arm (a+2-k.val) (by omega) (l-1)) ⟨k.val, by omega⟩
    else r
  have hf : {R | rooted_exterior_chain a l R}.Finite := by
    apply ((Set.finite_singleton r).union ((Set.finite_range near).union (Set.finite_range opp))).subset
    rintro S (⟨_,rfl⟩|⟨b,hb,hc,hl,rfl⟩|⟨_,k,hk,hd,hl,rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨⟨b,by omega⟩,by simp [near,hb,hc]⟩)
    · exact Or.inr (Or.inr ⟨⟨k,by omega⟩,by simp [opp,hk]⟩)
  have H (S) : S ∈ hf.toFinset ↔ rooted_exterior_chain a l S := hf.mem_toFinset
  obtain ⟨R,hR,hmin⟩ := Finset.exists_min_image hf.toFinset (rooted_exterior_cost t)
    ⟨r,(H _).mpr (Or.inl ⟨ha,rfl⟩)⟩
  exact ⟨R,(H _).mp hR,fun S hs => hmin S ((H S).mpr hs)⟩
