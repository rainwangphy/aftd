import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonLossRequiresEveryAntipodalExit
import AFTD.Kb.Tcs.PkFreeHoleSingletonLossExitOnAnyFourSites
import AFTD.Kb.Tcs.PkFreeHoleSingletonDeepRobberDegreeBelowTwiceLength
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberAntipodalExits
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.IsPkFree

/-!
# pk_free_six_hole_singleton_deep_robber_of_three_contacts_with_antipodes

Topic: graphs   Node: 4626471b3994

Provenance: helper lemma. Structural lemma for OP-606, arXiv:2610.36290, Conjecture 1.1. Rotate the three contacts into one of two masks, choose the forced antipodal exit, and deploy one cop into a gate with two cops on chosen sites. Two rounds give a forbidden induced path.

Let a connected graph exclude an induced path on six vertices. Put three cops on sites 3, 4, 5 of an induced six-cycle and a robber outside and nonadjacent to the cycle. If each robber neighbor touches the cycle, and one has exactly three cycle neighbors including an antipodal pair, the cops win.
-/

namespace Op606Impure

theorem opp_11_0 {V : Type*} {G : SimpleGraph V} (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G)
    (r p g : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i)) (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i))
    (reply : ∀ p, G.Adj r p → ∀ (a b : Fin 6), a≠b →
        ∃ q, G.Adj r q ∧ ¬G.Adj p q ∧ ¬G.Adj (f a) q ∧ ¬G.Adj (f b) q)
    (rp : G.Adj r p) (rg : G.Adj r g) (ps : Op606Force.sign f p 9)
    (gs : Op606Force.sign f g 11) (pg : ¬G.Adj p g) : False := by
  have h0_1 : G.Adj (f 0) (f 1) := f.map_rel_iff.mpr (by decide)
  have h0_2 : ¬G.Adj (f 0) (f 2) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 2) (f.map_rel_iff.mp e)
  have h0_3 : ¬G.Adj (f 0) (f 3) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 3) (f.map_rel_iff.mp e)
  have h0_4 : ¬G.Adj (f 0) (f 4) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 4) (f.map_rel_iff.mp e)
  have h0_5 : G.Adj (f 0) (f 5) := f.map_rel_iff.mpr (by decide)
  have h0_6 : ¬G.Adj (f 0) r := fun e => (far 0).2 e.symm
  have h0_7 : G.Adj (f 0) p := ((ps 0).mpr (by decide)).symm
  have h0_8 : G.Adj (f 0) g := ((gs 0).mpr (by decide)).symm
  have h1_2 : G.Adj (f 1) (f 2) := f.map_rel_iff.mpr (by decide)
  have h1_3 : ¬G.Adj (f 1) (f 3) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 3) (f.map_rel_iff.mp e)
  have h1_4 : ¬G.Adj (f 1) (f 4) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 4) (f.map_rel_iff.mp e)
  have h1_5 : ¬G.Adj (f 1) (f 5) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 5) (f.map_rel_iff.mp e)
  have h1_6 : ¬G.Adj (f 1) r := fun e => (far 1).2 e.symm
  have h1_7 : ¬G.Adj (f 1) p := fun e => (by decide : ¬(9:Nat).testBit 1=true) ((ps 1).mp e.symm)
  have h1_8 : G.Adj (f 1) g := ((gs 1).mpr (by decide)).symm
  have h2_3 : G.Adj (f 2) (f 3) := f.map_rel_iff.mpr (by decide)
  have h2_4 : ¬G.Adj (f 2) (f 4) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 2 4) (f.map_rel_iff.mp e)
  have h2_5 : ¬G.Adj (f 2) (f 5) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 2 5) (f.map_rel_iff.mp e)
  have h2_6 : ¬G.Adj (f 2) r := fun e => (far 2).2 e.symm
  have h2_7 : ¬G.Adj (f 2) p := fun e => (by decide : ¬(9:Nat).testBit 2=true) ((ps 2).mp e.symm)
  have h2_8 : ¬G.Adj (f 2) g := fun e => (by decide : ¬(11:Nat).testBit 2=true) ((gs 2).mp e.symm)
  have h3_4 : G.Adj (f 3) (f 4) := f.map_rel_iff.mpr (by decide)
  have h3_5 : ¬G.Adj (f 3) (f 5) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 3 5) (f.map_rel_iff.mp e)
  have h3_6 : ¬G.Adj (f 3) r := fun e => (far 3).2 e.symm
  have h3_7 : G.Adj (f 3) p := ((ps 3).mpr (by decide)).symm
  have h3_8 : G.Adj (f 3) g := ((gs 3).mpr (by decide)).symm
  have h4_5 : G.Adj (f 4) (f 5) := f.map_rel_iff.mpr (by decide)
  have h4_6 : ¬G.Adj (f 4) r := fun e => (far 4).2 e.symm
  have h4_7 : ¬G.Adj (f 4) p := fun e => (by decide : ¬(9:Nat).testBit 4=true) ((ps 4).mp e.symm)
  have h4_8 : ¬G.Adj (f 4) g := fun e => (by decide : ¬(11:Nat).testBit 4=true) ((gs 4).mp e.symm)
  have h5_6 : ¬G.Adj (f 5) r := fun e => (far 5).2 e.symm
  have h5_7 : ¬G.Adj (f 5) p := fun e => (by decide : ¬(9:Nat).testBit 5=true) ((ps 5).mp e.symm)
  have h5_8 : ¬G.Adj (f 5) g := fun e => (by decide : ¬(11:Nat).testBit 5=true) ((gs 5).mp e.symm)
  have h6_7 : G.Adj r p := rp
  have h6_8 : G.Adj r g := rg
  have h7_8 : ¬G.Adj p g := pg
  obtain ⟨q,h6_9,h8_9,h0_9,h1_9⟩:=reply g h6_8 0 1 (by decide)
  by_cases h5_9 : G.Adj (f 5) q
  · by_cases h2_9 : G.Adj (f 2) q
    · by_cases h4_9 : G.Adj (f 4) q
      · by_cases h7_9 : G.Adj p q
        · by_cases h3_9 : G.Adj (f 3) q
          · obtain ⟨z,h6_10,h9_10,h0_10,h4_10⟩:=reply q h6_9 0 4 (by decide)
            by_cases h5_10 : G.Adj (f 5) z
            · by_cases h1_10 : G.Adj (f 1) z
              · exact Op606Pure.path6 G hp (f 0) (f 1) z r q (f 4) h0_1 h1_10 h6_10.symm h6_9 h4_9.symm h0_10 h0_6 h0_9 h0_4 h1_6 h1_9 h1_4 (fun e => h9_10 e.symm) (fun e => h4_10 e.symm) (fun e => h4_6 e.symm)
              · by_cases h2_10 : G.Adj (f 2) z
                · by_cases h8_10 : G.Adj g z
                  · exact Op606Pure.path6 G hp (f 0) g z (f 2) q (f 4) h0_8 h8_10 h2_10.symm h2_9 h4_9.symm h0_10 h0_2 h0_9 h0_4 (fun e => h2_8 e.symm) h8_9 (fun e => h4_8 e.symm) (fun e => h9_10 e.symm) (fun e => h4_10 e.symm) h2_4
                  · exact Op606Pure.path6 G hp g (f 1) (f 2) z (f 5) (f 4) h1_8.symm h1_2 h2_10 h5_10.symm h4_5.symm (fun e => h2_8 e.symm) h8_10 (fun e => h5_8 e.symm) (fun e => h4_8 e.symm) h1_10 h1_5 h1_4 h2_5 h2_4 (fun e => h4_10 e.symm)
                · exact Op606Pure.path6 G hp (f 2) (f 1) (f 0) (f 5) z r h1_2.symm h0_1.symm h0_5 h5_10 h6_10.symm (fun e => h0_2 e.symm) h2_5 h2_10 h2_6 h1_5 h1_10 h1_6 h0_10 h0_6 h5_6
            · by_cases h1_10 : G.Adj (f 1) z
              · exact Op606Pure.path6 G hp (f 4) (f 5) (f 0) (f 1) z r h4_5 h0_5.symm h0_1 h1_10 h6_10.symm (fun e => h0_4 e.symm) (fun e => h1_4 e.symm) h4_10 h4_6 (fun e => h1_5 e.symm) h5_10 h5_6 h0_10 h0_6 h1_6
              · exact Op606Pure.path6 G hp (f 1) (f 0) (f 5) q r z h0_1.symm h0_5 h5_9 h6_9.symm h6_10 h1_5 h1_9 h1_6 h1_10 h0_9 h0_6 h0_10 h5_6 h5_10 h9_10
          · exact Op606Pure.path6 G hp (f 1) g (f 3) p q (f 5) h1_8 h3_8.symm h3_7 h7_9 h5_9.symm h1_3 h1_7 h1_9 h1_5 (fun e => h7_8 e.symm) h8_9 (fun e => h5_8 e.symm) h3_9 h3_5 (fun e => h5_7 e.symm)
        · exact Op606Pure.path6 G hp p (f 0) (f 1) (f 2) q (f 4) h0_7.symm h0_1 h1_2 h2_9 h4_9.symm (fun e => h1_7 e.symm) (fun e => h2_7 e.symm) h7_9 (fun e => h4_7 e.symm) h0_2 h0_9 h0_4 h1_9 h1_4 h2_4
      · exact Op606Pure.path6 G hp g (f 1) (f 2) q (f 5) (f 4) h1_8.symm h1_2 h2_9 h5_9.symm h4_5.symm (fun e => h2_8 e.symm) h8_9 (fun e => h5_8 e.symm) (fun e => h4_8 e.symm) h1_9 h1_5 h1_4 h2_5 h2_4 (fun e => h4_9 e.symm)
    · exact Op606Pure.path6 G hp (f 2) (f 1) (f 0) (f 5) q r h1_2.symm h0_1.symm h0_5 h5_9 h6_9.symm (fun e => h0_2 e.symm) h2_5 h2_9 h2_6 h1_5 h1_9 h1_6 h0_9 h0_6 h5_6
  · by_cases h4_9 : G.Adj (f 4) q
    · exact Op606Pure.path6 G hp (f 1) (f 0) (f 5) (f 4) q r h0_1.symm h0_5 h4_5.symm h4_9 h6_9.symm h1_5 h1_4 h1_9 h1_6 h0_4 h0_9 h0_6 h5_9 h5_6 h4_6
    · exact Op606Pure.path6 G hp (f 4) (f 5) (f 0) g r q h4_5 h0_5.symm h0_8 h6_8.symm h6_9 (fun e => h0_4 e.symm) h4_8 h4_6 h4_9 h5_8 h5_6 h5_9 h0_6 h0_9 h8_9

theorem opp_11_1 {V : Type*} {G : SimpleGraph V} (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G)
    (r p g : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i)) (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i))
    (reply : ∀ p, G.Adj r p → ∀ (a b : Fin 6), a≠b →
        ∃ q, G.Adj r q ∧ ¬G.Adj p q ∧ ¬G.Adj (f a) q ∧ ¬G.Adj (f b) q)
    (rp : G.Adj r p) (rg : G.Adj r g) (ps : Op606Force.sign f p 9)
    (gs : Op606Force.sign f g 11) (pg : G.Adj p g) : False := by
  have h0_1 : G.Adj (f 0) (f 1) := f.map_rel_iff.mpr (by decide)
  have h0_2 : ¬G.Adj (f 0) (f 2) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 2) (f.map_rel_iff.mp e)
  have h0_3 : ¬G.Adj (f 0) (f 3) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 3) (f.map_rel_iff.mp e)
  have h0_4 : ¬G.Adj (f 0) (f 4) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 4) (f.map_rel_iff.mp e)
  have h0_5 : G.Adj (f 0) (f 5) := f.map_rel_iff.mpr (by decide)
  have h0_6 : ¬G.Adj (f 0) r := fun e => (far 0).2 e.symm
  have h0_7 : G.Adj (f 0) p := ((ps 0).mpr (by decide)).symm
  have h0_8 : G.Adj (f 0) g := ((gs 0).mpr (by decide)).symm
  have h1_2 : G.Adj (f 1) (f 2) := f.map_rel_iff.mpr (by decide)
  have h1_3 : ¬G.Adj (f 1) (f 3) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 3) (f.map_rel_iff.mp e)
  have h1_4 : ¬G.Adj (f 1) (f 4) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 4) (f.map_rel_iff.mp e)
  have h1_5 : ¬G.Adj (f 1) (f 5) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 5) (f.map_rel_iff.mp e)
  have h1_6 : ¬G.Adj (f 1) r := fun e => (far 1).2 e.symm
  have h1_7 : ¬G.Adj (f 1) p := fun e => (by decide : ¬(9:Nat).testBit 1=true) ((ps 1).mp e.symm)
  have h1_8 : G.Adj (f 1) g := ((gs 1).mpr (by decide)).symm
  have h2_3 : G.Adj (f 2) (f 3) := f.map_rel_iff.mpr (by decide)
  have h2_4 : ¬G.Adj (f 2) (f 4) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 2 4) (f.map_rel_iff.mp e)
  have h2_5 : ¬G.Adj (f 2) (f 5) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 2 5) (f.map_rel_iff.mp e)
  have h2_6 : ¬G.Adj (f 2) r := fun e => (far 2).2 e.symm
  have h2_7 : ¬G.Adj (f 2) p := fun e => (by decide : ¬(9:Nat).testBit 2=true) ((ps 2).mp e.symm)
  have h2_8 : ¬G.Adj (f 2) g := fun e => (by decide : ¬(11:Nat).testBit 2=true) ((gs 2).mp e.symm)
  have h3_4 : G.Adj (f 3) (f 4) := f.map_rel_iff.mpr (by decide)
  have h3_5 : ¬G.Adj (f 3) (f 5) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 3 5) (f.map_rel_iff.mp e)
  have h3_6 : ¬G.Adj (f 3) r := fun e => (far 3).2 e.symm
  have h3_7 : G.Adj (f 3) p := ((ps 3).mpr (by decide)).symm
  have h3_8 : G.Adj (f 3) g := ((gs 3).mpr (by decide)).symm
  have h4_5 : G.Adj (f 4) (f 5) := f.map_rel_iff.mpr (by decide)
  have h4_6 : ¬G.Adj (f 4) r := fun e => (far 4).2 e.symm
  have h4_7 : ¬G.Adj (f 4) p := fun e => (by decide : ¬(9:Nat).testBit 4=true) ((ps 4).mp e.symm)
  have h4_8 : ¬G.Adj (f 4) g := fun e => (by decide : ¬(11:Nat).testBit 4=true) ((gs 4).mp e.symm)
  have h5_6 : ¬G.Adj (f 5) r := fun e => (far 5).2 e.symm
  have h5_7 : ¬G.Adj (f 5) p := fun e => (by decide : ¬(9:Nat).testBit 5=true) ((ps 5).mp e.symm)
  have h5_8 : ¬G.Adj (f 5) g := fun e => (by decide : ¬(11:Nat).testBit 5=true) ((gs 5).mp e.symm)
  have h6_7 : G.Adj r p := rp
  have h6_8 : G.Adj r g := rg
  have h7_8 : G.Adj p g := pg
  obtain ⟨q,h6_9,h8_9,h0_9,h1_9⟩:=reply g h6_8 0 1 (by decide)
  by_cases h5_9 : G.Adj (f 5) q
  · by_cases h2_9 : G.Adj (f 2) q
    · by_cases h4_9 : G.Adj (f 4) q
      · by_cases h7_9 : G.Adj p q
        · obtain ⟨z,h6_10,h9_10,h0_10,h4_10⟩:=reply q h6_9 0 4 (by decide)
          by_cases h5_10 : G.Adj (f 5) z
          · by_cases h1_10 : G.Adj (f 1) z
            · exact Op606Pure.path6 G hp (f 0) (f 1) z r q (f 4) h0_1 h1_10 h6_10.symm h6_9 h4_9.symm h0_10 h0_6 h0_9 h0_4 h1_6 h1_9 h1_4 (fun e => h9_10 e.symm) (fun e => h4_10 e.symm) (fun e => h4_6 e.symm)
            · by_cases h2_10 : G.Adj (f 2) z
              · by_cases h8_10 : G.Adj g z
                · exact Op606Pure.path6 G hp (f 0) g z (f 2) q (f 4) h0_8 h8_10 h2_10.symm h2_9 h4_9.symm h0_10 h0_2 h0_9 h0_4 (fun e => h2_8 e.symm) h8_9 (fun e => h4_8 e.symm) (fun e => h9_10 e.symm) (fun e => h4_10 e.symm) h2_4
                · exact Op606Pure.path6 G hp g (f 1) (f 2) z (f 5) (f 4) h1_8.symm h1_2 h2_10 h5_10.symm h4_5.symm (fun e => h2_8 e.symm) h8_10 (fun e => h5_8 e.symm) (fun e => h4_8 e.symm) h1_10 h1_5 h1_4 h2_5 h2_4 (fun e => h4_10 e.symm)
              · exact Op606Pure.path6 G hp (f 2) (f 1) (f 0) (f 5) z r h1_2.symm h0_1.symm h0_5 h5_10 h6_10.symm (fun e => h0_2 e.symm) h2_5 h2_10 h2_6 h1_5 h1_10 h1_6 h0_10 h0_6 h5_6
          · by_cases h1_10 : G.Adj (f 1) z
            · exact Op606Pure.path6 G hp (f 4) (f 5) (f 0) (f 1) z r h4_5 h0_5.symm h0_1 h1_10 h6_10.symm (fun e => h0_4 e.symm) (fun e => h1_4 e.symm) h4_10 h4_6 (fun e => h1_5 e.symm) h5_10 h5_6 h0_10 h0_6 h1_6
            · exact Op606Pure.path6 G hp (f 1) (f 0) (f 5) q r z h0_1.symm h0_5 h5_9 h6_9.symm h6_10 h1_5 h1_9 h1_6 h1_10 h0_9 h0_6 h0_10 h5_6 h5_10 h9_10
        · exact Op606Pure.path6 G hp p (f 0) (f 1) (f 2) q (f 4) h0_7.symm h0_1 h1_2 h2_9 h4_9.symm (fun e => h1_7 e.symm) (fun e => h2_7 e.symm) h7_9 (fun e => h4_7 e.symm) h0_2 h0_9 h0_4 h1_9 h1_4 h2_4
      · exact Op606Pure.path6 G hp g (f 1) (f 2) q (f 5) (f 4) h1_8.symm h1_2 h2_9 h5_9.symm h4_5.symm (fun e => h2_8 e.symm) h8_9 (fun e => h5_8 e.symm) (fun e => h4_8 e.symm) h1_9 h1_5 h1_4 h2_5 h2_4 (fun e => h4_9 e.symm)
    · exact Op606Pure.path6 G hp (f 2) (f 1) (f 0) (f 5) q r h1_2.symm h0_1.symm h0_5 h5_9 h6_9.symm (fun e => h0_2 e.symm) h2_5 h2_9 h2_6 h1_5 h1_9 h1_6 h0_9 h0_6 h5_6
  · by_cases h4_9 : G.Adj (f 4) q
    · exact Op606Pure.path6 G hp (f 1) (f 0) (f 5) (f 4) q r h0_1.symm h0_5 h4_5.symm h4_9 h6_9.symm h1_5 h1_4 h1_9 h1_6 h0_4 h0_9 h0_6 h5_9 h5_6 h4_6
    · exact Op606Pure.path6 G hp (f 4) (f 5) (f 0) g r q h4_5 h0_5.symm h0_8 h6_8.symm h6_9 (fun e => h0_4 e.symm) h4_8 h4_6 h4_9 h5_8 h5_6 h5_9 h0_6 h0_9 h8_9

theorem opp_13_0 {V : Type*} {G : SimpleGraph V} (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G)
    (r p g : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i)) (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i))
    (reply : ∀ p, G.Adj r p → ∀ (a b : Fin 6), a≠b →
        ∃ q, G.Adj r q ∧ ¬G.Adj p q ∧ ¬G.Adj (f a) q ∧ ¬G.Adj (f b) q)
    (rp : G.Adj r p) (rg : G.Adj r g) (ps : Op606Force.sign f p 9)
    (gs : Op606Force.sign f g 13) (pg : ¬G.Adj p g) : False := by
  have h0_1 : G.Adj (f 0) (f 1) := f.map_rel_iff.mpr (by decide)
  have h0_2 : ¬G.Adj (f 0) (f 2) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 2) (f.map_rel_iff.mp e)
  have h0_3 : ¬G.Adj (f 0) (f 3) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 3) (f.map_rel_iff.mp e)
  have h0_4 : ¬G.Adj (f 0) (f 4) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 4) (f.map_rel_iff.mp e)
  have h0_5 : G.Adj (f 0) (f 5) := f.map_rel_iff.mpr (by decide)
  have h0_6 : ¬G.Adj (f 0) r := fun e => (far 0).2 e.symm
  have h0_7 : G.Adj (f 0) p := ((ps 0).mpr (by decide)).symm
  have h0_8 : G.Adj (f 0) g := ((gs 0).mpr (by decide)).symm
  have h1_2 : G.Adj (f 1) (f 2) := f.map_rel_iff.mpr (by decide)
  have h1_3 : ¬G.Adj (f 1) (f 3) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 3) (f.map_rel_iff.mp e)
  have h1_4 : ¬G.Adj (f 1) (f 4) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 4) (f.map_rel_iff.mp e)
  have h1_5 : ¬G.Adj (f 1) (f 5) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 5) (f.map_rel_iff.mp e)
  have h1_6 : ¬G.Adj (f 1) r := fun e => (far 1).2 e.symm
  have h1_7 : ¬G.Adj (f 1) p := fun e => (by decide : ¬(9:Nat).testBit 1=true) ((ps 1).mp e.symm)
  have h1_8 : ¬G.Adj (f 1) g := fun e => (by decide : ¬(13:Nat).testBit 1=true) ((gs 1).mp e.symm)
  have h2_3 : G.Adj (f 2) (f 3) := f.map_rel_iff.mpr (by decide)
  have h2_4 : ¬G.Adj (f 2) (f 4) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 2 4) (f.map_rel_iff.mp e)
  have h2_5 : ¬G.Adj (f 2) (f 5) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 2 5) (f.map_rel_iff.mp e)
  have h2_6 : ¬G.Adj (f 2) r := fun e => (far 2).2 e.symm
  have h2_7 : ¬G.Adj (f 2) p := fun e => (by decide : ¬(9:Nat).testBit 2=true) ((ps 2).mp e.symm)
  have h2_8 : G.Adj (f 2) g := ((gs 2).mpr (by decide)).symm
  have h3_4 : G.Adj (f 3) (f 4) := f.map_rel_iff.mpr (by decide)
  have h3_5 : ¬G.Adj (f 3) (f 5) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 3 5) (f.map_rel_iff.mp e)
  have h3_6 : ¬G.Adj (f 3) r := fun e => (far 3).2 e.symm
  have h3_7 : G.Adj (f 3) p := ((ps 3).mpr (by decide)).symm
  have h3_8 : G.Adj (f 3) g := ((gs 3).mpr (by decide)).symm
  have h4_5 : G.Adj (f 4) (f 5) := f.map_rel_iff.mpr (by decide)
  have h4_6 : ¬G.Adj (f 4) r := fun e => (far 4).2 e.symm
  have h4_7 : ¬G.Adj (f 4) p := fun e => (by decide : ¬(9:Nat).testBit 4=true) ((ps 4).mp e.symm)
  have h4_8 : ¬G.Adj (f 4) g := fun e => (by decide : ¬(13:Nat).testBit 4=true) ((gs 4).mp e.symm)
  have h5_6 : ¬G.Adj (f 5) r := fun e => (far 5).2 e.symm
  have h5_7 : ¬G.Adj (f 5) p := fun e => (by decide : ¬(9:Nat).testBit 5=true) ((ps 5).mp e.symm)
  have h5_8 : ¬G.Adj (f 5) g := fun e => (by decide : ¬(13:Nat).testBit 5=true) ((gs 5).mp e.symm)
  have h6_7 : G.Adj r p := rp
  have h6_8 : G.Adj r g := rg
  have h7_8 : ¬G.Adj p g := pg
  obtain ⟨q,h6_9,h8_9,h2_9,h3_9⟩:=reply g h6_8 2 3 (by decide)
  by_cases h4_9 : G.Adj (f 4) q
  · by_cases h1_9 : G.Adj (f 1) q
    · by_cases h5_9 : G.Adj (f 5) q
      · by_cases h7_9 : G.Adj p q
        · by_cases h0_9 : G.Adj (f 0) q
          · obtain ⟨z,h6_10,h9_10,h2_10,h4_10⟩:=reply q h6_9 2 4 (by decide)
            by_cases h3_10 : G.Adj (f 3) z
            · by_cases h5_10 : G.Adj (f 5) z
              · by_cases h8_10 : G.Adj g z
                · by_cases h1_10 : G.Adj (f 1) z
                  · by_cases h7_10 : G.Adj p z
                    · exact Op606Pure.path6 G hp (f 2) g z p q (f 4) h2_8 h8_10 h7_10.symm h7_9 h4_9.symm h2_10 h2_7 h2_9 h2_4 (fun e => h7_8 e.symm) h8_9 (fun e => h4_8 e.symm) (fun e => h9_10 e.symm) (fun e => h4_10 e.symm) (fun e => h4_7 e.symm)
                    · exact Op606Pure.path6 G hp (f 2) g z (f 5) q p h2_8 h8_10 h5_10.symm h5_9 h7_9.symm h2_10 h2_5 h2_9 h2_7 (fun e => h5_8 e.symm) h8_9 (fun e => h7_8 e.symm) (fun e => h9_10 e.symm) (fun e => h7_10 e.symm) h5_7
                  · exact Op606Pure.path6 G hp (f 1) (f 2) g z (f 5) (f 4) h1_2 h2_8 h8_10 h5_10.symm h4_5.symm h1_8 h1_10 h1_5 h1_4 h2_10 h2_5 h2_4 (fun e => h5_8 e.symm) (fun e => h4_8 e.symm) (fun e => h4_10 e.symm)
                · exact Op606Pure.path6 G hp (f 2) g r z (f 5) (f 4) h2_8 h6_8.symm h6_10 h5_10.symm h4_5.symm h2_6 h2_10 h2_5 h2_4 h8_10 (fun e => h5_8 e.symm) (fun e => h4_8 e.symm) (fun e => h5_6 e.symm) (fun e => h4_6 e.symm) (fun e => h4_10 e.symm)
              · exact Op606Pure.path6 G hp (f 2) (f 3) z r q (f 5) h2_3 h3_10 h6_10.symm h6_9 h5_9.symm h2_10 h2_6 h2_9 h2_5 h3_6 h3_9 h3_5 (fun e => h9_10 e.symm) (fun e => h5_10 e.symm) (fun e => h5_6 e.symm)
            · exact Op606Pure.path6 G hp (f 2) (f 3) (f 4) q r z h2_3 h3_4 h4_9 h6_9.symm h6_10 h2_4 h2_9 h2_6 h2_10 h3_9 h3_6 h3_10 h4_6 h4_10 h9_10
          · exact Op606Pure.path6 G hp (f 2) g (f 0) p q (f 4) h2_8 h0_8.symm h0_7 h7_9 h4_9.symm (fun e => h0_2 e.symm) h2_7 h2_9 h2_4 (fun e => h7_8 e.symm) h8_9 (fun e => h4_8 e.symm) h0_9 h0_4 (fun e => h4_7 e.symm)
        · exact Op606Pure.path6 G hp p (f 3) (f 2) (f 1) q (f 5) h3_7.symm h2_3.symm h1_2.symm h1_9 h5_9.symm (fun e => h2_7 e.symm) (fun e => h1_7 e.symm) h7_9 (fun e => h5_7 e.symm) (fun e => h1_3 e.symm) h3_9 h3_5 h2_9 h2_5 h1_5
      · exact Op606Pure.path6 G hp g (f 2) (f 1) q (f 4) (f 5) h2_8.symm h1_2.symm h1_9 h4_9.symm h4_5 (fun e => h1_8 e.symm) h8_9 (fun e => h4_8 e.symm) (fun e => h5_8 e.symm) h2_9 h2_4 h2_5 h1_4 h1_5 (fun e => h5_9 e.symm)
    · exact Op606Pure.path6 G hp (f 1) (f 2) (f 3) (f 4) q r h1_2 h2_3 h3_4 h4_9 h6_9.symm h1_3 h1_4 h1_9 h1_6 h2_4 h2_9 h2_6 h3_9 h3_6 h4_6
  · by_cases h5_9 : G.Adj (f 5) q
    · exact Op606Pure.path6 G hp (f 2) (f 3) (f 4) (f 5) q r h2_3 h3_4 h4_5 h5_9 h6_9.symm h2_4 h2_5 h2_9 h2_6 h3_5 h3_9 h3_6 h4_9 h4_6 h5_6
    · exact Op606Pure.path6 G hp (f 5) (f 4) (f 3) g r q h4_5.symm h3_4.symm h3_8 h6_8.symm h6_9 (fun e => h3_5 e.symm) h5_8 h5_6 h5_9 h4_8 h4_6 h4_9 h3_6 h3_9 h8_9

theorem opp_13_1 {V : Type*} {G : SimpleGraph V} (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G)
    (r p g : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i)) (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i))
    (reply : ∀ p, G.Adj r p → ∀ (a b : Fin 6), a≠b →
        ∃ q, G.Adj r q ∧ ¬G.Adj p q ∧ ¬G.Adj (f a) q ∧ ¬G.Adj (f b) q)
    (rp : G.Adj r p) (rg : G.Adj r g) (ps : Op606Force.sign f p 9)
    (gs : Op606Force.sign f g 13) (pg : G.Adj p g) : False := by
  have h0_1 : G.Adj (f 0) (f 1) := f.map_rel_iff.mpr (by decide)
  have h0_2 : ¬G.Adj (f 0) (f 2) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 2) (f.map_rel_iff.mp e)
  have h0_3 : ¬G.Adj (f 0) (f 3) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 3) (f.map_rel_iff.mp e)
  have h0_4 : ¬G.Adj (f 0) (f 4) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 4) (f.map_rel_iff.mp e)
  have h0_5 : G.Adj (f 0) (f 5) := f.map_rel_iff.mpr (by decide)
  have h0_6 : ¬G.Adj (f 0) r := fun e => (far 0).2 e.symm
  have h0_7 : G.Adj (f 0) p := ((ps 0).mpr (by decide)).symm
  have h0_8 : G.Adj (f 0) g := ((gs 0).mpr (by decide)).symm
  have h1_2 : G.Adj (f 1) (f 2) := f.map_rel_iff.mpr (by decide)
  have h1_3 : ¬G.Adj (f 1) (f 3) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 3) (f.map_rel_iff.mp e)
  have h1_4 : ¬G.Adj (f 1) (f 4) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 4) (f.map_rel_iff.mp e)
  have h1_5 : ¬G.Adj (f 1) (f 5) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 5) (f.map_rel_iff.mp e)
  have h1_6 : ¬G.Adj (f 1) r := fun e => (far 1).2 e.symm
  have h1_7 : ¬G.Adj (f 1) p := fun e => (by decide : ¬(9:Nat).testBit 1=true) ((ps 1).mp e.symm)
  have h1_8 : ¬G.Adj (f 1) g := fun e => (by decide : ¬(13:Nat).testBit 1=true) ((gs 1).mp e.symm)
  have h2_3 : G.Adj (f 2) (f 3) := f.map_rel_iff.mpr (by decide)
  have h2_4 : ¬G.Adj (f 2) (f 4) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 2 4) (f.map_rel_iff.mp e)
  have h2_5 : ¬G.Adj (f 2) (f 5) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 2 5) (f.map_rel_iff.mp e)
  have h2_6 : ¬G.Adj (f 2) r := fun e => (far 2).2 e.symm
  have h2_7 : ¬G.Adj (f 2) p := fun e => (by decide : ¬(9:Nat).testBit 2=true) ((ps 2).mp e.symm)
  have h2_8 : G.Adj (f 2) g := ((gs 2).mpr (by decide)).symm
  have h3_4 : G.Adj (f 3) (f 4) := f.map_rel_iff.mpr (by decide)
  have h3_5 : ¬G.Adj (f 3) (f 5) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 3 5) (f.map_rel_iff.mp e)
  have h3_6 : ¬G.Adj (f 3) r := fun e => (far 3).2 e.symm
  have h3_7 : G.Adj (f 3) p := ((ps 3).mpr (by decide)).symm
  have h3_8 : G.Adj (f 3) g := ((gs 3).mpr (by decide)).symm
  have h4_5 : G.Adj (f 4) (f 5) := f.map_rel_iff.mpr (by decide)
  have h4_6 : ¬G.Adj (f 4) r := fun e => (far 4).2 e.symm
  have h4_7 : ¬G.Adj (f 4) p := fun e => (by decide : ¬(9:Nat).testBit 4=true) ((ps 4).mp e.symm)
  have h4_8 : ¬G.Adj (f 4) g := fun e => (by decide : ¬(13:Nat).testBit 4=true) ((gs 4).mp e.symm)
  have h5_6 : ¬G.Adj (f 5) r := fun e => (far 5).2 e.symm
  have h5_7 : ¬G.Adj (f 5) p := fun e => (by decide : ¬(9:Nat).testBit 5=true) ((ps 5).mp e.symm)
  have h5_8 : ¬G.Adj (f 5) g := fun e => (by decide : ¬(13:Nat).testBit 5=true) ((gs 5).mp e.symm)
  have h6_7 : G.Adj r p := rp
  have h6_8 : G.Adj r g := rg
  have h7_8 : G.Adj p g := pg
  obtain ⟨q,h6_9,h8_9,h2_9,h3_9⟩:=reply g h6_8 2 3 (by decide)
  by_cases h4_9 : G.Adj (f 4) q
  · by_cases h1_9 : G.Adj (f 1) q
    · by_cases h5_9 : G.Adj (f 5) q
      · by_cases h7_9 : G.Adj p q
        · by_cases h0_9 : G.Adj (f 0) q
          · obtain ⟨z,h6_10,h9_10,h2_10,h5_10⟩:=reply q h6_9 2 5 (by decide)
            by_cases h4_10 : G.Adj (f 4) z
            · by_cases h1_10 : G.Adj (f 1) z
              · by_cases h8_10 : G.Adj g z
                · by_cases h3_10 : G.Adj (f 3) z
                  · exact Op606Pure.path6 G hp (f 2) (f 3) z r q (f 5) h2_3 h3_10 h6_10.symm h6_9 h5_9.symm h2_10 h2_6 h2_9 h2_5 h3_6 h3_9 h3_5 (fun e => h9_10 e.symm) (fun e => h5_10 e.symm) (fun e => h5_6 e.symm)
                  · exact Op606Pure.path6 G hp (f 5) q (f 1) z g (f 3) h5_9 h1_9.symm h1_10 h8_10.symm h3_8.symm (fun e => h1_5 e.symm) h5_10 h5_8 (fun e => h3_5 e.symm) h9_10 (fun e => h8_9 e.symm) (fun e => h3_9 e.symm) h1_8 h1_3 (fun e => h3_10 e.symm)
                · exact Op606Pure.path6 G hp g (f 2) (f 1) z (f 4) (f 5) h2_8.symm h1_2.symm h1_10 h4_10.symm h4_5 (fun e => h1_8 e.symm) h8_10 (fun e => h4_8 e.symm) (fun e => h5_8 e.symm) h2_10 h2_4 h2_5 h1_4 h1_5 (fun e => h5_10 e.symm)
              · by_cases h8_10 : G.Adj g z
                · exact Op606Pure.path6 G hp (f 1) (f 2) g z (f 4) (f 5) h1_2 h2_8 h8_10 h4_10.symm h4_5 h1_8 h1_10 h1_4 h1_5 h2_10 h2_4 h2_5 (fun e => h4_8 e.symm) (fun e => h5_8 e.symm) (fun e => h5_10 e.symm)
                · exact Op606Pure.path6 G hp (f 1) (f 2) g r z (f 4) h1_2 h2_8 h6_8.symm h6_10 h4_10.symm h1_8 h1_6 h1_10 h1_4 h2_6 h2_10 h2_4 h8_10 (fun e => h4_8 e.symm) (fun e => h4_6 e.symm)
            · by_cases h3_10 : G.Adj (f 3) z
              · exact Op606Pure.path6 G hp (f 2) (f 3) z r q (f 5) h2_3 h3_10 h6_10.symm h6_9 h5_9.symm h2_10 h2_6 h2_9 h2_5 h3_6 h3_9 h3_5 (fun e => h9_10 e.symm) (fun e => h5_10 e.symm) (fun e => h5_6 e.symm)
              · exact Op606Pure.path6 G hp (f 2) (f 3) (f 4) q r z h2_3 h3_4 h4_9 h6_9.symm h6_10 h2_4 h2_9 h2_6 h2_10 h3_9 h3_6 h3_10 h4_6 h4_10 h9_10
          · obtain ⟨z,h6_10,h9_10,h0_10,h5_10⟩:=reply q h6_9 0 5 (by decide)
            by_cases h4_10 : G.Adj (f 4) z
            · by_cases h2_10 : G.Adj (f 2) z
              · exact Op606Pure.path6 G hp (f 0) (f 5) q r z (f 2) h0_5 h5_9 h6_9.symm h6_10 h2_10.symm h0_9 h0_6 h0_10 h0_2 h5_6 h5_10 (fun e => h2_5 e.symm) h9_10 (fun e => h2_9 e.symm) (fun e => h2_6 e.symm)
              · by_cases h1_10 : G.Adj (f 1) z
                · by_cases h8_10 : G.Adj g z
                  · by_cases h3_10 : G.Adj (f 3) z
                    · exact Op606Pure.path6 G hp (f 0) (f 5) q r z (f 3) h0_5 h5_9 h6_9.symm h6_10 h3_10.symm h0_9 h0_6 h0_10 h0_3 h5_6 h5_10 (fun e => h3_5 e.symm) h9_10 (fun e => h3_9 e.symm) (fun e => h3_6 e.symm)
                    · exact Op606Pure.path6 G hp (f 5) q (f 1) z g (f 3) h5_9 h1_9.symm h1_10 h8_10.symm h3_8.symm (fun e => h1_5 e.symm) h5_10 h5_8 (fun e => h3_5 e.symm) h9_10 (fun e => h8_9 e.symm) (fun e => h3_9 e.symm) h1_8 h1_3 (fun e => h3_10 e.symm)
                  · exact Op606Pure.path6 G hp (f 2) g (f 0) (f 5) (f 4) z h2_8 h0_8.symm h0_5 h4_5.symm h4_10 (fun e => h0_2 e.symm) h2_5 h2_4 h2_10 (fun e => h5_8 e.symm) (fun e => h4_8 e.symm) h8_10 h0_4 h0_10 h5_10
                · exact Op606Pure.path6 G hp (f 2) (f 1) (f 0) (f 5) (f 4) z h1_2.symm h0_1.symm h0_5 h4_5.symm h4_10 (fun e => h0_2 e.symm) h2_5 h2_4 h2_10 h1_5 h1_4 h1_10 h0_4 h0_10 h5_10
            · by_cases h3_10 : G.Adj (f 3) z
              · exact Op606Pure.path6 G hp (f 0) (f 5) (f 4) (f 3) z r h0_5 h4_5.symm h3_4.symm h3_10 h6_10.symm h0_4 h0_3 h0_10 h0_6 (fun e => h3_5 e.symm) h5_10 h5_6 h4_10 h4_6 h3_6
              · by_cases h2_10 : G.Adj (f 2) z
                · exact Op606Pure.path6 G hp (f 0) (f 5) (f 4) (f 3) (f 2) z h0_5 h4_5.symm h3_4.symm h2_3.symm h2_10 h0_4 h0_3 h0_2 h0_10 (fun e => h3_5 e.symm) (fun e => h2_5 e.symm) h5_10 (fun e => h2_4 e.symm) h4_10 h3_10
                · exact Op606Pure.path6 G hp (f 2) (f 3) (f 4) q r z h2_3 h3_4 h4_9 h6_9.symm h6_10 h2_4 h2_9 h2_6 h2_10 h3_9 h3_6 h3_10 h4_6 h4_10 h9_10
        · exact Op606Pure.path6 G hp p (f 3) (f 2) (f 1) q (f 5) h3_7.symm h2_3.symm h1_2.symm h1_9 h5_9.symm (fun e => h2_7 e.symm) (fun e => h1_7 e.symm) h7_9 (fun e => h5_7 e.symm) (fun e => h1_3 e.symm) h3_9 h3_5 h2_9 h2_5 h1_5
      · exact Op606Pure.path6 G hp g (f 2) (f 1) q (f 4) (f 5) h2_8.symm h1_2.symm h1_9 h4_9.symm h4_5 (fun e => h1_8 e.symm) h8_9 (fun e => h4_8 e.symm) (fun e => h5_8 e.symm) h2_9 h2_4 h2_5 h1_4 h1_5 (fun e => h5_9 e.symm)
    · exact Op606Pure.path6 G hp (f 1) (f 2) (f 3) (f 4) q r h1_2 h2_3 h3_4 h4_9 h6_9.symm h1_3 h1_4 h1_9 h1_6 h2_4 h2_9 h2_6 h3_9 h3_6 h4_6
  · by_cases h5_9 : G.Adj (f 5) q
    · exact Op606Pure.path6 G hp (f 2) (f 3) (f 4) (f 5) q r h2_3 h3_4 h4_5 h5_9 h6_9.symm h2_4 h2_5 h2_9 h2_6 h3_5 h3_9 h3_6 h4_9 h4_6 h5_6
    · exact Op606Pure.path6 G hp (f 5) (f 4) (f 3) g r q h4_5.symm h3_4.symm h3_8 h6_8.symm h6_9 (fun e => h3_5 e.symm) h5_8 h5_6 h5_9 h4_8 h4_6 h4_9 h3_6 h3_9 h8_9

theorem opp_15_0 {V : Type*} {G : SimpleGraph V} (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G)
    (r p g : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i)) (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i))
    (reply : ∀ p, G.Adj r p → ∀ (a b : Fin 6), a≠b →
        ∃ q, G.Adj r q ∧ ¬G.Adj p q ∧ ¬G.Adj (f a) q ∧ ¬G.Adj (f b) q)
    (rp : G.Adj r p) (rg : G.Adj r g) (ps : Op606Force.sign f p 9)
    (gs : Op606Force.sign f g 15) (pg : ¬G.Adj p g) : False := by
  have h0_1 : G.Adj (f 0) (f 1) := f.map_rel_iff.mpr (by decide)
  have h0_2 : ¬G.Adj (f 0) (f 2) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 2) (f.map_rel_iff.mp e)
  have h0_3 : ¬G.Adj (f 0) (f 3) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 3) (f.map_rel_iff.mp e)
  have h0_4 : ¬G.Adj (f 0) (f 4) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 0 4) (f.map_rel_iff.mp e)
  have h0_5 : G.Adj (f 0) (f 5) := f.map_rel_iff.mpr (by decide)
  have h0_6 : ¬G.Adj (f 0) r := fun e => (far 0).2 e.symm
  have h0_7 : G.Adj (f 0) p := ((ps 0).mpr (by decide)).symm
  have h0_8 : G.Adj (f 0) g := ((gs 0).mpr (by decide)).symm
  have h1_2 : G.Adj (f 1) (f 2) := f.map_rel_iff.mpr (by decide)
  have h1_3 : ¬G.Adj (f 1) (f 3) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 3) (f.map_rel_iff.mp e)
  have h1_4 : ¬G.Adj (f 1) (f 4) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 4) (f.map_rel_iff.mp e)
  have h1_5 : ¬G.Adj (f 1) (f 5) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 1 5) (f.map_rel_iff.mp e)
  have h1_6 : ¬G.Adj (f 1) r := fun e => (far 1).2 e.symm
  have h1_7 : ¬G.Adj (f 1) p := fun e => (by decide : ¬(9:Nat).testBit 1=true) ((ps 1).mp e.symm)
  have h1_8 : G.Adj (f 1) g := ((gs 1).mpr (by decide)).symm
  have h2_3 : G.Adj (f 2) (f 3) := f.map_rel_iff.mpr (by decide)
  have h2_4 : ¬G.Adj (f 2) (f 4) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 2 4) (f.map_rel_iff.mp e)
  have h2_5 : ¬G.Adj (f 2) (f 5) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 2 5) (f.map_rel_iff.mp e)
  have h2_6 : ¬G.Adj (f 2) r := fun e => (far 2).2 e.symm
  have h2_7 : ¬G.Adj (f 2) p := fun e => (by decide : ¬(9:Nat).testBit 2=true) ((ps 2).mp e.symm)
  have h2_8 : G.Adj (f 2) g := ((gs 2).mpr (by decide)).symm
  have h3_4 : G.Adj (f 3) (f 4) := f.map_rel_iff.mpr (by decide)
  have h3_5 : ¬G.Adj (f 3) (f 5) := fun e => (by decide : ¬(SimpleGraph.cycleGraph 6).Adj 3 5) (f.map_rel_iff.mp e)
  have h3_6 : ¬G.Adj (f 3) r := fun e => (far 3).2 e.symm
  have h3_7 : G.Adj (f 3) p := ((ps 3).mpr (by decide)).symm
  have h3_8 : G.Adj (f 3) g := ((gs 3).mpr (by decide)).symm
  have h4_5 : G.Adj (f 4) (f 5) := f.map_rel_iff.mpr (by decide)
  have h4_6 : ¬G.Adj (f 4) r := fun e => (far 4).2 e.symm
  have h4_7 : ¬G.Adj (f 4) p := fun e => (by decide : ¬(9:Nat).testBit 4=true) ((ps 4).mp e.symm)
  have h4_8 : ¬G.Adj (f 4) g := fun e => (by decide : ¬(15:Nat).testBit 4=true) ((gs 4).mp e.symm)
  have h5_6 : ¬G.Adj (f 5) r := fun e => (far 5).2 e.symm
  have h5_7 : ¬G.Adj (f 5) p := fun e => (by decide : ¬(9:Nat).testBit 5=true) ((ps 5).mp e.symm)
  have h5_8 : ¬G.Adj (f 5) g := fun e => (by decide : ¬(15:Nat).testBit 5=true) ((gs 5).mp e.symm)
  have h6_7 : G.Adj r p := rp
  have h6_8 : G.Adj r g := rg
  have h7_8 : ¬G.Adj p g := pg
  obtain ⟨q,h6_9,h8_9,h0_9,h1_9⟩:=reply g h6_8 0 1 (by decide)
  by_cases h5_9 : G.Adj (f 5) q
  · by_cases h2_9 : G.Adj (f 2) q
    · by_cases h4_9 : G.Adj (f 4) q
      · by_cases h7_9 : G.Adj p q
        · by_cases h3_9 : G.Adj (f 3) q
          · obtain ⟨z,h6_10,h9_10,h0_10,h4_10⟩:=reply q h6_9 0 4 (by decide)
            by_cases h1_10 : G.Adj (f 1) z
            · exact Op606Pure.path6 G hp (f 0) (f 1) z r q (f 4) h0_1 h1_10 h6_10.symm h6_9 h4_9.symm h0_10 h0_6 h0_9 h0_4 h1_6 h1_9 h1_4 (fun e => h9_10 e.symm) (fun e => h4_10 e.symm) (fun e => h4_6 e.symm)
            · by_cases h5_10 : G.Adj (f 5) z
              · by_cases h2_10 : G.Adj (f 2) z
                · by_cases h8_10 : G.Adj g z
                  · by_cases h7_10 : G.Adj p z
                    · exact Op606Pure.path6 G hp (f 1) g z p q (f 4) h1_8 h8_10 h7_10.symm h7_9 h4_9.symm h1_10 h1_7 h1_9 h1_4 (fun e => h7_8 e.symm) h8_9 (fun e => h4_8 e.symm) (fun e => h9_10 e.symm) (fun e => h4_10 e.symm) (fun e => h4_7 e.symm)
                    · exact Op606Pure.path6 G hp (f 4) q p (f 0) g z h4_9 h7_9.symm h0_7.symm h0_8 h8_10 h4_7 (fun e => h0_4 e.symm) h4_8 h4_10 (fun e => h0_9 e.symm) (fun e => h8_9 e.symm) h9_10 h7_8 h7_10 h0_10
                  · exact Op606Pure.path6 G hp (f 1) g r z (f 5) (f 4) h1_8 h6_8.symm h6_10 h5_10.symm h4_5.symm h1_6 h1_10 h1_5 h1_4 h8_10 (fun e => h5_8 e.symm) (fun e => h4_8 e.symm) (fun e => h5_6 e.symm) (fun e => h4_6 e.symm) (fun e => h4_10 e.symm)
                · exact Op606Pure.path6 G hp (f 2) (f 1) (f 0) (f 5) z r h1_2.symm h0_1.symm h0_5 h5_10 h6_10.symm (fun e => h0_2 e.symm) h2_5 h2_10 h2_6 h1_5 h1_10 h1_6 h0_10 h0_6 h5_6
              · exact Op606Pure.path6 G hp (f 1) (f 0) (f 5) q r z h0_1.symm h0_5 h5_9 h6_9.symm h6_10 h1_5 h1_9 h1_6 h1_10 h0_9 h0_6 h0_10 h5_6 h5_10 h9_10
          · exact Op606Pure.path6 G hp (f 1) g (f 3) p q (f 5) h1_8 h3_8.symm h3_7 h7_9 h5_9.symm h1_3 h1_7 h1_9 h1_5 (fun e => h7_8 e.symm) h8_9 (fun e => h5_8 e.symm) h3_9 h3_5 (fun e => h5_7 e.symm)
        · exact Op606Pure.path6 G hp p (f 0) (f 1) (f 2) q (f 4) h0_7.symm h0_1 h1_2 h2_9 h4_9.symm (fun e => h1_7 e.symm) (fun e => h2_7 e.symm) h7_9 (fun e => h4_7 e.symm) h0_2 h0_9 h0_4 h1_9 h1_4 h2_4
      · exact Op606Pure.path6 G hp (f 1) g r q (f 5) (f 4) h1_8 h6_8.symm h6_9 h5_9.symm h4_5.symm h1_6 h1_9 h1_5 h1_4 h8_9 (fun e => h5_8 e.symm) (fun e => h4_8 e.symm) (fun e => h5_6 e.symm) (fun e => h4_6 e.symm) (fun e => h4_9 e.symm)
    · exact Op606Pure.path6 G hp (f 2) (f 1) (f 0) (f 5) q r h1_2.symm h0_1.symm h0_5 h5_9 h6_9.symm (fun e => h0_2 e.symm) h2_5 h2_9 h2_6 h1_5 h1_9 h1_6 h0_9 h0_6 h5_6
  · by_cases h4_9 : G.Adj (f 4) q
    · exact Op606Pure.path6 G hp (f 1) (f 0) (f 5) (f 4) q r h0_1.symm h0_5 h4_5.symm h4_9 h6_9.symm h1_5 h1_4 h1_9 h1_6 h0_4 h0_9 h0_6 h5_9 h5_6 h4_6
    · exact Op606Pure.path6 G hp (f 4) (f 5) (f 0) g r q h4_5 h0_5.symm h0_8 h6_8.symm h6_9 (fun e => h0_4 e.symm) h4_8 h4_6 h4_9 h5_8 h5_6 h5_9 h0_6 h0_9 h8_9

end Op606Impure

namespace Op606Impure

theorem two_sites {V : Type*} {G : SimpleGraph V} (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G)
    (r : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i)) (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i))
    (lose : ¬CopsCanWinFrom G 3 (Op606Rotation.block f) r) (p : V) (rp : G.Adj r p) (a b : Fin 6) (ne : a≠b) :
    ∃ q, G.Adj r q ∧ ¬G.Adj p q ∧ ¬G.Adj (f a) q ∧ ¬G.Adj (f b) q := by
  let S := ((Finset.univ : Finset (Fin 6)).erase a).erase b
  have size : ∀ a b : Fin 6, a≠b → ((Finset.univ.erase a).erase b).card=4 := by decide
  obtain ⟨q,rq,_,pq,subset⟩:=pk_free_hole_singleton_loss_exit_on_any_four_sites G (by decide) hp f r far single lose S (size a b ne) p rp
  refine ⟨q,rq,pq,fun e => ?_,fun e => ?_⟩
  · exact (Finset.notMem_erase a _) (Finset.mem_erase.mp (subset a e.symm)).2
  · exact (Finset.notMem_erase b _) (subset b e.symm)

end Op606Impure

theorem pk_free_six_hole_singleton_deep_robber_of_three_contacts_with_antipodes {V : Type*}
    (G : SimpleGraph V) (hc : G.Connected) (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G)
    (r : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i)) (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i))
    (y : V) (ry : G.Adj r y) (a t : Fin 6) (ta : t≠a) (tb : t≠3+a)
    (sig : ∀ i : Fin 6, G.Adj y (f i) ↔ i=a ∨ i=3+a ∨ i=t) :
    CopsCanWinFrom G 3 (Op606Rotation.block f) r := by
  classical
  by_contra lose
  have turn : ∀ a t : Fin 6, t≠a → t≠3+a → ∃ s : Fin 6,
      (∀ j : Fin 6, (j+s=a ∨ j+s=3+a ∨ j+s=t) ↔ (11 : Nat).testBit j.val=true) ∨
      (∀ j : Fin 6, (j+s=a ∨ j+s=3+a ∨ j+s=t) ↔ (13 : Nat).testBit j.val=true) := by decide
  obtain ⟨s,shapes⟩:=turn a t ta tb
  let g:=Op606Rotation.turn f s
  have far' (i : Fin 6) : r≠g i ∧ ¬G.Adj r (g i) := far (i+s)
  have single' z (e : G.Adj r z) : ∃ j, G.Adj z (g j) := by
    obtain ⟨j,h⟩:=single z e
    exact ⟨j-s,by change G.Adj z (f (j-s+s)); simpa only [sub_add_cancel] using h⟩
  have lost:=Op606GateCount.turn_loses G (by decide) hp f r far single lose s
  obtain ⟨p,rp,ps⟩:=Op606Force.pure_zero hc hp g r far' single' lost
  have reply := Op606Impure.two_sites hp g r far' single' lost
  rcases shapes with h|h
  · have ys : Op606Force.sign g y 11 := fun j => (sig (j+s)).trans (h j)
    by_cases py : G.Adj p y
    · exact Op606Impure.opp_11_1 hp g r p y far' single' reply rp ry ps ys py
    · exact Op606Impure.opp_11_0 hp g r p y far' single' reply rp ry ps ys py
  · have ys : Op606Force.sign g y 13 := fun j => (sig (j+s)).trans (h j)
    by_cases py : G.Adj p y
    · exact Op606Impure.opp_13_1 hp g r p y far' single' reply rp ry ps ys py
    · exact Op606Impure.opp_13_0 hp g r p y far' single' reply rp ry ps ys py
