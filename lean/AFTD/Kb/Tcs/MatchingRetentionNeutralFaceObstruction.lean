import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionOneMixed
import AFTD.Kb.Tcs.MatchingRetentionFixedPivotObstruction
import AFTD.Kb.Tcs.MatchingRetentionOrientationObstruction

/-!
# matching_retention_neutral_face_obstruction

Topic: combinatorics   Node: 992af71574db

Provenance: helper lemma. IN-3269. OP-4566, arXiv:1801.05471 Conjecture 3. Experiments 88818 and 88823. Refutes the whole-face condition, leaving the count in the block budget open.

There exists a hypergraph H on nine vertices with every edge of size at least three and with no three pairwise disjoint edges, such that the complement of each edge-free set contains two disjoint edges. For every partition of the vertices into two blocks each containing an edge, there exists X containing two disjoint edges such that for every partition of X into two parts each containing an edge, neither part contains an edge lying wholly in one block but the complement in the nine-vertex set of at least one part contains an edge lying wholly in one block.
-/

namespace Retain.RingCuts
open Finset Retain.Fixed

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def pureAt (H : Finset (Finset Pt)) (B U : Finset Pt) : Prop :=
  Pack H (U ∩ B) 1 ∨ Pack H (U ∩ Bᶜ) 1

def hit (b u : ℕ) : Bool := single (u &&& b) || single (u &&& opp b)

lemma hit_iff {b : ℕ} (hb : Retain.Fixed.small b) (u : ℕ) : hit b u = true ↔ pureAt F (decode b) (decode u) := by
  have help (x : ℕ) (hx : Retain.Fixed.small x) : single (u &&& x) = true ↔
      Pack F (decode u ∩ decode x) 1 := by
    have hs : Retain.Fixed.small (u &&& x) := by
      apply lim
      intro i hi'
      simp [Nat.testBit_and,hi hx hi']
    rw [single_iff hs,show decode (u &&& x) = decode u ∩ decode x by
      ext v; simp [mem_d,Nat.testBit_and]]
  rw [hit, Bool.or_eq_true, help b hb, help (opp b) (opp_small hb), opp_d]
  rfl

lemma cross (B : Finset Pt) (hl : Pack F B 1) (hr : Pack F Bᶜ 1) :
    ∃ p ∈ pairs, ¬ pureAt F B (decode p.1) ∧ ¬ pureAt F B (decode p.2) ∧
      (pureAt F B (decode p.1)ᶜ ∨ pureAt F B (decode p.2)ᶜ) := by
  have tab : ∀ i : Fin 512, single i.val = true → single (opp i.val) = true →
      ∃ p ∈ pairs, hit i.val p.1 = false ∧ hit i.val p.2 = false ∧
        (hit i.val (opp p.1) = true ∨ hit i.val (opp p.2) = true) := by decide +kernel
  obtain ⟨b,hb,rfl⟩ := decode_surj B
  rw [← opp_d] at hr
  obtain ⟨p,hp,x,y,z⟩ := tab ⟨b,hb⟩ ((single_iff hb).mpr hl)
      ((single_iff (opp_small hb)).mpr hr)
  refine ⟨p,hp,?_,?_,?_⟩
  · rw [← hit_iff hb,x]
    decide
  · rw [← hit_iff hb,y]
    decide
  · rw [← opp_d,← opp_d,← hit_iff hb,← hit_iff hb]
    exact z

end Retain.RingCuts

open Finset Retain Retain.Fixed Retain.RingCuts

theorem matching_retention_neutral_face_obstruction :
    ∃ H : Finset (Finset (Fin 9)), (∀ e ∈ H, 3 ≤ e.card) ∧ ¬ Pack H univ 3 ∧
      (∀ X, ¬ Pack H X 1 → Pack H Xᶜ 2) ∧
      ∀ B, Pack H B 1 → Pack H Bᶜ 1 →
        ∃ X, Pack H X 2 ∧ ∀ U ⊆ X, Pack H U 1 → Pack H (X \ U) 1 →
          ¬ pureAt H B U ∧ ¬ pureAt H B (X \ U) ∧
            (pureAt H B Uᶜ ∨ pureAt H B (X \ U)ᶜ) := by
  refine ⟨F,card_min,cap,fun X => (saturate X).mp,?_⟩
  intro B hl hr
  obtain ⟨⟨a,b⟩,h,x,y,z⟩ := Retain.RingCuts.cross B hl hr
  obtain ⟨X,hX,hp⟩ := Retain.RingCuts.link h
  refine ⟨X,hX,?_⟩
  intro U hs h1 h2
  rcases hp U hs h1 h2 with ⟨r,s⟩|⟨r,s⟩
  · rw [s,r]
    exact ⟨x,y,z⟩
  · rw [s,r]
    exact ⟨y,x,z.symm⟩
