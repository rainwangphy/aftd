import AFTD.Prelude
import AFTD.Kb.Tcs.GraphIsDCut

/-!
# two_root_zero_misalignment_counterexample

Topic: graphs   Node: c396c6baf1bc

Provenance: original. Related work: A counterexample to a proposed strengthening of the rooted reduction for OP-2092, motivated by arXiv:2611.26556; experiments 48942 and 48943.

There is a simple graph on nine vertices with distinct nonadjacent roots 0 and 1, every other vertex has degree at least three, and every noncubic nonroot is adjacent to a root. No 2-cut avoids both roots, and seven times its number of edges is less than fifteen times seven plus eight. It has a 2-cut separating the roots with at most one crossing edge incident to each root, but every such cut places some noncubic nonroot adjacent to exactly one root on the opposite side from that root.
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace TwoRootZeroAlignment1467
open Finset

def edges : Finset (Sym2 (Fin 9)) :=
  {s(0,2), s(0,3), s(0,5), s(0,6), s(0,7), s(0,8), s(1,4),
   s(2,5), s(2,6), s(2,7), s(3,4), s(3,5), s(3,8), s(4,6), s(4,7), s(4,8)}

def G : SimpleGraph (Fin 9) := SimpleGraph.fromEdgeSet (↑edges : Set (Sym2 (Fin 9)))
instance : DecidableRel G.Adj := fun _ _ => by unfold G; infer_instance

def cut (T : Finset (Fin 9)) : Prop :=
  T.Nonempty ∧ (Tᶜ : Finset (Fin 9)).Nonempty ∧
  (∀ u ∈ T, (G.neighborFinset u \ T).card ≤ 2) ∧
  (∀ v ∈ Tᶜ, (G.neighborFinset v ∩ T).card ≤ 2)
instance (T : Finset (Fin 9)) : Decidable (cut T) := by unfold cut; infer_instance

lemma cut_iff (T : Finset (Fin 9)) : graph_is_d_cut G 2 T ↔ cut T := by
  unfold graph_is_d_cut cut
  congr! 10

lemma degree_and_dominance :
    (∀ v : Fin 9, v ≠ 0 → v ≠ 1 → 3 ≤ G.degree v) ∧
    (∀ v : Fin 9, v ≠ 0 → v ≠ 1 → G.degree v ≠ 3 → G.Adj v 0 ∨ G.Adj v 1) := by
  constructor <;> intro v <;> fin_cases v <;> decide +kernel

lemma price : 7 * G.edgeFinset.card < 15 * (Fintype.card (Fin 9) - 2) + 8 := by decide +kernel
lemma noedge : ¬ G.Adj 0 1 := by decide +kernel

lemma locked : ∀ T : Finset (Fin 9), 0 ∉ T → 1 ∉ T → ¬ cut T := by
  decide +kernel

lemma not_fully_aligned : ∀ T : Finset (Fin 9), 0 ∈ T → 1 ∉ T → cut T →
    (G.neighborFinset 0 \ T).card ≤ 1 → (G.neighborFinset 1 ∩ T).card ≤ 1 →
    ¬ (2 ∈ T ∧ 3 ∈ T ∧ 4 ∉ T) := by
  decide +kernel

/-- A rooted price-eight graph where every balanced split misaligns a noncubic satellite. -/
theorem nine_vertex_counterexample :
    (∀ v : Fin 9, v ≠ 0 → v ≠ 1 → 3 ≤ G.degree v) ∧
    (∀ v : Fin 9, v ≠ 0 → v ≠ 1 → G.degree v ≠ 3 → G.Adj v 0 ∨ G.Adj v 1) ∧
    ¬ G.Adj 0 1 ∧
    (∀ T : Finset (Fin 9), 0 ∉ T → 1 ∉ T → ¬ graph_is_d_cut G 2 T) ∧
    7 * G.edgeFinset.card < 15 * (Fintype.card (Fin 9) - 2) + 8 ∧
    (∀ T : Finset (Fin 9), 0 ∈ T → 1 ∉ T → graph_is_d_cut G 2 T →
      (G.neighborFinset 0 \ T).card ≤ 1 → (G.neighborFinset 1 ∩ T).card ≤ 1 →
      ¬ (2 ∈ T ∧ 3 ∈ T ∧ 4 ∉ T)) := by
  refine ⟨degree_and_dominance.1, degree_and_dominance.2, noedge, ?_, price, ?_⟩
  · intro T h0 h1 hcut
    exact locked T h0 h1 ((cut_iff T).mp hcut)
  · intro T h0 h1 hcut ha hb
    exact not_fully_aligned T h0 h1 ((cut_iff T).mp hcut) ha hb

/-- Zero misalignments cannot always be demanded, even when a balanced root cut exists. -/
theorem two_root_zero_misalignment_counterexample :
    ∃ (H : SimpleGraph (Fin 9)) (d : DecidableRel H.Adj),
    letI : DecidableRel H.Adj := d
    ¬ H.Adj 0 1 ∧
    (∀ v : Fin 9, v ≠ 0 → v ≠ 1 → 3 ≤ H.degree v) ∧
    (∀ v : Fin 9, v ≠ 0 → v ≠ 1 → H.degree v ≠ 3 → H.Adj v 0 ∨ H.Adj v 1) ∧
    (∀ T : Finset (Fin 9), 0 ∉ T → 1 ∉ T → ¬ graph_is_d_cut H 2 T) ∧
    7 * H.edgeFinset.card < 15 * (Fintype.card (Fin 9) - 2) + 8 ∧
    (∃ T : Finset (Fin 9), 0 ∈ T ∧ 1 ∉ T ∧ graph_is_d_cut H 2 T ∧
      (H.neighborFinset 0 \ T).card ≤ 1 ∧ (H.neighborFinset 1 ∩ T).card ≤ 1) ∧
    (∀ T : Finset (Fin 9), 0 ∈ T → 1 ∉ T → graph_is_d_cut H 2 T →
      (H.neighborFinset 0 \ T).card ≤ 1 → (H.neighborFinset 1 ∩ T).card ≤ 1 →
      ∃ v : Fin 9, v ≠ 0 ∧ v ≠ 1 ∧ H.degree v ≠ 3 ∧
        ((H.Adj v 0 ∧ ¬ H.Adj v 1 ∧ v ∉ T) ∨
         (H.Adj v 1 ∧ ¬ H.Adj v 0 ∧ v ∈ T))) := by
  have facts2 : (2 : Fin 9) ≠ 0 ∧ (2 : Fin 9) ≠ 1 ∧ G.degree 2 ≠ 3 ∧ G.Adj 2 0 ∧ ¬ G.Adj 2 1 := by decide +kernel
  have facts3 : (3 : Fin 9) ≠ 0 ∧ (3 : Fin 9) ≠ 1 ∧ G.degree 3 ≠ 3 ∧ G.Adj 3 0 ∧ ¬ G.Adj 3 1 := by decide +kernel
  have facts4 : (4 : Fin 9) ≠ 0 ∧ (4 : Fin 9) ≠ 1 ∧ G.degree 4 ≠ 3 ∧ G.Adj 4 1 ∧ ¬ G.Adj 4 0 := by decide +kernel
  refine ⟨G, inferInstance, noedge, degree_and_dominance.1, degree_and_dominance.2, ?_, price, ?_, ?_⟩
  · intro T h0 h1 hcut
    exact locked T h0 h1 ((cut_iff T).mp hcut)
  · let T : Finset (Fin 9) := univ.erase 1
    refine ⟨T, by decide +kernel, by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
    apply (cut_iff T).mpr
    decide +kernel
  · intro T h0 h1 hcut ha hb
    have fail := not_fully_aligned T h0 h1 ((cut_iff T).mp hcut) ha hb
    by_cases h2 : (2 : Fin 9) ∈ T
    · by_cases h3 : (3 : Fin 9) ∈ T
      · have h4 : (4 : Fin 9) ∈ T := by
          by_contra hn
          exact fail ⟨h2,h3,hn⟩
        exact ⟨4, facts4.1, facts4.2.1, facts4.2.2.1, Or.inr ⟨facts4.2.2.2.1, facts4.2.2.2.2, h4⟩⟩
      · exact ⟨3, facts3.1, facts3.2.1, facts3.2.2.1, Or.inl ⟨facts3.2.2.2.1, facts3.2.2.2.2, h3⟩⟩
    · exact ⟨2, facts2.1, facts2.2.1, facts2.2.2.1, Or.inl ⟨facts2.2.2.2.1, facts2.2.2.2.2, h2⟩⟩


end TwoRootZeroAlignment1467

theorem two_root_zero_misalignment_counterexample :
    ∃ (H : SimpleGraph (Fin 9)) (d : DecidableRel H.Adj),
    letI : DecidableRel H.Adj := d
    ¬ H.Adj 0 1 ∧
    (∀ v : Fin 9, v ≠ 0 → v ≠ 1 → 3 ≤ H.degree v) ∧
    (∀ v : Fin 9, v ≠ 0 → v ≠ 1 → H.degree v ≠ 3 → H.Adj v 0 ∨ H.Adj v 1) ∧
    (∀ T : Finset (Fin 9), 0 ∉ T → 1 ∉ T → ¬ graph_is_d_cut H 2 T) ∧
    7 * H.edgeFinset.card < 15 * (Fintype.card (Fin 9) - 2) + 8 ∧
    (∃ T : Finset (Fin 9), 0 ∈ T ∧ 1 ∉ T ∧ graph_is_d_cut H 2 T ∧
      (H.neighborFinset 0 \ T).card ≤ 1 ∧ (H.neighborFinset 1 ∩ T).card ≤ 1) ∧
    (∀ T : Finset (Fin 9), 0 ∈ T → 1 ∉ T → graph_is_d_cut H 2 T →
      (H.neighborFinset 0 \ T).card ≤ 1 → (H.neighborFinset 1 ∩ T).card ≤ 1 →
      ∃ v : Fin 9, v ≠ 0 ∧ v ≠ 1 ∧ H.degree v ≠ 3 ∧
        ((H.Adj v 0 ∧ ¬ H.Adj v 1 ∧ v ∉ T) ∨
         (H.Adj v 1 ∧ ¬ H.Adj v 0 ∧ v ∈ T))) := by
  exact TwoRootZeroAlignment1467.two_root_zero_misalignment_counterexample
