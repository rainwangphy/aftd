import AFTD.Prelude
import AFTD.Kb.Tcs.GraphDCutForcingStep
import AFTD.Kb.Tcs.DCutForcingMergesSharpEdgeBound
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.Tcs.GraphIsDCut
import AFTD.Kb.Tcs.GraphHasDCut

/-!
# two_immune_seven_vertex_graph_without_full_forcing_certificate

Topic: graphs   Node: 40a8e8de37ab

Provenance: helper lemma. OP-2092, Question 1 in https://arxiv.org/html/2611.26556v1. Campaign IN-1384. For prior propagation rules see https://doi.org/10.4230/LIPIcs.IPEC.2019.19, Observation 2 and Reduction Rule 3. The closed-neighborhood version also accounts for adjacent centers. The unrestricted d=1 density bound is known from https://doi.org/10.1002/jgt.20576.

There is a simple 2-immune graph on seven vertices with fourteen edges for which no sequence of bounded-cut forcing steps from the identity reaches a constant labeling.
-/

open Finset
open scoped Classical
namespace ImmuneStall2092
def mask : Fin 7 → Nat := ![120,104,112,99,101,31,31]
def row (u : Fin 7) : Finset (Fin 7) := Finset.univ.filter (fun v => (mask u).testBit v.val = true)
def group (u : Fin 7) : Fin 7 := if u = 6 then 5 else u
def graph : SimpleGraph (Fin 7) where
  Adj u v := v ∈ row u
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
theorem neigh (u : Fin 7) : graph.neighborFinset u = row u := by ext v; exact graph.mem_neighborFinset u v

set_option maxRecDepth 6000 in
theorem immune : graph_is_d_immune graph 2 := by
  have cert : ∀ S : Finset (Fin 7), S.Nonempty → Sᶜ.Nonempty →
      (∃ u ∈ S, 3 ≤ (row u \ S).card) ∨ ∃ u ∈ Sᶜ, 3 ≤ (row u ∩ S).card := by decide +kernel
  rintro ⟨S,cut⟩
  rcases cert S cut.1 cut.2.1 with ⟨u,hu,lt⟩|⟨u,hu,lt⟩
  · have h := cut.2.2.1 u hu; rw [neigh] at h; omega
  · have h := cut.2.2.2 u hu; rw [neigh] at h; omega

theorem invariant {f g : Fin 7 → Fin 7} (old : ∀ u v, f u = f v → group u = group v)
    (st : graph_d_cut_forcing_step graph 2 f g) : ∀ u v, g u = g v → group u = group v := by
  classical
  change ∃ a b, a ≠ b ∧ g = ImmuneMerge2092.merge a b ∘ f ∧ _ at st
  obtain ⟨a,b,ab,rfl,why⟩ := st
  have grouped (u v : Fin 7) (ua : f u = a) (vb : f v = b) : group u = group v := by
    rcases why with ⟨x,hx,hb⟩|⟨x,y,hx,hy,hb⟩
    · have cap : ∀ z : Fin 7, (Finset.univ.filter (fun j => group j = z)).card ≤ 2 := by decide +kernel
      have sub : (graph.neighborFinset x).filter (fun t => f t = b) ⊆
          Finset.univ.filter (fun t => group t = group v) := by
        intro t ht; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,old t v ((Finset.mem_filter.mp ht).2.trans vb.symm)⟩
      have := (Finset.card_le_card sub).trans (cap (group v)); omega
    · have cert : ∀ i j : Fin 7, 5 ≤ ((insert i (row i)) ∩ (insert j (row j))).card → group i = group j := by decide +kernel
      change 5 ≤ ((insert x (graph.neighborFinset x)) ∩ (insert y (graph.neighborFinset y))).card at hb
      rw [neigh,neigh] at hb
      exact (old u x (ua.trans hx.symm)).trans ((cert x y hb).trans (old y v (hy.trans vb.symm)))
  intro u v he
  by_cases ua : f u = a <;> by_cases va : f v = a
  · exact old u v (ua.trans va.symm)
  · apply grouped u v ua; simpa [ImmuneMerge2092.merge,Function.comp_def,ua,va] using he.symm
  · apply Eq.symm; apply grouped v u va; simpa [ImmuneMerge2092.merge,Function.comp_def,ua,va] using he
  · apply old u v; simpa [ImmuneMerge2092.merge,Function.comp_def,ua,va] using he

end ImmuneStall2092

open scoped Classical in
theorem two_immune_seven_vertex_graph_without_full_forcing_certificate :
    ∃ G : SimpleGraph (Fin 7), graph_is_d_immune G 2 ∧ G.edgeFinset.card = 14 ∧
      ¬ ∃ (k : ℕ) (f : ℕ → Fin 7 → Fin 7), f 0 = id ∧
        (∀ i < k, graph_d_cut_forcing_step G 2 (f i) (f (i+1))) ∧ ∃ v, ∀ x, f k x = v := by
  classical
  refine ⟨ImmuneStall2092.graph,ImmuneStall2092.immune,?_,?_⟩
  · have d : (∑ u, (ImmuneStall2092.row u).card) = 28 := by decide +kernel
    have e := ImmuneStall2092.graph.sum_degrees_eq_twice_card_edges
    simp_rw [← SimpleGraph.card_neighborFinset_eq_degree,ImmuneStall2092.neigh] at e
    omega
  · rintro ⟨k,f,start,move,v,final⟩
    have inv (i : ℕ) (hi : i ≤ k) : ∀ u w, f i u = f i w → ImmuneStall2092.group u = ImmuneStall2092.group w := by
      induction i with
      | zero => rw [start]; intro u w e; exact congrArg _ e
      | succ i ih => exact ImmuneStall2092.invariant (ih (by omega)) (move i (by omega))
    have bad := inv k (by omega) 0 1 ((final 0).trans (final 1).symm)
    exact (by decide : ImmuneStall2092.group 0 ≠ ImmuneStall2092.group 1) bad
