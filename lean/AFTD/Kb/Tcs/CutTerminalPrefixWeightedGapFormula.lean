import AFTD.Prelude
import AFTD.Kb.Tcs.RootedChainWeightedCountCounterexampleFamily
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.CutEndGadget
import AFTD.Kb.Tcs.CutAntipodalBlockPathReducesToIndexedChain
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.GraphGlueRootedCountProduct
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.CutMultirootCoreWithTerminalPaths
import AFTD.Kb.Tcs.CutChainOneBeadConnectedSetFormula
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cut_terminal_prefix_weighted_gap_formula

Topic: graphs   Node: 42c9b1959ad9

Provenance: helper lemma. Adaptive branch compression for OP-2743, arXiv:2612.00029.

For an a-cycle with a at least four, extend a bridge path of length l from its root and attach a final edge at the new root to form H. Compare with P, the (a+1)-cycle extended by l bridges, rooted at its tip. For any integer weight q, the difference of the scores N+qh, H minus P, equals X+2−2a+q(X+1−a)+(1−a+q)l, where X is a choose two.
-/

open CycleCut1491.Word
namespace Adjustable1525

theorem x_succ (a : ℕ) : x (a+1)=x a+a := by
  have hx (t : ℕ) : x t = (t.choose 2 : ℤ) := by rw [Nat.choose_two_right]; rfl
  rw [hx,hx,Nat.choose_succ_succ a 1,Nat.choose_one_right]
  push_cast
  ring

end Adjustable1525

open CycleCut1491.Word in
theorem cut_terminal_prefix_weighted_gap_formula (a l : ℕ) (ha : 4≤a) (q : ℤ) :
    let R := TerminalCore1491.along (first a (by omega)) l
    let H := close R 2 (by omega)
    let P := TerminalCore1491.along (first (a+1) (by omega)) l
    (connected_vertex_subset_count H.graph : ℤ) + q * (connected_vertex_subset_count_through H.graph H.root : ℤ) -
    ((connected_vertex_subset_count P.graph : ℤ) + q * (connected_vertex_subset_count_through P.graph P.root : ℤ)) =
    x a+2-2*a+q*(x a+1-a)+(1-(a:ℤ)+q)*l := by
  dsimp only
  let R := TerminalCore1491.along (first a (by omega)) l
  let H := close R 2 (by omega)
  let P := TerminalCore1491.along (first (a+1) (by omega)) l
  let Q := (l:ℤ)*(l-1)/2
  have hSig (b : ℕ) (hb : 4≤b) :
      signature (TerminalCore1491.along (first b (by omega)) l) =
      (2*x b+1+(l:ℤ)*(x b+2)+Q,x b+l) := by
    dsimp only [TerminalCore1491.along]
    rw [fold_sig,first_sig,bridges]
    simp [endpoint,CycleCut1491.Word.delta,show b≠3 by omega,Q]
  have hr := congrArg Prod.snd (hSig a ha)
  change (connected_vertex_subset_count_through R.graph R.root : ℤ)-1=x a+l at hr
  have hp := congrArg Prod.snd (hSig (a+1) (by omega))
  change (connected_vertex_subset_count_through P.graph P.root : ℤ)-1=x (a+1)+l at hp
  have hP := congrArg Prod.fst (hSig (a+1) (by omega))
  change (connected_vertex_subset_count P.graph : ℤ)=2*x (a+1)+1+(l:ℤ)*(x (a+1)+2)+Q at hP
  have hh := graph_obj a 2 (by omega) (by omega) (List.replicate l bridge)
  change (connected_vertex_subset_count H.graph : ℤ)=_ at hh
  simp only [obj,bridges,endpoint,join] at hh
  have d : CycleCut1491.Word.delta a = 0 := by simp [CycleCut1491.Word.delta,show a≠3 by omega]
  have e2 : x 2=1 := by norm_num [x]
  have d2 : CycleCut1491.Word.delta 2=0 := by decide
  norm_num [d,d2,e2] at hh
  have e : connected_vertex_subset_count_through (cut_end_gadget 2 (by omega)) (⟨0,by omega⟩ : Fin 2)=2 := by
    have h := (CycleCut1491.end_signature 2 (by omega)).2
    norm_num at h
    exact_mod_cast h
  have hH : (connected_vertex_subset_count_through H.graph H.root : ℤ)=2*(x a+l+1) := by
    change (connected_vertex_subset_count_through
      (graph_glue_at_root R.graph (cut_end_gadget 2 (by omega)) R.root (⟨0,by omega⟩ : Fin 2)) (Sum.inl R.root) : ℤ)=_
    rw [graph_glue_rooted_count_product,e,Nat.cast_mul]
    push_cast
    linarith only [hr]
  change (connected_vertex_subset_count H.graph : ℤ)+q*(connected_vertex_subset_count_through H.graph H.root : ℤ)-
    ((connected_vertex_subset_count P.graph : ℤ)+q*(connected_vertex_subset_count_through P.graph P.root : ℤ))=_
  rw [hH,hP,show (connected_vertex_subset_count_through P.graph P.root : ℤ)=x (a+1)+l+1 by omega,
    Adjustable1525.x_succ,hh]
  dsimp only [Q]
  ring
