import AFTD.Prelude
import AFTD.Kb.Tcs.FlowerCycleGraph
import AFTD.Kb.Tcs.StarStripGraph
import AFTD.Kb.Tcs.StarStripExternalBisectionPacking
import AFTD.Kb.Tcs.IsExternalBisection
import AFTD.Kb.Tcs.HasExternalBisectionTriple

/-!
# odd_flower_external_bisection_triple

Topic: graphs   Node: f9e089f51aaa

Provenance: helper lemma. OP-3848. Compare arXiv:2612.24444, Theorem 1.12 on existence of a single 2-bisection. Application and consistency check for the star strip construction.

The flower graph on n stars admits three external bisections covering every edge at least twice for every odd n at least seven.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
namespace StarStrip

def smallMasks : Fin 7 → Fin 4 → ℕ :=
  ![![7,0,4,2],![1,7,2,4],![4,2,7,3],![6,1,0,5],![3,6,5,0],![0,5,6,7],![6,3,1,1]]

def small (i : Fin 3) (x : Fin 7 × Fin 4) := (smallMasks x.1 x.2).testBit i.val

local instance decide_seven : DecidableRel (flower_cycle_graph 7).Adj := by
    unfold flower_cycle_graph star_strip_graph
    infer_instance

lemma start : has_external_bisection_triple (flower_cycle_graph 7) := by
  refine ⟨small,?_,?_⟩
  · unfold is_external_bisection
    decide +kernel
  decide +kernel

end StarStrip

theorem odd_flower_external_bisection_triple (n : ℕ) (hn : 7 ≤ n) (odd : n%2=1) :
    has_external_bisection_triple (flower_cycle_graph n) := by
  by_cases h : n=7
  · subst n; exact StarStrip.start
  unfold flower_cycle_graph
  obtain ⟨f,good,sep⟩ := star_strip_external_bisection_packing n 1 odd (by omega)
    (fun a b => (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2))
  refine ⟨fun i => f (0,i),fun i => good (0,i),?_⟩
  intro x y e i j u v
  exact congrArg Prod.snd (sep x y e (0,i) (0,j) u v)
