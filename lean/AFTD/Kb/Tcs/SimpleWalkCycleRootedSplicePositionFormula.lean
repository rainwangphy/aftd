import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkCycleMeanHitQuadratic
import AFTD.Kb.Tcs.SimpleWalkRootedSplicePathPositionDecomposition
import AFTD.Kb.Tcs.SimpleWalkRootedSpliceGain
import AFTD.Kb.Tcs.HittingSplicePathPairGain
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.Tcs.SimpleWalkMeanHit

/-!
# simple_walk_cycle_rooted_splice_position_formula

Topic: graphs   Node: daa47f8ca620

Provenance: helper lemma. AFTD fixed-order and fixed-girth unicyclic extremum question OP-3056, motivated by arXiv:2611.34295, Section 3. The criterion concerns the sum of the larger directed hit over all vertex pairs.

The gain from joining two co-located positive paths on a cycle equals the within-path gain plus one mixed row at each nonzero cyclic offset. At offset d the input potential is (a+b)d(g−d)/g.
-/

open Finset SimpleGraph
namespace CycleGain
noncomputable def term (g a b j : ℕ) : ℚ :=
  if j=0 then 0 else SpliceLine.mixed g (a+b) a
    (((a:ℚ)+b)*((j:ℚ)*((g:ℚ)-j)/(g:ℚ)))
noncomputable def model (g a b : ℕ) : ℚ :=
  hitting_splice_path_pair_gain g (a+b) a+∑ j ∈ range g, term g a b j
end CycleGain
open CycleGain

theorem simple_walk_cycle_rooted_splice_position_formula (k a b : ℕ) (s : Fin (k+3)) (ha : 1≤a) (hb : 1≤b) :
    simple_walk_rooted_splice_gain (cycleGraph (k+3)) s a b=model (k+3) a b := by
  let G := cycleGraph (k+3)
  have hm : 0<G.edgeFinset.card := by dsimp [G]; rw [CycleHit.edge_count]; omega
  have h := simple_walk_rooted_splice_path_position_decomposition G cycleGraph_connected s a b ha hb hm
  dsimp only [G] at h
  rw [CycleHit.edge_count] at h
  have hpot (v) :
      (simple_walk_mean_hit G s v-simple_walk_mean_hit G v s)/2+
      ((a+b:ℕ):ℚ)*(simple_walk_mean_hit G s v+simple_walk_mean_hit G v s)/(2*((k+3:ℕ):ℚ)) =
      ((a:ℚ)+b)*CycleHit.R k v s := by
    dsimp only [G]; rw [simple_walk_cycle_mean_hit_quadratic,simple_walk_cycle_mean_hit_quadratic,CycleHit.symm k s v]
    push_cast
    field_simp [show (k:ℚ)+3 ≠ 0 by positivity]; ring
  rw [h]
  change _ = CycleGain.model (k+3) a b
  unfold CycleGain.model
  congr 1
  dsimp only [G] at hpot
  simp_rw [hpot]
  have hterm (v : Fin (k+3)) : (if v=s then 0 else SpliceLine.mixed (k+3) (a+b) a
      (((a:ℚ)+b)*CycleHit.R k v s)) = term (k+3) a b (v-s).val := by
    by_cases he : v=s
    · subst v; simp [term]
    · have hn : (v-s).val ≠ 0 := fun hh => he (sub_eq_zero.mp (Fin.ext (by simpa using hh)))
      simp only [term,if_neg hn,if_neg he,CycleHit.R,CycleHit.height,Nat.cast_add,Nat.cast_ofNat]
  let f := fun v : Fin (k+3) => SpliceLine.mixed (k+3) (a+b) a (((a:ℚ)+b)*CycleHit.R k v s)
  calc
    (∑ v ∈ univ.erase s, f v) = ∑ v, if v=s then 0 else f v := by
      calc
        _ = ∑ v ∈ univ.erase s, if v=s then 0 else f v := by
          apply sum_congr rfl
          intro v hv
          rw [if_neg (Finset.ne_of_mem_erase hv)]
        _ = _ := by
          simpa using (univ.sum_erase_add (fun v : Fin (k+3) => if v=s then 0 else f v) (mem_univ s))
    _ = ∑ v : Fin (k+3), term (k+3) a b (v-s).val := sum_congr rfl (fun v _ => hterm v)
    _ = ∑ j ∈ range (k+3), term (k+3) a b j := by
      rw [←Fin.sum_univ_eq_sum_range]
      simpa only [sub_eq_add_neg,Equiv.coe_addRight] using Equiv.sum_comp (Equiv.addRight (-s)) (fun v : Fin (k+3) => term (k+3) a b v.val)
