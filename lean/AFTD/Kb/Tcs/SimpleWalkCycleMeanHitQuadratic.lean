import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkMeanHitEqOfLaplacian
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.Tcs.SimpleWalkMeanHit

/-!
# simple_walk_cycle_mean_hit_quadratic

Topic: graphs   Node: 17b185dd071b

Provenance: helper lemma. AFTD fixed-order and fixed-girth unicyclic extremum question OP-3056, motivated by arXiv:2611.34295, Section 3. The criterion concerns the sum of the larger directed hit over all vertex pairs.

For the unweighted cycle on g≥3 vertices, the directed hit from u to v equals d(g−d) with d the cyclic residue of u−v. The normalized value R is symmetric and lies in [0,g/4].
-/

open Finset SimpleGraph
namespace CycleHit

def height (k : ℕ) (z : Fin (k+3)) : ℚ := (z.val:ℚ)*((k:ℚ)+3-z.val)
theorem step (k : ℕ) (z : Fin (k+3)) (hz : z≠0) :
    2*height k z-height k (z-1)-height k (z+1)=2 := by
  have hzv : 0 < z.val := by
    by_contra! h; exact hz (Fin.ext (by simpa using h))
  have hpred := Fin.val_sub_one_of_ne_zero hz
  unfold height
  rw [hpred,Nat.cast_sub (by omega : 1 ≤ z.val),Nat.cast_one]
  by_cases h : z.val+1<k+3
  · rw [Fin.val_add_one_of_lt' h]; push_cast; ring
  · have he : z.val+1=k+3 := by omega
    have he' : (z.val:ℚ)+1=(k:ℚ)+3 := by exact_mod_cast he
    have hs : (z+1).val=0 := by
      rw [Fin.val_add,show (1 : Fin (k+3)).val=1 by rfl,he,Nat.mod_self]
    rw [hs]; push_cast; rw [show (z.val:ℚ)=k+2 by linarith only [he']]; ring

theorem height_neg (k : ℕ) (z : Fin (k+3)) : height k (-z)=height k z := by
  by_cases h : z=0
  · simp [h]
  have hv : z.val≠0 := fun hz => h (Fin.ext (by simpa using hz))
  have hn : (-z).val=k+3-z.val := by
    rw [Fin.val_neg',Nat.mod_eq_of_lt (by omega)]
  unfold height; rw [hn,Nat.cast_sub z.isLt.le]; push_cast; ring

def R (k : ℕ) (v w : Fin (k+3)) : ℚ := height k (v-w)/((k:ℚ)+3)
theorem symm (k : ℕ) (v w : Fin (k+3)) : R k v w=R k w v := by
  unfold R; rw [←height_neg k (v-w),neg_sub]
theorem diag (k : ℕ) (v : Fin (k+3)) : R k v v=0 := by simp [R,height]
theorem radius (k : ℕ) (v w : Fin (k+3)) : 0 ≤ R k v w ∧ R k v w ≤ ((k:ℚ)+3)/4 := by
  let z := v-w
  have hv : (z.val:ℚ) ≤ (k:ℚ)+3 := by exact_mod_cast z.isLt.le
  change 0 ≤ (z.val:ℚ)*((k:ℚ)+3-z.val)/((k:ℚ)+3) ∧ _ ≤ _
  constructor
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hv)) (by positivity)
  · apply (div_le_iff₀ (by positivity : 0 < (k:ℚ)+3)).2
    change (z.val:ℚ)*((k:ℚ)+3-z.val) ≤ ((k:ℚ)+3)/4*(k+3)
    nlinarith only [sq_nonneg (2*(z.val:ℚ)-(k+3))]
theorem degree_any (k : ℕ) (v : Fin (k+3)) [I : Fintype ((cycleGraph (k+3)).neighborSet v)] :
    @SimpleGraph.degree _ (cycleGraph (k+3)) v I=2 := by
  refine Eq.trans ?_ (cycleGraph_degree_three_le (n:=k) (v:=v))
  exact congrArg (fun J => @SimpleGraph.degree _ (cycleGraph (k+3)) v J) (Subsingleton.elim _ _)
theorem neighbors_any (k : ℕ) (v : Fin (k+3)) [I : Fintype ((cycleGraph (k+3)).neighborSet v)] :
    @SimpleGraph.neighborFinset _ (cycleGraph (k+3)) v I={v-1,v+1} := by
  refine Eq.trans ?_ (cycleGraph_neighborFinset (n:=k+1) (v:=v))
  exact congrArg (fun J => @SimpleGraph.neighborFinset _ (cycleGraph (k+3)) v J) (Subsingleton.elim _ _)
theorem edge_count (k : ℕ) [I : Fintype (cycleGraph (k+3)).edgeSet] :
    (@SimpleGraph.edgeFinset _ (cycleGraph (k+3)) I).card=k+3 := by
  have hI : I = (cycleGraph (k+3)).fintypeEdgeSet := Subsingleton.elim _ _
  subst I
  have he := (cycleGraph (k+3)).sum_degrees_eq_twice_card_edges
  simp only [degree_any,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  try simp only [Nat.cast_id] at he
  omega
theorem hits (k : ℕ) (v w : Fin (k+3)) :
    simple_walk_mean_hit (cycleGraph (k+3)) v w=height k (v-w) := by
  apply simple_walk_mean_hit_eq_of_laplacian (cycleGraph (k+3)) w (fun x => height k (x-w)) cycleGraph_connected
  · simp [height]
  · intro x hx
    rw [degree_any k x,neighbors_any k x]
    have hn : x-1 ≠ x+1 := by
      simp only [ne_eq,sub_eq_iff_eq_add,add_assoc x,left_eq_add]
      exact ne_of_beq_false rfl
    rw [sum_pair hn]
    simp only [Nat.cast_ofNat,show x-1-w=(x-w)-1 by abel,show x+1-w=(x-w)+1 by abel]
    linarith only [step k (x-w) (sub_ne_zero.mpr hx)]
end CycleHit

theorem simple_walk_cycle_mean_hit_quadratic (k : ℕ) (u v : Fin (k+3)) :
    simple_walk_mean_hit (SimpleGraph.cycleGraph (k+3)) u v =
      ((k:ℚ)+3)*CycleHit.R k u v := by
  rw [CycleHit.hits]; dsimp [CycleHit.R]; field_simp
