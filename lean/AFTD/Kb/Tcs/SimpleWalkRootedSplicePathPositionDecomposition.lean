import AFTD.Prelude
import AFTD.Kb.Tcs.HittingSplicePathPairGain
import AFTD.Kb.Tcs.SimpleWalkPendantRootOutwardLoadFormula
import AFTD.Kb.Tcs.SimpleWalkPendantSpliceIndexDecomposition
import AFTD.Kb.Tcs.SimpleWalkPendantRootProfile
import AFTD.Kb.Tcs.SimpleWalkPendantMergeCoreInvariantPositive
import AFTD.Kb.Tcs.SimpleWalkRootedSpliceGain
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.SimpleWalkMeanHitDirichletRec

/-!
# simple_walk_rooted_splice_path_position_decomposition

Topic: graphs   Node: cabba914c70c

Provenance: helper lemma. Finite line-coordinate reduction for the rooted pendant-path splice question OP-2995. The graph index is motivated by arXiv:2611.34295, Section 3. Experiment 51874.

For positive arms on a connected rooted core with at least one edge, the graph splice gain is the path-pair gain plus one mixed contribution for each nonroot core vertex. The mixed term uses only the original root-to-vertex and vertex-to-root hitting times, their half-difference augmented by t times their half-sum divided by the core edge count.
-/

open Finset
namespace SpliceGraphCoords
open SpliceLine
def arm (m t s i : ℕ) : ℚ := ((i:ℚ)+1)*((m:ℚ)+t-2*s+((i:ℚ)+1))

theorem sum_coords (m a b : ℕ) (g : ℚ → ℚ) :
    (∑ i ∈ range (a+b+1), g (coord m (a+b) a i)) =
      g 0 + (∑ i ∈ range a, g (arm m (a+b) a i)) + ∑ i ∈ range b, g (arm m (a+b) b i) := by
  rw [show a+b+1=a+(b+1) by omega,sum_range_add, sum_range_succ' (fun i => g (coord m (a+b) a (a+i))) b]
  have hlo : (∑ i ∈ range a, g (coord m (a+b) a i)) = ∑ i ∈ range a, g (arm m (a+b) a i) := by
    rw [← sum_range_reflect (fun i => g (coord m (a+b) a i))]
    apply sum_congr rfl; intro i hi; congr 1
    have hi' := mem_range.mp hi
    dsimp [coord,arm]
    rw [Nat.cast_sub (by omega : i ≤ a-1),Nat.cast_sub (by omega : 1 ≤ a)]
    push_cast
    rw [abs_of_nonpos (by linarith only [Nat.cast_nonneg i (α := ℚ)] : (a:ℚ)-1-i-a ≤ 0)]
    ring
  have hhi : (∑ i ∈ range b, g (coord m (a+b) a (a+(i+1)))) =
      ∑ i ∈ range b, g (arm m (a+b) b i) := by
    apply sum_congr rfl; intro i hi; congr 1
    dsimp [coord,arm]
    push_cast
    rw [abs_of_nonneg (by linarith only [Nat.cast_nonneg i (α := ℚ)] : 0 ≤ (a:ℚ)+(i+1)-a)]
    ring
  have hmid : coord m (a+b) a a = 0 := by simp [coord] <;> ring
  rw [hlo,hhi,Nat.add_zero,hmid]
  ring

theorem joined_coords (m t : ℕ) (g : ℚ → ℚ) :
    (∑ i ∈ range (t+1), g (coord m t 0 i)) = g 0 + ∑ i ∈ range t, g (arm m t t i) := by
  simpa using sum_coords m 0 t g

def dispersion (n : ℕ) (f : ℕ → ℚ) : ℚ :=
  ∑ j ∈ range n, ∑ i ∈ range j, |f j-f i|
def row (n : ℕ) (f : ℕ → ℚ) (z : ℚ) : ℚ := ∑ i ∈ range n, |z-f i|
def block (n k : ℕ) (f g : ℕ → ℚ) : ℚ := ∑ i ∈ range n, row k g (f i)

theorem row_zero (n : ℕ) (f : ℕ → ℚ) : row n f 0 = ∑ i ∈ range n, |f i| := by simp [row]
theorem block_swap (n k : ℕ) (f g : ℕ → ℚ) : block n k f g = block k n g f := by
  unfold block row
  rw [sum_comm]; apply sum_congr rfl
  intro j hj; apply sum_congr rfl; intro i hi; exact abs_sub_comm _ _
theorem twice_disperse (n : ℕ) (f : ℕ → ℚ) : 2*dispersion n f = block n n f f := by
  induction n with
  | zero => simp [dispersion,block]
  | succ n ih =>
    have hr (z : ℚ) : row (n+1) f z = row n f z + |z-f n| := sum_range_succ ..
    have hd : dispersion (n+1) f = dispersion n f + row n f (f n) := sum_range_succ ..
    have he : ∑ i ∈ range n, |f i-f n| = row n f (f n) := by
      apply sum_congr rfl; intro i hi; exact abs_sub_comm _ _
    rw [hd,mul_add,ih]
    unfold block
    rw [sum_range_succ]
    simp_rw [hr]
    rw [sum_add_distrib,he]
    simp only [sub_self,abs_zero,add_zero]
    ring

theorem row_coords (m a b : ℕ) (z : ℚ) :
    row (a+b+1) (coord m (a+b) a) z =
      |z| + row a (arm m (a+b) a) z + row b (arm m (a+b) b) z := by
  simpa only [row,sub_zero] using sum_coords m a b (fun y => |z-y|)

theorem disp_coords (m a b : ℕ) :
    dispersion (a+b+1) (coord m (a+b) a) =
      dispersion a (arm m (a+b) a) + dispersion b (arm m (a+b) b) +
      block a b (arm m (a+b) a) (arm m (a+b) b) +
      row a (arm m (a+b) a) 0 + row b (arm m (a+b) b) 0 := by
  let t := a+b
  let f := arm m t a
  let g := arm m t b
  let P := coord m t a
  have hr z : row (t+1) P z = |z| + row a f z + row b g z := row_coords .. 
  have hs := sum_coords m a b (row (t+1) P)
  change block (t+1) (t+1) P P = row (t+1) P 0 +
      (∑ i ∈ range a, row (t+1) P (f i)) + ∑ i ∈ range b, row (t+1) P (g i) at hs
  simp_rw [hr, sum_add_distrib] at hs
  rw [← row_zero a f,← row_zero b g] at hs
  change block (t+1) (t+1) P P = (|0| + row a f 0 + row b g 0) +
    ((row a f 0 + block a a f f) + block a b f g) +
    ((row b g 0 + block b a g f) + block b b g g) at hs
  rw [block_swap b a g f,← twice_disperse,← twice_disperse,← twice_disperse,abs_zero] at hs
  change dispersion (t+1) P = dispersion a f + dispersion b g + block a b f g + row a f 0 + row b g 0
  linarith only [hs]

theorem gain_coords (m a b : ℕ) :
    hitting_splice_path_pair_gain m (a+b) a =
      dispersion (a+b) (arm m (a+b) (a+b)) -
      dispersion a (arm m (a+b) a) - dispersion b (arm m (a+b) b) -
      block a b (arm m (a+b) a) (arm m (a+b) b) +
      row (a+b) (arm m (a+b) (a+b)) 0 - row a (arm m (a+b) a) 0 - row b (arm m (a+b) b) 0 := by
  have he : hitting_splice_path_pair_gain m (a+b) a =
      dispersion (a+b+1) (coord m (a+b) 0) - dispersion (a+b+1) (coord m (a+b) a) := by
    simp [hitting_splice_path_pair_gain,pairs,dispersion,sum_sub_distrib]
  have hz := disp_coords m 0 (a+b)
  simp only [zero_add] at hz
  have zd (f) : dispersion 0 f = 0 := by simp [dispersion]
  have zr (f) : row 0 f 0 = 0 := by simp [row]
  have zb (k f g) : block 0 k f g = 0 := by simp [block]
  rw [he,hz,disp_coords]
  rw [zd,zr,zb]; ring

theorem mixed_coords (m a b : ℕ) (z : ℚ) :
    mixed m (a+b) a z = ((m:ℚ)+(a+b:ℕ))*a*b +
      row (a+b) (arm m (a+b) (a+b)) z - row a (arm m (a+b) a) z - row b (arm m (a+b) b) z := by
  unfold mixed
  rw [sum_sub_distrib,joined_coords m (a+b) (fun y => |z-y|),sum_coords m a b (fun y => |z-y|)]
  simp only [row,sub_zero,Nat.cast_add]
  ring

end SpliceGraphCoords

open SpliceGraphCoords SpliceLine

theorem simple_walk_rooted_splice_path_position_decomposition {p : ℕ}
    (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] (hc : G.Connected) (r : Fin p)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hm : 0 < G.edgeFinset.card) :
    let t := a+b
    let m := G.edgeFinset.card
    let H := simple_walk_mean_hit G
    let z := fun v => (H r v-H v r)/2 + (t:ℚ)*(H r v+H v r)/(2*(m:ℚ))
    simple_walk_rooted_splice_gain G r a b = hitting_splice_path_pair_gain m t a +
      ∑ v ∈ Finset.univ.erase r, SpliceLine.mixed m t a (z v) := by
  classical
  dsimp only
  let t := a+b
  let m := G.edgeFinset.card
  let M := (m:ℚ)+t
  let H := simple_walk_mean_hit G
  let z (v : Fin p) := (H r v-H v r)/2 + (t:ℚ)*(H r v+H v r)/(2*(m:ℚ))
  let S := tree_attach_pendant_path a (tree_attach_pendant_path b G r) (.inr r)
  let core : Fin p → Fin a ⊕ (Fin b ⊕ Fin p) := fun v => .inr (.inr v)
  let P := simple_walk_mean_hit S
  have hpz (v : Fin p) : (P (core r) (core v) - P (core v) (core r))/2 = z v := by
    have ho := simple_walk_pendant_merge_core_invariant_positive a b G r r v ha hb hc
    have hi := simple_walk_pendant_merge_core_invariant_positive a b G r v r ha hb hc
    have hload := simple_walk_pendant_root_outward_load_formula G hc r v t (by dsimp [t]; omega) hm
    have hroot := simple_walk_pendant_root_profile t G r hc (.inr v)
    change P (core r) (core v) = _ at ho
    change P (core v) (core r) = _ at hi
    rw [ho,hi,hload,hroot]; dsimp [z,H,m]; ring
  have hzero : z r = 0 := by simp [z,H,(simple_walk_mean_hit_dirichlet_rec G r hc).1]
  let f := arm m t
  let C (v : Fin p) := M*a*b + row t (f t) (z v) - row a (f a) (z v) - row b (f b) (z v)
  have hg := simple_walk_pendant_splice_index_decomposition a b p G r ha hb hc
  dsimp only at hg
  change simple_walk_rooted_splice_gain G r a b = _ at hg
  have hM : ((G.edgeFinset.card+(a+b) : ℕ):ℚ)=M := Nat.cast_add ..
  simp only [hM,Nat.cast_succ] at hg
  let zS (v : Fin p) := (P (core r) (core v)-P (core v) (core r))/2
  let template (g : Fin p → ℚ) := ∑ v, (M*a*b+row t (f t) (g v)-row a (f a) (g v)-row b (f b) (g v))
  change simple_walk_rooted_splice_gain G r a b = template zS +
      (-M*a*b + dispersion t (f t) - dispersion a (f a) - dispersion b (f b) - block a b (f a) (f b)) at hg
  rw [show zS = z from funext hpz] at hg
  change simple_walk_rooted_splice_gain G r a b = (∑ v, C v) +
      (-M*a*b + dispersion t (f t) - dispersion a (f a) - dispersion b (f b) - block a b (f a) (f b)) at hg
  change simple_walk_rooted_splice_gain G r a b = hitting_splice_path_pair_gain m (a+b) a +
      ∑ v ∈ univ.erase r, mixed m (a+b) a (z v)
  have hmixed (v : Fin p) : mixed m (a+b) a (z v) = C v := mixed_coords m a b (z v)
  simp_rw [hmixed]
  rw [hg, ← sum_erase_add _ C (mem_univ r),gain_coords]
  change _ + (M*a*b+row t (f t) (z r)-row a (f a) (z r)-row b (f b) (z r)) + _ =
    dispersion t (f t)-dispersion a (f a)-dispersion b (f b)-block a b (f a) (f b)+row t (f t) 0-row a (f a) 0-row b (f b) 0+_
  rw [hzero]; ring
