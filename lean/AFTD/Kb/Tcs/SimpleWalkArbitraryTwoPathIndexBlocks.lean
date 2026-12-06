import AFTD.Prelude
import AFTD.Kb.Tcs.TreeAttachPendantPathsSwapRootsIso
import AFTD.Kb.Tcs.SimpleWalkMeanHitIso
import AFTD.Kb.Tcs.TreeAttachPendantPathGeometry
import AFTD.Kb.Tcs.TreeAttachPendantPathEdgeCountPositive
import AFTD.Kb.Tcs.FiniteSymmetricSumSumType
import AFTD.Kb.Tcs.FiniteSymmetricRangeSumTwiceTriangle
import AFTD.Kb.Tcs.SimpleWalkPendantRootAdditive
import AFTD.Kb.Tcs.SimpleWalkPendantArmCommute
import AFTD.Kb.Tcs.SimpleWalkPendantIntermediateAdditive
import AFTD.Kb.Tcs.SimpleWalkPendantRootProfile
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.TreeAttachPendantPath

/-!
# simple_walk_arbitrary_two_path_index_blocks

Topic: graphs   Node: 7ce6a85d24be

Provenance: helper lemma. AFTD fixed-order and fixed-girth unicyclic extremum question OP-3056, motivated by arXiv:2611.34295, Section 3. The criterion concerns the sum of the larger directed hit over all vertex pairs.

For positive paths attached at arbitrary marks of any connected simple core, given the symmetric and antisymmetric parts of its loaded directed hits, the full index is the sum of six explicit blocks for within-arm, within-core, mixed and cross-arm pairs. The two roots may coincide.
-/

open Finset
namespace SplitArmBlocks
noncomputable def Depth (i : ℕ) : ℚ := ((i+1 : ℕ) : ℚ)

noncomputable def Q (M : ℚ) (q i : ℕ) : ℚ :=
  Depth i * (M-2*(q : ℚ)+Depth i)

noncomputable def Within (M : ℚ) (q : ℕ) : ℚ :=
  M*(∑ j ∈ range q, ∑ i ∈ range j, ((j : ℚ)-(i : ℚ))) +
    ∑ j ∈ range q, ∑ i ∈ range j, |Q M q j-Q M q i|

theorem Rect (a b : ℕ) (g : ℕ → ℕ → ℚ) :
    (∑ i : Fin a, ∑ j : Fin b, g i.val j.val) = ∑ i ∈ range a, ∑ j ∈ range b, g i j := by
  simp_rw [Fin.sum_univ_eq_sum_range (g _) b]
  exact Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range b, g i j) a

theorem SumWithin (M : ℚ) (q : ℕ) (w : Fin q → Fin q → ℚ)
    (hs : ∀ i j, w i j = w j i)
    (hw : ∀ i j : Fin q, i.val ≤ j.val → w i j =
      M*((j.val : ℚ)-(i.val : ℚ))+|Q M q j.val-Q M q i.val|) :
    (∑ i, ∑ j, w i j)/2 = Within M q := by
  let f (i j : ℕ) : ℚ := M*|(j : ℚ)-(i : ℚ)| + |Q M q j-Q M q i|
  have hf (i j : ℕ) : f i j = f j i := by
    unfold f
    rw [abs_sub_comm (j : ℚ) i, abs_sub_comm (Q M q j) (Q M q i)]
  have hle (i j : Fin q) (h : i.val ≤ j.val) : w i j = f i.val j.val := by
    change w i j = M*|((j.val : ℚ)-(i.val : ℚ))|+_
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    exact hw i j h
  have hall (i j : Fin q) : w i j = f j.val i.val := by
    rcases le_total i.val j.val with h|h
    · rw [hle i j h, hf]
    · rw [hs, hle j i h]
  rw [show (∑ i, ∑ j, w i j) = ∑ j ∈ range q, ∑ i ∈ range q, f i j from by
    simp_rw [hall]
    exact Rect q q (fun j i => f i j)]
  rw [finite_symmetric_range_sum_twice_triangle q f hf (by intro i; simp [f])]
  have ht (j : ℕ) :
      (∑ i ∈ range j, f i j) =
      M*(∑ i ∈ range j, ((j : ℚ)-(i : ℚ))) +
        ∑ i ∈ range j, |Q M q j-Q M q i| := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hij : (i : ℚ) ≤ (j : ℚ) := by exact_mod_cast (mem_range.mp hi).le
    simp only [f, abs_of_nonneg (sub_nonneg.mpr hij)]
  simp_rw [ht]
  simp only [Within, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

noncomputable def W {V : Type*} (H : V → V → ℚ) (u v : V) := max (H u v) (H v u)

noncomputable def K {V : Type*} (H : V → V → ℚ) (R v : V) := (H R v+H v R)/2

noncomputable def Z {V : Type*} (H : V → V → ℚ) (R v : V) := (H R v-H v R)/2

theorem Max {x y A d : ℚ} (h₁ : x = A+d) (h₂ : y = A-d) :
    max x y = A+|d| := by
  rcases le_total 0 d with h|h
  · rw [abs_of_nonneg h, max_eq_left (by linarith)]; exact h₁
  · rw [abs_of_nonpos h, max_eq_right (by linarith)]; linarith

theorem Arm {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (hc : G.Connected)
    (M : ℚ) (hm : M = ((G.edgeFinset.card+q : ℕ) : ℚ)) :
    let H := simple_walk_mean_hit (tree_attach_pendant_path q G r)
    let R : Fin q ⊕ V := .inr r
    (∀ i : Fin q, H (.inl i) R = M*Depth i.val-Q M q i.val ∧
                  H R (.inl i) = M*Depth i.val+Q M q i.val) ∧
    (∀ (i : Fin q) (v : V), W H (.inl i) (.inr v) =
      K H R (.inr v) + (M*Depth i.val + |Z H R (.inr v)-Q M q i.val|)) ∧
    (∀ i j : Fin q, i.val ≤ j.val → W H (.inl i) (.inl j) =
      M*((j.val : ℚ)-(i.val : ℚ))+|Q M q j.val-Q M q i.val|) := by
  let H := simple_walk_mean_hit (tree_attach_pendant_path q G r)
  let R : Fin q ⊕ V := .inr r
  have io (i : Fin q) :
      H (.inl i) R = M*Depth i.val-Q M q i.val ∧
      H R (.inl i) = M*Depth i.val+Q M q i.val := by
    have hin := simple_walk_pendant_root_profile q G r hc (.inl i)
    change H (.inl i) R = ((i.val : ℚ)+1)*(2*(q : ℚ)-((i.val : ℚ)+1)) at hin
    have he := simple_walk_pendant_arm_commute q G r i hc
    change H (.inl i) R + H R (.inl i) = 2*_*Depth i.val at he
    rw [← hm] at he
    constructor
    · rw [hin]; unfold Q Depth; push_cast; ring
    · rw [hin] at he
      dsimp [Depth, Q] at he ⊢
      push_cast at he ⊢
      linarith only [he]
  refine ⟨io, ?_, ?_⟩
  · intro i v
    obtain ⟨h₁,h₂⟩ := simple_walk_pendant_root_additive q G r v i hc
    change H (.inr v) (.inl i) = H (.inr v) R+H R (.inl i) at h₁
    change H (.inl i) (.inr v) = H (.inl i) R+H R (.inr v) at h₂
    rw [(io i).1] at h₂
    rw [(io i).2] at h₁
    change max (H (.inl i) (.inr v)) (H (.inr v) (.inl i)) = _
    rw [← add_assoc]
    apply Max
    · dsimp only [K,Z]; linarith only [h₂]
    · dsimp only [K,Z]; linarith only [h₁]
  · intro i j hij
    obtain ⟨h₁,h₂⟩ := simple_walk_pendant_intermediate_additive q G r i j hc hij
    change H R (.inl j) = H R (.inl i)+H (.inl i) (.inl j) at h₁
    change H (.inl j) R = H (.inl j) (.inl i)+H (.inl i) R at h₂
    rw [(io j).2,(io i).2] at h₁
    rw [(io j).1,(io i).1] at h₂
    change max (H (.inl i) (.inl j)) (H (.inl j) (.inl i)) = _
    apply Max <;>
      dsimp only [Depth] at h₁ h₂ ⊢ <;> push_cast at h₁ h₂ ⊢ <;>
      linarith only [h₁,h₂]

noncomputable def Square {X V : Type*} [Fintype X] (H : V → V → ℚ) (e : X → V) : ℚ :=
  (∑ x, ∑ y, W H (e x) (e y))/2

noncomputable def Mixed {X Y V : Type*} [Fintype X] [Fintype Y] (H : V → V → ℚ)
    (e : X → V) (f : Y → V) : ℚ := ∑ x, ∑ y, W H (e x) (f y)

theorem SquareSplit {X Y V : Type*} [Fintype X] [Fintype Y] (H : V → V → ℚ)
    (e : X ⊕ Y → V) :
    Square H e = Square H (fun x => e (.inl x)) +
      Square H (fun y => e (.inr y)) +
      Mixed H (fun x => e (.inl x)) (fun y => e (.inr y)) := by
  exact finite_symmetric_sum_sum_type (fun x y => W H (e x) (e y))
    (fun x y => max_comm _ _)

theorem MixedSplit {X Y Z V : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (H : V → V → ℚ) (e : X → V) (f : Y ⊕ Z → V) :
    Mixed H e f = Mixed H e (fun y => f (.inl y)) +
      Mixed H e (fun z => f (.inr z)) := by
  simp only [Mixed, Fintype.sum_sum_type, Finset.sum_add_distrib]

theorem WithinBlock {V : Type*} (H : V → V → ℚ) (M : ℚ) (q : ℕ) (e : Fin q → V)
    (hw : ∀ i j : Fin q, i.val ≤ j.val → W H (e i) (e j) =
      M*((j.val : ℚ)-(i.val : ℚ))+|Q M q j.val-Q M q i.val|) :
    Square H e = Within M q :=
  SumWithin M q _ (fun _ _ => max_comm _ _) hw

end SplitArmBlocks

open Finset
namespace SplitArmBlocks
def baseBlock {p : ℕ} (K D : Fin p → Fin p → ℚ) : ℚ :=
  (∑ x, ∑ y, (K x y+|D x y|))/2
noncomputable def mixedBlock {p : ℕ} (M : ℚ) (K D : Fin p → Fin p → ℚ) (r : Fin p) (q : ℕ) : ℚ :=
  ∑ i : Fin q, ∑ v : Fin p, (K r v + (M*Depth i.val + |D r v-Q M q i.val|))
noncomputable def crossBlock {p : ℕ} (M : ℚ) (K D : Fin p → Fin p → ℚ) (r s : Fin p) (a b : ℕ) : ℚ :=
  ∑ i : Fin a, ∑ j : Fin b, (K r s + M*(Depth i.val+Depth j.val) + |D r s+Q M b j.val-Q M a i.val|)
end SplitArmBlocks
open SplitArmBlocks

theorem simple_walk_arbitrary_two_path_index_blocks {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] (hc : G.Connected)
    (a b : ℕ) (r s : Fin p) (ha : 0<a) (hb : 0<b) (K D : Fin p → Fin p → ℚ)
    (hflip : ∀ v w, K w v=K v w) (hneg : ∀ v w,D w v = -D v w)
    (hcore : ∀ v w, simple_walk_mean_hit
      (tree_attach_pendant_path a (tree_attach_pendant_path b G s) (.inr r))
      (.inr (.inr v)) (.inr (.inr w)) = K v w + D v w) :
    let M : ℚ := (G.edgeFinset.card+(a+b) : ℕ)
    let S := tree_attach_pendant_path a (tree_attach_pendant_path b G s) (.inr r)
    simple_walk_hitting_time_index S = Within M a + Within M b + baseBlock K D +
      mixedBlock M K D r a + mixedBlock M K D s b + crossBlock M K D r s a b := by
  classical
  let A := tree_attach_pendant_path a G r
  let B := tree_attach_pendant_path b G s
  let S := tree_attach_pendant_path a B (.inr r)
  let U := tree_attach_pendant_path b A (.inr s)
  let M : ℚ := (G.edgeFinset.card+(a+b) : ℕ)
  let H := simple_walk_mean_hit S
  let F := simple_walk_mean_hit U
  let e : S ≃g U := tree_attach_pendant_paths_swap_roots_iso a b G r s
  let ar : Fin a → Fin a ⊕ (Fin b ⊕ Fin p) := Sum.inl
  let br : Fin b → Fin a ⊕ (Fin b ⊕ Fin p) := fun j => .inr (.inl j)
  let cr : Fin p → Fin a ⊕ (Fin b ⊕ Fin p) := fun v => .inr (.inr v)
  letI : Nonempty (Fin p) := ⟨r⟩
  have hA := (tree_attach_pendant_path_geometry a G hc r).1
  have hB := (tree_attach_pendant_path_geometry b G hc s).1
  have mA : A.edgeFinset.card = G.edgeFinset.card+a := tree_attach_pendant_path_edge_count_positive a G r ha
  have mB : B.edgeFinset.card = G.edgeFinset.card+b := tree_attach_pendant_path_edge_count_positive b G s hb
  have mS : M = ((B.edgeFinset.card+a : ℕ) : ℚ) := by dsimp only [M]; rw [mB]; congr 1; omega
  have mU : M = ((A.edgeFinset.card+b : ℕ) : ℚ) := by dsimp only [M]; rw [mA]; congr 1; omega
  obtain ⟨_,aMixed,aSame⟩ := Arm a B (.inr r) hB M mS
  obtain ⟨bIO,bMixed,bSame⟩ := Arm b A (.inr s) hA M mU
  have hIso (x y) : H x y = F (e x) (e y) := simple_walk_mean_hit_iso S U e x y
  have hW (x y) : W H x y = W F (e x) (e y) := by unfold W; rw [hIso x y,hIso y x]
  have hCore (v w : Fin p) : H (cr v) (cr w) = K v w+D v w := hcore v w
  have hK (v w : Fin p) : SplitArmBlocks.K H (cr v) (cr w) = K v w := by
    unfold SplitArmBlocks.K; rw [hCore,hCore,hflip v w,hneg v w]; ring
  have hZ (v w : Fin p) : Z H (cr v) (cr w) = D v w := by
    unfold Z; rw [hCore,hCore,hflip v w,hneg v w]; ring
  have coreSquare : Square H cr = baseBlock K D := by
    have h (v w : Fin p) : W H (cr v) (cr w) = K v w+|D v w| := by
      apply Max (hCore v w)
      rw [hCore,hflip v w,hneg v w]; ring
    simp only [Square,h,baseBlock]
  have wa := WithinBlock H M a ar aSame
  have wb := WithinBlock H M b br (by intro i j hij; rw [hW]; exact bSame i j hij)
  have ca : Mixed H ar cr = mixedBlock M K D r a := by
    have h (i : Fin a) (v : Fin p) := aMixed i (.inr v)
    change ∀ i v, W H (ar i) (cr v) = SplitArmBlocks.K H (cr r) (cr v) +
      (M*Depth i.val + |Z H (cr r) (cr v)-Q M a i.val|) at h
    simp only [Mixed,h,hK,hZ,mixedBlock]
  have bThrough (j : Fin b) (v : Fin p) :
      H (cr v) (br j) = H (cr v) (cr s)+(M*Depth j.val+Q M b j.val) ∧
      H (br j) (cr v) = (M*Depth j.val-Q M b j.val)+H (cr s) (cr v) := by
    obtain ⟨h₁,h₂⟩ := simple_walk_pendant_root_additive b A (.inr s) (.inr v) j hA
    obtain ⟨hb₁,hb₂⟩ := bIO j
    change F (e (cr v)) (e (br j)) = F (e (cr v)) (e (cr s)) + F (e (cr s)) (e (br j)) at h₁
    change F (e (br j)) (e (cr v)) = F (e (br j)) (e (cr s))+F (e (cr s)) (e (cr v)) at h₂
    change F (e (br j)) (e (cr s)) = _ at hb₁
    change F (e (cr s)) (e (br j)) = _ at hb₂
    rw [hb₂] at h₁; rw [hb₁] at h₂
    simpa only [hIso] using And.intro h₁ h₂
  have cb : Mixed H br cr = mixedBlock M K D s b := by
    have h (j : Fin b) (v : Fin p) : W H (br j) (cr v) =
        K s v + (M*Depth j.val + |D s v-Q M b j.val|) := by
      rw [← add_assoc]
      apply SplitArmBlocks.Max
      · rw [(bThrough j v).2,hCore]; ring
      · rw [(bThrough j v).1,hCore,hflip s v,hneg s v]; ring
    simp only [Mixed,h,mixedBlock]
  have cx : Mixed H ar br = crossBlock M K D r s a b := by
    have h (i : Fin a) (j : Fin b) : W H (ar i) (br j) =
        K r s + M*(Depth i.val+Depth j.val) +
          |D r s+Q M b j.val-Q M a i.val| := by
      have ha' := aMixed i (.inl j)
      change W H (ar i) (br j) = SplitArmBlocks.K H (cr r) (br j) +
        (M*Depth i.val+|Z H (cr r) (br j)-Q M a i.val|) at ha'
      have hk : SplitArmBlocks.K H (cr r) (br j) = K r s + M*Depth j.val := by
        unfold SplitArmBlocks.K; rw [(bThrough j r).1,(bThrough j r).2,hCore,hCore,hflip r s,hneg r s]; ring
      have hz : Z H (cr r) (br j) = D r s + Q M b j.val := by
        unfold Z; rw [(bThrough j r).1,(bThrough j r).2,hCore,hCore,hflip r s,hneg r s]; ring
      rw [ha',hk,hz]; ring
    simp only [Mixed,h,crossBlock]
  have splitS := SquareSplit H (id : Fin a ⊕ (Fin b ⊕ Fin p) → _)
  change simple_walk_hitting_time_index S = Square H ar + Square H Sum.inr +
    Mixed H ar Sum.inr at splitS
  rw [SquareSplit H Sum.inr,MixedSplit H ar Sum.inr] at splitS
  change simple_walk_hitting_time_index S = Square H ar +
    (Square H br + Square H cr + Mixed H br cr) +
    (Mixed H ar br + Mixed H ar cr) at splitS
  rw [wa,wb,coreSquare,ca,cb,cx] at splitS
  change simple_walk_hitting_time_index S = _
  rw [splitS]; ring
