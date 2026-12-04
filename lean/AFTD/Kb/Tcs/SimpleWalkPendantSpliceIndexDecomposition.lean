import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkPendantRootAdditive
import AFTD.Kb.Tcs.SimpleWalkPendantIntermediateAdditive
import AFTD.Kb.Tcs.SimpleWalkPendantArmCommute
import AFTD.Kb.Tcs.SimpleWalkPendantArmToRoot
import AFTD.Kb.Tcs.SimpleWalkMeanHitIso
import AFTD.Kb.Tcs.TreeAttachPendantPathsSwapIso
import AFTD.Kb.Tcs.HittingSpliceAbstractDecomposition
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.FiniteSymmetricRangeSumTwiceTriangle
import AFTD.Kb.Tcs.SimpleWalkPendantRootProfile
import AFTD.Kb.Tcs.FiniteSymmetricSumSumType
import AFTD.Kb.Tcs.TreeAttachPendantPathGeometry
import AFTD.Kb.Tcs.TreeAttachPendantPathEdgeCountPositive
import AFTD.Kb.Tcs.SimpleWalkPendantMergeCoreInvariantPositive
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Wt

/-!
# simple_walk_pendant_splice_index_decomposition

Topic: graphs   Node: 5720dee0f50b

Provenance: helper lemma. Directed hitting-time decomposition for a pendant-arm splice toward OP-2435, arXiv:2611.34295.

For a connected finite core and two positive pendant arms at one root, the difference between the merged-arm and two-arm hitting-time indices equals the displayed sum of core-potential gains plus the branch gain.
-/

open Finset

private noncomputable def pendantSplitDepth (i : ℕ) : ℚ := ((i+1 : ℕ) : ℚ)
private noncomputable def pendantSplitQ (M : ℚ) (q i : ℕ) : ℚ :=
  pendantSplitDepth i * (M-2*(q : ℚ)+pendantSplitDepth i)

private noncomputable def pendantSplitWithin (M : ℚ) (q : ℕ) : ℚ :=
  M*(∑ j ∈ range q, ∑ i ∈ range j, ((j : ℚ)-(i : ℚ))) +
    ∑ j ∈ range q, ∑ i ∈ range j, |pendantSplitQ M q j-pendantSplitQ M q i|

private noncomputable def pendantSplitAcross (M : ℚ) (a b : ℕ) : ℚ :=
  M*(∑ i ∈ range a, ∑ j ∈ range b, (pendantSplitDepth i+pendantSplitDepth j)) +
    ∑ i ∈ range a, ∑ j ∈ range b, |pendantSplitQ M a i-pendantSplitQ M b j|

private noncomputable def pendantSplitCore {V : Type*} [Fintype V] (M : ℚ) (z : V → ℚ) (q : ℕ) : ℚ :=
  ∑ v : V, ∑ i ∈ range q, (M*pendantSplitDepth i+|z v-pendantSplitQ M q i|)

private theorem pendantSplitRect (a b : ℕ) (g : ℕ → ℕ → ℚ) :
    (∑ i : Fin a, ∑ j : Fin b, g i.val j.val) = ∑ i ∈ range a, ∑ j ∈ range b, g i j := by
  simp_rw [Fin.sum_univ_eq_sum_range (g _) b]
  exact Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range b, g i j) a

private theorem pendantSplitSumWithin (M : ℚ) (q : ℕ) (w : Fin q → Fin q → ℚ)
    (hs : ∀ i j, w i j = w j i)
    (hw : ∀ i j : Fin q, i.val ≤ j.val → w i j =
      M*((j.val : ℚ)-(i.val : ℚ))+|pendantSplitQ M q j.val-pendantSplitQ M q i.val|) :
    (∑ i, ∑ j, w i j)/2 = pendantSplitWithin M q := by
  let f (i j : ℕ) : ℚ := M*|(j : ℚ)-(i : ℚ)| + |pendantSplitQ M q j-pendantSplitQ M q i|
  have hf (i j : ℕ) : f i j = f j i := by
    unfold f
    rw [abs_sub_comm (j : ℚ) i, abs_sub_comm (pendantSplitQ M q j) (pendantSplitQ M q i)]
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
    exact pendantSplitRect q q (fun j i => f i j)]
  rw [finite_symmetric_range_sum_twice_triangle q f hf (by intro i; simp [f])]
  have ht (j : ℕ) :
      (∑ i ∈ range j, f i j) =
      M*(∑ i ∈ range j, ((j : ℚ)-(i : ℚ))) +
        ∑ i ∈ range j, |pendantSplitQ M q j-pendantSplitQ M q i| := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hij : (i : ℚ) ≤ (j : ℚ) := by exact_mod_cast (mem_range.mp hi).le
    simp only [f, abs_of_nonneg (sub_nonneg.mpr hij)]
  simp_rw [ht]
  simp only [pendantSplitWithin, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem pendantSplitSumCore {V : Type*} [Fintype V] (M : ℚ) (z K : V → ℚ) (q : ℕ)
    (w : Fin q → V → ℚ)
    (hw : ∀ i v, w i v = K v + (M*pendantSplitDepth i.val + |z v-pendantSplitQ M q i.val|)) :
    (∑ i, ∑ v, w i v) = (q : ℚ)*(∑ v, K v) + pendantSplitCore M z q := by
  rw [Finset.sum_comm]
  have hv (v : V) : (∑ i, w i v) = (q : ℚ)*K v +
      ∑ i ∈ range q, (M*pendantSplitDepth i + |z v-pendantSplitQ M q i|) := by
    simp_rw [hw]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact congrArg _ (Fin.sum_univ_eq_sum_range (fun i => M*pendantSplitDepth i + |z v-pendantSplitQ M q i|) q)
  simp_rw [hv]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

private theorem pendantSplitSumAcross (M : ℚ) (a b : ℕ) (w : Fin a → Fin b → ℚ)
    (hw : ∀ i j, w i j = M*(pendantSplitDepth i.val+pendantSplitDepth j.val) +
      |pendantSplitQ M a i.val-pendantSplitQ M b j.val|) :
    (∑ i, ∑ j, w i j) = pendantSplitAcross M a b := by
  simp_rw [hw]
  rw [pendantSplitRect a b (fun i j => M*(pendantSplitDepth i+pendantSplitDepth j)+|pendantSplitQ M a i-pendantSplitQ M b j|)]
  simp only [pendantSplitAcross, Finset.sum_add_distrib, ← Finset.mul_sum]

private noncomputable def pendantSplitW {V : Type*} (H : V → V → ℚ) (u v : V) := max (H u v) (H v u)
private noncomputable def pendantSplitK {V : Type*} (H : V → V → ℚ) (R v : V) := (H R v+H v R)/2
private noncomputable def pendantSplitZ {V : Type*} (H : V → V → ℚ) (R v : V) := (H R v-H v R)/2

private theorem pendantSplitMax {x y A d : ℚ} (h₁ : x = A+d) (h₂ : y = A-d) :
    max x y = A+|d| := by
  rcases le_total 0 d with h|h
  · rw [abs_of_nonneg h, max_eq_left (by linarith)]; exact h₁
  · rw [abs_of_nonpos h, max_eq_right (by linarith)]; linarith

private theorem pendantSplitArm {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (hc : G.Connected)
    (M : ℚ) (hm : M = ((G.edgeFinset.card+q : ℕ) : ℚ)) :
    let H := simple_walk_mean_hit (tree_attach_pendant_path q G r)
    let R : Fin q ⊕ V := .inr r
    (∀ i : Fin q, H (.inl i) R = M*pendantSplitDepth i.val-pendantSplitQ M q i.val ∧
                  H R (.inl i) = M*pendantSplitDepth i.val+pendantSplitQ M q i.val) ∧
    (∀ (i : Fin q) (v : V), pendantSplitW H (.inl i) (.inr v) =
      pendantSplitK H R (.inr v) + (M*pendantSplitDepth i.val + |pendantSplitZ H R (.inr v)-pendantSplitQ M q i.val|)) ∧
    (∀ i j : Fin q, i.val ≤ j.val → pendantSplitW H (.inl i) (.inl j) =
      M*((j.val : ℚ)-(i.val : ℚ))+|pendantSplitQ M q j.val-pendantSplitQ M q i.val|) := by
  let H := simple_walk_mean_hit (tree_attach_pendant_path q G r)
  let R : Fin q ⊕ V := .inr r
  have io (i : Fin q) :
      H (.inl i) R = M*pendantSplitDepth i.val-pendantSplitQ M q i.val ∧
      H R (.inl i) = M*pendantSplitDepth i.val+pendantSplitQ M q i.val := by
    have hin := simple_walk_pendant_root_profile q G r hc (.inl i)
    change H (.inl i) R = ((i.val : ℚ)+1)*(2*(q : ℚ)-((i.val : ℚ)+1)) at hin
    have he := simple_walk_pendant_arm_commute q G r i hc
    change H (.inl i) R + H R (.inl i) = 2*_*pendantSplitDepth i.val at he
    rw [← hm] at he
    constructor
    · rw [hin]; unfold pendantSplitQ pendantSplitDepth; push_cast; ring
    · rw [hin] at he
      dsimp [pendantSplitDepth, pendantSplitQ] at he ⊢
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
    apply pendantSplitMax
    · dsimp only [pendantSplitK,pendantSplitZ]; linarith only [h₂]
    · dsimp only [pendantSplitK,pendantSplitZ]; linarith only [h₁]
  · intro i j hij
    obtain ⟨h₁,h₂⟩ := simple_walk_pendant_intermediate_additive q G r i j hc hij
    change H R (.inl j) = H R (.inl i)+H (.inl i) (.inl j) at h₁
    change H (.inl j) R = H (.inl j) (.inl i)+H (.inl i) R at h₂
    rw [(io j).2,(io i).2] at h₁
    rw [(io j).1,(io i).1] at h₂
    change max (H (.inl i) (.inl j)) (H (.inl j) (.inl i)) = _
    apply pendantSplitMax <;>
      dsimp only [pendantSplitDepth] at h₁ h₂ ⊢ <;> push_cast at h₁ h₂ ⊢ <;>
      linarith only [h₁,h₂]

private noncomputable def pendantSplitSquare {X V : Type*} [Fintype X] (H : V → V → ℚ) (e : X → V) : ℚ :=
  (∑ x, ∑ y, pendantSplitW H (e x) (e y))/2

private noncomputable def pendantSplitMixed {X Y V : Type*} [Fintype X] [Fintype Y] (H : V → V → ℚ)
    (e : X → V) (f : Y → V) : ℚ := ∑ x, ∑ y, pendantSplitW H (e x) (f y)

private theorem pendantSplitSquareSplit {X Y V : Type*} [Fintype X] [Fintype Y] (H : V → V → ℚ)
    (e : X ⊕ Y → V) :
    pendantSplitSquare H e = pendantSplitSquare H (fun x => e (.inl x)) +
      pendantSplitSquare H (fun y => e (.inr y)) +
      pendantSplitMixed H (fun x => e (.inl x)) (fun y => e (.inr y)) := by
  exact finite_symmetric_sum_sum_type (fun x y => pendantSplitW H (e x) (e y))
    (fun x y => max_comm _ _)

private theorem pendantSplitMixedSplit {X Y Z V : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (H : V → V → ℚ) (e : X → V) (f : Y ⊕ Z → V) :
    pendantSplitMixed H e f = pendantSplitMixed H e (fun y => f (.inl y)) +
      pendantSplitMixed H e (fun z => f (.inr z)) := by
  simp only [pendantSplitMixed, Fintype.sum_sum_type, Finset.sum_add_distrib]

private theorem pendantSplitWithinBlock {V : Type*} (H : V → V → ℚ) (M : ℚ) (q : ℕ) (e : Fin q → V)
    (hw : ∀ i j : Fin q, i.val ≤ j.val → pendantSplitW H (e i) (e j) =
      M*((j.val : ℚ)-(i.val : ℚ))+|pendantSplitQ M q j.val-pendantSplitQ M q i.val|) :
    pendantSplitSquare H e = pendantSplitWithin M q :=
  pendantSplitSumWithin M q _ (fun _ _ => max_comm _ _) hw

private theorem pendantSplitCoreBlock {U V : Type*} [Fintype U] (H : V → V → ℚ) (M : ℚ) (z K : U → ℚ)
    (q : ℕ) (e : Fin q → V) (f : U → V)
    (hw : ∀ i v, pendantSplitW H (e i) (f v) =
      K v + (M*pendantSplitDepth i.val + |z v-pendantSplitQ M q i.val|)) :
    pendantSplitMixed H e f = (q : ℚ)*(∑ v, K v) + pendantSplitCore M z q :=
  pendantSplitSumCore M z K q _ hw

private theorem pendantSplitCrossBlock {V : Type*} (H : V → V → ℚ) (M : ℚ) (a b : ℕ)
    (e : Fin a → V) (f : Fin b → V)
    (hw : ∀ i j, pendantSplitW H (e i) (f j) = M*(pendantSplitDepth i.val+pendantSplitDepth j.val)+
      |pendantSplitQ M a i.val-pendantSplitQ M b j.val|) :
    pendantSplitMixed H e f = pendantSplitAcross M a b :=
  pendantSplitSumAcross M a b _ hw

private theorem pendantSplitGraph (a b p : ℕ) (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] (r : Fin p)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : G.Connected) :
    let t := a+b
    let M : ℚ := (G.edgeFinset.card+t : ℕ)
    let S := tree_attach_pendant_path a (tree_attach_pendant_path b G r) (.inr r)
    let H := simple_walk_mean_hit S
    let R := (Sum.inr (Sum.inr r) : Fin a ⊕ (Fin b ⊕ Fin p))
    let z := fun v : Fin p => (H R (.inr (.inr v))-H (.inr (.inr v)) R)/2
    simple_walk_hitting_time_index (tree_attach_pendant_path t G r) - simple_walk_hitting_time_index S =
      (pendantSplitCore M z t + pendantSplitWithin M t) -
       (pendantSplitCore M z a + pendantSplitCore M z b + pendantSplitWithin M a + pendantSplitWithin M b + pendantSplitAcross M a b) := by
  classical
  let t := a+b
  let A := tree_attach_pendant_path a G r
  let B := tree_attach_pendant_path b G r
  let M : ℚ := (G.edgeFinset.card+t : ℕ)
  let T := tree_attach_pendant_path t G r
  let S := tree_attach_pendant_path a B (.inr r)
  let U := tree_attach_pendant_path b A (.inr r)
  let H := simple_walk_mean_hit S
  let J := simple_walk_mean_hit T
  let F := simple_walk_mean_hit U
  let e : S ≃g U := tree_attach_pendant_paths_swap_iso a b G r
  let ar : Fin a → Fin a ⊕ (Fin b ⊕ Fin p) := Sum.inl
  let br : Fin b → Fin a ⊕ (Fin b ⊕ Fin p) := fun j => .inr (.inl j)
  let cr : Fin p → Fin a ⊕ (Fin b ⊕ Fin p) := fun v => .inr (.inr v)
  let K := fun v : Fin p => pendantSplitK H (cr r) (cr v)
  let z := fun v : Fin p => pendantSplitZ H (cr r) (cr v)
  have hA := (tree_attach_pendant_path_geometry a G hc r).1
  have hB := (tree_attach_pendant_path_geometry b G hc r).1
  have mA : A.edgeFinset.card = G.edgeFinset.card + a := tree_attach_pendant_path_edge_count_positive a G r ha
  have mB : B.edgeFinset.card = G.edgeFinset.card + b := tree_attach_pendant_path_edge_count_positive b G r hb
  have mS : M = ((B.edgeFinset.card+a : ℕ) : ℚ) := by dsimp only [M,t]; rw [mB]; congr 1; omega
  have mU : M = ((A.edgeFinset.card+b : ℕ) : ℚ) := by dsimp only [M,t]; rw [mA]; congr 1; omega
  obtain ⟨_,tMixed,tSame⟩ := pendantSplitArm t G r hc M rfl
  obtain ⟨_,aMixed,aSame⟩ := pendantSplitArm a B (.inr r) hB M mS
  obtain ⟨bIO,bMixed,bSame⟩ := pendantSplitArm b A (.inr r) hA M mU
  have hIso (x y) : H x y = F (e x) (e y) := simple_walk_mean_hit_iso S U e x y
  have hW (x y) : pendantSplitW H x y = pendantSplitW F (e x) (e y) := by
    unfold pendantSplitW; rw [hIso x y, hIso y x]
  have hCore (v w : Fin p) : J (.inr v) (.inr w) = H (cr v) (cr w) :=
    (simple_walk_pendant_merge_core_invariant_positive a b G r v w ha hb hc).symm
  have wt := pendantSplitWithinBlock J M t Sum.inl tSame
  have wa := pendantSplitWithinBlock H M a ar aSame
  have wb := pendantSplitWithinBlock H M b br (by
    intro i j hij; rw [hW]; exact bSame i j hij)
  have ca := pendantSplitCoreBlock H M z K a ar cr (fun i v => aMixed i (.inr v))
  have ct := pendantSplitCoreBlock J M z K t Sum.inl Sum.inr (by
    intro i v
    have h := tMixed i v
    change pendantSplitW J (.inl i) (.inr v) = pendantSplitK J (.inr r) (.inr v) + (_ + |pendantSplitZ J (.inr r) (.inr v)-_|) at h
    simpa only [K,z,pendantSplitK,pendantSplitZ,hCore] using h)
  have cb := pendantSplitCoreBlock H M z K b br cr (by
    intro i v
    rw [hW]
    change pendantSplitW F (.inl i) (.inr (.inr v)) = _
    have h := bMixed i (.inr v)
    change pendantSplitW F (.inl i) (.inr (.inr v)) =
      pendantSplitK F (e (cr r)) (e (cr v)) + (_ + |pendantSplitZ F (e (cr r)) (e (cr v)) - _|) at h
    simpa only [K,z,pendantSplitK,pendantSplitZ,hIso] using h)
  have cx := pendantSplitCrossBlock H M a b ar br (by
    intro i j
    have h := aMixed i (.inl j)
    change pendantSplitW H (ar i) (br j) =
      pendantSplitK H (cr r) (br j) + (M*pendantSplitDepth i.val+|pendantSplitZ H (cr r) (br j)-pendantSplitQ M a i.val|) at h
    obtain ⟨hback,hout⟩ := bIO j
    change F (e (br j)) (e (cr r)) = _ at hback
    change F (e (cr r)) (e (br j)) = _ at hout
    have hk : pendantSplitK H (cr r) (br j) = M*pendantSplitDepth j.val := by
      unfold pendantSplitK; rw [hIso,hIso,hback,hout]; ring
    have hz : pendantSplitZ H (cr r) (br j) = pendantSplitQ M b j.val := by
      unfold pendantSplitZ; rw [hIso,hIso,hback,hout]; ring
    rw [h,hk,hz,abs_sub_comm]; ring)
  have csq : pendantSplitSquare J (Sum.inr : Fin p → Fin t ⊕ Fin p) = pendantSplitSquare H cr := by
    simp only [pendantSplitSquare,pendantSplitW,hCore]
  have splitT := pendantSplitSquareSplit J (id : Fin t ⊕ Fin p → _)
  change simple_walk_hitting_time_index T = _ at splitT
  change simple_walk_hitting_time_index T = pendantSplitSquare J Sum.inl + pendantSplitSquare J Sum.inr +
    pendantSplitMixed J Sum.inl Sum.inr at splitT
  rw [wt,csq,ct] at splitT
  have splitS := pendantSplitSquareSplit H (id : Fin a ⊕ (Fin b ⊕ Fin p) → _)
  change simple_walk_hitting_time_index S = pendantSplitSquare H ar + pendantSplitSquare H Sum.inr +
    pendantSplitMixed H ar Sum.inr at splitS
  rw [pendantSplitSquareSplit H Sum.inr,pendantSplitMixedSplit H ar Sum.inr] at splitS
  change simple_walk_hitting_time_index S = pendantSplitSquare H ar +
    (pendantSplitSquare H br + pendantSplitSquare H cr + pendantSplitMixed H br cr) +
    (pendantSplitMixed H ar br + pendantSplitMixed H ar cr) at splitS
  rw [wa,wb,cb,cx,ca] at splitS
  change simple_walk_hitting_time_index T - simple_walk_hitting_time_index S =
    (pendantSplitCore M z t + pendantSplitWithin M t) -
      (pendantSplitCore M z a + pendantSplitCore M z b + pendantSplitWithin M a + pendantSplitWithin M b + pendantSplitAcross M a b)
  rw [splitT,splitS]
  dsimp only [t]; push_cast; ring

theorem simple_walk_pendant_splice_index_decomposition :
  ∀ (a b p : ℕ) (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] (r : Fin p),
    1 ≤ a → 1 ≤ b → G.Connected →
    let t := a+b
    let M : ℚ := (G.edgeFinset.card+t : ℕ)
    let S := tree_attach_pendant_path a (tree_attach_pendant_path b G r) (.inr r)
    let H := simple_walk_mean_hit S
    let R := (Sum.inr (Sum.inr r) : Fin a ⊕ (Fin b ⊕ Fin p))
    let z := fun v : Fin p => (H R (.inr (.inr v))-H (.inr (.inr v)) R)/2
    let Q := fun s i : ℕ => ((i+1 : ℕ) : ℚ)*(M-2*(s : ℚ)+((i+1 : ℕ) : ℚ))
    let C := fun v : Fin p => M*(a : ℚ)*(b : ℚ) +
      (∑ i ∈ Finset.range t, |z v-Q t i|) -
      (∑ i ∈ Finset.range a, |z v-Q a i|) -
      (∑ i ∈ Finset.range b, |z v-Q b i|)
    let D := fun s : ℕ => ∑ j ∈ Finset.range s, ∑ i ∈ Finset.range j, |Q s j-Q s i|
    let X := (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, |Q a i-Q b j|)
    simple_walk_hitting_time_index (tree_attach_pendant_path t G r) -
      simple_walk_hitting_time_index S =
        (∑ v : Fin p, C v)+(-M*(a : ℚ)*(b : ℚ)+D t-D a-D b-X) := by
  intro a b p G inst r ha hb hc
  let t := a+b
  let M : ℚ := (G.edgeFinset.card+t : ℕ)
  let H := simple_walk_mean_hit (tree_attach_pendant_path a (tree_attach_pendant_path b G r) (.inr r))
  let R := (Sum.inr (Sum.inr r) : Fin a ⊕ (Fin b ⊕ Fin p))
  let z := fun v : Fin p => (H R (.inr (.inr v))-H (.inr (.inr v)) R)/2
  have h := hitting_splice_abstract_decomposition a b p G.edgeFinset.card z
  change _ - _ = _
  rw [pendantSplitGraph a b p G r ha hb hc]
  change (pendantSplitCore M z t + pendantSplitWithin M t) -
    (pendantSplitCore M z a + pendantSplitCore M z b + pendantSplitWithin M a + pendantSplitWithin M b + pendantSplitAcross M a b) = _
  dsimp only [pendantSplitCore,pendantSplitWithin,pendantSplitAcross,pendantSplitQ,pendantSplitDepth,M,t] at *
  linear_combination h
