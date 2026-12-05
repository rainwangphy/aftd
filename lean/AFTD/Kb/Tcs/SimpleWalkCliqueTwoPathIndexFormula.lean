import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkTwoPendantCliqueCoreProfile
import AFTD.Kb.Tcs.TreeAttachPendantPathsSwapRootsIso
import AFTD.Kb.Tcs.TreeAttachPendantPathEdgeCountPositive
import AFTD.Kb.Tcs.TreeAttachPendantPathGeometry
import AFTD.Kb.Tcs.FiniteSymmetricSumSumType
import AFTD.Kb.Tcs.FiniteSymmetricRangeSumTwiceTriangle
import AFTD.Kb.Tcs.SimpleWalkPendantRootProfile
import AFTD.Kb.Tcs.SimpleWalkPendantArmCommute
import AFTD.Kb.Tcs.SimpleWalkPendantRootAdditive
import AFTD.Kb.Tcs.SimpleWalkPendantIntermediateAdditive
import AFTD.Kb.Tcs.SimpleWalkMeanHitIso
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.F

/-!
# simple_walk_clique_two_path_index_formula

Topic: graphs   Node: 9301c1ca8d8a

Provenance: helper lemma. Directed hitting times and distance layers for OP-2435, arXiv:2611.34295, section 3.

The hitting-time index of a clique with two positive pendant paths at arbitrary roots is an explicit finite rational sum over both path blocks, the clique block, mixed pairs and cross-path pairs. The only root dependence is through the two root loads and the uniform clique commute term.
-/

open Finset

private noncomputable def cliquePathFormulaDepth (i : ℕ) : ℚ := ((i+1 : ℕ) : ℚ)

private noncomputable def cliquePathFormulaQ (M : ℚ) (q i : ℕ) : ℚ :=
  cliquePathFormulaDepth i * (M-2*(q : ℚ)+cliquePathFormulaDepth i)

private noncomputable def cliquePathFormulaWithin (M : ℚ) (q : ℕ) : ℚ :=
  M*(∑ j ∈ range q, ∑ i ∈ range j, ((j : ℚ)-(i : ℚ))) +
    ∑ j ∈ range q, ∑ i ∈ range j, |cliquePathFormulaQ M q j-cliquePathFormulaQ M q i|

private theorem cliquePathFormulaRect (a b : ℕ) (g : ℕ → ℕ → ℚ) :
    (∑ i : Fin a, ∑ j : Fin b, g i.val j.val) = ∑ i ∈ range a, ∑ j ∈ range b, g i j := by
  simp_rw [Fin.sum_univ_eq_sum_range (g _) b]
  exact Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range b, g i j) a

private theorem cliquePathFormulaSumWithin (M : ℚ) (q : ℕ) (w : Fin q → Fin q → ℚ)
    (hs : ∀ i j, w i j = w j i)
    (hw : ∀ i j : Fin q, i.val ≤ j.val → w i j =
      M*((j.val : ℚ)-(i.val : ℚ))+|cliquePathFormulaQ M q j.val-cliquePathFormulaQ M q i.val|) :
    (∑ i, ∑ j, w i j)/2 = cliquePathFormulaWithin M q := by
  let f (i j : ℕ) : ℚ := M*|(j : ℚ)-(i : ℚ)| + |cliquePathFormulaQ M q j-cliquePathFormulaQ M q i|
  have hf (i j : ℕ) : f i j = f j i := by
    unfold f
    rw [abs_sub_comm (j : ℚ) i, abs_sub_comm (cliquePathFormulaQ M q j) (cliquePathFormulaQ M q i)]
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
    exact cliquePathFormulaRect q q (fun j i => f i j)]
  rw [finite_symmetric_range_sum_twice_triangle q f hf (by intro i; simp [f])]
  have ht (j : ℕ) :
      (∑ i ∈ range j, f i j) =
      M*(∑ i ∈ range j, ((j : ℚ)-(i : ℚ))) +
        ∑ i ∈ range j, |cliquePathFormulaQ M q j-cliquePathFormulaQ M q i| := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hij : (i : ℚ) ≤ (j : ℚ) := by exact_mod_cast (mem_range.mp hi).le
    simp only [f, abs_of_nonneg (sub_nonneg.mpr hij)]
  simp_rw [ht]
  simp only [cliquePathFormulaWithin, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private noncomputable def cliquePathFormulaW {V : Type*} (H : V → V → ℚ) (u v : V) := max (H u v) (H v u)

private noncomputable def cliquePathFormulaK {V : Type*} (H : V → V → ℚ) (R v : V) := (H R v+H v R)/2

private noncomputable def cliquePathFormulaZ {V : Type*} (H : V → V → ℚ) (R v : V) := (H R v-H v R)/2

private theorem cliquePathFormulaMax {x y A d : ℚ} (h₁ : x = A+d) (h₂ : y = A-d) :
    max x y = A+|d| := by
  rcases le_total 0 d with h|h
  · rw [abs_of_nonneg h, max_eq_left (by linarith)]; exact h₁
  · rw [abs_of_nonpos h, max_eq_right (by linarith)]; linarith

private theorem cliquePathFormulaArm {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (hc : G.Connected)
    (M : ℚ) (hm : M = ((G.edgeFinset.card+q : ℕ) : ℚ)) :
    let H := simple_walk_mean_hit (tree_attach_pendant_path q G r)
    let R : Fin q ⊕ V := .inr r
    (∀ i : Fin q, H (.inl i) R = M*cliquePathFormulaDepth i.val-cliquePathFormulaQ M q i.val ∧
                  H R (.inl i) = M*cliquePathFormulaDepth i.val+cliquePathFormulaQ M q i.val) ∧
    (∀ (i : Fin q) (v : V), cliquePathFormulaW H (.inl i) (.inr v) =
      cliquePathFormulaK H R (.inr v) + (M*cliquePathFormulaDepth i.val + |cliquePathFormulaZ H R (.inr v)-cliquePathFormulaQ M q i.val|)) ∧
    (∀ i j : Fin q, i.val ≤ j.val → cliquePathFormulaW H (.inl i) (.inl j) =
      M*((j.val : ℚ)-(i.val : ℚ))+|cliquePathFormulaQ M q j.val-cliquePathFormulaQ M q i.val|) := by
  let H := simple_walk_mean_hit (tree_attach_pendant_path q G r)
  let R : Fin q ⊕ V := .inr r
  have io (i : Fin q) :
      H (.inl i) R = M*cliquePathFormulaDepth i.val-cliquePathFormulaQ M q i.val ∧
      H R (.inl i) = M*cliquePathFormulaDepth i.val+cliquePathFormulaQ M q i.val := by
    have hin := simple_walk_pendant_root_profile q G r hc (.inl i)
    change H (.inl i) R = ((i.val : ℚ)+1)*(2*(q : ℚ)-((i.val : ℚ)+1)) at hin
    have he := simple_walk_pendant_arm_commute q G r i hc
    change H (.inl i) R + H R (.inl i) = 2*_*cliquePathFormulaDepth i.val at he
    rw [← hm] at he
    constructor
    · rw [hin]; unfold cliquePathFormulaQ cliquePathFormulaDepth; push_cast; ring
    · rw [hin] at he
      dsimp [cliquePathFormulaDepth, cliquePathFormulaQ] at he ⊢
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
    apply cliquePathFormulaMax
    · dsimp only [cliquePathFormulaK,cliquePathFormulaZ]; linarith only [h₂]
    · dsimp only [cliquePathFormulaK,cliquePathFormulaZ]; linarith only [h₁]
  · intro i j hij
    obtain ⟨h₁,h₂⟩ := simple_walk_pendant_intermediate_additive q G r i j hc hij
    change H R (.inl j) = H R (.inl i)+H (.inl i) (.inl j) at h₁
    change H (.inl j) R = H (.inl j) (.inl i)+H (.inl i) R at h₂
    rw [(io j).2,(io i).2] at h₁
    rw [(io j).1,(io i).1] at h₂
    change max (H (.inl i) (.inl j)) (H (.inl j) (.inl i)) = _
    apply cliquePathFormulaMax <;>
      dsimp only [cliquePathFormulaDepth] at h₁ h₂ ⊢ <;> push_cast at h₁ h₂ ⊢ <;>
      linarith only [h₁,h₂]

private noncomputable def cliquePathFormulaSquare {X V : Type*} [Fintype X] (H : V → V → ℚ) (e : X → V) : ℚ :=
  (∑ x, ∑ y, cliquePathFormulaW H (e x) (e y))/2

private noncomputable def cliquePathFormulaMixed {X Y V : Type*} [Fintype X] [Fintype Y] (H : V → V → ℚ)
    (e : X → V) (f : Y → V) : ℚ := ∑ x, ∑ y, cliquePathFormulaW H (e x) (f y)

private theorem cliquePathFormulaSquareSplit {X Y V : Type*} [Fintype X] [Fintype Y] (H : V → V → ℚ)
    (e : X ⊕ Y → V) :
    cliquePathFormulaSquare H e = cliquePathFormulaSquare H (fun x => e (.inl x)) +
      cliquePathFormulaSquare H (fun y => e (.inr y)) +
      cliquePathFormulaMixed H (fun x => e (.inl x)) (fun y => e (.inr y)) := by
  exact finite_symmetric_sum_sum_type (fun x y => cliquePathFormulaW H (e x) (e y))
    (fun x y => max_comm _ _)

private theorem cliquePathFormulaMixedSplit {X Y Z V : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (H : V → V → ℚ) (e : X → V) (f : Y ⊕ Z → V) :
    cliquePathFormulaMixed H e f = cliquePathFormulaMixed H e (fun y => f (.inl y)) +
      cliquePathFormulaMixed H e (fun z => f (.inr z)) := by
  simp only [cliquePathFormulaMixed, Fintype.sum_sum_type, Finset.sum_add_distrib]

private theorem cliquePathFormulaWithinBlock {V : Type*} (H : V → V → ℚ) (M : ℚ) (q : ℕ) (e : Fin q → V)
    (hw : ∀ i j : Fin q, i.val ≤ j.val → cliquePathFormulaW H (e i) (e j) =
      M*((j.val : ℚ)-(i.val : ℚ))+|cliquePathFormulaQ M q j.val-cliquePathFormulaQ M q i.val|) :
    cliquePathFormulaSquare H e = cliquePathFormulaWithin M q :=
  cliquePathFormulaSumWithin M q _ (fun _ _ => max_comm _ _) hw

private noncomputable def cliquePathFormulaCliqueArmMass {p : ℕ} (a b : ℕ) (r s x : Fin p) : ℚ :=
  (if x=r then (a : ℚ) else 0) + (if x=s then (b : ℚ) else 0)

private noncomputable def cliquePathFormulaCliqueHalfCommute {p : ℕ} (M : ℚ) (x y : Fin p) : ℚ :=
  if x=y then 0 else 2*M/(p : ℚ)

private noncomputable def cliquePathFormulaCliqueArmDip {p : ℕ} (L : Fin p → ℚ) (x y : Fin p) : ℚ :=
  2*(L x-L y)/(p : ℚ)

private noncomputable def cliquePathFormulaCliqueWithinCore {p : ℕ} (M : ℚ) (L : Fin p → ℚ) : ℚ :=
  (∑ x, ∑ y, (cliquePathFormulaCliqueHalfCommute M x y+|cliquePathFormulaCliqueArmDip L x y|))/2

private noncomputable def cliquePathFormulaCliquePathMixed {p : ℕ} (M : ℚ) (L : Fin p → ℚ) (r : Fin p) (q : ℕ) : ℚ :=
  ∑ i : Fin q, ∑ v : Fin p, (cliquePathFormulaCliqueHalfCommute M r v +
    (M*cliquePathFormulaDepth i.val + |cliquePathFormulaCliqueArmDip L r v-cliquePathFormulaQ M q i.val|))

private noncomputable def cliquePathFormulaCliquePathCross {p : ℕ} (M : ℚ) (L : Fin p → ℚ) (r s : Fin p) (a b : ℕ) : ℚ :=
  ∑ i : Fin a, ∑ j : Fin b, (cliquePathFormulaCliqueHalfCommute M r s +
    M*(cliquePathFormulaDepth i.val+cliquePathFormulaDepth j.val) +
    |cliquePathFormulaCliqueArmDip L r s+cliquePathFormulaQ M b j.val-cliquePathFormulaQ M a i.val|)

private theorem cliquePathFormulaCliquePathIndexFormula (a b p : ℕ) (r s : Fin p) (ha : 0<a) (hb : 0<b) :
    let G := (⊤ : SimpleGraph (Fin p))
    let M : ℚ := (G.edgeFinset.card+(a+b) : ℕ)
    let S := tree_attach_pendant_path a (tree_attach_pendant_path b G s) (.inr r)
    let L := cliquePathFormulaCliqueArmMass a b r s
    simple_walk_hitting_time_index S =
      cliquePathFormulaWithin M a + cliquePathFormulaWithin M b + cliquePathFormulaCliqueWithinCore M L +
      cliquePathFormulaCliquePathMixed M L r a + cliquePathFormulaCliquePathMixed M L s b + cliquePathFormulaCliquePathCross M L r s a b := by
  classical
  let G := (⊤ : SimpleGraph (Fin p))
  let A := tree_attach_pendant_path a G r
  let B := tree_attach_pendant_path b G s
  let S := tree_attach_pendant_path a B (.inr r)
  let U := tree_attach_pendant_path b A (.inr s)
  let M : ℚ := (G.edgeFinset.card+(a+b) : ℕ)
  let L := cliquePathFormulaCliqueArmMass a b r s
  let H := simple_walk_mean_hit S
  let F := simple_walk_mean_hit U
  let e : S ≃g U := tree_attach_pendant_paths_swap_roots_iso a b G r s
  let ar : Fin a → Fin a ⊕ (Fin b ⊕ Fin p) := Sum.inl
  let br : Fin b → Fin a ⊕ (Fin b ⊕ Fin p) := fun j => .inr (.inl j)
  let cr : Fin p → Fin a ⊕ (Fin b ⊕ Fin p) := fun v => .inr (.inr v)
  letI : Nonempty (Fin p) := ⟨r⟩
  have hc : G.Connected := SimpleGraph.connected_top
  have hA := (tree_attach_pendant_path_geometry a G hc r).1
  have hB := (tree_attach_pendant_path_geometry b G hc s).1
  have mA : A.edgeFinset.card = G.edgeFinset.card+a := tree_attach_pendant_path_edge_count_positive a G r ha
  have mB : B.edgeFinset.card = G.edgeFinset.card+b := tree_attach_pendant_path_edge_count_positive b G s hb
  have mS : M = ((B.edgeFinset.card+a : ℕ) : ℚ) := by dsimp only [M]; rw [mB]; congr 1; omega
  have mU : M = ((A.edgeFinset.card+b : ℕ) : ℚ) := by dsimp only [M]; rw [mA]; congr 1; omega
  obtain ⟨_,aMixed,aSame⟩ := cliquePathFormulaArm a B (.inr r) hB M mS
  obtain ⟨bIO,bMixed,bSame⟩ := cliquePathFormulaArm b A (.inr s) hA M mU
  have hIso (x y) : H x y = F (e x) (e y) := simple_walk_mean_hit_iso S U e x y
  have hW (x y) : cliquePathFormulaW H x y = cliquePathFormulaW F (e x) (e y) := by unfold cliquePathFormulaW; rw [hIso x y,hIso y x]
  have hCore (v w : Fin p) : H (cr v) (cr w) = cliquePathFormulaCliqueHalfCommute M v w + cliquePathFormulaCliqueArmDip L v w := by
    have h := simple_walk_two_pendant_clique_core_profile a b p r s v w ha hb
    change H (cr v) (cr w) = if v=w then 0 else 2*(M+L v-L w)/(p : ℚ) at h
    rw [h]; unfold cliquePathFormulaCliqueHalfCommute cliquePathFormulaCliqueArmDip
    by_cases hv : v=w
    · subst w; simp
    · simp only [if_neg hv]; ring
  have hflip (v w : Fin p) : cliquePathFormulaCliqueHalfCommute M w v = cliquePathFormulaCliqueHalfCommute M v w := by
    unfold cliquePathFormulaCliqueHalfCommute; by_cases h : w=v <;> simp [h,Ne.symm,eq_comm]
  have hneg (v w : Fin p) : cliquePathFormulaCliqueArmDip L w v = -cliquePathFormulaCliqueArmDip L v w := by unfold cliquePathFormulaCliqueArmDip; ring
  have hK (v w : Fin p) : cliquePathFormulaK H (cr v) (cr w) = cliquePathFormulaCliqueHalfCommute M v w := by
    unfold cliquePathFormulaK; rw [hCore,hCore,hflip v w,hneg v w]; ring
  have hZ (v w : Fin p) : cliquePathFormulaZ H (cr v) (cr w) = cliquePathFormulaCliqueArmDip L v w := by
    unfold cliquePathFormulaZ; rw [hCore,hCore,hflip v w,hneg v w]; ring
  have coreSquare : cliquePathFormulaSquare H cr = cliquePathFormulaCliqueWithinCore M L := by
    have h (v w : Fin p) : cliquePathFormulaW H (cr v) (cr w) = cliquePathFormulaCliqueHalfCommute M v w+|cliquePathFormulaCliqueArmDip L v w| := by
      apply cliquePathFormulaMax (hCore v w)
      rw [hCore,hflip v w,hneg v w]; ring
    simp only [cliquePathFormulaSquare,h,cliquePathFormulaCliqueWithinCore]
  have wa := cliquePathFormulaWithinBlock H M a ar aSame
  have wb := cliquePathFormulaWithinBlock H M b br (by intro i j hij; rw [hW]; exact bSame i j hij)
  have ca : cliquePathFormulaMixed H ar cr = cliquePathFormulaCliquePathMixed M L r a := by
    have h (i : Fin a) (v : Fin p) := aMixed i (.inr v)
    change ∀ i v, cliquePathFormulaW H (ar i) (cr v) = cliquePathFormulaK H (cr r) (cr v) +
      (M*cliquePathFormulaDepth i.val + |cliquePathFormulaZ H (cr r) (cr v)-cliquePathFormulaQ M a i.val|) at h
    simp only [cliquePathFormulaMixed,h,hK,hZ,cliquePathFormulaCliquePathMixed]
  have bThrough (j : Fin b) (v : Fin p) :
      H (cr v) (br j) = H (cr v) (cr s)+(M*cliquePathFormulaDepth j.val+cliquePathFormulaQ M b j.val) ∧
      H (br j) (cr v) = (M*cliquePathFormulaDepth j.val-cliquePathFormulaQ M b j.val)+H (cr s) (cr v) := by
    obtain ⟨h₁,h₂⟩ := simple_walk_pendant_root_additive b A (.inr s) (.inr v) j hA
    obtain ⟨hb₁,hb₂⟩ := bIO j
    change F (e (cr v)) (e (br j)) = F (e (cr v)) (e (cr s)) + F (e (cr s)) (e (br j)) at h₁
    change F (e (br j)) (e (cr v)) = F (e (br j)) (e (cr s))+F (e (cr s)) (e (cr v)) at h₂
    change F (e (br j)) (e (cr s)) = _ at hb₁
    change F (e (cr s)) (e (br j)) = _ at hb₂
    rw [hb₂] at h₁; rw [hb₁] at h₂
    simpa only [hIso] using And.intro h₁ h₂
  have cb : cliquePathFormulaMixed H br cr = cliquePathFormulaCliquePathMixed M L s b := by
    have h (j : Fin b) (v : Fin p) : cliquePathFormulaW H (br j) (cr v) =
        cliquePathFormulaCliqueHalfCommute M s v + (M*cliquePathFormulaDepth j.val + |cliquePathFormulaCliqueArmDip L s v-cliquePathFormulaQ M b j.val|) := by
      rw [← add_assoc]
      apply cliquePathFormulaMax
      · rw [(bThrough j v).2,hCore]; ring
      · rw [(bThrough j v).1,hCore,hflip s v,hneg s v]; ring
    simp only [cliquePathFormulaMixed,h,cliquePathFormulaCliquePathMixed]
  have cx : cliquePathFormulaMixed H ar br = cliquePathFormulaCliquePathCross M L r s a b := by
    have h (i : Fin a) (j : Fin b) : cliquePathFormulaW H (ar i) (br j) =
        cliquePathFormulaCliqueHalfCommute M r s + M*(cliquePathFormulaDepth i.val+cliquePathFormulaDepth j.val) +
          |cliquePathFormulaCliqueArmDip L r s+cliquePathFormulaQ M b j.val-cliquePathFormulaQ M a i.val| := by
      have ha' := aMixed i (.inl j)
      change cliquePathFormulaW H (ar i) (br j) = cliquePathFormulaK H (cr r) (br j) +
        (M*cliquePathFormulaDepth i.val+|cliquePathFormulaZ H (cr r) (br j)-cliquePathFormulaQ M a i.val|) at ha'
      have hk : cliquePathFormulaK H (cr r) (br j) = cliquePathFormulaCliqueHalfCommute M r s + M*cliquePathFormulaDepth j.val := by
        unfold cliquePathFormulaK; rw [(bThrough j r).1,(bThrough j r).2,hCore,hCore,hflip r s,hneg r s]; ring
      have hz : cliquePathFormulaZ H (cr r) (br j) = cliquePathFormulaCliqueArmDip L r s + cliquePathFormulaQ M b j.val := by
        unfold cliquePathFormulaZ; rw [(bThrough j r).1,(bThrough j r).2,hCore,hCore,hflip r s,hneg r s]; ring
      rw [ha',hk,hz]; ring
    simp only [cliquePathFormulaMixed,h,cliquePathFormulaCliquePathCross]
  have splitS := cliquePathFormulaSquareSplit H (id : Fin a ⊕ (Fin b ⊕ Fin p) → _)
  change simple_walk_hitting_time_index S = cliquePathFormulaSquare H ar + cliquePathFormulaSquare H Sum.inr +
    cliquePathFormulaMixed H ar Sum.inr at splitS
  rw [cliquePathFormulaSquareSplit H Sum.inr,cliquePathFormulaMixedSplit H ar Sum.inr] at splitS
  change simple_walk_hitting_time_index S = cliquePathFormulaSquare H ar +
    (cliquePathFormulaSquare H br + cliquePathFormulaSquare H cr + cliquePathFormulaMixed H br cr) +
    (cliquePathFormulaMixed H ar br + cliquePathFormulaMixed H ar cr) at splitS
  rw [wa,wb,coreSquare,ca,cb,cx] at splitS
  change simple_walk_hitting_time_index S = _
  rw [splitS]; ring

theorem simple_walk_clique_two_path_index_formula (a b p : ℕ) (r s : Fin p) (ha : 0<a) (hb : 0<b) :
    let G := (⊤ : SimpleGraph (Fin p))
    let M : ℚ := (G.edgeFinset.card+(a+b) : ℕ)
    let S := tree_attach_pendant_path a (tree_attach_pendant_path b G s) (.inr r)
    let depth := fun i : ℕ => ((i+1:ℕ):ℚ)
    let qval := fun q i : ℕ => depth i*(M-2*(q:ℚ)+depth i)
    let load := fun x : Fin p => (if x=r then (a:ℚ) else 0)+(if x=s then (b:ℚ) else 0)
    let K := fun x y : Fin p => if x=y then (0:ℚ) else 2*M/(p:ℚ)
    let Z := fun x y : Fin p => 2*(load x-load y)/(p:ℚ)
    let within := fun q : ℕ => M*(∑ j∈range q, ∑ i∈range j, ((j:ℚ)-(i:ℚ)))+
      (∑ j∈range q, ∑ i∈range j, |qval q j-qval q i|)
    let mixed := fun (x : Fin p) (q : ℕ) => ∑ i : Fin q, ∑ v : Fin p,
      (K x v+(M*depth i.val+|Z x v-qval q i.val|))
    simple_walk_hitting_time_index S = within a+within b+(∑ x, ∑ y, (K x y+|Z x y|))/2+
      mixed r a+mixed s b+(∑ i : Fin a,∑ j : Fin b,
        (K r s+M*(depth i.val+depth j.val)+|Z r s+qval b j.val-qval a i.val|)) := by
  exact cliquePathFormulaCliquePathIndexFormula a b p r s ha hb
