import AFTD.Prelude
import AFTD.Kb.Tcs.TreeAttachPendantPath

/-!
# tree_attach_pendant_path_geometry

Topic: graphs   Node: 11950d879635

Provenance: helper lemma. Independent proof for the path-maximality problem OP-2436. Prior complete tree extremality result is Theorem 3 of https://doi.org/10.5281/zenodo.24574394 .

Attaching q new vertices in a path to a connected core preserves connectedness. Core distances persist, cross distances add the height to the distance from the junction, and path distances are the absolute difference of the indices.
-/

namespace PendantPathMetric

private noncomputable def D {C : Type*} {q : ℕ} (G : SimpleGraph C) (r : C) : (Fin q ⊕ C) → (Fin q ⊕ C) → ℕ
  | .inl i, .inl j => (i.val-j.val)+(j.val-i.val)
  | .inl i, .inr y => i.val+1+G.dist r y
  | .inr x, .inl j => j.val+1+G.dist x r
  | .inr x, .inr y => G.dist x y

private theorem toward {C : Type*} {G : SimpleGraph C} (hc : G.Connected) {x y : C} (hne : x ≠ y) :
    ∃ z, G.Adj x z ∧ G.dist z y < G.dist x y := by
  obtain ⟨w,hw⟩ := hc.exists_walk_length_eq_dist x y
  cases w with
  | nil => exact False.elim (hne rfl)
  | cons h p =>
    exact ⟨_, h, by have := SimpleGraph.dist_le p; simp only [SimpleGraph.Walk.length_cons] at hw; omega⟩

private theorem walk_bound {U : Type*} {H : SimpleGraph U} {y : U} (d : U → ℕ)
    (hy : d y = 0) (hlip : ∀ i j, H.Adj i j → d i ≤ d j+1) {x : U} (w : H.Walk x y) :
    d x ≤ w.length := by
  generalize ey : y = z at w
  induction w with
  | nil => subst_vars; simpa using hy.le
  | cons h w ih =>
    have := hlip _ _ h
    simp only [SimpleGraph.Walk.length_cons]
    have := ih ey
    omega

private theorem realizes {U : Type*} {H : SimpleGraph U} (d : U → U → ℕ)
    (hzero : ∀ y, d y y=0) (hlip : ∀ i j, H.Adj i j → ∀ y, d i y ≤ d j y+1)
    (hnext : ∀ i y, i≠y → ∃ j, H.Adj i j ∧ d j y < d i y) :
    H.Preconnected ∧ ∀ i y, H.dist i y = d i y := by
  have hwalk (i y : U) : ∃ w : H.Walk i y, w.length ≤ d i y := by
    generalize he : d i y = k
    induction k using Nat.strong_induction_on generalizing i with
    | h k ih =>
      by_cases e : i=y
      · subst i; exact ⟨.nil, Nat.zero_le _⟩
      obtain ⟨j,hij,hj⟩ := hnext i y e
      obtain ⟨w,hw⟩ := ih (d j y) (he ▸ hj) j rfl
      exact ⟨.cons hij w, by simp only [SimpleGraph.Walk.length_cons]; omega⟩
  have pre : H.Preconnected := fun i y => ⟨(hwalk i y).choose⟩
  refine ⟨pre,fun i y => le_antisymm ?_ ?_⟩
  · obtain ⟨w,hw⟩ := hwalk i y
    exact (SimpleGraph.dist_le w).trans hw
  · obtain ⟨w,hw⟩ := (pre i y).exists_walk_length_eq_dist
    rw [← hw]
    exact walk_bound (fun t => d t y) (hzero y) (fun i j h => hlip i j h y) w

private theorem path_metric {C : Type*} (q : ℕ) {G : SimpleGraph C} (hc : G.Connected) (r : C) :
    (tree_attach_pendant_path q G r).Preconnected ∧
    ∀ i y, (tree_attach_pendant_path q G r).dist i y = D G r i y := by
  apply realizes
  · rintro (i|x) <;> simp [D]
  · rintro (i|x) (j|z) h (k|y)
    all_goals dsimp [tree_attach_pendant_path] at h; dsimp [D]
    · omega
    · omega
    · obtain ⟨hi,rfl⟩ := h; simp; omega
    · obtain ⟨hi,rfl⟩ := h; omega
    · obtain ⟨hj,rfl⟩ := h; simp; omega
    · obtain ⟨hj,rfl⟩ := h; omega
    · have L := @SimpleGraph.Connected.dist_triangle _ G x z r hc
      have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr h
      omega
    · have L := @SimpleGraph.Connected.dist_triangle _ G x z y hc
      have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr h
      omega
  · rintro (i|x) (j|y) h
    · have hval : i.val ≠ j.val := fun e => h (congrArg Sum.inl (Fin.ext e))
      by_cases hij : i.val < j.val
      · let k : Fin q := ⟨i.val+1, by omega⟩
        exact ⟨.inl k, Or.inl rfl, by dsimp [D,k]; omega⟩
      · let k : Fin q := ⟨i.val-1, by have := i.isLt; omega⟩
        exact ⟨.inl k, Or.inr (by dsimp [k]; omega), by dsimp [D,k]; omega⟩
    · by_cases hi : i.val=0
      · exact ⟨.inr r,⟨hi,rfl⟩,by simp [D,hi]⟩
      · let k : Fin q := ⟨i.val-1,by have := i.isLt; omega⟩
        exact ⟨.inl k,Or.inr (by dsimp [k]; omega),by dsimp [D,k]; omega⟩
    · by_cases hx : x=r
      · subst x
        let k : Fin q := ⟨0, by have := j.isLt; omega⟩
        exact ⟨.inl k,⟨rfl,rfl⟩,by simp [D,k]⟩
      · obtain ⟨z,hz,hd⟩ := toward hc hx
        exact ⟨.inr z,hz,by dsimp [D]; omega⟩
    · have hx : x≠y := fun e => h (congrArg Sum.inr e)
      obtain ⟨z,hz,hd⟩ := toward hc hx
      exact ⟨.inr z,hz,hd⟩

end PendantPathMetric

theorem tree_attach_pendant_path_geometry {C : Type*} (q : ℕ) (G : SimpleGraph C)
    (hc : G.Connected) (r : C) :
    (tree_attach_pendant_path q G r).Connected ∧ ∀ x y : Fin q ⊕ C, (tree_attach_pendant_path q G r).dist x y = (match x,y with
      | .inl i,.inl j => (i.val-j.val)+(j.val-i.val)
      | .inl i,.inr v => i.val+1+G.dist r v
      | .inr u,.inl j => j.val+1+G.dist u r
      | .inr u,.inr v => G.dist u v) := by
  letI : Nonempty (Fin q ⊕ C) := ⟨.inr r⟩
  refine ⟨⟨(PendantPathMetric.path_metric q hc r).1⟩,?_⟩
  rintro (i|u) (j|v) <;> apply (PendantPathMetric.path_metric q hc r).2
