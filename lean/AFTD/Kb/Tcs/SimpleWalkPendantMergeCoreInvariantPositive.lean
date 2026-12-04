import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkMeanHitDirichletRec
import AFTD.Kb.Tcs.SimpleWalkMeanHitEqOfLaplacian
import AFTD.Kb.Tcs.TreeAttachPendantPathGeometry
import AFTD.Kb.Tcs.SimpleWalkPendantArmToRoot
import AFTD.Kb.Tcs.SimpleWalkPendantArmToCoreAdditive
import AFTD.Kb.Tcs.SimpleWalkTwoPendantFirstValues
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkMeanHit

/-!
# simple_walk_pendant_merge_core_invariant_positive

Topic: graphs   Node: 931eb65ea5ec

Provenance: helper lemma. Core hitting-time invariance for the pendant-arm splice toward OP-2435, arXiv:2611.34295.

For positive a and b and a connected finite core, directed hitting times between core vertices are unchanged when the two pendant arms of lengths a and b at the root are replaced by one arm of length a+b.
-/

open Finset Matrix

private lemma corefix_hs_core_neighbor_set {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    [DecidableRel (tree_attach_pendant_path q G r).Adj] (v : V) (hv : v ≠ r) :
    (tree_attach_pendant_path q G r).neighborFinset (.inr v) =
      (G.neighborFinset v).image Sum.inr := by
  ext z
  rw [SimpleGraph.mem_neighborFinset]
  rcases z with i | w
  · simp [tree_attach_pendant_path, hv]
  · simp [tree_attach_pendant_path, SimpleGraph.mem_neighborFinset]
private lemma corefix_hs_core_degree {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    [DecidableRel (tree_attach_pendant_path q G r).Adj] (v : V) (hv : v ≠ r) :
    (tree_attach_pendant_path q G r).degree (.inr v) = G.degree v := by
  rw [SimpleGraph.degree, corefix_hs_core_neighbor_set q G r v hv, Finset.card_image_of_injective _ Sum.inr_injective]
  rfl
private lemma corefix_hs_root_neighbor_set {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    [DecidableRel (tree_attach_pendant_path q G r).Adj] (hq : 0 < q) :
    (tree_attach_pendant_path q G r).neighborFinset (.inr r) =
      (G.neighborFinset r).image Sum.inr ∪ {.inl (⟨0,hq⟩ : Fin q)} := by
  ext z
  rw [SimpleGraph.mem_neighborFinset]
  rcases z with i | v
  · simp [tree_attach_pendant_path, Fin.ext_iff]
  · simp [tree_attach_pendant_path, SimpleGraph.mem_neighborFinset]

private lemma corefix_hs_root_neighbor_disjoint {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (hq : 0 < q) :
    Disjoint ((G.neighborFinset r).image (Sum.inr : V → Fin q ⊕ V)) {.inl (⟨0,hq⟩ : Fin q)} := by
  simp [Finset.disjoint_left]

private lemma corefix_hs_root_degree {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    [DecidableRel (tree_attach_pendant_path q G r).Adj] (hq : 0 < q) :
    (tree_attach_pendant_path q G r).degree (.inr r) = G.degree r + 1 := by
  rw [SimpleGraph.degree, corefix_hs_root_neighbor_set q G r hq,
    Finset.card_union_of_disjoint (corefix_hs_root_neighbor_disjoint q G r hq)]
  rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_singleton]
  rfl

private lemma corefix_hs_root_neighbor_sum {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    [DecidableRel (tree_attach_pendant_path q G r).Adj] (hq : 0 < q)
    (f : Fin q ⊕ V → ℚ) :
    (∑ y ∈ (tree_attach_pendant_path q G r).neighborFinset (.inr r), f y) =
      (∑ x ∈ G.neighborFinset r, f (.inr x)) + f (.inl (⟨0,hq⟩ : Fin q)) := by
  rw [corefix_hs_root_neighbor_set q G r hq, Finset.sum_union (corefix_hs_root_neighbor_disjoint q G r hq),
    Finset.sum_image]
  · simp
  · intro x hx y hy hxy
    exact Sum.inr.inj hxy

private lemma corefix_hs_first_arm_to_core {V : Type*} [Fintype V] (q : ℕ)
    (G : SimpleGraph V) (r v : V) (hq : 0 < q) (hc : G.Connected) :
    let H := simple_walk_mean_hit (tree_attach_pendant_path q G r)
    H (.inl (⟨0,hq⟩ : Fin q)) (.inr v) = H (.inr r) (.inr v) + (2*(q : ℚ)-1) := by
  have ha := simple_walk_pendant_arm_to_root q G r (⟨0,hq⟩ : Fin q) hc
  have hb := simple_walk_pendant_arm_to_core_additive q G r v (⟨0,hq⟩ : Fin q) hc
  have hq1 : 1 ≤ 2*q := by omega
  simp only [Fin.val_mk, zero_add, Nat.cast_one, one_mul] at ha
  rw [Nat.cast_sub hq1] at ha
  push_cast at ha
  dsimp only at hb ⊢
  linarith
private lemma corefix_hs_double_core_degree {V : Type*} [Fintype V] [DecidableEq V] (a b : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r x : V)
    [DecidableRel (tree_attach_pendant_path b G r).Adj]
    [DecidableRel (tree_attach_pendant_path a (tree_attach_pendant_path b G r) (.inr r)).Adj]
    (hx : x ≠ r) :
    (tree_attach_pendant_path a (tree_attach_pendant_path b G r) (.inr r)).degree (.inr (.inr x)) = G.degree x := by
  have hx' : (Sum.inr x : Fin b ⊕ V) ≠ .inr r := by simpa using hx
  rw [corefix_hs_core_degree a (tree_attach_pendant_path b G r) (.inr r) (.inr x) hx',
    corefix_hs_core_degree b G r x hx]

private lemma corefix_hs_double_core_neighbor_sum {V : Type*} [Fintype V] [DecidableEq V] (a b : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r x : V)
    [DecidableRel (tree_attach_pendant_path b G r).Adj]
    [DecidableRel (tree_attach_pendant_path a (tree_attach_pendant_path b G r) (.inr r)).Adj]
    (hx : x ≠ r) (f : Fin a ⊕ (Fin b ⊕ V) → ℚ) :
    (∑ y ∈ (tree_attach_pendant_path a (tree_attach_pendant_path b G r) (.inr r)).neighborFinset (.inr (.inr x)), f y) =
      ∑ w ∈ G.neighborFinset x, f (.inr (.inr w)) := by
  have hx' : (Sum.inr x : Fin b ⊕ V) ≠ .inr r := by simpa using hx
  rw [corefix_hs_core_neighbor_set a (tree_attach_pendant_path b G r) (.inr r) (.inr x) hx', Finset.sum_image]
  · rw [corefix_hs_core_neighbor_set b G r x hx, Finset.sum_image]
    intro x hx y hy hxy; exact Sum.inr.inj hxy
  · intro x hx y hy hxy; exact Sum.inr.inj hxy

private lemma corefix_hs_double_root_degree {V : Type*} [Fintype V] [DecidableEq V] (a b : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    [DecidableRel (tree_attach_pendant_path b G r).Adj]
    [DecidableRel (tree_attach_pendant_path a (tree_attach_pendant_path b G r) (.inr r)).Adj]
    (ha : 0 < a) (hb : 0 < b) :
    (tree_attach_pendant_path a (tree_attach_pendant_path b G r) (.inr r)).degree (.inr (.inr r)) = G.degree r + 2 := by
  rw [corefix_hs_root_degree a (tree_attach_pendant_path b G r) (.inr r) ha,
    corefix_hs_root_degree b G r hb]

private lemma corefix_hs_double_root_neighbor_sum {V : Type*} [Fintype V] [DecidableEq V] (a b : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    [DecidableRel (tree_attach_pendant_path b G r).Adj]
    [DecidableRel (tree_attach_pendant_path a (tree_attach_pendant_path b G r) (.inr r)).Adj]
    (ha : 0 < a) (hb : 0 < b) (f : Fin a ⊕ (Fin b ⊕ V) → ℚ) :
    (∑ y ∈ (tree_attach_pendant_path a (tree_attach_pendant_path b G r) (.inr r)).neighborFinset (.inr (.inr r)), f y) =
      (∑ w ∈ G.neighborFinset r, f (.inr (.inr w))) +
        f (.inr (.inl (⟨0,hb⟩ : Fin b))) + f (.inl (⟨0,ha⟩ : Fin a)) := by
  rw [corefix_hs_root_neighbor_sum a (tree_attach_pendant_path b G r) (.inr r) ha]
  rw [corefix_hs_root_neighbor_sum b G r hb (fun z => f (.inr z))]

theorem simple_walk_pendant_merge_core_invariant_positive {V : Type*} [Fintype V] (a b : ℕ)
    (G : SimpleGraph V) (r u v : V) (ha : 0 < a) (hb : 0 < b) (hc : G.Connected) :
    simple_walk_mean_hit
      (tree_attach_pendant_path a (tree_attach_pendant_path b G r) (.inr r))
      (.inr (.inr u)) (.inr (.inr v)) =
    simple_walk_mean_hit (tree_attach_pendant_path (a+b) G r) (.inr u) (.inr v) := by
  classical
  let t := a+b
  let B := tree_attach_pendant_path b G r
  let S := tree_attach_pendant_path a B (.inr r)
  let N := tree_attach_pendant_path t G r
  let R : Fin a ⊕ (Fin b ⊕ V) := .inr (.inr r)
  let T : Fin a ⊕ (Fin b ⊕ V) := .inr (.inr v)
  let H := simple_walk_mean_hit S
  let C : ℚ := H R T
  let P : Fin t ⊕ V → ℚ := fun z => simple_walk_mean_hit N z (.inr r)
  let F : Fin t ⊕ V → ℚ := fun z => match z with
    | .inl i => P (.inl i)+C
    | .inr x => H (.inr (.inr x)) T
  have ht : 0 < t := by dsimp [t]; omega
  have hB : B.Connected := (tree_attach_pendant_path_geometry b G hc r).1
  have hS : S.Connected := (tree_attach_pendant_path_geometry a B hB (.inr r)).1
  have hN : N.Connected := (tree_attach_pendant_path_geometry t G hc r).1
  have hSrec := simple_walk_mean_hit_dirichlet_rec S T hS
  have hNroot := simple_walk_mean_hit_dirichlet_rec N (.inr r) hN
  have htarget : F (.inr v) = 0 := hSrec.1
  have hrec : ∀ z : Fin t ⊕ V, z ≠ .inr v →
      (N.degree z : ℚ)*F z - ∑ y ∈ N.neighborFinset z, F y = (N.degree z : ℚ) := by
    intro z hz
    rcases z with i | x
    · have hnb : ∀ y ∈ N.neighborFinset (.inl i), F y = P y+C := by
        intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        rcases y with j | w
        · rfl
        · change i.val=0 ∧ w=r at hy
          obtain ⟨_,hw⟩ := hy
          subst w
          dsimp [F,C,R]
          have hzero : P (.inr r) = 0 := hNroot.1
          rw [hzero]
          ring
      have hsum : (∑ y ∈ N.neighborFinset (.inl i), F y) =
          (∑ y ∈ N.neighborFinset (.inl i), P y) + (N.degree (.inl i) : ℚ)*C := by
        calc
          _ = ∑ y ∈ N.neighborFinset (.inl i), (P y+C) := Finset.sum_congr rfl hnb
          _ = _ := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
              SimpleGraph.card_neighborFinset_eq_degree]
      have hact := hNroot.2 (.inl i) (by simp)
      change (N.degree (.inl i) : ℚ)*(P (.inl i)+C) - _ = _
      rw [hsum]
      linarith
    · by_cases hx : x = r
      · subst x
        have hrv : r ≠ v := by intro he; subst v; exact hz rfl
        have hfirst := simple_walk_two_pendant_first_values a b G r v ha hb hc
        have hact := hSrec.2 R (by simpa [R,T] using hrv)
        have hdegS : S.degree R = G.degree r+2 := corefix_hs_double_root_degree a b G r ha hb
        have hdegN : N.degree (.inr r) = G.degree r+1 := corefix_hs_root_degree t G r ht
        have hsumS : (∑ y ∈ S.neighborFinset R, H y T) =
            (∑ w ∈ G.neighborFinset r, H (.inr (.inr w)) T) +
              H (.inr (.inl (⟨0,hb⟩ : Fin b))) T + H (.inl (⟨0,ha⟩ : Fin a)) T :=
          corefix_hs_double_root_neighbor_sum a b G r ha hb (fun y => H y T)
        have hsumN : (∑ y ∈ N.neighborFinset (.inr r), F y) =
            (∑ w ∈ G.neighborFinset r, H (.inr (.inr w)) T) + (C+(2*(t : ℚ)-1)) := by
          have hfirstN := corefix_hs_first_arm_to_core t G r r ht hc
          have hzero : P (.inr r) = 0 := hNroot.1
          have hP : P (.inl (⟨0,ht⟩ : Fin t)) = 2*(t : ℚ)-1 := by
            dsimp only at hfirstN
            change P (.inl (⟨0,ht⟩ : Fin t)) = P (.inr r)+(2*(t : ℚ)-1) at hfirstN
            linarith
          rw [corefix_hs_root_neighbor_sum t G r ht F]
          simp only [F,hP]
          ring
        change (N.degree (.inr r) : ℚ)*C - _ = _
        change (S.degree R : ℚ)*C - (∑ y ∈ S.neighborFinset R, H y T) = (S.degree R : ℚ) at hact
        change H (.inl (⟨0,ha⟩ : Fin a)) T = C+(2*(a : ℚ)-1) ∧
          H (.inr (.inl (⟨0,hb⟩ : Fin b))) T = C+(2*(b : ℚ)-1) at hfirst
        rw [hdegS,hsumS,hfirst.1,hfirst.2] at hact
        rw [hdegN,hsumN]
        dsimp [t] at *
        push_cast at *
        linarith
      · have hxv : x ≠ v := by intro he; subst x; exact hz rfl
        have hdegS : S.degree (.inr (.inr x)) = G.degree x := corefix_hs_double_core_degree a b G r x hx
        have hdegN : N.degree (.inr x) = G.degree x := corefix_hs_core_degree t G r x hx
        have hsumS : (∑ y ∈ S.neighborFinset (.inr (.inr x)), H y T) =
            ∑ w ∈ G.neighborFinset x, H (.inr (.inr w)) T :=
          corefix_hs_double_core_neighbor_sum a b G r x hx (fun y => H y T)
        have hsumN : (∑ y ∈ N.neighborFinset (.inr x), F y) =
            ∑ w ∈ G.neighborFinset x, H (.inr (.inr w)) T := by
          rw [corefix_hs_core_neighbor_set t G r x hx, Finset.sum_image]
          intro x hx y hy hxy; exact Sum.inr.inj hxy
        have hact := hSrec.2 (.inr (.inr x)) (by simpa [T] using hxv)
        change (N.degree (.inr x) : ℚ)*H (.inr (.inr x)) T - _ = _
        change (S.degree (.inr (.inr x)) : ℚ)*H (.inr (.inr x)) T -
          (∑ y ∈ S.neighborFinset (.inr (.inr x)), H y T) = (S.degree (.inr (.inr x)) : ℚ) at hact
        rw [hdegS,hsumS] at hact
        rw [hdegN,hsumN]
        exact hact
  have h := simple_walk_mean_hit_eq_of_laplacian N (.inr v) F hN htarget hrec (.inr u)
  change simple_walk_mean_hit N (.inr u) (.inr v) = H (.inr (.inr u)) T at h
  exact h.symm
