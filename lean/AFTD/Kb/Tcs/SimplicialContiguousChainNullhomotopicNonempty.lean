import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteFaceRealization

/-!
# simplicial_contiguous_chain_nullhomotopic_nonempty

Topic: combinatorics   Node: 5c0fbdc9b758

Provenance: helper lemma. Auxiliary topological step for OP-2957, arXiv:2212.05871, Question 7.5.

For finite face families K contained in downward-closed L, if the realization of L is nonempty and a finite chain of vertex maps runs from the identity to a constant with each adjacent pair contiguous into L, then the natural inclusion of the realizations is homotopic to a constant map.
-/

open scoped BigOperators
open Finset

namespace FiniteCechTopology
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def push (f : V → V) (p : V → ℝ) : V → ℝ := FunOnFinite.linearMap ℝ ℝ f p

def blend (f g : V → V) (t : Set.Icc (0 : ℝ) 1) (p : V → ℝ) : V → ℝ :=
  (1 - (t : ℝ)) • push f p + (t : ℝ) • push g p

lemma push_simplex (f : V → V) (p : V → ℝ) (hp : p ∈ stdSimplex ℝ V) :
    push f p ∈ stdSimplex ℝ V := by
  exact stdSimplex.image_linearMap f ⟨p, hp, rfl⟩

lemma push_outside (f : V → V) (p : V → ℝ) (σ : Finset V)
    (hp : ∀ v, v ∉ σ → p v = 0) (w : V) (hw : w ∉ σ.image f) : push f p w = 0 := by
  classical
  simp only [push, FunOnFinite.linearMap_apply_apply]
  apply Finset.sum_eq_zero
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
  have hn : v ∉ σ := by
    intro h
    exact hw (Finset.mem_image.mpr ⟨v, h, hv⟩)
  exact hp v hn

lemma push_mem (K L : Finset (Finset V)) (f : V → V)
    (hf : ∀ σ ∈ K, σ.image f ∈ L) (p : finite_face_realization K) :
    push f p.val ∈ finite_face_realization L := by
  obtain ⟨hp, σ, hσ, hs⟩ := p.property
  refine ⟨push_simplex f p.val hp, σ.image f, hf σ hσ, ?_⟩
  intro w hw
  exact push_outside f p.val σ hs w hw

lemma blend_mem (K L : Finset (Finset V)) (f g : V → V)
    (hfg : ∀ σ ∈ K, σ.image f ∪ σ.image g ∈ L)
    (t : Set.Icc (0 : ℝ) 1) (p : finite_face_realization K) :
    blend f g t p.val ∈ finite_face_realization L := by
  obtain ⟨hp, σ, hσ, hs⟩ := p.property
  have hf := push_simplex f p.val hp
  have hg := push_simplex g p.val hp
  have ht0 : 0 ≤ (t : ℝ) := t.property.1
  have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
  have hsum : (1 - (t : ℝ)) + (t : ℝ) = 1 := by ring
  have hstd : blend f g t p.val ∈ stdSimplex ℝ V := by
    exact (convex_iff_add_mem.mp (convex_stdSimplex ℝ V)) hf hg ht1 ht0 hsum
  refine ⟨hstd, σ.image f ∪ σ.image g, hfg σ hσ, ?_⟩
  intro w hw
  have hfw : w ∉ σ.image f := fun hm => hw (mem_union_left _ hm)
  have hgw : w ∉ σ.image g := fun hm => hw (mem_union_right _ hm)
  have hf0 := push_outside f p.val σ hs w hfw
  have hg0 := push_outside g p.val σ hs w hgw
  simp [blend, hf0, hg0]

def push_map (K L : Finset (Finset V)) (f : V → V)
    (hf : ∀ σ ∈ K, σ.image f ∈ L) : C(finite_face_realization K, finite_face_realization L) where
  toFun p := ⟨push f p.val, push_mem K L f hf p⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (FunOnFinite.continuous_linearMap ℝ ℝ f).comp continuous_subtype_val

lemma blend_continuous (K : Finset (Finset V)) (f g : V → V) :
    Continuous (fun z : Set.Icc (0 : ℝ) 1 × finite_face_realization K => blend f g z.1 z.2.val) := by
  have ht : Continuous (fun z : Set.Icc (0 : ℝ) 1 × finite_face_realization K => (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hp : Continuous (fun z : Set.Icc (0 : ℝ) 1 × finite_face_realization K => z.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hf := (FunOnFinite.continuous_linearMap ℝ ℝ f).comp hp
  have hg := (FunOnFinite.continuous_linearMap ℝ ℝ g).comp hp
  exact ((continuous_const.sub ht).smul hf).add (ht.smul hg)

lemma contiguous_homotopy (K L : Finset (Finset V)) (f g : V → V)
    (hf : ∀ σ ∈ K, σ.image f ∈ L) (hg : ∀ σ ∈ K, σ.image g ∈ L)
    (hfg : ∀ σ ∈ K, σ.image f ∪ σ.image g ∈ L) :
    (push_map K L f hf).Homotopic (push_map K L g hg) := by
  refine ⟨{
    toFun := fun z => ⟨blend f g z.1 z.2.val, blend_mem K L f g hfg z.1 z.2⟩
    continuous_toFun := (blend_continuous K f g).subtype_mk _
    map_zero_left := ?_
    map_one_left := ?_
  }⟩
  · intro p
    apply Subtype.ext
    simp [blend, push_map]
  · intro p
    apply Subtype.ext
    simp [blend, push_map]

lemma push_const_eq (K : Finset (Finset V)) (v : V)
    (p q : finite_face_realization K) :
    push (Function.const V v) p.val = push (Function.const V v) q.val := by
  classical
  funext w
  simp only [push, FunOnFinite.linearMap_apply_apply, Function.const_apply]
  by_cases h : v = w
  · simp [h, p.property.1.2, q.property.1.2]
  · simp [h]

theorem chain_nullhomotopic (K L : Finset (Finset V)) (hKL : K ⊆ L)
    (h_down : ∀ {F G : Finset V}, F ∈ L → G ⊆ F → G ∈ L)
    (hL : (finite_face_realization L).Nonempty)
    (m : ℕ) (f : Fin (m+1) → V → V) (v₀ : V)
    (h₀ : f 0 = id) (hm : f (Fin.last m) = Function.const _ v₀)
    (h_contig : ∀ (j : Fin m) (σ : Finset V), σ ∈ K →
      σ.image (f j.castSucc) ∪ σ.image (f j.succ) ∈ L) :
    ∃ (h : finite_face_realization K ⊆ finite_face_realization L)
      (c : finite_face_realization L),
      (ContinuousMap.inclusion h).Homotopic (ContinuousMap.const _ c) := by
  classical
  have inc : finite_face_realization K ⊆ finite_face_realization L := by
    intro p hp
    obtain ⟨hs, σ, hσ, hz⟩ := hp
    exact ⟨hs, σ, hKL hσ, hz⟩
  by_cases hK : (finite_face_realization K).Nonempty
  · obtain ⟨p, hp⟩ := hK
    let p₀ : finite_face_realization K := ⟨p,hp⟩
    by_cases hzero : m=0
    · subst m
      have heq : (id : V → V) = Function.const _ v₀ := by
        have hfi : f (Fin.last 0) = id := by simpa using h₀
        exact hfi.symm.trans hm
      let c : finite_face_realization L := ⟨p, inc hp⟩
      have he : (ContinuousMap.inclusion inc) = ContinuousMap.const _ c := by
        ext q : 1
        apply Subtype.ext
        have hpush := push_const_eq K v₀ q p₀
        have hsame : q.val = p₀.val := by
          calc
            q.val = push id q.val := by simp [push]
            _ = push (Function.const V v₀) q.val := by rw [heq]
            _ = push (Function.const V v₀) p₀.val := hpush
            _ = push id p₀.val := by rw [heq]
            _ = p₀.val := by simp [push]
        exact hsame
      refine ⟨inc,c,?_⟩
      rw [he]
    · have hmpos : 0 < m := by omega
      have hface (j : Fin (m+1)) : ∀ σ ∈ K, σ.image (f j) ∈ L := by
        intro σ hσ
        by_cases hj : j.val < m
        · let i : Fin m := ⟨j.val,hj⟩
          have he : i.castSucc = j := Fin.ext rfl
          have hmem := h_contig i σ hσ
          have hsub : σ.image (f i.castSucc) ⊆ σ.image (f i.castSucc) ∪ σ.image (f i.succ) := by
            intro x hx
            exact mem_union_left _ hx
          simpa only [he] using h_down hmem hsub
        · have hjm : j.val=m := by have := j.isLt; omega
          let i : Fin m := ⟨m-1,by omega⟩
          have he : i.succ = j := by apply Fin.ext; dsimp [i]; omega
          have hmem := h_contig i σ hσ
          have hsub : σ.image (f i.succ) ⊆ σ.image (f i.castSucc) ∪ σ.image (f i.succ) := by
            intro x hx
            exact mem_union_right _ hx
          simpa only [he] using h_down hmem hsub
      let F (j : Fin (m+1)) := push_map K L (f j) (hface j)
      have hstep (j : Fin m) : (F j.castSucc).Homotopic (F j.succ) :=
        contiguous_homotopy K L _ _ (hface j.castSucc) (hface j.succ) (h_contig j)
      have hchain : ∀ i : ℕ, ∀ hi : i ≤ m,
          (F 0).Homotopic (F ⟨i,Nat.lt_succ_of_le hi⟩) := by
        intro i
        induction i with
        | zero =>
          intro hi
          simpa using ContinuousMap.Homotopic.refl (F 0)
        | succ i ih =>
          intro hi
          have hil : i < m := by omega
          exact (ih (by omega)).trans (hstep ⟨i,hil⟩)
      have hF0 : F 0 = ContinuousMap.inclusion inc := by
        ext q : 1
        apply Subtype.ext
        change push (f 0) q.val = q.val
        rw [h₀]
        simp [push]
      let c : finite_face_realization L := F (Fin.last m) p₀
      have hFm : F (Fin.last m) = ContinuousMap.const _ c := by
        ext q : 1
        apply Subtype.ext
        change push (f (Fin.last m)) q.val = push (f (Fin.last m)) p₀.val
        simpa only [hm] using push_const_eq K v₀ q p₀
      have done := hchain m le_rfl
      have he : (⟨m,Nat.lt_succ_of_le le_rfl⟩ : Fin (m+1)) = Fin.last m := Fin.ext rfl
      rw [he,hF0,hFm] at done
      exact ⟨inc,c,done⟩
  · obtain ⟨p,hp⟩ := hL
    let c : finite_face_realization L := ⟨p,hp⟩
    have hempty : IsEmpty (finite_face_realization K) := ⟨fun q => hK ⟨q.val,q.property⟩⟩
    letI := hempty
    have he : (ContinuousMap.inclusion inc) = ContinuousMap.const _ c := by
      ext q
      exact isEmptyElim q
    refine ⟨inc,c,?_⟩
    rw [he]
end
end FiniteCechTopology

theorem simplicial_contiguous_chain_nullhomotopic_nonempty {V : Type*} [Fintype V] [DecidableEq V] (K L : Finset (Finset V)) (hKL : K ⊆ L) (h_down : ∀ {F G : Finset V}, F ∈ L → G ⊆ F → G ∈ L) (hL : (finite_face_realization L).Nonempty) (m : ℕ) (f : Fin (m + 1) → V → V) (v₀ : V) (h₀ : f 0 = id) (hm : f (Fin.last m) = Function.const _ v₀) (h_contig : ∀ (j : Fin m) (σ : Finset V), σ ∈ K → σ.image (f j.castSucc) ∪ σ.image (f j.succ) ∈ L) : ∃ (h : finite_face_realization K ⊆ finite_face_realization L) (c : finite_face_realization L), (ContinuousMap.inclusion h).Homotopic (ContinuousMap.const _ c) := by
  exact FiniteCechTopology.chain_nullhomotopic K L hKL h_down hL m f v₀ h₀ hm h_contig
