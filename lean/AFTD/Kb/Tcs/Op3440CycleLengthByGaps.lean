import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440MixedIntersectionGradedSet
import AFTD.Kb.Tcs.Op3440MixedIntersectionGradedExterior
import AFTD.Kb.Tcs.Op3440ExteriorSetCircumference
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.TwoDisjointPathsOfAvoidsOne
import AFTD.Kb.Tcs.Op3440MixedIntersectionOrder

/-!
# op3440_cycle_length_by_gaps

Topic: graphs   Node: 7eee5681529a

Provenance: helper lemma. For OP-3440, arXiv:2612.14683, Conjecture 1. Extend op3440_mixed_intersection_graded_set to arbitrary integral endpoint scores.

Let P be a longest path in a finite simple graph and C any cycle meeting P. If every s+1 consecutive vertices of P meet C, then the length of C is at most s+1 times the number of common vertices.
-/

open OP3440 OP3440.Rect OP3440.Fans SimpleGraph.Walk Finset in
theorem op3440_cycle_length_by_gaps {V : Type*} [Fintype V] (G : SimpleGraph V)
    {u v w : V} (P : G.Walk u v) (hP : P.IsPath)
    (hPmax : ∀ (x y : V) (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (C : G.Walk w w) (hC : C.IsCycle) (hi : ∃ x ∈ P.support, x ∈ C.support)
    (s : ℕ) (hgap : ∀ i : ℕ, i+s ≤ P.length →
      ∃ j : ℕ, i ≤ j ∧ j ≤ i+s ∧ P.getVert j ∈ C.support) :
    C.length ≤ {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard * (s+1) := by
  classical
  let S := P.support.toFinset ∩ C.support.toFinset
  have hS : ∀ x, x ∈ S ↔ x ∈ P.support ∧ x ∈ C.support := by simp [S]
  have heq : {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard = S.card := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext x
    exact (by simpa using (hS x).symm)
  rw [heq]
  by_contra! h
  obtain ⟨x,hx,q,r,e,hq⟩ := prefix_hit (p := P) {x | x ∈ C.support} hi
  change x ∈ C.support at hx
  have hp := hP
  rw [e] at hp
  have hm : x ∈ S := (hS _).mpr ⟨by rw [e]; exact support_subset_support_append_left _ _ q.end_mem_support,hx⟩
  have he : pos P x = q.length := by rw [e,pos_prefix _ _ hp.of_append_left]
  let D := C.rotate x hx
  have hd : D.IsCycle := hC.rotate hx
  have hq' := join hp.of_append_left hd.isPath_dropLast (by
    intro z hz hz'
    exact hq _ hz ((mem_support_rotate_iff _ _ _).mp ((mem_dl hd _).mp hz')))
  have h1 := hPmax _ _ _ hq'
  rw [length_append] at h1
  have h2 := length_dropLast_add_one hd.not_nil
  have h3 : D.length = C.length := length_rotate C x hx
  let t (i : Fin S.card) := q.length + 1 + i.val*(s+1)
  have ht (i : Fin S.card) : t i+s ≤ P.length := by
    have h4 := Nat.mul_le_mul_right (s+1) (show i.val+1 ≤ S.card from i.isLt)
    rw [Nat.add_mul,one_mul] at h4
    unfold t
    omega
  choose f hf hf' hc using fun i => hgap (t i) (ht i)
  have hp' (i : Fin S.card) : pos P (P.getVert (f i)) = f i := by
    rw [pos_get hP,min_eq_left ((hf' _).trans (ht i))]
  have inc (i j : Fin S.card) (hij : i < j) : f i < f j := by
    have h4 := Nat.mul_le_mul_right (s+1) (show i.val+1 ≤ j.val from hij)
    rw [Nat.add_mul,one_mul] at h4
    have h5 := hf' i
    have h6 := hf j
    unfold t at h5 h6
    omega
  let F := fun i => P.getVert (f i)
  have hinj : Function.Injective F := by
    intro i j hij
    have h4 := congrArg (pos P) hij
    unfold F at h4
    rw [hp',hp'] at h4
    exact le_antisymm (not_lt.mp (fun h => (inc j i h).ne h4.symm))
      (not_lt.mp (fun h => (inc i j h).ne h4))
  have hfS : univ.image F ⊆ S.erase x := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    refine mem_erase.mpr ⟨?_,(hS _).mpr ⟨P.getVert_mem_support _,hc _⟩⟩
    intro hn
    have h4 := congrArg (pos P) hn
    unfold F at h4
    rw [hp',he] at h4
    have h5 := hf i
    unfold t at h5
    omega
  have h4 := card_le_card hfS
  rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin] at h4
  have h5 := card_erase_add_one hm
  omega
