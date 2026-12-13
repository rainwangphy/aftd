import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440ExteriorSetCircumference
import AFTD.Kb.Tcs.Op3440MixedIntersectionOrder
import AFTD.Kb.Tcs.Op3440LongestCycleLengthLeLongestPathLengthAddOne
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.SimpleGraphIsKConnected

/-!
# op3440_mixed_intersection_exterior_set

Topic: graphs   Node: 15cd7e68e5fe

Provenance: helper lemma. Mixed intersection consequence for OP-3440, arXiv:2612.14683, Conjecture 1, of op3440_exterior_set_circumference. The disjoint intervals argument follows op3440_mixed_intersection_order.

In a finite simple k-connected graph with k ≥ 2 let P be any longest simple path and C any longest simple cycle. Suppose that some set T outside the cycle has at least s+1 vertices for a nonnegative integer s, and that each distinct pair in T is joined inside T by a simple path of at least s edges. If every block of s+2 consecutive vertices along P meets C, then P and C have at least k common vertices.
-/

namespace OP3440.Fans.Strong
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {a b c d u v w x y z : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {m n k s : ℕ} {T A B : Finset V}

lemma blank_indices {S : Finset V} (h : P.IsPath) (hl : (S.card+1)*(s+1) ≤ P.length+1) :
    ∃ i : ℕ, i+s ≤ P.length ∧ ∀ j, i ≤ j → j ≤ i+s → P.getVert j ∉ S := by
  classical
  have he : ∃ i : Fin (S.card+1),
      ∀ v ∈ S, i.val*(s+1) ≤ pos P v → i.val*(s+1)+s < pos P v := by
    by_contra! hn
    choose f hf hmin hmax using hn
    have hi : Function.Injective f := by
      have hb : ∀ i j, i < j → f i ≠ f j := by
        intro i j hlt h
        have h1 := hmax i
        have h2 := hmin j
        rw [h] at h1
        have := Nat.mul_le_mul_right (s+1) (show i.val + 1 ≤ j.val from hlt)
        rw [Nat.add_mul,one_mul] at this
        omega
      intro i j hij
      exact le_antisymm (not_lt.mp (fun h => hb j i h hij.symm)) (not_lt.mp (fun h => hb i j h hij))
    have hsub : univ.image f ⊆ S := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact hf _
    have := card_le_card hsub
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at this
    omega
  obtain ⟨i,hi⟩ := he
  have hle := (Nat.mul_le_mul_right (s+1) (show i.val + 1 ≤ S.card+1 from i.isLt)).trans hl
  rw [Nat.add_mul,one_mul] at hle
  let l := i.val*(s+1)
  have hs : l+s ≤ P.length := by unfold l; omega
  refine ⟨l,hs,?_⟩
  intro j hj h1 hv
  have h2 : pos P (P.getVert j) = j := by rw [pos_get h,min_eq_left (by omega)]
  exact (hi _ hv (hj.trans_eq h2.symm)).not_ge (by rw [h2]; exact h1)

end OP3440.Fans.Strong

theorem op3440_mixed_intersection_exterior_set {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    {u v w : V} (P : G.Walk u v) (hP : P.IsPath)
    (hPmax : ∀ (x y : V) (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (C : G.Walk w w) (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (T : Finset V) (ht : ∀ v ∈ T, v ∉ C.support)
    (s : ℕ) (hs : s+1 ≤ T.card)
    (hl : ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
      ∃ p : G.Walk x y, p.IsPath ∧ (∀ z ∈ p.support, z ∈ T) ∧ s ≤ p.length)
    (hgap : ∀ i : ℕ, i+(s+1) ≤ P.length →
      ∃ j : ℕ, i ≤ j ∧ j ≤ i+(s+1) ∧ P.getVert j ∈ C.support) :
    k ≤ {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard := by
  classical
  by_contra! hn
  let S : Finset V := P.support.toFinset ∩ C.support.toFinset
  have hS : ∀ x, x ∈ S ↔ x ∈ P.support ∧ x ∈ C.support := by simp [S]
  have heq : {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard = S.card := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext x
    simp [hS]
  rw [heq] at hn
  have h1 := op3440_exterior_set_circumference G k hk hG C hC hCmax T ht s hs hl
  have h2 := op3440_longest_cycle_length_le_longest_path_length_add_one G P hPmax C hC
  have h3 : (S.card+1)*(s+1+1) ≤ P.length+1 :=
    (Nat.mul_le_mul_right (s+2) hn).trans (h1.trans h2)
  obtain ⟨i,hi,h⟩ := OP3440.Fans.Strong.blank_indices hP h3
  obtain ⟨j,hj,hj',hjc⟩ := hgap i hi
  exact h j hj hj' ((hS _).mpr ⟨P.getVert_mem_support j,hjc⟩)
