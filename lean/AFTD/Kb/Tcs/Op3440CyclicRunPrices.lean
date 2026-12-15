import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440MixedPermutationCost
import AFTD.Kb.Tcs.Op3440RunPriceDuality
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# op3440_cyclic_run_prices

Topic: graphs   Node: 8b37145bb0f5

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1. Reassignment of exterior paths with shared gates and free ends.

In a finite simple graph suppose p bounds the lengths of all simple paths and c, at least two, those of all simple cycles. Fix a nonempty cyclic list of distinct anchors. The allowed interior set S(i,j) for resource i in slot j avoids all anchors. Sets are disjoint if both indices differ. Each slot joins its anchor a to the next b. An option of cost m is a simple path between a and b with interior in S(i,j) and length m. For designated pairs (i,j) also allow two disjoint simple tails from a and b otherwise in S(i,j), with integer cost their total length plus c minus p. Any two designated pairs agree in at least one index. Suppose each slot j has an option using resource j of integer cost r(j), with total cost c. Integer prices q exist such that every option m for resource i in slot j satisfies m+q(i) ≤ r(j)+q(j).
-/

set_option maxHeartbeats 3000000

open Finset OP3440.Reprice in
theorem op3440_cyclic_run_prices {V : Type*} [Fintype V] {G : SimpleGraph V} {n p c : ℕ}
    (hc : 2 ≤ c)
    (hP : ∀ x y : V, ∀ Q : G.Walk x y, Q.IsPath → Q.length ≤ p)
    (hC : ∀ x : V, ∀ Q : G.Walk x x, Q.IsCycle → Q.length ≤ c)
    (x : Fin (n+1) → V) (hx : Function.Injective x)
    (S : Fin (n+1) → Fin (n+1) → Set V) (hs : ∀ i j k, x k ∉ S i j)
    (hd : ∀ i j a b, i ≠ a → j ≠ b → Disjoint (S i j) (S a b))
    (cut : Fin (n+1) → Fin (n+1) → Prop)
    (hcut : ∀ i j a b, cut i j → cut a b → i = a ∨ j = b)
    (r : Fin (n+1) → ℤ) (hr : (∑ j, r j) = c)
    (home : ∀ j, Mixed G p c (x j) (x (j+1)) (S j j) (cut j j) (r j)) :
    ∃ q : Fin (n+1) → ℤ, ∀ i j m, Mixed G p c (x j) (x (j+1)) (S i j) (cut i j) m →
      m + q i ≤ r j + q j := by
  classical
  let T (j i : Fin (n+1)) := {m : ℤ | Mixed G p c (x j) (x (j+1)) (S i j) (cut i j) m}
  have bound (j i : Fin (n+1)) : BddAbove (T j i) := by
    refine ⟨max (p : ℤ) ((p : ℤ)+c),?_⟩
    rintro m (⟨Q,hQ,rfl,_⟩|⟨_,u,v,L,R,hL,hR,_,_,_,rfl⟩)
    · have := hP _ _ _ hQ
      omega
    · have := hP _ _ _ hL
      have := hP _ _ _ hR
      omega
  have sum_bound (σ : Equiv.Perm (Fin (n+1))) (s : Fin (n+1) → ℤ)
      (h : ∀ j, s j ∈ T j (σ j)) : ∑ j, s j ≤ ∑ j, r j := by
    rw [hr]
    apply op3440_mixed_permutation_cost hc hP hC x hx (fun j => S (σ j) j)
      (fun i j => hs _ _ _) (fun i j hij => hd _ _ _ _ (σ.injective.ne hij) hij)
      (fun j => cut (σ j) j) _ s h
    intro i j hi hj
    exact (hcut _ _ _ _ hi hj).elim (fun h => σ.injective h) id
  let L (j i : Fin (n+1)) := sSup (T j i)
  let E (j i : Fin (n+1)) := (T j i).Nonempty
  have hit (j i : Fin (n+1)) (h : E j i) : L j i ∈ T j i := Int.csSup_mem h (bound _ _)
  have diag (j : Fin (n+1)) : E j j := ⟨r j,home j⟩
  have eq (j : Fin (n+1)) : L j j = r j := by
    have hl := sum_bound 1 (fun k => L k k) (fun k => hit k k (diag k))
    have hr' (k : Fin (n+1)) (_ : k ∈ univ) : r k ≤ L k k :=
      le_csSup (bound _ _) (home k)
    exact ((sum_eq_sum_iff_of_le hr').mp (le_antisymm (sum_le_sum hr') hl) j (mem_univ _)).symm
  let w j i := L j i - r j
  have perm (σ : Equiv.Perm (Fin (n+1))) (hσ : ∀ j, E j (σ j)) : (∑ j, w j (σ j)) ≤ 0 := by
    unfold w
    rw [sum_sub_distrib,sub_nonpos]
    exact sum_bound σ (fun j => L j (σ j)) (fun j => hit _ _ (hσ j))
  obtain ⟨q,hq⟩ := op3440_run_price_duality E w diag (by intro j; simp [w,eq]) perm
  refine ⟨q,?_⟩
  intro i j m hm
  have hl : m ≤ L j i := le_csSup (bound _ _) hm
  have hh := hq j i ⟨m,hm⟩
  unfold w at hh
  omega
