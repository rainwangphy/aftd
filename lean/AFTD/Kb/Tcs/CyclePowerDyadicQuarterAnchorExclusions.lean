import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleIslandBlockNeighbourhoodThreeOfOuterFull

/-!
# cycle_power_dyadic_quarter_anchor_exclusions

Topic: combinatorics   Node: 5702acb1e8f0

Provenance: helper lemma. OP-205, RT-1, IN-2665 (arXiv:2610.15635). Integer class model reduction for the cycle power problem. No vertex counts or periodicity used.

Consider a tight integer Boolean class model of width 8G where G = 2^j, with exact dyadic ownership and coverage at every ordinary distance from 1 to 8G−1. Let G ≥ 2. Take coordinates relative to p. If the class at a nonnegative root q has both outer quarters full, then no earlier nonnegative root t contains a vertex in [q,t+2G), and no later root t contains a vertex in [t+6G,q+8G).
-/

set_option maxHeartbeats 1800000

theorem cycle_power_dyadic_quarter_anchor_exclusions (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (G : ℕ) (hG : G = 2^j) (hg : 2 ≤ G)
    (q : ℕ)
    (F : ∀ c < 2*G, x (p+(q:ℤ)) c = true ∧ x (p+(q:ℤ)) (c+6*G) = true) :
    let X := fun r v : ℕ => x (p + (r : ℤ)) (v-r) = true
    (∀ t v, t < q → q ≤ v → v < t+2*G → X t v → False) ∧
    (∀ t v, q < t → t+6*G ≤ v → v < q+8*G → X t v → False) := by
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  have A : ∀ b < 2^(j+3), (b < 2^j ∨ 7*2^j ≤ b) → x (p+(q:ℤ)) b = true := by
    intro b hb hw
    rcases hw with w|w
    · exact (F b (by omega)).1
    have y := (F (b-6*G) (by omega)).2
    rwa [Nat.sub_add_cancel (by omega : 6*G ≤ b)] at y
  obtain ⟨R,L⟩ := rt1f_anchor j x htight hexact (p+(q:ℤ)) A
  obtain ⟨_,_,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨lQ,hQ,oQ⟩ := sc (2*G) (by omega)
  dsimp only
  constructor
  · intro t v h hq ht X
    by_cases k : v < t+G
    · have y := L (q-t) (by omega) (by omega) (v-t) (by omega) (by omega)
      rw [show p+(q:ℤ)-((q-t:ℕ):ℤ)=p+(t:ℤ) by omega] at y
      exact Bool.false_ne_true (y.symm.trans X)
    have w := hQ t v (v+6*G) (by omega) ht (by omega) (by omega) X
    have := oQ t q v (v+6*G) (by omega) hq ht (by omega) (by omega) X w
      (F (v-q) (by omega)).1
      (by change x _ _ = _; rw [show v+6*G-q=v-q+6*G by omega]; exact (F _ (by omega)).2)
    omega
  intro t v h ht hq X
  by_cases k : t+7*G ≤ v
  · have y := R (t-q) (by omega) (by omega) (v-t) (by omega) (by omega)
    rw [show p+(q:ℤ)+((t-q:ℕ):ℤ)=p+(t:ℤ) by omega] at y
    exact Bool.false_ne_true (y.symm.trans X)
  have w := lQ t (v-6*G) v (by omega) (by omega) (by omega) (by omega) X
  have := oQ t q (v-6*G) v (by omega) (by omega) (by omega) (by omega) (by omega) w X
    (F (v-6*G-q) (by omega)).1
    (by change x _ _ = _; rw [show v-q=v-6*G-q+6*G by omega]; exact (F _ (by omega)).2)
  omega
