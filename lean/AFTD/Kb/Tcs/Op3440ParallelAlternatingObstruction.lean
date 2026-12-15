import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.G

/-!
# op3440_parallel_alternating_obstruction

Topic: graphs   Node: de463d04a572

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1. Diagnostic experiments 62486 and 62487 on a directed cycle of private contacts. This is a limitation of the proposed reassembly, not a counterexample to the intersection conjecture.

Take two cycles of different colors on the same n vertices in the same cyclic order, with n at least three, keeping both copies of each edge. Pair the four ends at each vertex in one of two ways that alternate colors. A turn pairs parallel edges and a straight step pairs incoming to outgoing. Take any finite family of such pairings with positive total natural weight for which each pairing gives a single circuit, expressed as constancy of binary edge labels preserved by the pairs. At some vertex the total weight of pairings turning there is strictly below half the total. Thus even averaging cannot balance the two choices at every vertex.
-/

namespace OP3440.DoubleRing
open Finset
variable {n : ℕ}

def afterEdge (x : Fin n) : Fin n :=
  if h : x.val + 1 < n then ⟨x.val+1,h⟩ else ⟨0,by omega⟩

/-- Each color has one edge at each position around the ring.
At the vertex between i and its successor, true pairs each incoming edge
with the outgoing edge of the other color. False pairs the parallel edges.
A single circuit is equivalent to constancy of all binary labels preserved
by each pairing. -/
def Joined (p : Fin n → Bool) : Prop :=
  ∀ f g : Fin n → Bool, (∀ i,
    if p i then f i = g (afterEdge i) ∧ g i = f (afterEdge i)
    else f i = g i ∧ f (afterEdge i) = g (afterEdge i)) →
    ∀ i j, f i = g j

lemma single_turn {p : Fin n → Bool} (h : Joined p) :
    (univ.filter fun i => p i = false).card ≤ 1 := by
  have impossible (a b : Fin n) (ha : p a = false) (hb : p b = false) (hlt : a < b) : False := by
    let f (i : Fin n) := decide (a.val < i.val ∧ i.val ≤ b.val)
    have ab : a.val < b.val := hlt
    have step (i : Fin n) :
        if p i then f i = f (afterEdge i) ∧ f i = f (afterEdge i)
        else f i = f i ∧ f (afterEdge i) = f (afterEdge i) := by
      split
      next hi =>
        have na : i.val ≠ a.val := fun e => by rw [Fin.ext e,ha] at hi; contradiction
        have nb : i.val ≠ b.val := fun e => by rw [Fin.ext e,hb] at hi; contradiction
        have eq : f i = f (afterEdge i) := by
          unfold afterEdge f
          split <;> simp only [decide_eq_decide] <;> omega
        exact ⟨eq,eq⟩
      next => exact ⟨rfl,rfl⟩
    have eq := h f f step a b
    simp [f] at eq
    exact hlt.not_ge eq
  apply card_le_one.mpr
  intro i hi j hj
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (impossible i j (mem_filter.mp hi).2 (mem_filter.mp hj).2 lt).elim
  · exact eq
  exact (impossible j i (mem_filter.mp hj).2 (mem_filter.mp hi).2 gt).elim
end OP3440.DoubleRing

open Finset OP3440.DoubleRing in
theorem op3440_parallel_alternating_obstruction {n : ℕ} (hn : 3 ≤ n)
    {ι : Type*} (I : Finset ι) (w : ι → ℕ) (hw : 0 < ∑ i ∈ I, w i)
    (p : ι → Fin n → Bool) (hc : ∀ i ∈ I, Joined (p i)) :
    ∃ k : Fin n, 2 * (∑ i ∈ I, if p i k = false then w i else 0) < ∑ i ∈ I, w i := by
  have small (i) (hi : i ∈ I) : (∑ k : Fin n, if p i k = false then w i else 0) ≤ w i := by
    rw [← sum_filter,sum_const,smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (single_turn (hc i hi))).trans_eq (one_mul _)
  by_contra! h
  have cap := sum_le_sum small
  rw [sum_comm] at cap
  have hl := sum_le_sum (s := univ) (fun k _ => h k)
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,← mul_sum] at hl
  have l := Nat.mul_le_mul_right (∑ i ∈ I, w i) hn
  omega
