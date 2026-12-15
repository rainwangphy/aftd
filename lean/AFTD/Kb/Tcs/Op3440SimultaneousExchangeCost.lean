import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440DisjointReplacementSum
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.Support

/-!
# op3440_simultaneous_exchange_cost

Topic: graphs   Node: 7b9009ffee13

Provenance: helper lemma. Campaign on OP-3440, arXiv:2612.14683, Section 2. Quantitative version of the first exchange on several disjoint subpaths of two paths with bounded deficits. Compare op3440_parallel_track_separation.

In a simple graph let P from s to t and R from a to b be simple paths. Suppose p and r bound the lengths of all simple paths with the respective endpoints. For each i in a finite set I take subpaths in either orientation M_i of P from u_i to x_i and N_i of R from u_i to y_i meeting the opposite path only at u_i, with x_i outside R and y_i outside P. Let D_i be a simple path from x_i to y_i meeting P only at x_i and R only at y_i. Assume pairwise vertex disjointness within each of the three families M, N and D. Then the sum of the lengths of P and R plus twice the sum of the lengths of D_i is at most p+r.
-/

namespace OP3440
open SimpleGraph SimpleGraph.Walk Finset
set_option maxHeartbeats 1600000

lemma swap_one_side {V ι : Type*} {G : SimpleGraph V}
    {s t a b : V} (P : G.Walk s t) (R : G.Walk a b)
    (hp : P.IsPath) (hr : R.IsPath) (p : ℕ)
    (hpm : ∀ Q : G.Walk s t, Q.IsPath → Q.length ≤ p)
    (I : Finset ι) (u x y : ι → V)
    (M : ∀ i, G.Walk (u i) (x i)) (N : ∀ i, G.Walk (u i) (y i))
    (D : ∀ i, G.Walk (x i) (y i))
    (hm : ∀ i ∈ I, (M i).IsSubwalk P ∨ (M i).reverse.IsSubwalk P)
    (hn : ∀ i ∈ I, (N i).IsSubwalk R ∨ (N i).reverse.IsSubwalk R)
    (hx : ∀ i ∈ I, x i ∉ R.support)
    (hg : ∀ i ∈ I, ∀ z ∈ (N i).support, z ∈ P.support → z = u i)
    (hD : ∀ i ∈ I, (D i).IsPath ∧ (∀ z ∈ (D i).support, z ∈ P.support → z = x i) ∧
      ∀ z ∈ (D i).support, z ∈ R.support → z = y i)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      (M i).support.Disjoint (M j).support ∧ (N i).support.Disjoint (N j).support ∧
        (D i).support.Disjoint (D j).support) :
    P.length + (∑ i ∈ I, (N i).length) + (∑ i ∈ I, (D i).length) ≤
      p + ∑ i ∈ I, (M i).length := by
  let T := fun i => (N i).append (D i).reverse
  have mem (i : ι) (z : V) : z ∈ (T i).support ↔ z ∈ (N i).support ∨ z ∈ (D i).support := by
    simp [T,mem_support_append_iff]
  have ni (i : ι) (hi : i ∈ I) := side_info hr (hn i hi)
  have ne (i : ι) (hi : i ∈ I) : u i ≠ x i := by
    intro he
    exact hx i hi (he ▸ (ni i hi).2 (N i).start_mem_support)
  have path (i : ι) (hi : i ∈ I) : (T i).IsPath := by
    apply join (ni i hi).1 (hD i hi).1.reverse
    intro z hz hw
    exact (hD i hi).2.2 z (by simpa using hw) ((ni i hi).2 hz)
  have far (i : ι) (hi : i ∈ I) (z : V) (hz : z ∈ (T i).support) (hw : z ∈ P.support) :
      z = u i ∨ z = x i :=
    ((mem i z).mp hz).imp (fun h => hg i hi z h hw) (fun h => (hD i hi).2.1 z h hw)
  have dis (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I) (hne : i ≠ j) :
      (T i).support.Disjoint (T j).support := by
    intro z hz hw
    obtain ⟨_,hN,hconn⟩ := hd i hi j hj hne
    rcases (mem i z).mp hz with h|h <;> rcases (mem j z).mp hw with h'|h'
    · exact hN h h'
    · have e := (hD j hj).2.2 z h' ((ni i hi).2 h)
      exact hN h (e.symm ▸ (N j).end_mem_support)
    · have e := (hD i hi).2.2 z h ((ni j hj).2 h')
      exact hN (e.symm ▸ (N i).end_mem_support) h'
    · exact hconn h h'
  obtain ⟨Q,hQ,hL⟩ := op3440_disjoint_replacement_sum P hp I u x M T ne hm path far
    (fun i hi j hj e => (hd i hi j hj e).1) dis
  simp only [T,length_append,length_reverse,sum_add_distrib] at hL
  have := hpm Q hQ
  omega
end OP3440
set_option maxHeartbeats 1600000

open Finset in
theorem op3440_simultaneous_exchange_cost {V ι : Type*} {G : SimpleGraph V}
    {s t a b : V} (P : G.Walk s t) (R : G.Walk a b)
    (hp : P.IsPath) (hr : R.IsPath) (p r : ℕ)
    (hpm : ∀ Q : G.Walk s t, Q.IsPath → Q.length ≤ p)
    (hrm : ∀ Q : G.Walk a b, Q.IsPath → Q.length ≤ r)
    (I : Finset ι) (u x y : ι → V)
    (M : ∀ i, G.Walk (u i) (x i)) (N : ∀ i, G.Walk (u i) (y i))
    (D : ∀ i, G.Walk (x i) (y i))
    (hm : ∀ i ∈ I, (M i).IsSubwalk P ∨ (M i).reverse.IsSubwalk P)
    (hn : ∀ i ∈ I, (N i).IsSubwalk R ∨ (N i).reverse.IsSubwalk R)
    (hx : ∀ i ∈ I, x i ∉ R.support) (hy : ∀ i ∈ I, y i ∉ P.support)
    (hf : ∀ i ∈ I, ∀ z ∈ (M i).support, z ∈ R.support → z = u i)
    (hg : ∀ i ∈ I, ∀ z ∈ (N i).support, z ∈ P.support → z = u i)
    (hD : ∀ i ∈ I, (D i).IsPath ∧ (∀ z ∈ (D i).support, z ∈ P.support → z = x i) ∧
      ∀ z ∈ (D i).support, z ∈ R.support → z = y i)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      (M i).support.Disjoint (M j).support ∧ (N i).support.Disjoint (N j).support ∧
        (D i).support.Disjoint (D j).support) :
    P.length + R.length + 2 * (∑ i ∈ I, (D i).length) ≤ p + r := by
  have hl := OP3440.swap_one_side P R hp hr p hpm I u x y M N D hm hn hx hg hD hd
  have hh := OP3440.swap_one_side R P hr hp r hrm I u y x N M
    (fun i => (D i).reverse) hn hm hy hf
    (fun i hi => ⟨(hD i hi).1.reverse,
      fun z hz => (hD i hi).2.2 z (by simpa using hz),
      fun z hz => (hD i hi).2.1 z (by simpa using hz)⟩)
    (fun i hi j hj e => ⟨(hd i hi j hj e).2.1,(hd i hi j hj e).1,
      by simpa using (hd i hi j hj e).2.2⟩)
  simp only [SimpleGraph.Walk.length_reverse] at hh
  omega
