import AFTD.Prelude

/-!
# supertoken_cycle_signed_dispatch

Topic: graphs   Node: 2c71cf18744a

Provenance: helper lemma. OP-1169. Independent routing argument for arXiv:2611.06275, Conjecture 4.5. Related to experiments 73644, 73646 and 73647. Uses the path exchange idea from supertoken_walk_exchange_after_meeting on integer lifts.

For capacities c on a nonempty cycle, target sites y and a Boolean greedy flag, the input is a list of source sites and integer directions, the current sites x of the labels and signed remaining displacements d. The empty list succeeds if x equals y, d vanishes and capacities hold. Each other step requires capacity feasibility, a direction s of 1 or −1 and a label at the source. In greedy mode the selected label must maximize s times remaining displacement among those present there. Move it by s modulo the cycle size and subtract s from its displacement, then check the tail.
-/

open Finset Fin.CommRing in
def supertoken_cycle_signed_dispatch {n k : ℕ} [NeZero n] (c : Fin n → ℕ)
    (y : Fin k → Fin n) (greedy : Bool) :
    List (Fin n × ℤ) → (Fin k → Fin n) → (Fin k → ℤ) → Prop
  | [], x, d => x = y ∧ d = 0 ∧ ∀ v, (univ.filter fun i => x i = v).card ≤ c v
  | (v,s) :: w, x, d =>
    (∀ u, (univ.filter fun i => x i = u).card ≤ c u) ∧ (s = 1 ∨ s = -1) ∧
      ∃ i, x i = v ∧ (greedy = true → ∀ j, x j = v → s*d j ≤ s*d i) ∧
        supertoken_cycle_signed_dispatch c y greedy w
          (Function.update x i (v + (s : Fin n))) (Function.update d i (d i - s))
