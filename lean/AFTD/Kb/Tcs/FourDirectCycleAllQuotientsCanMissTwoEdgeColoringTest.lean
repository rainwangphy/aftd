import AFTD.Prelude
import AFTD.Kb.Tcs.Weight

/-!
# four_direct_cycle_all_quotients_can_miss_two_edge_coloring_test

Topic: graphs   Node: e4f42b798707

Provenance: helper lemma. Original partial result toward OP-2092, Question 1 of arXiv:2611.26556. Related work on bounded-degree cuts: doi:10.4230/LIPIcs.IPEC.2019.19.

There is a four-center incidence system with direct four-cycle, strict sharp sparsity on every subset, and an actual 2-cut for which every nonconstant quotient misses the two-retained-edge sufficient bound. Each quotient charges a pair of cells two plus their maximum cross-neighbor count, capped at five, and saves one on each of up to two unit-weight pairs.
-/

namespace QuotientCycle2092
open Finset
def direct : Fin 4 → Finset (Fin 4)
  | 0 => {1,3}
  | 1 => {0,2}
  | 2 => {1,3}
  | 3 => {0,2}
def row : Fin 4 → Finset (Fin 5)
  | 0 => {0,1}
  | 1 => Finset.univ
  | 2 => {2}
  | 3 => {3,4}
def supports : Fin 5 → Finset (Fin 4)
  | 0 => {0,1}
  | 1 => {0,1}
  | 2 => {1,2}
  | 3 => {1,3}
  | 4 => {1,3}
def insideCount (S : Finset (Fin 4)) := (∑ i ∈ S,((direct i) ∩ S).card)/2
def repeated (q : Fin 4 → Fin 4) := ∑ l : Fin 5, ((supports l).image q).card-1
def weight (q : Fin 4 → Fin 4) (a b : Fin 4) : ℕ :=
  if a<b then Finset.univ.sup (fun i : Fin 4 =>
    if q i=a then ((direct i).filter (fun j => q j=b)).card
    else if q i=b then ((direct i).filter (fun j => q j=a)).card else 0) else 0
def price (q : Fin 4 → Fin 4) :=
  let pairs := (Finset.univ : Finset (Fin 4 × Fin 4))
  (∑ ab∈pairs, if weight q ab.1 ab.2=0 then 0 else min 5 (2+weight q ab.1 ab.2))-
    min 2 (pairs.filter (fun ab => weight q ab.1 ab.2=1)).card
def evidence :=
  (∀ i l, l∈row i ↔ i∈supports l) ∧
  (∀ S : Finset (Fin 4), 2≤S.card → 3*(∑ i∈S,(row i).card)+7*insideCount S <
    3*(S.biUnion row).card+15*(S.card-1)) ∧
  (∀ i : Fin 4, ((row i).filter (fun l => ¬(l=2 ↔ i=2))).card+
    ((direct i).filter (fun j => ¬(j=2 ↔ i=2))).card≤2) ∧
  (∀ q : Fin 4 → Fin 4, 2≤(Finset.univ.image q).card →
    5*((Finset.univ.image q).card-1) ≤ repeated q+price q)

end QuotientCycle2092

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem four_direct_cycle_all_quotients_can_miss_two_edge_coloring_test : QuotientCycle2092.evidence := by unfold QuotientCycle2092.evidence; exact ⟨by decide,by decide,by decide,by decide⟩
