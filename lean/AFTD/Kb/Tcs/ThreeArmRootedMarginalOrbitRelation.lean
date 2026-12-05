import AFTD.Prelude

/-!
# three_arm_rooted_marginal_orbit_relation

Topic: graphs   Node: da4df034b620

Provenance: helper lemma. Auxiliary observable and obstruction analysis for OP-2803. For rooted branch polynomials, arXiv:2302.08394v3, Theorem 9 and Proposition 11.

Consider a tripod with three arms of lengths 4, 3 and 2, named A, B and C in decreasing length order. For each site v, terminal-subset cardinality k and edge length l, count the k-subsets whose union of paths from v has l edges. At every k and l the sum of the counts at A-depth-4, B-depth-1 and C-depth-1 equals the sum at the hub, A-depth-3 and B-depth-3. These six sites belong to distinct automorphism orbits.
-/

open Finset

/-- A site on the three arms is represented by the arm number and its depth.
The hub is represented by depth zero. -/
def marginalTripodLength (arm : Fin 3) : ℕ := ![4,3,2] arm

def marginalTripodSpan (arm : Fin 3) (depth : ℕ) (s : Finset (Fin 3)) : ℕ :=
  if s = ∅ then 0 else
  if s = {arm} then marginalTripodLength arm - depth else
  (∑ i ∈ s, marginalTripodLength i) + (if arm ∈ s then 0 else depth)

def marginalTripodCount (arm : Fin 3) (depth k l : ℕ) : ℕ :=
  (univ.filter (fun s : Finset (Fin 3) => s.card = k ∧ marginalTripodSpan arm depth s = l)).card

open Finset SimpleGraph in
theorem three_arm_rooted_marginal_orbit_relation (k l : ℕ) :
    marginalTripodCount 0 4 k l + marginalTripodCount 1 1 k l + marginalTripodCount 2 1 k l =
    marginalTripodCount 0 0 k l + marginalTripodCount 0 3 k l + marginalTripodCount 1 3 k l := by
  have hlt (a : Fin 3) (d : Fin 5) (s : Finset (Fin 3)) (hd : (d : ℕ) ≤ marginalTripodLength a) :
      marginalTripodSpan a d s < 10 := by
    revert hd; revert s; revert d; revert a; decide
  have hz (a : Fin 3) (d : Fin 5) (hd : (d : ℕ) ≤ marginalTripodLength a)
      (hh : 3 < k ∨ 10 ≤ l) : marginalTripodCount a d k l=0 := by
    unfold marginalTripodCount
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨_,hk,hl⟩ := mem_filter.mp hs
    have hs' : s.card ≤ 3 := by simpa using card_le_univ s
    have hs'' := hlt a d s hd
    omega
  have cert : ∀ (i : Fin 4) (j : Fin 10),
      marginalTripodCount 0 4 i j + marginalTripodCount 1 1 i j + marginalTripodCount 2 1 i j =
      marginalTripodCount 0 0 i j + marginalTripodCount 0 3 i j + marginalTripodCount 1 3 i j := by decide
  by_cases h : k < 4 ∧ l < 10
  · exact cert ⟨k,h.1⟩ ⟨l,h.2⟩
  · have hh : 3 < k ∨ 10 ≤ l := by omega
    have h0 := hz 0 0 (by decide) hh
    have h1 := hz 0 3 (by decide) hh
    have h2 := hz 0 4 (by decide) hh
    have h3 := hz 1 1 (by decide) hh
    have h4 := hz 1 3 (by decide) hh
    have h5 := hz 2 1 (by decide) hh
    change marginalTripodCount 0 0 k l = 0 at h0
    change marginalTripodCount 0 3 k l = 0 at h1
    change marginalTripodCount 0 4 k l = 0 at h2
    change marginalTripodCount 1 1 k l = 0 at h3
    change marginalTripodCount 1 3 k l = 0 at h4
    change marginalTripodCount 2 1 k l = 0 at h5
    omega
