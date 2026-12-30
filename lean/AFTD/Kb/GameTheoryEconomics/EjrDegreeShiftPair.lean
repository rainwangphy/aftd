import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.EjrShiftPairOfTraces

/-!
# ejr_degree_shift_pair

Topic: social_choice   Node: 4d07151709f4

Provenance: original. Related work: IN-3440, OP-22. Approval rankings, arXiv:2007.01795 §7.1 Q2. Compare arXiv:2302.01989 Propositions 7–8 and arXiv:2612.35194 pages 2–3. Uses the four levels guaranteed by ejr_pair_preservation_window to lift a smaller committee problem. This also handles odd triangles at size 4 and 3s when every type has s voters, with u=9 and d=s−3, as tested in 92851. The usual two-level packing can fail at odd s (92820).

Fix any approval profile A of n positive voters on m candidates and natural numbers a,b,c,d,k,s,u satisfying 0<a, b≤m, c≥3, s=d+c, c*c≤s+3*c, (c−1)*a≤u≤c*a, c*b≤s*u and u+k≤b. Fix any indexed family H of voter sets with k entries indexed by Fin k, allowing repetitions. Suppose each voter occurs in at least d entries of H, each entry has at least s candidates approved by all its members, and for every positive level r and every group G which is r-cohesive at b one has r≤s. Then there exist two candidate sets U and V such that U is contained in V, U is an EJR committee of size a and V is an EJR committee of size b. Both sets are chosen existentially and jointly.
-/

open Finset
namespace EJRShift

private lemma level {c d r s : ℕ} (hc : 3 ≤ c) (eq : s = d+c) (wide : c*c ≤ s+3*c)
    (rs : r ≤ s) (dr : d < r) :
    ∃ z, 1 ≤ z ∧ z ≤ c ∧ (z ≤ 2 ∨ c-1 ≤ z) ∧ r ≤ d + z ∧ z*s ≤ r*c := by
  by_cases top : r = s
  · exact ⟨c,by omega,le_rfl,.inr (by omega),by omega,by rw [top,mul_comm]⟩
  by_cases low : r ≤ d+2
  · refine ⟨r-d,by omega,by omega,.inl (by omega),by omega,?_⟩
    have n := Nat.mul_le_mul_left d rs
    rw [eq,Nat.sub_mul]
    rw [eq] at n
    apply Nat.sub_le_iff_le_add.mpr
    nlinarith
  refine ⟨c-1,by omega,by omega,.inr le_rfl,by omega,?_⟩
  rw [Nat.sub_mul,one_mul]
  apply Nat.sub_le_iff_le_add.mpr
  have n := Nat.mul_le_mul_left c (show d+3 ≤ r by omega)
  rw [eq] at *
  nlinarith

end EJRShift

theorem ejr_degree_shift_pair {n m a b c d k s u : ℕ} (A : Fin n → Finset (Fin m))
    (hn : 0 < n) (ha : 0 < a) (bm : b ≤ m)
    (hc : 3 ≤ c) (eq : s = d+c) (wide : c*c ≤ s+3*c)
    (lo : (c-1)*a ≤ u) (up : u ≤ c*a) (rate : c*b ≤ s*u) (budget : u+k ≤ b)
    (H : Fin k → Finset (Fin n))
    (many : ∀ i, d ≤ (univ.filter fun j => i ∈ H j).card)
    (room : ∀ j, s ≤ (univ.filter fun e => ∀ i ∈ H j, e ∈ A i).card)
    (cap : ∀ r, 1 ≤ r → ∀ G, is_ejr_cohesive_group A b r G → r ≤ s) :
    ∃ U V : Finset (Fin m), U ⊆ V ∧ is_ejr_committee A a U ∧ is_ejr_committee A b V := by
  refine ejr_shift_pair_of_traces A hn ha bm hc lo up budget H (fun _ => d) many
    (fun j _ _ => eq.ge.trans (room j)) ?_
  intro r hr G co
  have rs := cap r hr G co
  have pos : 0 < s := by omega
  by_cases small : r ≤ d
  · have nz : G.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_right ((Nat.mul_pos hr hn).trans_le co.1))
    obtain ⟨i,ig⟩ := nz
    exact .inl ⟨i,ig,small⟩
  obtain ⟨z,zp,zc,ok,rz,price⟩ := EJRShift.level hc eq wide rs (by omega)
  have mid : z*b ≤ r*u := by
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      z*b*s = z*s*b := by ring
      _ ≤ r*c*b := Nat.mul_le_mul_right b price
      _ ≤ r*(s*u) := by rw [mul_assoc]; exact Nat.mul_le_mul_left r rate
      _ = r*u*s := by ring
  have bp : 0 < b := (Nat.pos_of_mul_pos_left ((Nat.mul_pos hr hn).trans_le co.1))
  have zr : z ≤ r := Nat.le_of_mul_le_mul_right (mid.trans
    (Nat.mul_le_mul_left r (show u ≤ b by omega))) bp
  refine .inr ⟨z,zp,zc,ok,G,Subset.rfl,⟨?_,zr.trans co.2⟩,fun _ _ => rz⟩
  apply Nat.le_of_mul_le_mul_right _ bp
  calc
    z*n*b = z*b*n := by ring
    _ ≤ r*u*n := Nat.mul_le_mul_right _ mid
    _ = r*n*u := by ring
    _ ≤ G.card*b*u := Nat.mul_le_mul_right _ co.1
    _ = G.card*u*b := by ring
