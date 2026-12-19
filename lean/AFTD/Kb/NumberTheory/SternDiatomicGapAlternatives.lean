import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicQuarterGapTest
import AFTD.Kb.NumberTheory.SternDiatomicShiftOneDensity
import AFTD.Kb.NumberTheory.SternDiatomicHalfGridEquivalence
import AFTD.Kb.NumberTheory.SternDiatomicFourthShiftVanishingIff
import AFTD.Kb.NumberTheory.SternDiatomicDyadicReduction
import AFTD.Kb.NumberTheory.SternDiatomicUnshiftedLift
import AFTD.Kb.NumberTheory.SternDiatomicDyadicComplementaryLifts
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.G

/-!
# stern_diatomic_gap_alternatives

Topic: elementary_number_theory   Node: c2646b01dad9

Provenance: original. Related work: OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. The paper checks bounded dyadic shifts. This treats pairs of central orders uniformly across all dyadic shifts at least eight.

Let s be the diatomic sequence given by s(0)=0, s(1)=1, s(2i)=s(i), s(2i+1)=s(i)+s(i+1). For each natural j, either for every natural a the square matrix of size 2^(a+2)·(4·(8j+2)+3)+1 with rational entries s(u+v+2^(a+3)) at zero-based row u and column v has nonzero determinant, or for every natural a the square matrix of size 2^(a+2)·(4·(8j+4)+3)+1 with the same entry rule has nonzero determinant.
-/

namespace DiatomicQuarter
open DiatomicPair DiatomicCount DiatomicOrigin
set_option maxHeartbeats 3700000
set_option maxRecDepth 3400
set_option linter.unusedSimpArgs false

def side2 (u v : List ℕ) := O (O (E u) (O u v)) (E (O u v))
def side4 (u v : List ℕ) := O (E (O u v)) (O (O u v) (E v))

lemma diff {u v : List ℕ} (h : Valid u v) :
    (16:ℤ) ∣ residue (side2 u v)-residue (side4 u v)-8 := by
  have a:=dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add
    (dvd_mul_of_dvd_right h.h1 (2:ℤ)) (dvd_mul_of_dvd_right h.h2 (2:ℤ))) h.h3)
    h.h5) (dvd_mul_of_dvd_right h.h6 (3:ℤ))) h.h8) h.h10) h.h11)
    (dvd_mul_of_dvd_right h.h13 (3:ℤ))) h.h14
  let z:=13*DiatomicOrigin.M u u 2 + 31*DiatomicOrigin.M u u 3 + 19*DiatomicOrigin.M u u 4 +
    3*DiatomicOrigin.M u u 5 - DiatomicOrigin.M u u 6 - 2*DiatomicOrigin.M u u 8 -
    2*DiatomicOrigin.M u v 2 - 2*DiatomicOrigin.M u v 4 - 14*DiatomicOrigin.M v v 2 -
    33*DiatomicOrigin.M v v 3 - 19*DiatomicOrigin.M v v 4 - 4*DiatomicOrigin.M v v 5 -
    3*DiatomicOrigin.M v v 6 - 2*DiatomicOrigin.M v v 7 - 5
  have aux {y : ℤ} (ha : (8:ℤ) ∣ y)
      (eq : residue (side2 u v)-residue (side4 u v)-8=2*y+16*z) :
      (16:ℤ) ∣ residue (side2 u v)-residue (side4 u v)-8 := by omega
  apply aux a
  simp only [side2,side4,residue,z,rel1,rel2,rel3,rel5,rel6,rel8,rel10,rel11,rel13,rel14,
    ee,oo,eo,oe,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

def survives (k : ℕ) :=
  ∀ a : ℕ, (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (2^(a+3))
    (2^(a+2)*(4*k+3)+1)).det ≠ 0

lemma sufficient {k : ℕ} {u v : List ℕ} (p : Pair k u v) (h : (16:ℤ) ∣ residue v) :
    survives k := by
  intro a hz
  have e:=(stern_diatomic_half_grid_equivalence a (4*k+3)).mp hz
  rw [show 4*(4*k+3)+1=2*(8*k+6)+1 by omega,show 8=2*4 by rfl] at e
  rcases (DiatomicBlocks.odd_iff 4 (8*k+6)).mp e with g|g
  · obtain ⟨i,hi,_⟩:=(stern_diatomic_fourth_shift_vanishing_iff _).mp g
    omega
  exact stern_diatomic_quarter_gap_test k u v p h g

lemma choose (j : ℕ) : survives (8*j+2) ∨ survives (8*j+4) := by
  obtain ⟨u,v,p,h⟩ : ∃ u v, Pair j u v ∧ (16:ℤ) ∣ residue (side2 u v)-residue (side4 u v)-8 := by
    by_cases hz : j=0
    · subst j
      exact ⟨[],[0],DiatomicPair.start,by decide +kernel⟩
    obtain ⟨u,v,p,t⟩:=existsValid j (by omega)
    exact ⟨u,v,p,diff t⟩
  have x : Pair (8*j+2) (E (O (E u) (O u v))) (side2 u v) := by
    rw [show 8*j+2=2*(2*(2*j)+1) by omega]
    exact p.evenPair.oddPair.evenPair
  have y : Pair (8*j+4) (E (E (O u v))) (side4 u v) := by
    rw [show 8*j+4=2*(2*(2*j+1)) by omega]
    exact p.oddPair.evenPair.evenPair
  have r:=always x
  by_cases hx : (16:ℤ) ∣ residue (side2 u v)
  · exact Or.inl (sufficient x hx)
  exact Or.inr (sufficient y (by omega))
end DiatomicQuarter

theorem stern_diatomic_gap_alternatives (j : ℕ) :
    (∀ a : ℕ, (Matrix.of (fun u v : Fin (2^(a+2)*(4*(8*j+2)+3)+1) =>
      (sternDiatomic (u.val+v.val+2^(a+3)) : ℚ))).det ≠ 0) ∨
    (∀ a : ℕ, (Matrix.of (fun u v : Fin (2^(a+2)*(4*(8*j+4)+3)+1) =>
      (sternDiatomic (u.val+v.val+2^(a+3)) : ℚ))).det ≠ 0) := DiatomicQuarter.choose j
