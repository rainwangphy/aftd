import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicOneDividerObstruction
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.Tcs.Bit

/-!
# epistemic_valid_seat_not_downward

Topic: fair_division   Node: c153a75e9f9d

Provenance: original. Related work: OP-4721, IN-3686. Joint epistemic EFX and reverse epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. Experiments 97543, 97544, 97547, 97550. Section 3 of arXiv:2611.37774 preserves actual completions after reducing a reservation for compatible pairs. With unrestricted rows this can fail even if the completion may replace tolerance of the reservation by global forward witnesses.

There are two monotone valuations on seven goods and a reservation S whose complement admits a split P,Q giving both observers ordinary EFX against one another and S. After removing a specific good from S, no split of the new complement gives both observers global three-agent EEFX at factor one and mutual EFX.
-/

namespace ReturningGood
open Finset EpistemicTriple
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

open CutFailure (code remove swept sweep bound bit unique)

def val (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0x0
    else if i.val = 1 then 0x22221111222211102222111022221110222211112222111022221110222211101111111111101110111011101110111011111111111011101110111011101110
    else 0x22222121212121212222212121212121222221202120212022222120212021202222212021202120222221202120212022221100110011002222110011001100 : ℕ) >>> (4*s)) % 16

def cut (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0x0
    else if i.val = 1 then 0x22221111222211102222111022221110222211112222111022221110222011101111111111101110111011101110111011111110111011101110111011101000
    else 0x22222121212121212222212121212120222221202120212022222120212021002222212021202120222221202120210022221100110011002220110011001000 : ℕ) >>> (4*s)) % 16

lemma cert : ∀ i : Fin 3, ∀ s : Fin 128,
    (cut i s ≤ val i s) ∧
    (∀ g : Fin 7, s.val.testBit g.val = true →
      val i (s.val ^^^ 2^g.val) ≤ cut i s) ∧
    (cut i s = 0 ∨ ∃ g : Fin 7, s.val.testBit g.val = true ∧
      val i (s.val ^^^ 2^g.val) = cut i s) := by decide +kernel

noncomputable def row (i : Fin 3) (S : Bag 7) : ℝ := val i (code S)

lemma mono (i : Fin 3) : is_monotone_valuation (row i) := by
  refine ⟨Nat.cast_nonneg _,?_⟩
  intro S T st
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases e : T ⊆ S
    · rw [Subset.antisymm st e]
    obtain ⟨a,ht,hs⟩ := not_subset.mp e
    have sub : S ⊆ T.erase a := by
      intro b hb
      exact mem_erase.mpr ⟨by rintro rfl; exact hs hb,st hb⟩
    apply (ih _ (erase_ssubset ht) sub).trans
    have u := cert i ⟨code T,bound _⟩
    have d := (u.2.1 a ((bit _ _).mpr ht)).trans u.1
    unfold row
    rw [remove ht]
    exact Nat.cast_le.mpr d

lemma safe (i : Fin 3) (S T : Bag 7) :
    Safe (row i) S T ↔ cut i (code T) ≤ val i (code S) := by
  have h := cert i ⟨code T,bound _⟩
  constructor
  · intro ok
    rcases h.2.2 with e|⟨g,hg,e⟩
    · exact e.le.trans (Nat.zero_le _)
    have w := (bit T g).mp hg
    have l := Nat.cast_le (α := ℝ) |>.mp (show (val i (code (T.erase g)) : ℝ) ≤ ↑(val i (code S)) from ok _ w)
    rw [remove w] at l
    exact e.ge.trans l
  · intro ok g hg
    unfold row
    rw [remove hg]
    exact Nat.cast_le.mpr ((h.2.1 g ((bit T g).mpr hg)).trans ok)

def sees (i : Fin 3) (x y z : ℕ) : Bool :=
  decide (cut i y ≤ val i x) && decide (cut i z ≤ val i x)

lemma seat (i : Fin 3) (P Q C : Bag 7) :
    Seat (row i) P Q C ↔ sees i (code P) (code Q) (code C) = true := by
  simp [Seat,safe,sees]


def front (i : Fin 3) (x : ℕ) : Bool :=
  ((if i.val = 1 then 0xfffefefefffefefeffeeeeeeffeeeeee
     else 0xfffffffffeeefeeefeeefeeefcccfccc : ℕ) >>> x) % 2 == 1

def audit (x y z : ℕ) : Bool :=
  (!sees 1 x y z || front 1 x) && (!sees 2 x y z || front 2 x) &&
  !(z == 3 && front 1 x && front 2 y && decide (cut 1 y ≤ val 1 x) && decide (cut 2 x ≤ val 2 y))

lemma tested : sweep audit 7 0 0 0 = true := by decide +kernel
lemma necessary {P Q C : Bag 7} (s : Split P Q C) {i : Fin 3} (ni : i ≠ 0)
    (a : Seat (row i) P Q C) : front i (code P) = true := by
  have w := swept s audit tested
  rw [seat] at a
  simp only [audit,Bool.and_eq_true] at w
  have l := w.1
  fin_cases i
  · exact (ni rfl).elim
  · simpa [show sees 1 (code P) (code Q) (code C) = true from a] using l.1
  · simpa [show sees 2 (code P) (code Q) (code C) = true from a] using l.2

lemma fmask {i : Fin 3} (ni : i ≠ 0) {S : Bag 7}
    (f : is_alpha_eefx_bundle (row i) 3 1 S) : front i (code S) = true := by
  obtain ⟨Y,dis,all,ok⟩ := f
  have s : Split S (Y 0) (Y 1) := by
    intro g
    have hj (i) (h : g ∈ Y i) : g ∉ S := by
      have w := mem_biUnion.mpr ⟨i,mem_univ _,h⟩
      rw [all] at w
      exact (mem_sdiff.mp w).2
    refine ⟨?_,fun t h => hj _ h t,fun t h => hj _ h t,fun u => disjoint_left.mp (dis 0 1 (by decide)) u⟩
    by_cases h : g ∈ S
    · exact Or.inl h
    have w : g ∈ univ.biUnion Y := by rw [all]; simp [h]
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp w
    right
    fin_cases i <;> tauto
  simp only [one_mul] at ok
  exact necessary s ni ⟨ok 0,ok 1⟩


end ReturningGood
open EpistemicTriple ReturningGood
open CutFailure (code unique remove swept)

theorem epistemic_valid_seat_not_downward :
    ∃ a b : Row 7, is_monotone_valuation a ∧ is_monotone_valuation b ∧
      ∃ P Q S : Bag 7, Split P Q S ∧ Seat a P Q S ∧ Seat b Q P S ∧
        ∃ g ∈ S, ¬ ∃ H K, Split H K (S.erase g) ∧
          is_alpha_eefx_bundle a 3 1 H ∧ is_alpha_eefx_bundle b 3 1 K ∧
          Safe a H K ∧ Safe b K H := by
  let P : Bag 7 := {3,4}
  let Q : Bag 7 := {5,6}
  let S : Bag 7 := {0,1,2}
  have p : code P = 24 := unique (by decide) (by decide +kernel)
  have q : code Q = 96 := unique (by decide) (by decide +kernel)
  have r : code S = 7 := unique (by decide) (by decide +kernel)
  refine ⟨row 1,row 2,mono 1,mono 2,P,Q,S,?_,?_,?_,2,by decide,?_⟩
  · unfold Split
    decide +kernel
  · rw [seat,p,q,r]
    decide +kernel
  · rw [seat,p,q,r]
    decide +kernel
  · rintro ⟨H,K,d,h,k,u,v⟩
    have e := swept d audit tested
    have sg : code (S.erase 2) = 3 := by
      rw [remove (show (2 : Fin 7) ∈ S by decide),r]
      decide
    rw [safe] at u v
    simp [audit,sg,fmask (by decide) h,fmask (by decide) k,u,v] at e
