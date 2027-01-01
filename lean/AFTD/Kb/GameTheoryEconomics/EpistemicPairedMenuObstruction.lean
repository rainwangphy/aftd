import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicOneDividerObstruction
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.Tcs.Bit

/-!
# epistemic_paired_menu_obstruction

Topic: fair_division   Node: 93ba669a5f7d

Provenance: original. Related work: OP-4721, IN-3686. Joint epistemic EFX and reverse epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. The paired version of joint_epistemic_of_closed_menu was tested in 97510, 97514, 97520, 97525 and compressed in 97527–28, 97531. Requiring a fixed non-swapping agent within each pair of entries is an extra restriction.

There exists a profile v of three nonnegative monotone real valuations on seven goods satisfying both of the following properties. First there exists a complete allocation satisfying ordinary EFX for v, so each agent weakly prefers her own bundle to any one-good deletion of any rival bundle. Second, for every choice of distinct nonzero indices i and j among the three agents numbered zero through two, and every partition of the seven goods into three indexed bundles P, Q and C, the following implication holds for v. Suppose j values C at least as much as any one-good deletion of P or Q. Suppose i values both P and Q at least as much as any one-good deletion of C, and P and Q are each an EEFX bundle for i at factor one with three agents. For each S equal to P or Q suppose further that the complement of S can be partitioned into U for agent one and V for agent two such that each values their assigned part at least as much as every one-good deletion of S. The two partitions can differ. Then some one-good deletion of C has strictly higher value to agent zero than P.
-/

namespace DoubleOffer
open Finset EpistemicTriple
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

open CutFailure (code remove swept sweep bound bit unique)

def val (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0x22212221222111112221222122211111222122212221111122212221222111112220222022200000222022202220000022202220222000002220222022200000
    else if i.val = 1 then 0x55545554555455525554555455545552555255525552555255525552555255524444444444443331444444444444111133303330333033300000000000000000
    else 0x55555555555544425555555555554442555555555555222255555555555522224443444344434441444144414441444133333333333300000000000000000000 : ℕ) >>> (4*s)) % 16

def cut (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0x22212221222111112221222122211111222122212221111122212221222111102220222022200000222022202220000022202220222000002220200020000000
    else if i.val = 1 then 0x55545554555455525554555455545552555255525552555255525552555252204444444444443331444444414441111033303330333030000000000000000000
    else 0x55555555555544425555555555554442555555555555222255555552555222204443444344434441444144414441411033333330333000000000000000000000 : ℕ) >>> (4*s)) % 16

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
  ((if i.val = 1 then 0xfffffffffffffffffffffff8eeee0000
     else 0xfffffffffffffffffffffeeefff00000 : ℕ) >>> x) % 2 == 1
def back (x : ℕ) : Bool := ((0x11700000117111fffff : ℕ) >>> x) % 2 == 1

def testPair (i j : Fin 3) (x y z : ℕ) : Bool :=
  !(sees j z x y && decide (cut i z ≤ val i x) && decide (cut i z ≤ val i y) &&
    front i x && front i y && back x && back y && decide (cut 0 z ≤ val 0 x))

def audit (x y z : ℕ) : Bool :=
  (!sees 1 x y z || front 1 x) && (!sees 2 x y z || front 2 x) &&
  (!(cut 1 z ≤ val 1 x && cut 2 z ≤ val 2 y) || back z) &&
  testPair 1 2 x y z && testPair 2 1 x y z

lemma tested : sweep audit 7 0 0 0 = true := by decide +kernel
lemma consequences {P Q C : Bag 7} (s : Split P Q C) :
    (∀ i : Fin 3, i ≠ 0 → Seat (row i) P Q C → front i (code P) = true) ∧
    (Safe (row 1) P C → Safe (row 2) Q C → back (code C) = true) ∧
    (∀ i j : Fin 3, i ≠ 0 → j ≠ 0 → i ≠ j →
      testPair i j (code P) (code Q) (code C) = true) := by
  have w := swept s audit tested
  simp only [audit,Bool.and_eq_true] at w
  refine ⟨?_,?_,?_⟩
  · intro i ni a
    rw [seat] at a
    have l := w.1.1.1
    fin_cases i
    · exact (ni rfl).elim
    · simpa [show sees 1 (code P) (code Q) (code C) = true from a] using l.1
    · simpa [show sees 2 (code P) (code Q) (code C) = true from a] using l.2
  · rw [safe,safe]
    intro x y
    simpa [x,y] using w.1.1.2
  · intro i j ni nj ne
    fin_cases i <;> fin_cases j <;> first | exact (ni rfl).elim | exact (nj rfl).elim | exact (ne rfl).elim | exact w.1.2 | exact w.2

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
  exact (consequences s).1 i ni ⟨ok 0,ok 1⟩

lemma bmask {S : Bag 7}
    (h : ∃ U V, Split U V S ∧ Safe (row 1) U S ∧ Safe (row 2) V S) :
    back (code S) = true := by
  obtain ⟨U,V,d,u,v⟩ := h
  exact (consequences d).2.1 u v

lemma actual : Exact (row 0) (row 1) (row 2) := by
  let A : Bag 7 := {0,2}
  let B : Bag 7 := {1,6}
  let C : Bag 7 := {3,4,5}
  have a : code A = 5 := unique (by decide) (by decide +kernel)
  have b : code B = 66 := unique (by decide) (by decide +kernel)
  have c : code C = 56 := unique (by decide) (by decide +kernel)
  refine ⟨A,B,C,?_,?_,?_,?_⟩
  · unfold Split
    decide +kernel
  all_goals rw [seat,a,b,c]; decide +kernel

end DoubleOffer
open EpistemicTriple DoubleOffer
open CutFailure (code)

theorem epistemic_paired_menu_obstruction :
    ∃ v : Fin 3 → Row 7, (∀ i, is_monotone_valuation (v i)) ∧
      Exact (v 0) (v 1) (v 2) ∧
      ∀ i j : Fin 3, i ≠ 0 → j ≠ 0 → i ≠ j →
      ∀ P Q C, Split P Q C → Seat (v j) C P Q →
        Safe (v i) P C → Safe (v i) Q C →
        is_alpha_eefx_bundle (v i) 3 1 P → is_alpha_eefx_bundle (v i) 3 1 Q →
        (∃ U V, Split U V P ∧ Safe (v 1) U P ∧ Safe (v 2) V P) →
        (∃ U V, Split U V Q ∧ Safe (v 1) U Q ∧ Safe (v 2) V Q) →
        ¬ Safe (v 0) P C := by
  refine ⟨row,mono,actual,?_⟩
  intro i j ni nj ne P Q C s t p q u v a b h
  have w := (consequences s).2.2 i j ni nj ne
  rw [seat] at t
  rw [safe] at p q h
  simp [testPair,t,p,q,fmask ni u,fmask ni v,bmask a,bmask b,h] at w
