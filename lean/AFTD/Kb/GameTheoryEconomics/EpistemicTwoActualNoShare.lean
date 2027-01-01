import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicOneDividerObstruction
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.Tcs.Bit

/-!
# epistemic_two_actual_no_share

Topic: fair_division   Node: 6e9714851cb1

Provenance: original. Related work: OP-4721, IN-3686. Joint epistemic EFX and reverse epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. Obstruction to applying epistemic_hitting_forward with actual EFX for the two known observers in place of forward certificates. Experiments 97679, 97684 and 97687.

There exist three nonnegative monotone valuations on eight goods, all giving zero to the empty set. Agent zero has only values zero and one and can partition all goods into three bundles worth one each. An ordinary EFX allocation exists. In every complete allocation in which agents one and two both satisfy ordinary EFX against both of their rivals, agent zero receives value zero.
-/

namespace ActualGap
open Finset EpistemicTriple
set_option maxHeartbeats 3500000
set_option maxRecDepth 4000

open CutFailure (code remove swept sweep bound bit unique)

def val (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0x1111111111111111111111111111111111111111100000001000000010000000111111111000000010000000100000001111111110000000100000001000000011111111100000001000000010000000111111111000000010000000100000001111111110000000100000001000000011111111100000001000000010000000
    else if i.val = 1 then 0x7777776277627762777777627762776277776661666166617777606064606060777777517731773177777750773077307777665166316631777750504430303077777752772277227777775277227722777766516611661177775050440000007777775177117711777777507700770077776651661166117777505044000000
    else 0x8888888888888888878677628786776288888888888888887740774077007700888888888888888887807740878077007777777777777777774077407700770088888888888888888686666286866262888888888888888866406640330000008888888888888888868066408380000066556641555511116640664033000000 : ℕ) >>> (4*s)) % 16

def cut (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0x1111111111111111111111111111111011111111100000001000000010000000111111111000000010000000100000001111111110000000100000001000000011111111100000001000000010000000111111111000000010000000100000001111111110000000100000001000000011111110100000001000000000000000
    else if i.val = 1 then 0x7777776277627762777777627762776277776661666166617777606064606030777777517731773177777750773077307777665166316631777750504430300077777752772277227777775277227720777766516611661177775050440000007777775177117711777777507700700077776651661161107770500040000000
    else 0x8888888888888888878677628786776288888888888888887740774077007700888888888888888887807740878077007777777777777771774077407700700088888888888888888686666286826220888888888888888166406640330000008888888888888881868066408300000066556641555111106640600030000000 : ℕ) >>> (4*s)) % 16

lemma cert : ∀ i : Fin 3, ∀ s : Fin 256,
    (cut i s ≤ val i s) ∧
    (∀ g : Fin 8, s.val.testBit g.val = true →
      val i (s.val ^^^ 2^g.val) ≤ cut i s) ∧
    (cut i s = 0 ∨ ∃ g : Fin 8, s.val.testBit g.val = true ∧
      val i (s.val ^^^ 2^g.val) = cut i s) := by decide +kernel

noncomputable def row (i : Fin 3) (S : Bag 8) : ℝ := val i (code S)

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

lemma safe (i : Fin 3) (S T : Bag 8) :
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

lemma seat (i : Fin 3) (P Q C : Bag 8) :
    Seat (row i) P Q C ↔ sees i (code P) (code Q) (code C) = true := by
  simp [Seat,safe,sees]



def audit (x y z : ℕ) : Bool :=
  (val 0 x == 0) || !sees 1 y x z || !sees 2 z x y
lemma tested : sweep audit 8 0 0 0 = true := by decide +kernel
lemma binary : ∀ s : Fin 256, val 0 s = 0 ∨ val 0 s = 1 := by decide +kernel
lemma actual : Exact (row 0) (row 1) (row 2) := by
  let A : Bag 8 := ∅
  let B : Bag 8 := {1,2,3,6,7}
  let C : Bag 8 := {0,4,5}
  have a : code A = 0 := unique (by decide) (by decide +kernel)
  have b : code B = 206 := unique (by decide) (by decide +kernel)
  have c : code C = 49 := unique (by decide) (by decide +kernel)
  refine ⟨A,B,C,?_,?_,?_,?_⟩
  · unfold Split
    decide +kernel
  all_goals rw [seat,a,b,c]; decide +kernel

end ActualGap
open EpistemicTriple ActualGap
open CutFailure (code unique swept bound)

theorem epistemic_two_actual_no_share :
    ∃ v : Fin 3 → Row 8, (∀ i, is_monotone_valuation (v i) ∧ v i ∅ = 0) ∧
      (∀ S, v 0 S = 0 ∨ v 0 S = 1) ∧ Exact (v 0) (v 1) (v 2) ∧
      (∃ P Q C, Split P Q C ∧ v 0 P = 1 ∧ v 0 Q = 1 ∧ v 0 C = 1) ∧
      ∀ A B C, Split A B C → Seat (v 1) B A C → Seat (v 2) C A B → v 0 A = 0 := by
  refine ⟨row,?_,?_,actual,?_,?_⟩
  · intro i
    refine ⟨mono i,?_⟩
    have h : code (∅ : Bag 8) = 0 := unique (by decide) (by decide +kernel)
    unfold row
    rw [h]
    have z : ∀ i : Fin 3, val i 0 = 0 := by decide +kernel
    rw [z, Nat.cast_zero]
  · intro S
    unfold row
    rcases binary ⟨code S,bound _⟩ with q|q
    · left
      exact_mod_cast (show val 0 (code S) = 0 from q)
    · right
      exact_mod_cast (show val 0 (code S) = 1 from q)
  · let P : Bag 8 := {0,1,2}
    let Q : Bag 8 := {3,4}
    let C : Bag 8 := {5,6,7}
    have a : code P = 7 := unique (by decide) (by decide +kernel)
    have b : code Q = 24 := unique (by decide) (by decide +kernel)
    have c : code C = 224 := unique (by decide) (by decide +kernel)
    refine ⟨P,Q,C,?_,?_⟩
    · unfold Split
      decide +kernel
    have h : val 0 7 = 1 ∧ val 0 24 = 1 ∧ val 0 224 = 1 := by decide +kernel
    simp [row,a,b,c,h.1,h.2.1,h.2.2]
  · intro A B C s y z
    have w := swept s audit tested
    rw [seat] at y z
    have eq : val 0 (code A) = 0 := by simpa [audit,y,z] using w
    simp [row,eq]
