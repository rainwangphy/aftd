import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicOneDividerObstruction
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.Tcs.Bit

/-!
# epistemic_actual_maximum_obstruction

Topic: fair_division   Node: 35c660a86bde

Provenance: original. Related work: OP-4721, IN-3774. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. The residual split cannot always be chosen to repair the exchange failure at a maximal exterior. Experiments 100128, 100138 and 100142.

There are two monotone valuations b,c of eight goods and bundles X,U with the following properties. An exterior is a bundle Y in a partition Y,B,C of all goods where b accepts B and c accepts C. X is an exterior. For every such partition with X contained in Y, we have Y equal to X and some good g of B with B minus g equal to U. No exterior contains U. Covering another bundle means weakly preferring the held bundle to every one-good deletion of that bundle. Accepting means covering both other bundles in the partition.
-/

namespace MaxActual
open Finset EpistemicTriple
open CutFailure (code remove swept sweep bound bit unique)
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

def val (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0x8888888888888888888887878887878688878785888783828887855588838110888881808887818088888180888481808887818088878180888781108883711088888888888783838888878788848180888783828887838288878110887381108888818088878180888881808883817088878180888781808885811088114110
    else if i.val = 1 then 0x7777777777777777777777707777777077777777777777727777777077777770777777707777777077777770777477707777777070707070777771707070707077777777777777727777777077777770777777727777777277777770777777707777777077777770777777107773761077777770707070707775711070704010
    else 0x7777777777777777777777707777777077777777777777727777777077777770777777707777777077777770777477707777777070707070777771707070707077777777777777727777777077777770777777727777777277777770777777707777777077777770777777107773761077777770707070707775711070704010 : ℕ) >>> (4*s)) % 16

def cut (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0x8888888888888886888887878886868088878585888783828887855088838110888881808887818088888180888381708887818088878180888581108831411088888887888783828888878088838170888783828887828088858110883141108888818088878180888581708871711088878180888181108851411081101000
    else if i.val = 1 then 0x7777777777777772777777707777777077777772777777727777777077777770777777707777777077777770777376707777777070707070777571707070701077777772777777727777777077777770777777727777777077777770777070107777777077737670777576107670601077757170707070107570401070101000
    else 0x7777777777777772777777707777777077777772777777727777777077777770777777707777777077777770777376707777777070707070777571707070701077777772777777727777777077777770777777727777777077777770777070107777777077737670777576107670601077757170707070107570401070101000 : ℕ) >>> (4*s)) % 16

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
  !(sees 0 y x z && sees 1 z x y) ||
    (!(x.testBit 0 && x.testBit 1) || (x == 3 && (y == 216 || y == 240))) &&
    !(x.testBit 4 && x.testBit 6 && x.testBit 7)

lemma checked : sweep audit 8 0 0 0 = true := by decide +kernel

def R : Bag 8 := {0,1}
def T : Bag 8 := {4,6,7}

lemma facts {X B C : Bag 8} (s : Split X B C) (u : Seat (row 0) B X C)
    (v : Seat (row 1) C X B) :
    (R ⊆ X → X = R ∧ (code B = 216 ∨ code B = 240)) ∧ ¬ T ⊆ X := by
  have h := swept s audit checked
  have x := (seat 0 _ _ _).mp u
  have y := (seat 1 _ _ _).mp v
  unfold audit at h
  rw [x,y] at h
  simp at h
  constructor
  · intro r
    have h0 : (code X).testBit 0 = true := (CutFailure.bit X 0).mpr (r (by decide))
    have h1 : (code X).testBit 1 = true := (CutFailure.bit X 1).mpr (r (by decide))
    simp at h0
    have ht : code X = 3 ∧ (code B = 216 ∨ code B = 240) := by grind
    refine ⟨?_,ht.2⟩
    have e : code R = 3 := unique (by decide) (by decide +kernel)
    ext g
    rw [← CutFailure.bit,← CutFailure.bit,ht.1,e]
  intro t
  have h4 : (code X).testBit 4 = true := (CutFailure.bit X 4).mpr (t (by decide))
  have h6 : (code X).testBit 6 = true := (CutFailure.bit X 6).mpr (t (by decide))
  have h7 : (code X).testBit 7 = true := (CutFailure.bit X 7).mpr (t (by decide))
  grind

lemma start : ∃ B C, Split R B C ∧ Seat (row 0) B R C ∧ Seat (row 1) C R B := by
  let B : Bag 8 := {3,4,6,7}
  let C : Bag 8 := {2,5}
  have h : code R = 3 := unique (by decide) (by decide +kernel)
  have k : code B = 216 := unique (by decide) (by decide +kernel)
  have q : code C = 36 := unique (by decide) (by decide +kernel)
  refine ⟨B,C,?_,?_,?_⟩
  · unfold Split
    decide +kernel
  all_goals rw [seat,h,k,q]; decide +kernel

lemma misses {B : Bag 8} (h : code B = 216 ∨ code B = 240) :
    ∃ g ∈ B, B.erase g = T := by
  have f (g : Fin 8) (hg : (code B).testBit g.val = true)
      (eq : code B ^^^ 2^g.val = 208) : ∃ g ∈ B, B.erase g = T := by
    have v := (CutFailure.bit B g).mp hg
    have e : code T = 208 := unique (by decide) (by decide +kernel)
    refine ⟨g,v,?_⟩
    ext k
    rw [← CutFailure.bit,← CutFailure.bit,remove v,eq,e]
  rcases h with h|h
  · apply f 3 <;> rw [h] <;> decide
  · apply f 5 <;> rw [h] <;> decide

end MaxActual
open EpistemicTriple MaxActual

theorem epistemic_actual_maximum_obstruction :
    ∃ (b c : Row 8) (X U : Bag 8), is_monotone_valuation b ∧ is_monotone_valuation c ∧
      (∃ B C, Split X B C ∧ Seat b B X C ∧ Seat c C X B) ∧
      ∀ Y B C, Split Y B C → Seat b B Y C → Seat c C Y B →
        (X ⊆ Y → Y = X ∧ ∃ g ∈ B, B.erase g = U) ∧ ¬ U ⊆ Y := by
  refine ⟨row 0,row 1,R,T,mono 0,mono 1,start,?_⟩
  intro Y B C d b c
  obtain ⟨p,q⟩ := facts d b c
  exact ⟨fun h => ⟨(p h).1,misses (p h).2⟩,q⟩
