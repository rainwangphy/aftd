import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicOneDividerObstruction
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Bit

/-!
# epistemic_balanced_pair_obstruction

Topic: fair_division   Node: be0b96a198b6

Provenance: original. Related work: OP-4721, IN-3774. Simultaneous EEFX and REEFX, arXiv:2612.44756 Section 5. Obstruction to removing the third valuation via a balanced pair and EpistemicTriple.block without the ordinary failure hypothesis. Experiments 99836, 99861, 99863.

There are two nonnegative monotone real valuations a,b of six goods for which there is no partition Q,H,K of the goods such that a accepts Q, b accepts both K and H, a on H covers K, H admits a forward EEFX certificate for a with three agents at factor one, and a second partition Q,P,C exists with a on P and b on C both covering Q. Covering a bundle means weakly preferring the held bundle to every one-good deletion of that bundle. Accepting means covering both other bundles of the partition.
-/

namespace BalancedOutside
open Finset EpistemicTriple
open CutFailure (code remove swept sweep bound bit unique)
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

def val (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0x5555555555555554555555545555555355555050535230005550504032201000
    else if i.val = 1 then 0x5555555555555555555555555551515155555252555552225553511151114110
    else 0x5555555555555554555555545555555355555050535230005550504032201000 : ℕ) >>> (4*s)) % 16

def cut (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0x5555555455555553555555535553533055525040522010005240400020000000
    else if i.val = 1 then 0x5555555555555552555555515151511055555222555242205331411041101000
    else 0x5555555455555553555555535553533055525040522010005240400020000000 : ℕ) >>> (4*s)) % 16

lemma cert : ∀ i : Fin 3, ∀ s : Fin 64,
    (cut i s ≤ val i s) ∧
    (∀ g : Fin 6, s.val.testBit g.val = true →
      val i (s.val ^^^ 2^g.val) ≤ cut i s) ∧
    (cut i s = 0 ∨ ∃ g : Fin 6, s.val.testBit g.val = true ∧
      val i (s.val ^^^ 2^g.val) = cut i s) := by decide +kernel

noncomputable def row (i : Fin 3) (S : Bag 6) : ℝ := val i (code S)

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

lemma safe (i : Fin 3) (S T : Bag 6) :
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

lemma seat (i : Fin 3) (P Q C : Bag 6) :
    Seat (row i) P Q C ↔ sees i (code P) (code Q) (code C) = true := by
  simp [Seat,safe,sees]

def eligible (s : ℕ) : Bool := Nat.testBit 0xfffffffffee8eaa0 s
def paid (s : ℕ) : Bool := Nat.testBit 0x1170517177f s

def audit (x y z : ℕ) : Bool :=
  (!sees 0 x y z || eligible x) &&
  (!(cut 0 z ≤ val 0 x && cut 1 z ≤ val 1 y) || paid z) &&
  !(eligible x && paid z && sees 1 x y z &&
    cut 0 y ≤ val 0 x && sees 1 y x z && sees 2 z x y)

lemma full : sweep audit 6 0 0 0 = true := by decide +kernel

lemma facts {H K Q : Bag 6} (s : Split H K Q) :
    (Seat (row 0) H K Q → eligible (code H) = true) ∧
    (Safe (row 0) H Q → Safe (row 1) K Q → paid (code Q) = true) ∧
    (eligible (code H) = true → paid (code Q) = true →
      Seat (row 1) H K Q →
      Safe (row 0) H K → Seat (row 1) K H Q → Seat (row 2) Q H K → False) := by
  have h := swept s audit full
  simp only [seat,safe]
  simp [audit] at h
  grind

lemma forward {S : Bag 6} (f : is_alpha_eefx_bundle (row 0) 3 1 S) :
    eligible (code S) = true := by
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
  exact (facts s).1 ⟨ok 0,ok 1⟩

lemma copy : row 0 = row 2 := by funext s; rfl

end BalancedOutside

open EpistemicTriple BalancedOutside

theorem epistemic_balanced_pair_obstruction :
    ∃ a b : Row 6, is_monotone_valuation a ∧ is_monotone_valuation b ∧
      ¬ ∃ Q H K P C, Split Q H K ∧ Seat a Q H K ∧ Seat b K Q H ∧ Seat b H K Q ∧
        Safe a H K ∧ is_alpha_eefx_bundle a 3 1 H ∧
        Split Q P C ∧ Safe a P Q ∧ Safe b C Q := by
  refine ⟨row 0,row 1,mono 0,mono 1,?_⟩
  rintro ⟨Q,H,K,P,C,d,q,k,e,h,u,s,p,w⟩
  rw [BalancedOutside.copy] at q
  exact (facts d.swap.last).2.2 (forward u) ((facts s.swap.last).2.1 p w) e h k.flip q
