import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicOneDividerObstruction
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Bit

/-!
# epistemic_balanced_payment_obstruction

Topic: fair_division   Node: 934b11a54fc7

Provenance: original. Related work: OP-4721, IN-3774. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Test for replacing the payment row independently while retaining a balanced split for b. Experiments 99924 and 99926.

There exist four monotone valuations a,b,c,p of eight goods, p binary with values zero or one, with no ordinary EFX partition for a,b,c. There is no partition Q,H,K with c accepting Q, b accepting both H and K, a on H covering K, H having a three-agent EEFX certificate for a at factor one, and a second partition Q,P,C with p on P and b on C covering Q. Covering another bundle means weakly preferring the held bundle to every one-good deletion of that bundle. Accepting means covering both other bundles in the partition.
-/

namespace IndependentReverse
open Finset EpistemicTriple
open CutFailure (code remove swept sweep bound bit unique)
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

def val (i : Fin 4) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0xaaaaaaaaaaaaaaa9aaaaaaaaaaaaaaa9aaaaaaaaaaaaaaa9aaaaaaaaaaaa7774aaaaaaaaaaaaaaa7aaaaaaaaaaaaaaa2aaaaaaaaaaaaaaa2aaaaaaa9aaa97661aaaaaaa8aaa8aaa0aaa9aaa7aaa7aaa0aaa9aaa7aaa7aaa0a8877777777711109887988598859880988598859885888098859885988588805000300030000000
    else if i.val = 1 then 0x9999999999999999999999999999999999999999999999999995999599959661999999999999999999999999999999989999999999999998999599949994555099999997999799969996999699967666999699969996766699909990999021109999999499949333999497729772100099949772977210009770777077701000
    else if i.val = 2 then 0x7777777777777776777777777777777677777777777777767777777677767771777777767776777677777776777677737777777677767773777777737773766177777777777774407777777777776440777777777777644076615440544044407777777577757220777575557555222077757555755522207221000000000000
    else 0x1111111111111111111111111111111011111111111111101111111011101110111111111111111111111111111110001111111111111000111111101110100011111111111111101111111111111000111111111111100010001000100010001111111111111110111111111111100011111111111110001000000000000000 : ℕ) >>> (4*s)) % 16

def cut (i : Fin 4) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0xaaaaaaaaaaaaaaa9aaaaaaaaaaaaaaa4aaaaaaaaaaaaaaa4aaaaaaa9aaa97661aaaaaaaaaaaaaaa2aaaaaaa9aaa9a881aaaaaaa9aaa9a881aaa9a991a9916110aaa9aaa7aaa7aaa0aaa7aaa7aaa7a880aaa7aaa7aaa7a88087777770777010009885988598858880988588808880800098858880888080003000000000000000
    else if i.val = 1 then 0x9999999999999999999999999999999899999999999999989995999499946550999999999999999899999998999898809999999899989880999497709770500099999996999696669996999699966660999699969996666099909770977010009994977397733330977277707770100097727770777010007770700070000000
    else if i.val = 2 then 0x7777777777777776777777777777777377777777777777737777777377737661777777767776777377777775777576617777777577757661777376617661611077777777777774407777777577754440777777757775444074414440444040007775755575552220755555505550200075555550555020002110000000000000
    else 0x1111111111111111111111111111111011111111111111101111111011101000111111111111111011111111111110001111111111111000111010001000000011111111111111101111111111111000111111111111100010001000100000001111111111111000111111101110000011111110111000000000000000000000 : ℕ) >>> (4*s)) % 16

lemma cert : ∀ i : Fin 4, ∀ s : Fin 256,
    (cut i s ≤ val i s) ∧
    (∀ g : Fin 8, s.val.testBit g.val = true →
      val i (s.val ^^^ 2^g.val) ≤ cut i s) ∧
    (cut i s = 0 ∨ ∃ g : Fin 8, s.val.testBit g.val = true ∧
      val i (s.val ^^^ 2^g.val) = cut i s) := by decide +kernel

noncomputable def row (i : Fin 4) (S : Bag 8) : ℝ := val i (code S)

lemma mono (i : Fin 4) : is_monotone_valuation (row i) := by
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

lemma safe (i : Fin 4) (S T : Bag 8) :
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

def sees (i : Fin 4) (x y z : ℕ) : Bool :=
  decide (cut i y ≤ val i x) && decide (cut i z ≤ val i x)

lemma seat (i : Fin 4) (P Q C : Bag 8) :
    Seat (row i) P Q C ↔ sees i (code P) (code Q) (code C) = true := by
  simp [Seat,safe,sees]

def eligible (s : ℕ) : Bool := Nat.testBit 0xfffffffffffffffffffffffefffefffefffefffefffefff0fffefffefffe8880 s
def paid (s : ℕ) : Bool := Nat.testBit 0x100010117000100070007177f000100070007777f0117111f111fffff s

def audit (x y z : ℕ) : Bool :=
  (!sees 0 x y z || eligible x) &&
  (!(cut 3 z ≤ val 3 x && cut 1 z ≤ val 1 y) || paid z) &&
  !(sees 0 x y z && sees 1 y x z && sees 2 z x y) &&
  !(eligible x && paid z && sees 1 x y z &&
    cut 0 y ≤ val 0 x && sees 1 y x z && sees 2 z x y)

lemma full : sweep audit 8 0 0 0 = true := by decide +kernel

lemma facts {H K Q : Bag 8} (s : Split H K Q) :
    (Seat (row 0) H K Q → eligible (code H) = true) ∧
    (Safe (row 3) H Q → Safe (row 1) K Q → paid (code Q) = true) ∧
    ¬ (Seat (row 0) H K Q ∧ Seat (row 1) K H Q ∧ Seat (row 2) Q H K) ∧
    (eligible (code H) = true → paid (code Q) = true →
      Seat (row 1) H K Q →
      Safe (row 0) H K → Seat (row 1) K H Q → Seat (row 2) Q H K → False) := by
  have h := swept s audit full
  simp only [seat,safe]
  simp [audit] at h
  grind

lemma forward {S : Bag 8} (f : is_alpha_eefx_bundle (row 0) 3 1 S) :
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

end IndependentReverse

open EpistemicTriple IndependentReverse

theorem epistemic_balanced_payment_obstruction :
    ∃ a b c p : Row 8, is_monotone_valuation a ∧ is_monotone_valuation b ∧
      is_monotone_valuation c ∧ is_monotone_valuation p ∧ (∀ S, p S = 0 ∨ p S = 1) ∧
      ¬ Exact a b c ∧
      ¬ ∃ Q H K P C, Split Q H K ∧ Seat c Q H K ∧ Seat b K Q H ∧ Seat b H K Q ∧
        Safe a H K ∧ is_alpha_eefx_bundle a 3 1 H ∧
        Split Q P C ∧ Safe p P Q ∧ Safe b C Q := by
  refine ⟨row 0,row 1,row 2,row 3,mono 0,mono 1,mono 2,mono 3,?_,?_,?_⟩
  · have e : ∀ i : Fin 256, val 3 i = 0 ∨ val 3 i = 1 := by decide +kernel
    intro S
    have d : val 3 (CutFailure.code S) = 0 ∨ val 3 (CutFailure.code S) = 1 :=
      e ⟨CutFailure.code S,CutFailure.bound S⟩
    rcases d with h|h
    · left
      unfold row
      rw [h,Nat.cast_zero]
    · right
      unfold row
      rw [h,Nat.cast_one]
  · rintro ⟨H,K,Q,d,h,k,q⟩
    exact (facts d).2.2.1 ⟨h,k,q⟩
  rintro ⟨Q,H,K,P,C,d,q,k,other,h,u,s,p,w⟩
  exact (facts d.swap.last).2.2.2 (forward u) ((facts s.swap.last).2.1 p w)
    other h k.flip q
