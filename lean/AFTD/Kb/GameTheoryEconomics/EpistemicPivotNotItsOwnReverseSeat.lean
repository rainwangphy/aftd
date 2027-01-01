import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicOneDividerObstruction
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Bit

/-!
# epistemic_pivot_not_its_own_reverse_seat

Topic: fair_division   Node: 753c21b03ad4

Provenance: original. Related work: OP-4721, IN-3686. Joint epistemic EFX and reverse epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. Experiments 97459, 97464, 97468 and 97470. The extra good in a cyclic critical conflict defeats both the single-divider repair and the attempt to give the high pivot to its original optimizer. This is a local obstruction only.

There exist three monotone real valuations a,b,c on subsets of nine goods with no ordinary EFX allocation (not Exact a b c). Here a row accepts a part of a partition when the value of that part is at least the value of each of the other two parts after any single deletion. There is a partition P,Q,C into three labeled parts with the following properties. Both Seat a P Q C and Seat a Q P C hold, so a accepts both P and Q. For each of b and c there is one good in C whose removal leaves a part strictly more valuable to that row than both P and Q. Agent a strictly prefers Q to P. For every partition X,Y,Z, the minimum of a(X) and a(Y) is at most a(P). For every ordered split H,K of the complement of Q, a(H) is at most a(P). Some ordered split H,K of that complement gives b two acceptable parts H and K in H,K,Q. For every ordered split U,V of that complement, it is impossible for b on U and c on V each to cover the value to that observer of every deletion from Q. Finally, for every ordered split H,K of that complement with b accepting H and K in H,K,Q, H fails the forward three-agent EEFX test for a at factor one.
-/

namespace PrivatePivot
open Finset EpistemicTriple
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

open CutFailure (code remove swept sweep bound bit unique)

def val (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0xeeeeeeeeeeeeddd9eeeeeeeeeeeeddd9eeeeeeeeeeeeddd9ddd9ddd9ddd9ddd9dddcdddcdddcddd9dddcdddcdddcddd9dddcdddcdddcddd9ddd9ddd9ddd9ddd9eeeeeeeeeeeebbb9eeeeeeeeeeeebbb9eeeeeeeeeeeebbb9bbb9bbb9bbb9bbb9cccccccccccc2220cccccccccccc0000cccccccccccc00006666666666660000eeeeeeeeeeeeddd7eeeeeeeeeeeeddd7eeeeeeeeeeeeddd7ddd3ddd3ddd3ddd3dddaddd8ddd8ddd7dddaddd8ddd8ddd7dddaddd8ddd8ddd7ddd1ddd1ddd1ddd1eeeeeeeeeeeebbb5eeeeeeeeeeeebbb5eeeeeeeeeeeebbb5bbb0bbb0bbb0bbb0aaaaaaa8aaa80000aaaa888888880000aaaa8888888800004440444044400000
    else if i.val = 1 then 0xeeedeeedeeedeee9eeedeeedeeedeee9eeedeeedeeedeee9dddddddddddd9999ddddddddddddccc9ddddddddddddccc9ddddddddddddccc9dddddddddddd9999eeebeeebeeebeee9eeebeeebeeebeee9eeebeeebeeebeee9bbbbbbbbbbbb9999ccc6ccc6ccc6ccc6ccc6ccc6ccc6ccc6ccc6ccc6ccc6ccc62000200020000000eeedeeedeeedeee3eeedeeedeeedeee3eeedeeedeeedeee3dddddddddddd7773ddddddddddddaaa1dddddddddddd8881dddddddddddd8881dddddddddddd7771eeebeeebeeebeee0eeebeeebeeebeee0eeebeeebeeebeee0bbbbbbbbbbbb5550aaa4aaa4aaa4aaa0a884a884a8848880a884a884a88488800000000000000000
    else 0xeeedeeedeeedddddeeedeeedeeedddddeeedeeedeeedddddeee9eee9eee99999ddddddddddddddddddddddddddddddddddddddddddddddddccc9ccc9ccc99999eeebeeebeeebbbbbeeebeeebeeebbbbbeeebeeebeeebbbbbeee9eee9eee99999ccc2ccc0ccc06660ccc2ccc0ccc06660ccc2ccc0ccc06660ccc0ccc0ccc06660eeedeeedeeedddddeeedeeedeeedddddeeedeeedeeedddddeee7eee7eee73333dddddddddddddddddddddddddddddddddddddddddddddddda887a887a8871111eeebeeebeeebbbbbeeebeeebeeebbbbbeeebeeebeeebbbbbeee5eee5eee50000aaa0a880a8804440aaa0a880a8804440aaa0a880a8804440a880a880a8800000 : ℕ) >>> (4*s)) % 16

def cut (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0xeeeeeeeeeeeeddd9eeeeeeeeeeeeddd9eeeeeeeeeeeeddd9ddd9ddd9ddd9ddd9dddcdddcdddcddd9dddcdddcdddcddd9dddcdddcdddcddd9ddd9ddd9ddd9ddd1eeeeeeeeeeeebbb9eeeeeeeeeeeebbb9eeeeeeeeeeeebbb9bbb9bbb9bbb9bbb0cccccccccccc2000ccccccc8ccc80000ccccccc8ccc800006666666066600000eeeeeeeeeeeeddd7eeeeeeeeeeeeddd7eeeeeeeeeeeeddd7ddd3ddd3ddd3ddd1dddaddd8ddd8ddd7dddaddd8ddd8ddd1dddaddd8ddd8ddd1ddd1ddd1ddd1d110eeeeeeeeeeeebbb5eeeeeee8eee8bbb0eeeeeee8eee8bbb0bbb0bbb0bbb0b000aaaaa888a8880000aaa8888088800000aaa88880888000004440400040000000
    else if i.val = 1 then 0xeeedeeedeeedeee9eeedeeedeeedeee9eeedeeedeeedeee9dddddddddddd9999ddddddddddddccc9ddddddddddddccc9ddddddddddddccc9dddddddddddd9991eeebeeebeeebeee9eeebeeebeeebeee9eeebeeebeeebeee9bbbbbbbbbbbb9990ccc6ccc6ccc6ccc6ccc6ccc6ccc6c880ccc6ccc6ccc6c8802000000000000000eeedeeedeeedeee3eeedeeedeeedeee3eeedeeedeeedeee3dddddddddddd7771ddddddddddddaaa1dddddddddddd8881dddddddddddd8881ddddddd1ddd17110eeebeeebeeebeee0eeebeeebeeebe880eeebeeebeeebe880bbbbbbb0bbb05000aaa4aaa4aaa4a880a884888088808000a8848880888080000000000000000000
    else 0xeeedeeedeeedddddeeedeeedeeedddddeeedeeedeeedddddeee9eee9eee99999ddddddddddddddddddddddddddddddddddddddddddddddddccc9ccc9ccc99991eeebeeebeeebbbbbeeebeeebeeebbbbbeeebeeebeeebbbbbeee9eee9eee99990ccc2ccc0ccc06660ccc0ccc0ccc06660ccc0ccc0ccc06660ccc0c880c8806000eeedeeedeeedddddeeedeeedeeedddddeeedeeedeeedddddeee7eee7eee73331ddddddddddddddddddddddddddddddd1ddddddddddddddd1a887a881a8811110eeebeeebeeebbbbbeeebeeebeeebbbb0eeebeeebeeebbbb0eee5e880e8800000aaa0a880a8804440a880a880a8804000a880a880a8804000a880800080000000 : ℕ) >>> (4*s)) % 16

lemma cert : ∀ i : Fin 3, ∀ s : Fin 512,
    (cut i s ≤ val i s) ∧
    (∀ g : Fin 9, s.val.testBit g.val = true →
      val i (s.val ^^^ 2^g.val) ≤ cut i s) ∧
    (cut i s = 0 ∨ ∃ g : Fin 9, s.val.testBit g.val = true ∧
      val i (s.val ^^^ 2^g.val) = cut i s) := by decide +kernel

noncomputable def row (i : Fin 3) (S : Bag 9) : ℝ := val i (code S)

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

lemma safe (i : Fin 3) (S T : Bag 9) :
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

lemma seat (i : Fin 3) (P Q C : Bag 9) :
    Seat (row i) P Q C ↔ sees i (code P) (code Q) (code C) = true := by
  simp [Seat,safe,sees]

def audit (p q c : ℕ) : Bool :=
  !(sees 0 p q c && sees 1 q p c && sees 2 c p q) &&
  !(val 0 p > 13 && val 0 q > 13) &&
  !(c == 84 && val 0 p > 13) &&
  (!(c == 84 && sees 1 p q c && sees 1 q p c) || p == 136 || p == 291) &&
  !(c == 84 && cut 1 c ≤ val 1 p && cut 2 c ≤ val 2 q) &&
  !((p == 136 || p == 291) && sees 0 p q c)

lemma first : sweep audit 8 256 0 0 = true := by decide +kernel
lemma second : sweep audit 8 0 256 0 = true := by decide +kernel
lemma third : sweep audit 8 0 0 256 = true := by decide +kernel
lemma full : sweep audit 9 0 0 0 = true := by
  rw [sweep,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨first,second⟩,third⟩

lemma facts {P Q C : Bag 9} (s : Split P Q C) :
    ¬ (Seat (row 0) P Q C ∧ Seat (row 1) Q P C ∧ Seat (row 2) C P Q) ∧
    ¬ (13 < val 0 (code P) ∧ 13 < val 0 (code Q)) ∧
    (code C = 84 → val 0 (code P) ≤ 13) ∧
    (code C = 84 → Seat (row 1) P Q C → Seat (row 1) Q P C →
      code P = 136 ∨ code P = 291) ∧
    (code C = 84 → ¬ (Safe (row 1) P C ∧ Safe (row 2) Q C)) ∧
    (code P = 136 ∨ code P = 291 → ¬ Seat (row 0) P Q C) := by
  have h := swept s audit full
  simp only [seat,safe]
  simp [audit] at h
  grind

lemma bad {S : Bag 9} (e : code S = 136 ∨ code S = 291) :
    ¬ is_alpha_eefx_bundle (row 0) 3 1 S := by
  rintro ⟨Y,dis,all,ok⟩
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
  exact (facts s).2.2.2.2.2 e ⟨ok 0,ok 1⟩

def P : Bag 9 := {0,7}
def Q : Bag 9 := {2,4,6}
def C : Bag 9 := {1,3,5,8}
def H : Bag 9 := {3,7}
def K : Bag 9 := {0,1,5,8}
lemma codes : code P = 129 ∧ code Q = 84 ∧ code C = 298 ∧ code H = 136 ∧ code K = 291 := by
  refine ⟨unique ?_ ?_,unique ?_ ?_,unique ?_ ?_,unique ?_ ?_,unique ?_ ?_⟩ <;> decide +kernel

end PrivatePivot
open EpistemicTriple PrivatePivot
open CutFailure (code remove)

theorem epistemic_pivot_not_its_own_reverse_seat :
    ∃ a b c : Row 9, is_monotone_valuation a ∧ is_monotone_valuation b ∧
      is_monotone_valuation c ∧ ¬ Exact a b c ∧
      ∃ P Q C, Split P Q C ∧ Seat a P Q C ∧ Seat a Q P C ∧
        Dominates b C P Q ∧ Dominates c C P Q ∧ a P < a Q ∧
        (∀ X Y Z, Split X Y Z → min (a X) (a Y) ≤ a P) ∧
        (∀ H K, Split H K Q → a H ≤ a P) ∧
        (∃ H K, Split H K Q ∧ Seat b H K Q ∧ Seat b K H Q) ∧
        (∀ U V, Split U V Q → ¬ (Safe b U Q ∧ Safe c V Q)) ∧
        ∀ H K, Split H K Q → Seat b H K Q → Seat b K H Q →
          ¬ is_alpha_eefx_bundle a 3 1 H := by
  obtain ⟨p,q,r,h,k⟩ := codes
  have price : val 0 (code P) = 13 := by rw [p]; decide +kernel
  refine ⟨row 0,row 1,row 2,mono _,mono _,mono _,?_,P,Q,C,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨X,Y,Z,s,u⟩
    exact (facts s).1 u
  · unfold Split
    decide +kernel
  · rw [seat,p,q,r]
    decide +kernel
  · rw [seat,p,q,r]
    decide +kernel
  · refine ⟨3,by decide,?_⟩
    unfold row
    rw [remove (show (3 : Fin 9) ∈ C by decide),p,q,r]
    simp only [Nat.cast_lt]
    decide +kernel
  · refine ⟨5,by decide,?_⟩
    unfold row
    rw [remove (show (5 : Fin 9) ∈ C by decide),p,q,r]
    simp only [Nat.cast_lt]
    decide +kernel
  · unfold row
    rw [p,q,Nat.cast_lt]
    decide +kernel
  · intro X Y Z s
    have w := (facts s).2.1
    unfold row
    simp only [price,min_le_iff,Nat.cast_le]
    omega
  · intro X Y s
    unfold row
    rw [price,Nat.cast_le]
    exact (facts s).2.2.1 q
  · refine ⟨H,K,?_,?_,?_⟩
    · unfold Split
      decide +kernel
    · rw [seat,h,k,q]
      decide +kernel
    · rw [seat,h,k,q]
      decide +kernel
  · intro U V s
    exact (facts s).2.2.2.2.1 q
  · intro X Y s u v
    exact bad ((facts s).2.2.2.1 q u v)
