import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicOneDividerObstruction
import AFTD.Kb.GameTheoryEconomics.EpistemicDirectedOfRemovableSupport
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Bit

/-!
# epistemic_balanced_directed_failure

Topic: fair_division   Node: fd2f358ae0e4

Provenance: original. Related work: OP-4721, IN-3774. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. The balanced exterior in the one-exception construction cannot in general survive the extra forward requirement, even if the target can vary. Experiments 100329, 100331, 100334, 100338, 100340, 100342.

There exist three monotone valuations a,b,c on nine goods with no ordinary EFX allocation and with the following directed solution. There are partitions H,K,Q and P,C,Q of all goods sharing Q, with b accepting K and c accepting Q in the first, a on H covering K, H having a three-agent EEFX certificate at factor one for a, and a on P and b on C both covering Q in the second. Yet no such two partitions exist if b must additionally accept H in the first partition, even when the requirement that a on H cover K is dropped. Covering another bundle means weakly preferring the held bundle to every one-good deletion of that bundle. Accepting means covering both other bundles in the partition.
-/

namespace DividerNine
open Finset EpistemicTriple
open CutFailure (code remove swept sweep bound bit unique)
set_option maxHeartbeats 11000000
set_option maxRecDepth 5000

def val (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeceeeeeeeeeeeeeeeceeeeeeeeeeeeedd3eeeeeeeeeeeeeeeeeeeeeeeeeeeeeee8eeeeeeeeeeeeeee8eeeeeeeeeeeebbb2eeeeeeeeeeeeeee8eeeeeeeeeeeeeee6eeeeeeeeeeeeeee6eeeceee9eee98552eeedeee6eee6ecc6eee6ecc6ecc6ccc6eee6ecc6ecc6ccc6d000200020002000eeeeeeeeeeeeeeeceeeeeeeeeeeeeeeceeeeeeeeeeeeeeeceeeeeeeeeeeeccc3eeeeeeeeeeeeeee9eeeeeeeeeeeec881eeeeeeeeeeeec881eeeeeeedeeed8771eeeeeeeeeeeeeee0eeeeeee9eee9eee0eeeeeee9eee9eee0eccbebb9ebb95220ecc8ebb6ebb6baa0b884b884b884a880b884b884b884a8800000000000000000
    else if i.val = 1 then 0xdddddddddddddddddddddddddddddddddddddddddddddddddddddddadddadaa0ddddddddddddddddddddddddddddddddddddddddddddddddddddddd7ddd7a770dddddddddddddddcddddddddddddddd8ddddddddddddddd8ddddddd1ddd1d440dddaddd3ddd3a220ddd5dbb3dbb31110ddd5dbb3dbb31110dbb5bbb1bbb11000dddddddddddddddddddddddddddddddddddddddddddddddddddbdddadddaaaa0dddddddddddddddddddddddddddddddcdddddddddddddddcddd9d773d7737660dddddddddddddddadddddddadddadaa8dddddddadddadaa8ddd0ddd0ddd02220ddd7a770a7705220ddd5a770a7701000ddd5a770a7701000b990977097701000
    else 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffdfff1fffffffffffffffffffffffffffffffcfffffffffffffffcfffdfffcfffcfff1fffffffffffffffffffffffffffffff8fffffffffffffff8fffffff3fff3faa1fffffffdfffdc666fffdfffdfffd6666fffdfffdfffd6666f222222122212111fffffffffffffffffffffffffffffffffffffffffffffffffffbfffafffafff0fffffffffffffffdfffffffefffefff3fffffffefffefff3fff8fff7fff7fee0fffffffffffffff0fffffffffffffbb0fffffffffffffbb0fff5fbb0fbb0caa0ffffdccbdccb5440fffba998a9982220fffba998a99822200000000000000000 : ℕ) >>> (4*s)) % 16

def cut (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeceeeeeeeeeeeeeeeceeeeeeeeeeeedcc3eeeeeeeeeeeeeee9eeeeeeeeeeeeecc6eeeeeeeeeeeeecc6eeeeeeedeeedb771eeeeeeeeeeeeeee6eeeeeee9eee9eee6eeeeeee9eee9eee6eeebebb9ebb95220eee8ecc6ecc6ccc6ecc6ccc6ccc6c880ecc6ccc6ccc6c8802000200020000000eeeeeeeeeeeeeeeceeeeeeeeeeeeeee3eeeeeeeeeeeeeee3eeeeeeedeeedc771eeeeeeeeeeeeeaa1eeeeeeedeeeda881eeeeeeedeeeda881eeededd1edd17110eeeeeee9eee9eee0eeebeee9eee9e880eeebeee9eee9e880ebb9b990b9902000ebb6baa4baa4a880b884a880a8808000b884a880a88080000000000000000000
    else if i.val = 1 then 0xdddddddddddddddddddddddddddddddddddddddddddddddddddddddadddadaa0dddddddddddddddddddddddddddddddcdddddddddddddddcddd9dbb3dbb37660dddddddddddddddadddddddadddadaa8dddddddadddadaa8ddd5ddd1ddd14220ddd7dbb3dbb35220ddd5bbb1bbb11000ddd5bbb1bbb11000bbb1b770b7701000dddddddddddddddddddddddddddddddcdddddddddddddddcdddaddd3ddd3a660dddddddddddddddcdddddddcdddcdcc0dddddddcdddcdcc0d993977097706000dddddddadddadaa8dddaddd8ddd8a880dddaddd8ddd8a880ddd0d770d7702000ddd5a770a7702000d990977097701000d9909770977010009770700070000000
    else 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffcfffcfff1fffffffffffffffdfffffffefffefff6fffffffefffefff6fffcfff7fff7fee1fffffffffffffff8fffffffffffffbb6fffffffffffffbb6fff5fbb1fbb1caa1fffffffdfffd6666fffdfdd8fdd86661fffdfdd8fdd866612221211121111110fffffffffffffffffffffffffffffff3fffffffffffffff3fffafff7fff7fee0fffffffefffefff3fffefff8fff8fee0fffefff8fff8fee0fff7fee0fee0e000fffffffffffffbb0fffffff8fff8caa0fffffff8fff8caa0fbb0caa0caa0a000fffbcbb8cbb84220fbb8988098802000fbb89880988020000000000000000000 : ℕ) >>> (4*s)) % 16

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



def good (x : ℕ) : Bool := Nat.testBit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8880fffffffffffffffffffffffefffefffefffefffefffefffefffefffefffe0000 x
def paid (z : ℕ) : Bool := Nat.testBit 0x1000000010001011700000001000101170117111f111f7fff00000000000000010000000700070117000100070007177f0117177f177fffff z

def verify (x y z : ℕ) : Bool :=
  (!(sees 0 x y z && sees 1 y x z && sees 2 z x y)) &&
  (!sees 0 x y z || good x) &&
  (!(cut 0 z ≤ val 0 x && cut 1 z ≤ val 1 y) || paid z) &&
  (!(good x && paid z && sees 1 x y z && sees 1 y x z && sees 2 z x y))

lemma checked : sweep verify 9 0 0 0 = true := by decide +kernel

lemma bounds {H K Q : Bag 9} (d : Split H K Q) :
    ¬ (Seat (row 0) H K Q ∧ Seat (row 1) K H Q ∧ Seat (row 2) Q H K) ∧
    (Seat (row 0) H K Q → good (code H) = true) ∧
    (Safe (row 0) H Q → Safe (row 1) K Q → paid (code Q) = true) ∧
    (good (code H) = true → paid (code Q) = true → Seat (row 1) H K Q →
      Seat (row 1) K H Q → Seat (row 2) Q H K → False) := by
  have h := swept d verify checked
  simp only [seat,safe]
  simp [verify] at h
  grind

lemma forward {S : Bag 9} : is_alpha_eefx_bundle (row 0) 3 1 S → good (code S) = true := by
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
  exact (bounds s).2.1 ⟨ok 0,ok 1⟩

def Directed (a b c : Row 9) : Prop :=
  ∃ H K Q P C, Split H K Q ∧ Seat b K H Q ∧ Seat c Q H K ∧ Safe a H K ∧
    is_alpha_eefx_bundle a 3 1 H ∧ Split P C Q ∧ Safe a P Q ∧ Safe b C Q

lemma witness : Directed (row 0) (row 1) (row 2) := by
  let H : Bag 9 := {0,1,4}
  have h : code H = 19 := unique (by decide) (by decide +kernel)
  let K : Bag 9 := {3,5,6}
  have k : code K = 104 := unique (by decide) (by decide +kernel)
  let Q : Bag 9 := {2,7,8}
  have q : code Q = 388 := unique (by decide) (by decide +kernel)
  let S : Bag 9 := {6,7,8}
  have s : code S = 448 := unique (by decide) (by decide +kernel)
  let T : Bag 9 := {2,3,5}
  have t : code T = 44 := unique (by decide) (by decide +kernel)
  let P : Bag 9 := {0,4,6}
  have p : code P = 81 := unique (by decide) (by decide +kernel)
  let C : Bag 9 := {1,3,5}
  have c : code C = 42 := unique (by decide) (by decide +kernel)

  refine ⟨H,K,Q,P,C,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold Split
    decide +kernel
  · rw [seat,h,k,q]
    decide +kernel
  · rw [seat,h,k,q]
    decide +kernel
  · rw [safe,h,k]
    decide +kernel
  · apply EpistemicSupport.cert (K := S) (Q := T)
    · unfold Split
      decide +kernel
    rw [seat,h,s,t]
    decide +kernel
  · unfold Split
    decide +kernel
  · rw [safe,p,q]
    decide +kernel
  · rw [safe,c,q]
    decide +kernel

end DividerNine
open EpistemicTriple DividerNine

theorem epistemic_balanced_directed_failure :
    ∃ a b c : Row 9, is_monotone_valuation a ∧ is_monotone_valuation b ∧
      is_monotone_valuation c ∧ ¬ Exact a b c ∧ Directed a b c ∧
      ¬ ∃ H K Q P C, Split H K Q ∧ Seat b H K Q ∧ Seat b K H Q ∧ Seat c Q H K ∧
        is_alpha_eefx_bundle a 3 1 H ∧ Split P C Q ∧ Safe a P Q ∧ Safe b C Q := by
  refine ⟨row 0,row 1,row 2,mono 0,mono 1,mono 2,?_,witness,?_⟩
  · rintro ⟨H,K,Q,d,h,k,q⟩
    exact (bounds d).1 ⟨h,k,q⟩
  rintro ⟨H,K,Q,P,C,d,h,k,q,f,s,u,v⟩
  exact (bounds d).2.2.2 (forward f) ((bounds s).2.2.1 u v) h k q
