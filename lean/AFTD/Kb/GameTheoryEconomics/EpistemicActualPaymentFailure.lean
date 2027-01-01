import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicOneDividerObstruction
import AFTD.Kb.GameTheoryEconomics.EpistemicDirectedOfRemovableSupport
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# epistemic_actual_payment_failure

Topic: fair_division   Node: 5972bb1f21cf

Provenance: original. Related work: OP-4721, IN-3774. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Separate protections of the two payers may be possible at one target when no admissible target allows a single redistribution protecting both. Experiments 100385, 100387, 100388, 100390, 100451, 100533, 100535, 100536, 100538, 100539, 100541.

There are three nonnegative monotone real valuations a,b,c on ten goods without an ordinary EFX allocation. Call a partition H,K,Q of all goods admissible if b accepts K, c accepts Q, a on H covers K and a has a three-agent EEFX certificate at factor one for H. Some admissible partition admits two further partitions P,C,Q and R,U,Q of all goods with the same Q. In the first a accepts P and b on C covers Q. In the second a on R covers Q and b accepts U. Yet there is no admissible partition admitting a partition P,C,Q of all goods with that same Q in which a accepts P and b accepts C. Covering another bundle means weakly preferring the held bundle to every one-good deletion of that bundle. Accepting means covering both other bundles in the partition.
-/

namespace ActualPay
open Finset EpistemicTriple
open CutFailure (code remove swept sweep bound unique)
set_option maxHeartbeats 25500000
set_option maxRecDepth 5000

def val (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffef881fffffffffffffffffffffffffffffff9fffffffffffffff9fff8fff8fff82221fffbfff6fff6fdd6fff6fff6fff6ddd6fff6fff6fff6ddd6e000200020002000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1fffffffffffffffffffffffffffffffbfffffffffffffffbfffffffefffef881fffffffffffffff8fffffffffffffff4fffffffffffffff4fff8fff8fff82221fff8fff6fff6edd4fff4edd4edd4ddd4fff4edd4edd4ddd4e000200020001000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1fffffffffffffffffffffffffffffffbfffffffffffffffbfffffffefffef881fffffffffffffff8fffffffffffffff4fffffffffffffff4fff8fff8fff82221fff8fff6fff6edd4fff4edd4edd4ddd4fff4edd4edd4ddd4e000200020001000fffffffffffffffefffffffffffffffefffffffffffffffeffffffffffffbbb1fffffffffffffff8fffffffffffffee3fffffffffffffee3fffffffefffe8771fffffffefffefff0fffffff8fff8fff0fffffff8fff8fff0fff8ecc8ecc82220fff4fbb4fbb4ebb0ebb4baa4baa4b990ebb4baa4baa4b9905000200020001000
    else if i.val = 1 then 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee5eee5e660eeeeeeeeeeeeeeeeeeeeeeeeeeeeeee9eeeeeeeeeeeeeee9eee2eee2eee20000eee8eee1eee1c330eee1edd1edd13330eee1edd1edd13330ecc1ccc0ccc00000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeedeeeeeeeeeeeeeeedeeeeeee5eee5e660eeeeeeeeeeeeeeeeeeeeeeeceeeceaa9eeeeeeeceeeceaa9eee1eee0eee00000eee6eee1eee15330ecc1ecc1ecc13330ecc1ecc1ecc13330caa0a880a8800000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeedeeeeeeeeeeeeeeedeeeeeee5eee5e660eeeeeeeeeeeeeeeeeeeeeeeceeeceaa9eeeeeeeceeeceaa9eee1eee0eee00000eee6eee1eee15330ecc1ecc1ecc13330ecc1ecc1ecc13330caa0a880a8800000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeceeeceeece880eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeedeeeeeeeeeeeeeeedeeeae884e8847220eeeeeeedeeedeeebeeeceee7eee7d665eeeceee7eee7d665eee0eee0eee00000eee6ecc1ecc14330ecc1caa1caa13330ecc1caa1caa133308880888088800000
    else 0xccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc1cccccccccccccccccccccccccccccccbcccccccccccccccbccccccc5ccc5cbb1ccccccccccccccccccccccccccccccc0ccccccccccccccc0ccc0ccc0ccc06660cccbcccacccaa333cccacccaccca0000cccacccaccca0000b440444044400000ccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc1ccccccccccccccccccccccccccccccc8ccccccccccccccc8cccbccc5ccc5cbb1ccccccccccccccc4cccccccccccccaa0cccccccccccccaa0ccc0cbb0cbb06660cccbcbbacbba5333cccacaaacaaa0000cccacaaacaaa0000b220000000000000ccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc1ccccccccccccccccccccccccccccccc8ccccccccccccccc8cccbccc5ccc5cbb1ccccccccccccccc4cccccccccccccaa0cccccccccccccaa0ccc0cbb0cbb06660cccbcbbacbba5333cccacaaacaaa0000cccacaaacaaa0000b220000000000000cccccccccccccccbccccccccccccccc9ccccccccccccccc9cccacccacccacbb1cccccccbcccbcccbcccccccbcccbcbb5cccccccbcccbcbb5ccc6cbb4cbb4bbb1ccccccccccccccc2ccccccccccccc660ccccccccccccc660ccc0c990c9906660cbbacbb7cbb73222caa7a777a7770000caa7a777a77700000000000000000000 : ℕ) >>> (4*s)) % 16

def cut (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1fffffffffffffffffffffffffffffffbfffffffffffffffbfffffffefffef881fffffffffffffff9fffffffffffffff6fffffffffffffff6fff8fff8fff82221fff8fff6fff6edd6fff6fdd6fdd6ddd4fff6fdd6fdd6ddd4e000200020001000fffffffffffffffffffffffffffffffefffffffffffffffefffffffffffffbb1fffffffffffffffbfffffffffffffee4fffffffffffffee4fffffffefffe8771fffffffffffffff4fffffff8fff8fff4fffffff8fff8fff4fff8fcc8fcc82220fff6fdd4fdd4edd4fdd4ddd4ddd4d990fdd4ddd4ddd4d9905000200020001000fffffffffffffffffffffffffffffffefffffffffffffffefffffffffffffbb1fffffffffffffffbfffffffffffffee4fffffffffffffee4fffffffefffe8771fffffffffffffff4fffffff8fff8fff4fffffff8fff8fff4fff8fcc8fcc82220fff6fdd4fdd4edd4fdd4ddd4ddd4d990fdd4ddd4ddd4d9905000200020001000fffffffffffffffefffffffffffffff3fffffffffffffff3fffffffefffeb771fffffffffffffee3fffffffefffee991fffffffefffee991fffefee1fee17110fffffff8fff8fff0fff8fff8fff8f990fff8fff8fff8f990fcc8c880c8802000fbb4ebb4ebb4b990baa4b990b9909000baa4b990b99090002000100010000000
    else if i.val = 1 then 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeedeeeeeeeeeeeeeeedeeeeeee5eee5e660eeeeeeeeeeeeeeeeeeeeeeeceeeceaa9eeeeeeeceeeceaa9eee2eee0eee00000eee6eee1eee15330edd1ecc1ecc13330edd1ecc1ecc13330ccc0c880c8800000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeceeece880eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeedeeeeeeeeeeeeeeedeeeae884e8847220eeeeeeeeeeeeeeebeeeceee9eee9d995eeeceee9eee9d995eee0eee0eee00000eee6ecc1ecc14330ecc1caa1caa13330ecc1caa1caa13330a880888088800000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeceeece880eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeedeeeeeeeeeeeeeeedeeeae884e8847220eeeeeeeeeeeeeeebeeeceee9eee9d995eeeceee9eee9d995eee0eee0eee00000eee6ecc1ecc14330ecc1caa1caa13330ecc1caa1caa13330a880888088800000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeedeeeeeeeeeeeeeeedeeeceee4eee48220eeeeeeeeeeeeeeedeeeeeeedeeededd0eeeeeeedeeededd0eaa4888088802000eeedeeebeeebebb5eee7eee5eee56550eee7eee5eee56550eee0e880e8800000ecc1caa1caa13330caa1a880a8803000caa1a880a88030008880800080000000
    else 0xccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc1ccccccccccccccccccccccccccccccc8ccccccccccccccc8cccbccc5ccc5cbb1ccccccccccccccc4cccccccccccccaa0cccccccccccccaa0ccc0cbb0cbb06660cccbcccaccca5333cccacaaacaaa0000cccacaaacaaa0000b440400040000000ccccccccccccccccccccccccccccccc9ccccccccccccccc9cccccccacccacbb1cccccccccccccccbcccccccbcccbcbb5cccccccbcccbcbb5ccc6cbb4cbb4bbb1ccccccccccccccc3ccccccccccccc660ccccccccccccc660ccc0c990c9906660cccacbbacbba3332caaaaaa7aaa70000caaaaaa7aaa700002000000000000000ccccccccccccccccccccccccccccccc9ccccccccccccccc9cccccccacccacbb1cccccccccccccccbcccccccbcccbcbb5cccccccbcccbcbb5ccc6cbb4cbb4bbb1ccccccccccccccc3ccccccccccccc660ccccccccccccc660ccc0c990c9906660cccacbbacbba3332caaaaaa7aaa70000caaaaaa7aaa700002000000000000000cccccccccccccccbcccccccccccccbb5cccccccccccccbb5cccacbb4cbb4bbb1cccccccbcccbcbb5cccbcbb7cbb7bbb1cccbcbb7cbb7bbb1cbb4bbb1bbb1b110ccccccccccccc662ccccccc7ccc76660ccccccc7ccc76660c990966096606000cbb7b777b7772220a777777077700000a7777770777000000000000000000000 : ℕ) >>> (4*s)) % 16

lemma cert : ∀ i : Fin 3, ∀ s : Fin 1024,
    (cut i s ≤ val i s) ∧
    (∀ g : Fin 10, s.val.testBit g.val = true →
      val i (s.val ^^^ 2^g.val) ≤ cut i s) ∧
    (cut i s = 0 ∨ ∃ g : Fin 10, s.val.testBit g.val = true ∧
      val i (s.val ^^^ 2^g.val) = cut i s) := by decide +kernel

noncomputable def row (i : Fin 3) (S : Bag 10) : ℝ := val i (code S)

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
    have d := (u.2.1 a ((CutFailure.bit _ _).mpr ht)).trans u.1
    unfold row
    rw [remove ht]
    exact Nat.cast_le.mpr d

lemma safe (i : Fin 3) (S T : Bag 10) :
    Safe (row i) S T ↔ cut i (code T) ≤ val i (code S) := by
  have h := cert i ⟨code T,bound _⟩
  constructor
  · intro ok
    rcases h.2.2 with e|⟨g,hg,e⟩
    · exact e.le.trans (Nat.zero_le _)
    have w := (CutFailure.bit T g).mp hg
    have l := Nat.cast_le (α := ℝ) |>.mp (show (val i (code (T.erase g)) : ℝ) ≤ ↑(val i (code S)) from ok _ w)
    rw [remove w] at l
    exact e.ge.trans l
  · intro ok g hg
    unfold row
    rw [remove hg]
    exact Nat.cast_le.mpr ((h.2.1 g ((CutFailure.bit T g).mpr hg)).trans ok)

def sees (i : Fin 3) (x y z : ℕ) : Bool :=
  decide (cut i y ≤ val i x) && decide (cut i z ≤ val i x)

lemma seat (i : Fin 3) (P Q C : Bag 10) :
    Seat (row i) P Q C ↔ sees i (code P) (code Q) (code C) = true := by
  simp [Seat,safe,sees]



def good (x : ℕ) : Bool := Nat.testBit 0xfffffffffffffffefffffffffffffffefffffffffffffff0ffffffffffff8880fffffffffffffffefffffffffffffffefffffffffffffff0fffffffefffe8000fffffffffffffffefffffffffffffffefffffffffffffff0fffffffefffe8000fffffffffffffffefffffffefffefffefffefffefffefff0fffefffefffe8000 x
def paid (z : ℕ) : Bool := Nat.testBit 0x10000000000000117000000010001111f0117111f111f7fff00000000000000010000000100010117000000010001111f0117111f111f7fff00000000000000010000000100010117000000010001111f0117111f111f7fff00000000000000010000000100010117000100070007177f0117177f177fffff z

def verify (x y z : ℕ) : Bool :=
  (!(sees 0 x y z && sees 1 y x z && sees 2 z x y)) &&
  (!sees 0 x y z || good x) &&
  (!(sees 0 x y z && sees 1 y x z) || paid z) &&
  (!(good x && paid z && cut 0 y ≤ val 0 x && sees 1 y x z && sees 2 z x y))

lemma checked : sweep verify 10 0 0 0 = true := by decide +kernel

lemma bounds {H K Q : Bag 10} (d : Split H K Q) :
    ¬ (Seat (row 0) H K Q ∧ Seat (row 1) K H Q ∧ Seat (row 2) Q H K) ∧
    (Seat (row 0) H K Q → good (code H) = true) ∧
    (Seat (row 0) H K Q → Seat (row 1) K H Q → paid (code Q) = true) ∧
    (good (code H) = true → paid (code Q) = true → Safe (row 0) H K →
      Seat (row 1) K H Q → Seat (row 2) Q H K → False) := by
  have h := swept d verify checked
  simp only [seat,safe]
  simp [verify] at h
  grind

lemma forward {S : Bag 10} : is_alpha_eefx_bundle (row 0) 3 1 S → good (code S) = true := by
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

def Separate (a b c : Row 10) : Prop :=
  ∃ H K Q P C R U, Split H K Q ∧ Seat b K H Q ∧ Seat c Q H K ∧ Safe a H K ∧
    is_alpha_eefx_bundle a 3 1 H ∧ Split P C Q ∧ Seat a P C Q ∧ Safe b C Q ∧
    Split R U Q ∧ Safe a R Q ∧ Seat b U R Q

lemma witness : Separate (row 0) (row 1) (row 2) := by
  let H : Bag 10 := {0,2,6}
  have h : code H = 69 := unique (by decide) (by decide +kernel)
  let K : Bag 10 := {5,7,9}
  have k : code K = 672 := unique (by decide) (by decide +kernel)
  let Q : Bag 10 := {1,3,4,8}
  have q : code Q = 282 := unique (by decide) (by decide +kernel)
  let S : Bag 10 := {5,7,8,9}
  have s : code S = 928 := unique (by decide) (by decide +kernel)
  let T : Bag 10 := {1,3,4}
  have t : code T = 26 := unique (by decide) (by decide +kernel)
  let P : Bag 10 := {0,2,6,9}
  have p : code P = 581 := unique (by decide) (by decide +kernel)
  let C : Bag 10 := {5,7}
  have c : code C = 160 := unique (by decide) (by decide +kernel)
  let R : Bag 10 := {0,5,9}
  have r : code R = 545 := unique (by decide) (by decide +kernel)
  let U : Bag 10 := {2,6,7}
  have u : code U = 196 := unique (by decide) (by decide +kernel)
  refine ⟨H,K,Q,P,C,R,U,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
  · rw [seat,p,c,q]
    decide +kernel
  · rw [safe,c,q]
    decide +kernel

  · unfold Split
    decide +kernel
  · rw [safe,r,q]
    decide +kernel
  · rw [seat,u,r,q]
    decide +kernel

end ActualPay
open EpistemicTriple ActualPay

theorem epistemic_actual_payment_failure :
    ∃ a b c : Row 10, is_monotone_valuation a ∧ is_monotone_valuation b ∧
      is_monotone_valuation c ∧ ¬ Exact a b c ∧ Separate a b c ∧
      ¬ ∃ H K Q P C, Split H K Q ∧ Seat b K H Q ∧ Seat c Q H K ∧ Safe a H K ∧
        is_alpha_eefx_bundle a 3 1 H ∧ Split P C Q ∧ Seat a P C Q ∧ Seat b C P Q := by
  refine ⟨row 0,row 1,row 2,mono 0,mono 1,mono 2,?_,witness,?_⟩
  · rintro ⟨H,K,Q,d,h,k,q⟩
    exact (bounds d).1 ⟨h,k,q⟩
  rintro ⟨H,K,Q,P,C,d,k,q,h,f,s,u,v⟩
  exact (bounds d).2.2.2 (forward f) ((bounds s).2.2.1 u v) h k q
