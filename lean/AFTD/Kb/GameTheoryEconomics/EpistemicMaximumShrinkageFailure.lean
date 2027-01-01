import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicOneDividerObstruction
import AFTD.Kb.GameTheoryEconomics.EpistemicDirectedOfRemovableSupport
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# epistemic_maximum_shrinkage_failure

Topic: fair_division   Node: 351d3e9b431f

Provenance: original. Related work: OP-4721, IN-3774. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Failure of picking the exceptional target by shrinking its original owner’s slot at a utility-maximizing reservation, even if either rival may be chosen and payment is omitted. Experiments 100335, 100348, 100349, 100350, 100352, 100353, 100354.

There exist three monotone valuations a,b,c on nine goods with no ordinary EFX allocation. Consider every partition X,B,C of all goods with b accepting B and c accepting C. The maximum value of X to a is 12 and some maximizing X has a three-agent EEFX certificate at factor one for a. For every maximizing partition X,B,C and every partition H,K,Q of all goods with b accepting K, c accepting Q and H having such a forward certificate for a, the following two restrictions hold. If a on H covers Q then K cannot be a strict subset of B. If a on H covers K then Q cannot be a strict subset of C. Covering another bundle means weakly preferring the held bundle to every one-good deletion of that bundle. Accepting means covering both other bundles in the partition.
-/

namespace NoShrink
open Finset EpistemicTriple
open CutFailure (code remove swept sweep bound unique)
set_option maxHeartbeats 11000000
set_option maxRecDepth 5000

def val (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0xddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddd1ddddddddddddddddddddddddddddddd6ddddddddddddddd6dddddddcdddcd551ddddddddddddddddddddddddddddddd7ddddddddddddddd7dddddddcdddcd111dddddddddddddddddddddddddddddcc6dddddddddddddcc6dddcdddbdddb1111ddddddddddddddd5ddddddddddddddd2ddddddddddddddd2dddaddd7ddd77550ddd8ddd5ddd5daa1ddd0ddd0ddd0aaa0ddd0ddd0ddd0aaa0d550555055505550ddddddddddddddd4ddddddd7ddd7ddd0ddddddd7ddd7ddd0ddd9d777d7770000ddd7ddd2ddd2c880ddd0daa0daa08880ddd0daa0daa088805220322032200000
    else if i.val = 1 then 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeceeeceeeceee0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeedeeeeeeeeeeeeeeedeee9eee8eee8c770eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee9eee9eee9a330eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeedeeeeeeeeeeeeeeedddd8dcc7dcc73330eeeeeeedeeededdceeeeeeeaeeeaeaa8eeeeeeeaeeeaeaa8eee9eee5eee58770eeeaeee9eee98662eee2eee0eee06660eee2eee0eee06660ecc0ccc0ccc06660eeeceeeceeeccccbeeeaeee9eee9a998eeeaeee9eee9a998eee5eee5eee51000eee7eee4eee48000eee2eaa0eaa06000eee2eaa0eaa06000caa0aaa0aaa01000
    else 0xeeeeeeeeeeeeeeebeeeeeeeeeeeeeeebeeeeeeeeeeeeeeebeeebeeeaeeeaeee3eeeeeeeeeeeeeee9eeeeeeeeeeeeeee9eeeeeeeeeeeeeee9eee9eee9eee9eee1eeeeeeeeeeeeeee9eeeeeeeeeeeeeee8eeeeeeeeeeeeeee8eee9eee9eee9ebb3eeeeeeeeeeeeeee7eeeeeeeaeeeaeee5eeeeeeeaeeeaeee5ecc9ebb8ebb8bbb0eeeeeeeeeeeeeeebeeeeeeeeeeeeeee0eeeeeeeeeeeeeee0eee8eee6eee6edd0eeeeeeedeeed8774eeeaeeeaeeea7770eeeaeeeaeeea77709333333033302000eeeeeeeeeeeeb992eeeeeeeeeeeeb990eeeeeeeeeeeeb990eee3e990e9909990eeeeeeeceeec8772eeeaeeeaeeea4440eeeaeeeaeeea44409110000000000000 : ℕ) >>> (4*s)) % 16

def cut (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0xddddddddddddddddddddddddddddddd7ddddddddddddddd7dddddddcdddcd551dddddddddddddddddddddddddddddcc6dddddddddddddcc6dddcdddbdddb5551ddddddddddddddddddddddddddddddd6ddddddddddddddd6dddcdddbdddb1111ddddddddddddddd6dddddddbdddbc881dddddddbdddbc881dddbdbb1dbb11110ddddddddddddddd4ddddddd7ddd7ddd0ddddddd7ddd7ddd0ddd9d777d7775550ddd7ddd2ddd2caa0ddd0daa0daa0a880ddd0daa0daa0a8805550555055505000ddddddd7ddd7ddd0ddd9ddd7ddd7d880ddd9ddd7ddd7d880d997777077700000ddd2daa0daa08880daa0a880a8808000daa0a880a88080003220200020000000
    else if i.val = 1 then 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeceee9eee9e770eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeedeeeeeeeeeeeeeeedeee8ecc7ecc77660eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeedeeeeeeeeeeeeeeedeee9eee7eee73330eeeeeeeeeeeeeeedeeeeeeedeeededd0eeeeeeedeeededd0dcc7caa0caa03000eeeeeeeceeececcbeeeaeee9eee9a998eeeaeee9eee9a998eee5eee5eee57660eee9eee4eee48660eee2ecc0ecc06660eee2ecc0ecc06660ccc0caa0caa06000eeeceeebeeebcbb8eee9eee8eee89880eee9eee8eee89880eee5eaa0eaa01000eee4eaa0eaa06000eaa0aaa0aaa01000eaa0aaa0aaa01000aaa0a000a0000000
    else 0xeeeeeeeeeeeeeeebeeeeeeeeeeeeeee9eeeeeeeeeeeeeee9eeeaeee9eee9eee3eeeeeeeeeeeeeee9eeeeeeeaeeeaeee5eeeeeeeaeeeaeee5eee9eee8eee8ebb0eeeeeeeeeeeeeee8eeeeeeeeeeeeeee5eeeeeeeeeeeeeee5eee9ebb8ebb8bbb0eeeeeeeceeeceee5eeeaeeeaeeeaebb0eeeaeeeaeeeaebb0ebb8bbb0bbb0b000eeeeeeeeeeeeeee4eeeeeeeeeeeeedd0eeeeeeeeeeeeedd0eee6edd0edd0d990eeeeeeeceeec8772eeeaeeeaeeea7440eeeaeeeaeeea74409330300030000000eeeeeeeeeeeeb992eeeeeeeaeeea9990eeeeeeeaeeea9990e990999099909000eeeceeeaeeea7440eeeaeaa0eaa04000eeeaeaa0eaa040001000000000000000 : ℕ) >>> (4*s)) % 16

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
    have d := (u.2.1 a ((CutFailure.bit _ _).mpr ht)).trans u.1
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

lemma seat (i : Fin 3) (P Q C : Bag 9) :
    Seat (row i) P Q C ↔ sees i (code P) (code Q) (code C) = true := by
  simp [Seat,safe,sees]



def good (x : ℕ) : Bool := Nat.testBit 0xfffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffff8fffffffffffffffeffffeeeeeeeeeeeefffffffefffefff0fffeeeeeeeeeeee0 x

def left (y : ℕ) : Bool := Nat.testBit 0x70007000f0000000f000f000f y
def right (z : ℕ) : Bool := Nat.testBit 0x100010111 z

def verify (x y z : ℕ) : Bool :=
  (!sees 0 x y z || good x) &&
  (!(sees 1 y x z && sees 2 z x y) ||
    (!sees 0 x y z && val 0 x ≤ 12 &&
      (!(val 0 x == 12) || ((y == 99 || y == 83) && (z == 20 || z == 24 || z == 36 || z == 40))) &&
      (!good x || ((!(cut 0 z ≤ val 0 x) || !left y) && (!(cut 0 y ≤ val 0 x) || !right z)))))

lemma checked : sweep verify 9 0 0 0 = true := by decide +kernel

def Pair (b c : Row 9) (X B C : Bag 9) : Prop :=
  Split X B C ∧ Seat b B X C ∧ Seat c C X B

lemma bounds {H K Q : Bag 9} (d : Split H K Q) :
    (Seat (row 0) H K Q → good (code H) = true) ∧
    (Seat (row 1) K H Q → Seat (row 2) Q H K →
    ¬ Seat (row 0) H K Q ∧ val 0 (code H) ≤ 12 ∧
    (val 0 (code H) = 12 → (code K = 99 ∨ code K = 83) ∧
      (code Q = 20 ∨ code Q = 24 ∨ code Q = 36 ∨ code Q = 40)) ∧
    (good (code H) = true → (Safe (row 0) H Q → left (code K) = false) ∧
      (Safe (row 0) H K → right (code Q) = false))) := by
  have h := swept d verify checked
  simp only [seat,safe]
  simp [verify] at h
  grind

def below (x y : ℕ) : Prop :=
  x ≠ y ∧ ∀ i : Fin 9, x.testBit i.val = true → y.testBit i.val = true

instance (x y : ℕ) : Decidable (below x y) := by unfold below; infer_instance

lemma shrink {S T : Bag 9} (st : S ⊂ T) : below (code S) (code T) := by
  refine ⟨?_,fun i h => (CutFailure.bit _ _).mpr (st.1 ((CutFailure.bit _ _).mp h))⟩
  intro e
  apply st.2
  intro i hi
  rw [← CutFailure.bit,e]
  exact (CutFailure.bit _ _).mpr hi

lemma small : ∀ t : Fin 512,
    ((below t 99 ∨ below t 83) → left t = true) ∧
    ((below t 20 ∨ below t 24 ∨ below t 36 ∨ below t 40) → right t = true) := by decide +kernel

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
  exact (bounds s).1 ⟨ok 0,ok 1⟩


lemma start : ∃ X B C, Pair (row 1) (row 2) X B C ∧
    is_alpha_eefx_bundle (row 0) 3 1 X ∧ row 0 X = 12 := by
  let X : Bag 9 := {2,7,8}
  have x : code X = 388 := unique (by decide) (by decide +kernel)
  let B : Bag 9 := {0,1,5,6}
  have b : code B = 99 := unique (by decide) (by decide +kernel)
  let C : Bag 9 := {3,4}
  have c : code C = 24 := unique (by decide) (by decide +kernel)
  let S : Bag 9 := {3,4,5,6}
  have s : code S = 120 := unique (by decide) (by decide +kernel)
  let T : Bag 9 := {0,1}
  have t : code T = 3 := unique (by decide) (by decide +kernel)

  refine ⟨X,B,C,⟨?_,?_,?_⟩,?_,?_⟩
  · unfold Split
    decide +kernel
  · rw [seat,x,b,c]
    decide +kernel
  · rw [seat,x,b,c]
    decide +kernel
  · apply EpistemicSupport.cert (K := S) (Q := T)
    · unfold Split
      decide +kernel
    rw [seat,x,s,t]
    decide +kernel
  · unfold row
    rw [x,show val 0 388 = 12 by decide +kernel]
    norm_num

end NoShrink
open NoShrink EpistemicTriple
open CutFailure (code bound)

theorem epistemic_maximum_shrinkage_failure :
    ∃ a b c : Row 9, is_monotone_valuation a ∧ is_monotone_valuation b ∧
      is_monotone_valuation c ∧ ¬ Exact a b c ∧
      (∃ X B C, Pair b c X B C ∧ is_alpha_eefx_bundle a 3 1 X ∧ a X = 12) ∧
      (∀ X B C, Pair b c X B C → a X ≤ 12) ∧
      ∀ X B C H K Q, Pair b c X B C → a X = 12 → Pair b c H K Q →
        is_alpha_eefx_bundle a 3 1 H →
          (Safe a H Q → ¬ K ⊂ B) ∧ (Safe a H K → ¬ Q ⊂ C) := by
  refine ⟨row 0,row 1,row 2,mono 0,mono 1,mono 2,?_,start,?_,?_⟩
  · rintro ⟨X,B,C,d,h,k,q⟩
    exact ((bounds d).2 k q).1 h
  · rintro X B C ⟨d,k,q⟩
    unfold row
    exact_mod_cast ((bounds d).2 k q).2.1
  rintro X B C H K Q ⟨d,k,q⟩ e ⟨s,y,z⟩ f
  have peak : val 0 (code X) = 12 := by unfold row at e; exact_mod_cast e
  obtain ⟨u,v⟩ := ((bounds d).2 k q).2.2.1 peak
  obtain ⟨l,r⟩ := ((bounds s).2 y z).2.2.2 (forward f)
  constructor
  · intro h t
    have hit : left (code K) = true := (small ⟨code K,bound _⟩).1 (by
      have a := shrink t
      change below (code K) 99 ∨ below (code K) 83
      rcases u with u|u <;> rw [u] at a <;> tauto)
    exact Bool.noConfusion ((l h).symm.trans hit)
  · intro h t
    have hit : right (code Q) = true := (small ⟨code Q,bound _⟩).2 (by
      have a := shrink t
      change below (code Q) 20 ∨ below (code Q) 24 ∨ below (code Q) 36 ∨ below (code Q) 40
      rcases v with v|v|v|v <;> rw [v] at a <;> tauto)
    exact Bool.noConfusion ((r h).symm.trans hit)
