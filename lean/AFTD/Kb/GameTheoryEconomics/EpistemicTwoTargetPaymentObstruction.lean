import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicOneDividerObstruction
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Bit

/-!
# epistemic_two_target_payment_obstruction

Topic: fair_division   Node: 5d1ccd924343

Provenance: original. Related work: OP-4721, IN-3774. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Two targets that can pay for each other by any deletion would suffice for the directed extension. Experiments 99938 and 99959.

There are three monotone valuations a,b,c on eight goods admitting no ordinary EFX allocation. Call Q an option if some partition Q,H,K has c accepting Q, b accepting K, a on H covering K, and H forward EEFX for a at factor one with three agents. No partition X,Y,Z has both X and Z options with b on Y enlarged by any single good of X covering Z and b on Y enlarged by any single good of Z covering X. Covering another bundle means weakly preferring the held bundle to every one-good deletion of that bundle. Accepting means covering both other bundles in the partition.
-/

namespace TwoTargets
open Finset EpistemicTriple
open CutFailure (code remove swept sweep bound bit unique)
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

def val (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0x8888888888888885888888888888888588888888888888858888888888885551888888888888888388888888888886638888888888888663888888878887544188888886888688808886888588858880888688858885888086658555855500008888877387738660888387738773666088838773877366608111200020000000
    else if i.val = 1 then 0x8888888888888888888888888888888888888888888888888885888588855551888888888888888888888888888888878888888888888887888586648664322188888886888686658888888588856555888888858885655588808880888000008888888188818331888177707770333088817770777033308660666066600000
    else 0x7777777777777774777777777777777477777777777777747774777477747771777777777777777477777775777577737777777577757773777277727772766177777777777777707777777777775440777777777777544075505440544044407777777577757110766576657665000076657665766500007220222022200000 : ℕ) >>> (4*s)) % 16

def cut (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0x8888888888888885888888888888888388888888888888838888888788875441888888888888866388888887888766618888888788876661888787718771411088888885888588808885888588858660888588858885866085555550555000008883877387736660877376607660600087737660766060002110000000000000
    else if i.val = 1 then 0x8888888888888888888888888888888788888888888888878885888488845221888888888888888788888887888787718888888788878771866466616661211088888885888585558885888588855550888588858885555088808660866000008881877187713330877076607660300087707660766030006660600060000000
    else 0x7777777777777774777777777777777377777777777777737774777277727661777777757775777377757775777576617775777577757661777276617661611077777777777774407777777577754440777777757775444074404440444040007775766576651000766565506550000076656550655000002220200020000000 : ℕ) >>> (4*s)) % 16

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

def eligible (s : ℕ) : Bool := Nat.testBit 0xfffffffffffffffefffffffffffffffefffefffefffefff0fffefffefffee880 s
def target (s : ℕ) : Bool := Nat.testBit 0x1160000011001101008011601160116000000080ee00ee00000 s


def can (x y z : ℕ) : Bool :=
  decide (∀ g : Fin 8, x.testBit g.val = true → cut 1 z ≤ val 1 (2^g.val ||| y))

def audit (x y z : ℕ) : Bool :=
  (!sees 0 x y z || eligible x) &&
  !(sees 0 x y z && sees 1 y x z && sees 2 z x y) &&
  (!(eligible x && cut 0 y ≤ val 0 x && sees 1 y x z && sees 2 z x y) || target z) &&
  !(target x && target z && can x y z && can z y x)

lemma full : sweep audit 8 0 0 0 = true := by decide +kernel

lemma facts {H K Q : Bag 8} (s : Split H K Q) :
    (Seat (row 0) H K Q → eligible (code H) = true) ∧
    ¬ (Seat (row 0) H K Q ∧ Seat (row 1) K H Q ∧ Seat (row 2) Q H K) ∧
    (eligible (code H) = true → Safe (row 0) H K → Seat (row 1) K H Q →
      Seat (row 2) Q H K → target (code Q) = true) ∧
    (target (code H) = true → target (code Q) = true →
      can (code H) (code K) (code Q) = true → can (code Q) (code K) (code H) = true → False) := by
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

def OptionFor (a b c : Row 8) (Q : Bag 8) : Prop :=
  ∃ H K, Split Q H K ∧ Seat c Q H K ∧ Seat b K Q H ∧ Safe a H K ∧ is_alpha_eefx_bundle a 3 1 H

lemma fits {Q : Bag 8} (o : OptionFor (row 0) (row 1) (row 2) Q) :
    target (code Q) = true := by
  obtain ⟨H,K,d,q,k,h,f⟩ := o
  exact (facts d.swap.last).2.2.1 (forward f) h k.flip q

lemma addCode (S : Bag 8) (g : Fin 8) :
    code (insert g S) = 2^g.val ||| code S := by
  apply unique (Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) g.isLt) (bound S))
  intro x
  simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,
    Fin.val_inj,CutFailure.bit,mem_insert]
  grind

lemma goes {X Y Z : Bag 8} (w : ∀ g ∈ X, Safe (row 1) (insert g Y) Z) :
    can (code X) (code Y) (code Z) = true := by
  apply decide_eq_true
  intro g hg
  rw [← addCode]
  exact (safe 1 _ _).mp (w g ((bit _ _).mp hg))

end TwoTargets

open EpistemicTriple TwoTargets

theorem epistemic_two_target_payment_obstruction :
    ∃ a b c : Row 8, is_monotone_valuation a ∧ is_monotone_valuation b ∧
      is_monotone_valuation c ∧ ¬ Exact a b c ∧
      ¬ ∃ X Y Z, Split X Y Z ∧ OptionFor a b c X ∧ OptionFor a b c Z ∧
        (∀ g ∈ X, Safe b (insert g Y) Z) ∧ (∀ g ∈ Z, Safe b (insert g Y) X) := by
  refine ⟨row 0,row 1,row 2,mono 0,mono 1,mono 2,?_,?_⟩
  · rintro ⟨H,K,Q,d,h,k,q⟩
    exact (facts d).2.1 ⟨h,k,q⟩
  rintro ⟨X,Y,Z,d,x,z,p,q⟩
  exact (facts d).2.2.2 (fits x) (fits z) (goes p) (goes q)
