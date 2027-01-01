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
# epistemic_directed_payment_cost

Topic: fair_division   Node: eee10f5347f6

Provenance: original. Related work: OP-4721, IN-3774. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Two distinct losses from maximizing the utility of the agent with a possible outgoing exception in epistemic_directed_extension. Experiments 100112, 100116, 100119, 100147, 100149, 100152, 100154.

There are monotone valuations a,b,c on eight goods with no ordinary EFX allocation. Consider all three-way partitions H,K,Q of all the goods where b accepts K and c accepts Q. The maximum value of H to a is 7. Requiring in addition that a on H cover K gives maximum 6. Requiring both that comparison and a second three-way partition Q,P,C of all goods with a on P and b on C covering Q gives maximum 5. Each maximum has an attaining partition with a three-agent forward EEFX certificate at factor one for a on H. The upper bounds hold even without the forward requirement. Covering another bundle means weakly preferring the held bundle to every one-good deletion of that bundle. Accepting means covering both other bundles in the partition.
-/

namespace PaySteps
open Finset EpistemicTriple
open CutFailure (code remove swept sweep bound bit unique)
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

def val (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0x8888888888888886888888888888888688888888888888868888888888888662888888888888888588888888888888838888888888888883888888878887844288888888888888808888888588858880888888858885888088858555855522208888888388838660866386638663666086638663866366603000100010001000
    else if i.val = 1 then 0x9999999999999999999999999999999999999999999999999995999599959991999999999999999999999999999999989999999999999998999598839883733199999998999897769997999499944444999799949994444499919991999100008881877087705220877086608660222087708660866022208770755075500000
    else 0x8888888888888886888888888888888688888888888888868888888588858882888888888888888588888888888888848888888888888884888888848884877288888888888888808888888888888550888888888888855085527552755255508888877687768330888686668666333088868666866633308111100010001000 : ℕ) >>> (4*s)) % 16

def cut (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0x8888888888888886888888888888888388888888888888838888888788878442888888888888888388888887888786628888888788878662888787728772422088888885888588808885888588858660888588858885866085555550555020008883866386636660866366606660600086636660666060001000100010000000
    else if i.val = 1 then 0x9999999999999999999999999999999899999999999999989995999399939331999999999999999899999998999898819999999899989881988385518551311099989996999676649994999499944440999499949994444099919550955000008770866086602220877075507550200087707550755020007550500050000000
    else 0x8888888888888886888888888888888488888888888888848888888488848772888888888888888488888886888687728888888688868772888487728772722088888888888885508888888688865550888888868886555085525550555050008886866686663330866666606660300086666660666030001110100010000000 : ℕ) >>> (4*s)) % 16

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


def paid (z : ℕ) : Bool := Nat.testBit 0x10000000100010117000101170117177f1117177f177f7fff z

def check (x y z : ℕ) : Bool :=
  (!(cut 0 z ≤ val 0 x && cut 1 z ≤ val 1 y) || paid z) &&
  (!(sees 1 y x z && sees 2 z x y) ||
    (val 0 x ≤ 7 && (!(cut 0 y ≤ val 0 x) ||
      (val 0 x < cut 0 z && val 0 x ≤ 6 && (!paid z || val 0 x ≤ 5)))))

lemma checked : sweep check 8 0 0 0 = true := by decide +kernel

lemma bounds {H K Q : Bag 8} (d : Split H K Q) :
    (Safe (row 0) H Q → Safe (row 1) K Q → paid (code Q) = true) ∧
    (Seat (row 1) K H Q → Seat (row 2) Q H K →
      val 0 (code H) ≤ 7 ∧ (Safe (row 0) H K → ¬ Safe (row 0) H Q ∧ val 0 (code H) ≤ 6 ∧
        (paid (code Q) = true → val 0 (code H) ≤ 5))) := by
  have h := swept d check checked
  simp only [seat,safe]
  simp [check] at h
  grind

def Entry (a b c : Row 8) (H K Q : Bag 8) : Prop :=
  Split H K Q ∧ Seat b K H Q ∧ Seat c Q H K ∧ is_alpha_eefx_bundle a 3 1 H
def Pays (a b : Row 8) (Q : Bag 8) : Prop :=
  ∃ P C, Split Q P C ∧ Safe a P Q ∧ Safe b C Q

lemma hit7 : ∃ H K Q, Entry (row 0) (row 1) (row 2) H K Q ∧
    row 0 H = 7 := by
  let H : Bag 8 := {2,7}
  have h : code H = 132 := unique (by decide) (by decide +kernel)
  let K : Bag 8 := {0,1,4,6}
  have k : code K = 83 := unique (by decide) (by decide +kernel)
  let Q : Bag 8 := {3,5}
  have q : code Q = 40 := unique (by decide) (by decide +kernel)
  let S : Bag 8 := {3,4,5,6}
  have s : code S = 120 := unique (by decide) (by decide +kernel)
  let T : Bag 8 := {0,1}
  have t : code T = 3 := unique (by decide) (by decide +kernel)
  refine ⟨H,K,Q,⟨?_,?_,?_,?_⟩,?_⟩
  · unfold Split
    decide +kernel
  · rw [seat,h,k,q]
    decide +kernel
  · rw [seat,h,k,q]
    decide +kernel
  · apply EpistemicSupport.cert (K := S) (Q := T)
    · unfold Split
      decide +kernel
    rw [seat,h,s,t]
    decide +kernel
  · unfold row
    rw [h, show val 0 132 = 7 by decide +kernel]
    norm_num

lemma hit6 : ∃ H K Q, Entry (row 0) (row 1) (row 2) H K Q ∧
    Safe (row 0) H K ∧ row 0 H = 6 := by
  let H : Bag 8 := {0,4}
  have h : code H = 17 := unique (by decide) (by decide +kernel)
  let K : Bag 8 := {1,2,6}
  have k : code K = 70 := unique (by decide) (by decide +kernel)
  let Q : Bag 8 := {3,5,7}
  have q : code Q = 168 := unique (by decide) (by decide +kernel)
  let S : Bag 8 := {5,6,7}
  have s : code S = 224 := unique (by decide) (by decide +kernel)
  let T : Bag 8 := {1,2,3}
  have t : code T = 14 := unique (by decide) (by decide +kernel)
  refine ⟨H,K,Q,⟨?_,?_,?_,?_⟩,?_, ?_⟩
  · unfold Split
    decide +kernel
  · rw [seat,h,k,q]
    decide +kernel
  · rw [seat,h,k,q]
    decide +kernel
  · apply EpistemicSupport.cert (K := S) (Q := T)
    · unfold Split
      decide +kernel
    rw [seat,h,s,t]
    decide +kernel
  · rw [safe,h,k]
    decide +kernel
  · unfold row
    rw [h, show val 0 17 = 6 by decide +kernel]
    norm_num

lemma hit5 : ∃ H K Q, Entry (row 0) (row 1) (row 2) H K Q ∧
    Safe (row 0) H K ∧ Pays (row 0) (row 1) Q ∧ row 0 H = 5 := by
  let H : Bag 8 := {0,2,6}
  have h : code H = 69 := unique (by decide) (by decide +kernel)
  let K : Bag 8 := {4,7}
  have k : code K = 144 := unique (by decide) (by decide +kernel)
  let Q : Bag 8 := {1,3,5}
  have q : code Q = 42 := unique (by decide) (by decide +kernel)
  let S : Bag 8 := {4,5,7}
  have s : code S = 176 := unique (by decide) (by decide +kernel)
  let T : Bag 8 := {1,3}
  have t : code T = 10 := unique (by decide) (by decide +kernel)
  let P : Bag 8 := {4,6,7}
  have p : code P = 208 := unique (by decide) (by decide +kernel)
  let C : Bag 8 := {0,2}
  have c : code C = 5 := unique (by decide) (by decide +kernel)
  refine ⟨H,K,Q,⟨?_,?_,?_,?_⟩,?_, ⟨P,C,?_,?_,?_⟩,?_⟩
  · unfold Split
    decide +kernel
  · rw [seat,h,k,q]
    decide +kernel
  · rw [seat,h,k,q]
    decide +kernel
  · apply EpistemicSupport.cert (K := S) (Q := T)
    · unfold Split
      decide +kernel
    rw [seat,h,s,t]
    decide +kernel
  · rw [safe,h,k]
    decide +kernel
  · unfold Split
    decide +kernel
  · rw [safe,p,q]
    decide +kernel
  · rw [safe,c,q]
    decide +kernel
  · unfold row
    rw [h, show val 0 69 = 5 by decide +kernel]
    norm_num

end PaySteps
open EpistemicTriple PaySteps

theorem epistemic_directed_payment_cost :
    ∃ a b c : Row 8, is_monotone_valuation a ∧ is_monotone_valuation b ∧
      is_monotone_valuation c ∧ ¬ Exact a b c ∧
      (∃ H K Q, Entry a b c H K Q ∧ a H = 7) ∧
      (∃ H K Q, Entry a b c H K Q ∧ Safe a H K ∧ a H = 6) ∧
      (∃ H K Q, Entry a b c H K Q ∧ Safe a H K ∧ Pays a b Q ∧ a H = 5) ∧
      ∀ H K Q, Split H K Q → Seat b K H Q → Seat c Q H K →
        a H ≤ 7 ∧ (Safe a H K → a H ≤ 6 ∧ (Pays a b Q → a H ≤ 5)) := by
  refine ⟨row 0,row 1,row 2,mono 0,mono 1,mono 2,?_,hit7,hit6,hit5,?_⟩
  · rintro ⟨H,K,Q,d,h,k,q⟩
    exact ((bounds d).2 k q).2 h.1 |>.1 h.2
  intro H K Q d k q
  obtain ⟨t,u⟩ := (bounds d).2 k q
  constructor
  · unfold row
    exact_mod_cast t
  intro h
  obtain ⟨_,v,w⟩ := u h
  constructor
  · unfold row
    exact_mod_cast v
  rintro ⟨P,C,e,p,z⟩
  have y := w ((bounds e.swap.last).1 p z)
  unfold row
  exact_mod_cast y
