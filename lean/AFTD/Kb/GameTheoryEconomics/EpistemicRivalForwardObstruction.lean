import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicOneDividerObstruction
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Bit

/-!
# epistemic_rival_forward_obstruction

Topic: fair_division   Node: 244eaca2a704

Provenance: original. Related work: OP-4721, IN-3774. Simultaneous EEFX and REEFX, arXiv:2612.44756 Section 5. Obstruction to requiring the possible complainer in epistemic_directed_extension to also accept the neutral agent’s holding under a second forward certificate. Experiments 99835, 99861, 99863.

There exist three nonnegative monotone real valuations a,b,c of eight goods with no ordinary EFX allocation. Moreover there is no partition Q,H,K of the goods in which c accepts Q against H and K, b accepts K against Q and H, a on H covers K, both H and K separately admit a three-agent forward EEFX certificate for a at factor one, and there is a partition Q,P,C in which a on P and b on C each cover Q. Covering another bundle means weakly preferring the held bundle to every one-good deletion of that other bundle. Accepting means covering both other bundles.
-/

namespace RivalForward
open Finset EpistemicTriple
open CutFailure (code remove swept sweep bound bit unique)
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

def val (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0x7777777777777777777777777777777477777777777777747777777777774441777777777777777777777777777777737777777777777773777777767776433177777777777777707775777477747770777577747774777077747444744411107773777277726550777277727772555077727772777255502000000000000000
    else if i.val = 1 then 0x7777777777777777777777777777777777777777777777777775777477747551777777777777777777777777777777767777777777777776777477737773733177777777777775547777777477747444777777747774744477717771777100007772777177713221777077707770222077707770777022206550555055500000
    else 0x7777777777777775777777777777777577777777777777757777777577757771777777777777777477777777777777737777777777777773777777737773766177777777777777717777777777777441777777777777744177705440544044407776777577752000777577757775000077757775777500003220222022200000 : ℕ) >>> (4*s)) % 16

def cut (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0x7777777777777777777777777777777377777777777777737777777677764331777777777777777377777776777675517777777677767551777676617661311077777774777477707774777477747550777477747774755074444440444010007772777277725550777275507550500077727550755050000000000000000000
    else if i.val = 1 then 0x7777777777777777777777777777777677777777777777767774777377737331777777777777777677777776777676617777777677767661777375517551311077777774777474447774777477744440777477747774444077717550755000007771777177712220777075507550200077707550755020005550500050000000
    else 0x7777777777777775777777777777777377777777777777737777777377737661777777777777777377777775777576617777777577757661777376617661611077777777777774417777777577754440777777757775444074404440444040007775777577750000777575507550000077757550755000002220200020000000 : ℕ) >>> (4*s)) % 16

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

def eligible (s : ℕ) : Bool := Nat.testBit 0xfffffffffffffffffffffffffffffffffffffffefffefff0fffefeeefeee8000 s
def paid (s : ℕ) : Bool := Nat.testBit 0x10000000100010117000101170117177f0117111f111fffff s

def audit (x y z : ℕ) : Bool :=
  (!sees 0 x y z || eligible x) &&
  (!(cut 0 z ≤ val 0 x && cut 1 z ≤ val 1 y) || paid z) &&
  !(sees 0 x y z && sees 1 y x z && sees 2 z x y) &&
  !(eligible x && paid z && eligible y &&
    cut 0 y ≤ val 0 x && sees 1 y x z && sees 2 z x y)

lemma full : sweep audit 8 0 0 0 = true := by decide +kernel

lemma facts {H K Q : Bag 8} (s : Split H K Q) :
    (Seat (row 0) H K Q → eligible (code H) = true) ∧
    (Safe (row 0) H Q → Safe (row 1) K Q → paid (code Q) = true) ∧
    ¬ (Seat (row 0) H K Q ∧ Seat (row 1) K H Q ∧ Seat (row 2) Q H K) ∧
    (eligible (code H) = true → paid (code Q) = true →
      eligible (code K) = true →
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

end RivalForward

open EpistemicTriple RivalForward

theorem epistemic_rival_forward_obstruction :
    ∃ a b c : Row 8, is_monotone_valuation a ∧ is_monotone_valuation b ∧
      is_monotone_valuation c ∧ ¬ Exact a b c ∧
      ¬ ∃ Q H K P C, Split Q H K ∧ Seat c Q H K ∧ Seat b K Q H ∧ Safe a H K ∧
        is_alpha_eefx_bundle a 3 1 H ∧ is_alpha_eefx_bundle a 3 1 K ∧
        Split Q P C ∧ Safe a P Q ∧ Safe b C Q := by
  refine ⟨row 0,row 1,row 2,mono 0,mono 1,mono 2,?_,?_⟩
  · rintro ⟨H,K,Q,d,h,k,q⟩
    exact (facts d).2.2.1 ⟨h,k,q⟩
  rintro ⟨Q,H,K,P,C,d,q,k,h,u,v,s,p,w⟩
  exact (facts d.swap.last).2.2.2 (forward u) ((facts s.swap.last).2.1 p w)
    (forward v) h k.flip q
