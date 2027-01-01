import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicRivalForwardObstruction
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.EpistemicOneDividerObstruction
import AFTD.Kb.Tcs.Bit

/-!
# epistemic_independent_forward_obstruction

Topic: fair_division   Node: a90839554c67

Provenance: original. Related work: OP-4721, IN-3774. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Independent replacement of the missing forward test of epistemic_directed_extension. Experiments 99914, 99917, 99918.

There are monotone valuations a,b,c,f on eight goods with f equal to the indicator of meeting the pair of goods 2 and 3, and with no ordinary EFX partition for a,b,c. Whenever Q,H,K is a partition with c accepting Q, b accepting K and a on H covering K, and Q,P,C a partition with a on P and b on C both covering Q, neither good 2 nor good 3 belongs to H and H has no three-agent forward EEFX certificate for f at factor one. Covering another bundle means weakly preferring the held bundle to every one-good deletion of that bundle. Accepting means covering both other bundles in the partition.
-/

namespace RivalForward
open EpistemicTriple Finset
open CutFailure (code remove swept sweep bound bit unique)
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

def avoid (x y z : ℕ) : Bool :=
  !(paid z && cut 0 y ≤ val 0 x && sees 1 y x z && sees 2 z x y) ||
    (!x.testBit 2 && !x.testBit 3 && (!x.testBit 0 || !x.testBit 4))

lemma avoided : sweep avoid 8 0 0 0 = true := by decide +kernel

noncomputable def marks (S : Bag 8) : ℝ := if 2 ∈ S ∨ 3 ∈ S then 1 else 0

lemma monoMarks : is_monotone_valuation marks := by
  constructor
  · simp [marks]
  intro S T st
  unfold marks
  split
  · next h =>
      rw [if_pos (h.imp (@st 2) (@st 3))]
  · split <;> norm_num

lemma insufficient {S : Bag 8} (u : (2 : Fin 8) ∉ S) (v : (3 : Fin 8) ∉ S)
    (w : (0 : Fin 8) ∉ S ∨ (4 : Fin 8) ∉ S) :
    ¬ is_alpha_eefx_bundle marks 3 1 S := by
  rintro ⟨Y,_,all,ok⟩
  have pick (g : Fin 8) (ng : g ∉ S) : ∃ i, g ∈ Y i := by
    have p : g ∈ univ.biUnion Y := by rw [all]; simp [ng]
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp p
    exact ⟨i,hi⟩
  have alone (i) (h : (2 : Fin 8) ∈ Y i ∨ (3 : Fin 8) ∈ Y i)
      (g) (hg : g ∈ Y i) : g = 2 ∨ g = 3 := by
    by_contra! ne
    have good : (2 : Fin 8) ∈ (Y i).erase g ∨ (3 : Fin 8) ∈ (Y i).erase g := by
      simp only [mem_erase]
      grind
    have t := ok i g hg
    rw [one_mul,show marks S = 0 by simp [marks,u,v],
      show marks ((Y i).erase g) = 1 from if_pos good] at t
    norm_num at t
  obtain ⟨i,hi⟩ := pick 2 u
  obtain ⟨j,hj⟩ := pick 3 v
  have ne : i ≠ j := by
    rintro rfl
    have e : (3 : Fin 8) ∈ (Y i).erase 2 := mem_erase.mpr ⟨by decide,hj⟩
    have t := ok i 2 hi
    rw [one_mul,show marks S = 0 by simp [marks,u,v],
      show marks ((Y i).erase 2) = 1 from if_pos (Or.inr e)] at t
    norm_num at t
  have outside (g) (ng : g ∉ S) : g = 2 ∨ g = 3 := by
    obtain ⟨k,hk⟩ := pick g ng
    have h : k = i ∨ k = j := by omega
    rcases h with rfl|rfl
    · exact alone k (Or.inl hi) g hk
    · exact alone k (Or.inr hj) g hk
  rcases w with e|e
  · exact (by decide : ¬ ((0 : Fin 8) = 2 ∨ (0 : Fin 8) = 3)) (outside 0 e)
  · exact (by decide : ¬ ((4 : Fin 8) = 2 ∨ (4 : Fin 8) = 3)) (outside 4 e)

end RivalForward
open EpistemicTriple RivalForward

theorem epistemic_independent_forward_obstruction :
    ∃ a b c f : Row 8, is_monotone_valuation a ∧ is_monotone_valuation b ∧
      is_monotone_valuation c ∧ is_monotone_valuation f ∧
      (∀ S, f S = if (2 : Fin 8) ∈ S ∨ (3 : Fin 8) ∈ S then 1 else 0) ∧ ¬ Exact a b c ∧
      ∀ Q H K P C, Split Q H K → Seat c Q H K → Seat b K Q H → Safe a H K →
        Split Q P C → Safe a P Q → Safe b C Q →
        (2 : Fin 8) ∉ H ∧ (3 : Fin 8) ∉ H ∧ ¬ is_alpha_eefx_bundle f 3 1 H := by
  refine ⟨row 0,row 1,row 2,marks,mono 0,mono 1,mono 2,monoMarks,fun _ => rfl,?_,?_⟩
  · rintro ⟨H,K,Q,d,h,k,q⟩
    exact (facts d).2.2.1 ⟨h,k,q⟩
  intro Q H K P C d q k h s p w
  have t := CutFailure.swept d.swap.last avoid avoided
  have r := (facts s.swap.last).2.1 p w
  have kh := (seat 1 K H Q).mp k.flip
  have qh := (seat 2 Q H K).mp q
  have hk := (safe 0 H K).mp h
  simp [avoid,r,kh,qh,hk] at t
  have out (g : Fin 8) (l : (CutFailure.code H).testBit g.val = false) : g ∉ H := by
    intro e
    exact Bool.false_ne_true (l.symm.trans ((CutFailure.bit H g).mpr e))
  exact ⟨out 2 t.1.1,out 3 t.1.2,insufficient (out 2 t.1.1) (out 3 t.1.2)
    (t.2.imp (fun e => out 0 (by simpa using e)) (out 4))⟩
