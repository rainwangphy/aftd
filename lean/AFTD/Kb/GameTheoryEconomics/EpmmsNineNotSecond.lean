import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitTrappedExists
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitSecondPartition
import AFTD.Kb.GameTheoryEconomics.EpmmsNoReverseHard
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.Tcs.Rate
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.V

/-!
# epmms_nine_not_second

Topic: fair_division   Node: 7e95cecae467

Provenance: helper lemma. Helper for OP-3130. Compare arXiv:2612.06515 Section 6 and arXiv:2612.28336 Section 3. Insertion by two alternative deletions.

The specified voter and split pieces used to prove epmms_split_trapped_exists fail the additional condition of epmms_split_second_partition.
-/

set_option maxHeartbeats 3500000
set_option maxRecDepth 3000
open E3130 E3130.Spare E3130.Obstacle E3130.Turn Finset
namespace E3130.Nine
variable {P Q R : Bag}

def completes9 (x c : ℕ) :=
  let r := 511 ^^^ (x ||| c)
  c &&& r = 0 ∧ c &&& x = 0 ∧ r &&& x = 0 ∧ c ||| r ||| x = 511 ∧
    95420 ≤ mass c ∧ 95420 ≤ mass r

instance (x c : ℕ) : Decidable (completes9 x c) := by unfold completes9; dsimp; infer_instance

def lowTable (x : ℕ) : Bool :=
  decide (mass x < 95420 → x = 147 ∨ x = 292 ∨ completes9 x 72 ∨ completes9 x 384 ∨ completes9 x 112)

lemma allLows : allBits lowTable 9 511 0 = true := by decide +kernel

lemma lowHead (d : hardAt profile 0 P Q R small) :
    P = headSet 147 ∨ P = headSet 292 := by
  have e : indexed (1 : Fin 4) 0 2 3 := by unfold indexed; decide
  have pl := d.low nonneg e
  have pk : headSet (key P) = P := by rw [head_key,inter_eq_left.mpr (inside d.1)]
  have pm : mass (key P) < 95420 := by
    change worth rate P < worth rate small at pl
    rw [← pk,mass_of,sum_small] at pl
    exact_mod_cast pl
  have bad {c : ℕ} (h : completes9 (key P) c) : False := by
    let r := 511 ^^^ (key P ||| c)
    obtain ⟨cr,cp,rp,tot,lc,lr⟩ := h
    have z : four (headSet c) (headSet r) P small := by
      have zz := baseFour cr cp rp tot
      rw [pk] at zz
      exact zz
    have wc : worth (profile 0) small ≤ worth (profile 0) (headSet c) := by
      change worth rate small ≤ worth rate _
      rw [sum_small,mass_of]
      exact_mod_cast lc
    have wr : worth (profile 0) small ≤ worth (profile 0) (headSet r) := by
      change worth rate small ≤ worth rate _
      rw [sum_small,mass_of]
      exact_mod_cast lr
    have t := upperPair nonneg e 0 z (pl.le.trans wc) (pl.le.trans wr) wc wr
    have h' : headSet c ∪ headSet r = R ∪ Q := by
      ext g
      have m1 := z g
      have m2 := d.1 g
      simp only [mem_union]
      grind
    rw [h'] at t
    exact d.2.2.2.2.2 t
  have z := allBits_ok allLows (lowMask (bound P)) (bound P)
  rw [Nat.zero_or,lowTable,decide_eq_true_eq] at z
  rcases z pm with p|p|h|h|h
  · exact .inl (pk.symm.trans (congrArg headSet p))
  · exact .inr (pk.symm.trans (congrArg headSet p))
  · exact (bad h).elim
  · exact (bad h).elim
  exact (bad h).elim

lemma noCross : ¬crossHard profile 0 small := by
  rintro ⟨P,Q,R,U,V,W,d,f,h,_,_,_⟩
  have a : P ≠ U := by rintro rfl; exact h.2.1 f.1.dj
  have b : P ≠ V := by rintro rfl; exact h.1 f.1.dj.symm
  have c : U ≠ V := by
    rintro rfl
    have n : U = ∅ := disjoint_self.mp f.1.dj
    exact h.1 (by simp [n])
  have l := lowHead d
  have m := lowHead f
  have n := lowHead f.flip
  grind
end E3130.Nine
open E3130.Nine

theorem epmms_nine_not_second :
    ¬E3130.Turn.second E3130.Nine.profile 0 (E3130.Nine.headSet 168) E3130.Nine.small := by
  intro h
  have p : four (headSet 69) (headSet 274) (headSet 168) small := by
    apply baseFour <;> decide
  apply (h.resolve_left E3130.Nine.noCross).2 _ _ p
  change fineSide rate _ _ _ _
  unfold fineSide
  rw [mass_of,mass_of,mass_of,sum_small]
  have a : mass 69 = 97474 := by decide
  have b : mass 274 = 96902 := by decide
  have x : mass 168 = 96148 := by decide
  rw [a,b,x]
  refine ⟨by norm_num,by norm_num,?_⟩
  intro g t
  rw [E3130.Nine.unit g (mem_sdiff.mp t).2]
  norm_num
