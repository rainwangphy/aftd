import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockTailBudget
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints

/-!
# condorcet_clock_tail_terminal

Topic: social_choice   Node: 3b0039fe3cb1

Provenance: helper lemma. OP-4157, harvest IN-2926. IN-2737, experiment 77904, state/campaigns/condorcet_four_tools/clock_tail.md. Existing comparison for condorcet_clock_private_drift.

For feasible moment vectors the terminal price at common activation 1−Y plus 3/200000 is at most the branch gain times Y times the difference of Y·0.58³ and the branch offset, for 0.58 ≤ Y ≤ 1.
-/

namespace ClockTail
noncomputable section
set_option maxHeartbeats 34000000
set_option maxRecDepth 24000

def base (x y z w : ℝ) : Mark :=
  ⟨x+y+z+w, 21/50*(y+z+w), 21/50*(z+w), 21/50*w⟩

def feasible (a : Mark) := a.s = 1 ∧ a.x ≤ 21/50 ∧ a.y ≤ a.x ∧ a.z ≤ a.y ∧ 0 ≤ a.z

lemma decomp {a : Mark} (ok : feasible a) :
    ∃ x y z w, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w ∧ a = base x y z w := by
  obtain ⟨sa,l,xy,yz,zp⟩ := ok
  refine ⟨1-50/21*a.x,50/21*(a.x-a.y),50/21*(a.y-a.z),50/21*a.z,
    by linarith,by linarith,by linarith,by linarith,?_⟩
  cases a
  simp only [base,Mark.mk.injEq] at *
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

def diff (B i j : Bool) (a b c : Mark) :=
  gain B*weight i*(weight j*low^3*a.s*b.s*c.s -
    ClockEcho.delta B*a.s*b.s*c.s) -
    offer B i 1 (1-weight j) a b c - eps*a.s*b.s*c.s

lemma corner (B : Bool) (x y z w l m n r u v p q : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hl : 0 ≤ l) (hm : 0 ≤ m) (hn : 0 ≤ n) (hr : 0 ≤ r)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    let a := base x y z w
    let b := base l m n r
    let c := base u v p q
    0 ≤ diff B false false a b c ∧
    0 ≤ diff B true true a b c ∧
    0 ≤ diff B false true a b c + diff B true false a b c := by
  cases B <;> refine ⟨?_,?_,?_⟩ <;>
    simp only [diff,base,offer,list00,list01,list10,list11,weight,gain,
      low,eps,sym,ClockEcho.delta,ClockEcho.room,ClockQuad.β,Bool.false_eq_true,if_false,if_true] <;>
    ring_nf <;> positivity

lemma diff_good (B : Bool) (a b c : Mark) (ha : feasible a) (hb : feasible b) (hc : feasible c) :
    0 ≤ diff B false false a b c ∧ 0 ≤ diff B true true a b c ∧
    0 ≤ diff B false true a b c + diff B true false a b c := by
  obtain ⟨x,y,z,w,hx,hy,hz,hw,rfl⟩ := decomp ha
  obtain ⟨l,m,n,r,hl,hm,hn,hr,rfl⟩ := decomp hb
  obtain ⟨u,v,p,q,hu,hv,hp,hq,rfl⟩ := decomp hc
  exact corner B x y z w l m n r u v p q hx hy hz hw hl hm hn hr hu hv hp hq

lemma offer_lin (B i : Bool) (a b c : Mark) (t : ℝ) :
    offer B i 1 t a b c = offer B i 1 0 a b c +
      t*(offer B i 1 1 a b c - offer B i 1 0 a b c) := by
  cases B <;> cases i <;> simp only [offer,list00,list01,list10,list11,
    Bool.false_eq_true,if_false,if_true] <;> ring

lemma offer_mean (B i : Bool) (a b c : Mark) (Y : ℝ) :
    offer B i 1 (1-Y) a b c = mix Y (offer B i 1 (1-low) a b c) (offer B i 1 0 a b c) := by
  rw [offer_lin B i a b c (1-Y),offer_lin B i a b c (1-low)]
  unfold mix low
  ring

end
end ClockTail
open ClockTail
set_option maxHeartbeats 6000000

theorem condorcet_clock_tail_terminal
    (B : Bool) (Y : ℝ) (yl : 58/100 ≤ Y) (yh : Y ≤ 1)
    (a b c : Mark) (ha : feasible a) (hb : feasible b) (hc : feasible c) :
    price B Y (1-Y) a b c + eps ≤
      gain B*Y*(Y*(58/100)^3-ClockEcho.delta B) := by
  obtain ⟨p,q,r⟩ := diff_good B a b c ha hb hc
  have t := sub_nonneg.mpr (show low ≤ Y from yl)
  have s := sub_nonneg.mpr yh
  have z := add_nonneg (add_nonneg (mul_nonneg (sq_nonneg (1-Y)) p)
    (mul_nonneg (sq_nonneg (Y-low)) q)) (mul_nonneg (mul_nonneg s t) r)
  simp only [diff,ha.1,hb.1,hc.1,ClockTail.weight,low,Bool.false_eq_true,if_true,if_false,
    sub_self] at z
  rw [price,offer_mean B false a b c Y,offer_mean B true a b c Y]
  unfold mix low
  apply sub_nonneg.mp
  exact (mul_nonneg (show (0:ℝ) ≤ 2500/441 by norm_num) z).trans_eq (by ring)
