import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440ProperCutSwitch
import AFTD.Kb.Tcs.Op3440ComponentSignatureObstruction
import AFTD.Kb.Tcs.Op3440IncidentParitySpace
import AFTD.Kb.Tcs.Op3440BlueTwinReduction
import AFTD.Kb.Tcs.Op3440CommonTrackModel
import AFTD.Kb.Tcs.Op3440SwitchingIncidenceTest
import AFTD.Kb.Tcs.Op3440LinkSignatureExchange
import AFTD.Kb.Tcs.Op3440MatchingSupport
import AFTD.Kb.Tcs.Op3440Cover33Orders
import AFTD.Kb.Tcs.Op3440Cover33Opposed
import AFTD.Kb.Tcs.Op3440Cover33Blocked
import AFTD.Kb.Tcs.Op3440Cover33Simple
import AFTD.Kb.Tcs.Op3440PinnedTourParity
import AFTD.Kb.Tcs.F

/-!
# not_op3440_simple_exclusive_covers

Topic: graphs   Node: 0302907734ba

Provenance: original. Related work: OP-3440, arXiv:2612.14683 Conjecture 1 and Section 2. Campaign session 9. Refutation of an attempted strengthening of op3440_positive_rank_simple_forced motivated by the uniform plane identity. Computed in 65546–51. The stronger claim would exclude the uniform cover even without an odd moment.

There exist n ≥ 3, two cyclic orders s : Bool → Fin n → Fin n without a proper four-track cut (simpleOrders s), directed tracks x and y in Bool × Fin n with distinct first coordinates, and Boolean track labels A,L satisfying all three conditions of OP3440.CoverCase. The link (x,y) cannot turn (noTurn s x y). Every valid complementary decomposition gives x and y opposite colors (opposed s x y). Finally threeCircuits s x y A L holds. The A-true tracks form one Hamilton cycle and the A-false tracks form two circuits on disjoint parts spanning all sites, with x on the L-true circuit and y on the L-false circuit. Precisely, A vanishes at x,y, L takes values true and false there respectively, L vanishes where A holds, and each A color occurs twice at every site. L is locally constant on incident tracks of each A color. Any binary field label locally constant within each A color is constant on every (A,L) class.
-/

namespace OP3440.CoverCase
open Finset OP3440.Cord OP3440.Shade

abbrev simpleOrders {n : ℕ} (s : Bool → Fin n → Fin n) : Prop :=
  Orders s ∧
      (∀ b : Fin n → Bool, (∀ d, 2 ≤ (univ.filter fun i => b i=d).card) →
        (univ.filter fun e : Bool × Fin n => b e.2 ≠ b (s e.1 e.2)).card ≠ 4)

abbrev noTurn {n : ℕ} (s : Bool → Fin n → Fin n) (x y : Bool × Fin n) : Prop :=
  (∀ H, ¬ Flag.Turn (stars s) {(x,y)} Prod.fst Prod.snd H)

abbrev opposed {n : ℕ} (s : Bool → Fin n → Fin n) (x y : Bool × Fin n) : Prop :=
  (∀ F, Sig.valid s F → F x ≠ F y)

abbrev threeCircuits {n : ℕ} (s : Bool → Fin n → Fin n) (x y : Bool × Fin n)
    (A L : Bool × Fin n → Bool) : Prop :=
  A x=false ∧ A y=false ∧ L x=true ∧ L y=false ∧
      (∀ e, A e=true → L e=false) ∧
      (∀ v d, (atColor (stars s) A v d).card=2) ∧
      (∀ v, ∀ e ∈ stars s v, ∀ f ∈ stars s v, A e=A f → L e=L f) ∧
      (∀ B : Bool × Fin n → ZMod 2, (∀ v, Seam.Meets (stars s) A B v) →
        ∀ e f, A e=A f → L e=L f → B e=B f)

end OP3440.CoverCase

set_option maxHeartbeats 13500000
set_option maxRecDepth 5500
namespace OP3440.Check33
open Finset Shade Trace Cord

def cy := color 37386931592128838643
def line := color 82999933763108864
def par (e : E) := edge ((2622600231786810774724247353183608345435219875673517558611757176350059872678010939626063626574217139464670380430890834898073331375914139648 >>> (ix e * 7)) % 128)
def site (e : E) := Fin.ofNat 33 ((71612226749964370145930179379811272667689233527373370666075748291539592033416716428502950122798672186187716361729089600 >>> (ix e * 6)) % 64)
def ht (e : E) := (20372694865713304257354113611766992180677979406958258601171238646915961191722823887986913005416933462124350075660165184 >>> (ix e * 6)) % 64

def tip (a b : Bool) : E := if a then (false,0) else if b then (true,23) else (false,32)
lemma chains : ∀ e, e = tip (cy e) (line e) ∨
    ((e.2=site e ∨ dst e=site e) ∧ ((par e).2=site e ∨ dst (par e)=site e) ∧
     cy e=cy (par e) ∧ line e=line (par e) ∧ ht (par e)<ht e) := by decide +kernel

lemma connected (B : E → ZMod 2) (he : ∀ v, Seam.Meets (stars s) cy B v)
    (e f : E) (a : cy e=cy f) (b : line e=line f) : B e=B f := by
  have key : ∀ n, ∀ x, ht x < n → B x=B (tip (cy x) (line x)) := by
    intro n
    induction n with
    | zero => intro x hx;omega
    | succ n ih =>
      intro x hx
      rcases chains x with h|⟨ax,ay,eq,ey,lt⟩
      · exact congrArg B h
      rw [he _ _ ((inc _ _).mpr ax) _ ((inc _ _).mpr ay) eq,ih (par x) (by omega),eq,ey]
  exact (key _ e (Nat.lt_succ_self _)).trans (by rw [a,b];exact (key _ f (Nat.lt_succ_self _)).symm)

lemma splitAt : ∀ v, ∀ e ∈ stars s v, ∀ f ∈ stars s v,
    cy e=cy f → line e=line f := by decide +kernel

end OP3440.Check33

open OP3440 OP3440.CoverCase in
theorem not_op3440_simple_exclusive_covers :
    ∃ (n : ℕ) (_ : 3 ≤ n) (s : Bool → Fin n → Fin n) (x y : Bool × Fin n)
        (A L : Bool × Fin n → Bool),
      simpleOrders s ∧ x.1 ≠ y.1 ∧ noTurn s x y ∧ opposed s x y ∧ threeCircuits s x y A L := by
  exact ⟨33,by decide,Check33.s,(true,23),(false,32),Check33.cy,Check33.line,
    ⟨op3440_cover33_orders,op3440_cover33_simple⟩,by decide,op3440_cover33_blocked,op3440_cover33_opposed,⟨
    by decide,by decide,by decide,by decide,by decide +kernel,by decide +kernel,
    Check33.splitAt,Check33.connected⟩⟩
