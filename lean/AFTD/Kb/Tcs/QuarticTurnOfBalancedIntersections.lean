import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticTurnIntersectionResidue
import AFTD.Kb.Tcs.QuarticTriangleEdgePins
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.QuarticBinaryTransitionCongruence
import AFTD.Kb.Tcs.QuarticSelfDualLineCount
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.F

/-!
# quartic_turn_of_balanced_intersections

Topic: graphs   Node: 736f63d81b65

Provenance: helper lemma. OP-3798, proposed here from op3440_pinned_tour_parity. Compare arXiv:2304.05299 Theorem 5.17 for the tree count and https://www.dpmms.cam.ac.uk/~agt2/HC.pdf Theorem 2.1 for edge-pair parity. The difference of the two within-class counts equals the difference of the two degree sums. The turn congruence forces both degree sums odd. At a vertex of odd degree no nonzero compatible translation preserving the pins is possible. Thus its full compatible kernel consists of zero and itself. Use the existing pinned-word criterion.

In a connected simple quartic graph on at least five vertices with two-tree count two modulo four after deleting v, prescribe three distinct incident edges p,s,t. On the even binary edge functions zero at p and s and one at t, join x,y when their intersection has the specified nonzero even boundary r avoiding v. For any predicate on words pinned to zero at p, suppose the ordered adjacency counts within the predicate and within its complement agree modulo four. Then a word satisfying the predicate and this prescription gives a Hamilton decomposition by its two color classes.
-/

open Finset
set_option maxHeartbeats 3600000
set_option maxRecDepth 3600
namespace Q3798Boundary
open Q3798Fourier Q3798Graph Q3798Plane
open scoped Classical
noncomputable section

lemma balance {V : Type} [Fintype V] (D : V → V → Prop) [DecidableRel D] (h : V → Prop)
    (sym : ∀ x y,D x y → D y x)
    (cnt : (∑ x,∑ y, if D x y then 1 else (0:ℕ)) % 4=2)
    (eq : (∑ x,∑ y, if D x y ∧ h x ∧ h y then 1 else (0:ℕ)) % 4 =
          (∑ x,∑ y, if D x y ∧ ¬ h x ∧ ¬ h y then 1 else (0:ℕ)) % 4) :
    ∃ x, h x ∧ ¬ 2 ∣ (∑ y, if D x y then 1 else (0:ℕ)) := by
  let w (x y : V) := if h x ∧ D x y then 1 else (0:ℕ)
  have e (x y : V) : (if D x y then 1 else (0:ℕ)) +
      (if D x y ∧ h x ∧ h y then 1 else 0) =
      (if D x y ∧ ¬ h x ∧ ¬ h y then 1 else 0) + (w x y+w y x) := by
    have d : D y x ↔ D x y := ⟨sym y x,sym x y⟩
    by_cases a : h x <;> by_cases b : h y <;> by_cases c : D x y <;> simp [w,d,a,b,c]
  have add := sum_congr (s₁:=univ) (s₂:=univ) rfl fun x _ =>
    sum_congr (s₁:=univ) (s₂:=univ) rfl fun y _ => e x y
  simp only [sum_add_distrib] at add
  have flip : (∑ x,∑ y,w y x) = ∑ x,∑ y,w x y := sum_comm
  rw [flip] at add
  by_contra! no
  have k : 2 ∣ ∑ x,∑ y,w x y := by
    apply dvd_sum
    intro x _
    by_cases b : h x
    · simpa only [w,b,true_and] using no x b
    simp [w,b]
  omega

variable {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4)
    (hc : G.Connected) (p s t : G.edgeSet)

include hc reg in
lemma extract (n : 5 ≤ Fintype.card I)
    (v : I) (hp : p∈star G v) (hs : s∈star G v) (ht : t∈star G v)
    (ps : p≠s) (pt : p≠t) (st : s≠t)
    (r : I → F) (x : pinned G p) (a : x.val s=0) (b : x.val t=1)
    (odd : ¬ 2 ∣ (∑ y : pinned G p,
      if (y.val s=0 ∧ y.val t=1) ∧ bd G (x.val*y.val)=r then 1 else (0:ℕ))) :
    dec x.val∈parts G tour := by
  have nx : x≠0 := by intro e;subst x;exact zero_ne_one b
  let C := coding G reg p hc
  have alone (z : pinned G p) (h : compat (C.X x) (C.X z))
      (d : z.val t=0) : z=0 := by
    by_contra nz
    apply odd
    have e := (pin_local G reg p hc v s t hp hs ht ps pt st).2 x z a
      (by rw [b];exact one_ne_zero) h
    have k : bd G (x.val*z.val)=0 := by
      funext i
      rw [←local_det G reg x.val z.val (pin_bd G p x) (pin_bd G p z)]
      exact h i
    have c (y : pinned G p) : bd G (x.val*(y+z).val) = bd G (x.val*y.val) := by
      change bd G (x.val*(y.val+z.val))=_
      rw [mul_add,bd_add,k,add_zero]
    rw [←ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    apply pair_off _ nz
    intro y
    simp only [c]
    simp [e,d]
  have uniq (z : pinned G p) : compat (C.X x) (C.X z) ↔ z=0 ∨ z=x := by
    constructor
    · intro k
      rcases (by decide : ∀ t:F,t=0 ∨ t=1) (z.val t) with l|l
      · exact Or.inl (alone z k l)
      right
      have w : compat (C.X x) (C.X (z+x)) := by
        intro i
        rw [C.ad,Pi.add_apply,det_add,det_self,k i,zero_add]
      have h := alone (z+x) w (by change z.val t+x.val t=0;rw [l,b,dbl])
      exact add_right_cancel (h.trans (dbl x).symm)
    rintro (rfl|rfl)
    · intro i;rw [c0];simp [det]
    · intro i;rw [det_self]
  apply parts_of_two G reg p hc n x nx
  have e : (univ.filter fun z => compat (C.X x) (C.X z))={x,0} := by
    ext z;simp [uniq,or_comm]
  rw [sum_boole,Nat.cast_id,e,card_pair nx]

end
end Q3798Boundary

open Q3798Graph Q3798Fourier in
open scoped Classical in
theorem quartic_turn_of_balanced_intersections {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4)
    (hc : G.Connected) (n : 5 ≤ Fintype.card I)
    (v : I) (p s t : G.edgeSet)
    (hp : p∈star G v) (hs : s∈star G v) (ht : t∈star G v)
    (ps : p≠s) (pt : p≠t) (st : s≠t)
    (r : I → F) (rv : r v=0) (rs : ∑ i,r i=0) (nr : r≠0)
    (m : Nat.card (unord (drop G v) SimpleGraph.IsTree)%4=2)
    (h : pinned G p → Prop)
    (equal : let D := fun x y : pinned G p =>
        (x.val s=0 ∧ x.val t=1) ∧ (y.val s=0 ∧ y.val t=1) ∧ bd G (x.val*y.val)=r
      (∑ x,∑ y, if D x y ∧ h x ∧ h y then 1 else (0:ℕ)) % 4 =
      (∑ x,∑ y, if D x y ∧ ¬ h x ∧ ¬ h y then 1 else (0:ℕ)) % 4) :
    ∃ x : pinned G p, x.val s=0 ∧ x.val t=1 ∧ h x ∧ dec x.val∈parts G tour := by
  classical
  let D := fun x y : pinned G p =>
    (x.val s=0 ∧ x.val t=1) ∧ (y.val s=0 ∧ y.val t=1) ∧ bd G (x.val*y.val)=r
  have sym (x y) : D x y → D y x := by
    rintro ⟨a,b,c⟩
    exact ⟨b,a,by rw [mul_comm];exact c⟩
  have mass : (∑ x,∑ y, if D x y then 1 else (0:ℕ))%4=2 := by
    have e := (quartic_turn_intersection_residue G reg hc n v p s t hp hs ht ps pt st r rv rs nr).trans m
    simpa only [D] using e
  obtain ⟨x,hx,k⟩ := Q3798Boundary.balance D h sym mass equal
  have a : x.val s=0 ∧ x.val t=1 := by
    by_contra q
    exact k (by simp [D,q])
  refine ⟨x,a.1,a.2,hx,Q3798Boundary.extract G reg hc p s t n v hp hs ht ps pt st r x a.1 a.2 ?_⟩
  simpa only [D,a,true_and] using k
