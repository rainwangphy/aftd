import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticTurnOfBalancedIntersections
import AFTD.Kb.Tcs.QuarticTurnIntersectionResidue
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticTriangleEdgePins
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.QuarticBinaryTransitionCongruence
import AFTD.Kb.Tcs.QuarticSelfDualLineCount
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Wt

/-!
# quartic_turn_balance_iff_odd_slice

Topic: graphs   Node: 313126a15b43

Provenance: helper lemma. OP-3798. IN-2306. Strengthens the counting step of quartic_turn_of_balanced_intersections to an equivalence for any predicate. See quartic_turn_balanced_edge_tests and experiments 72903, 72904 and 72907.

Let G be a connected simple 4-regular graph on at least five vertices. Suppose the number of unordered partitions into two spanning trees after deleting v is two modulo four. Fix distinct edges p,s,t incident to v and a nonzero even vertex mask r missing v. Consider even edge words avoiding p,s and containing t. Mark them by any predicate on even words avoiding p. Count ordered pairs with intersection boundary r, once with both words marked and once with both unmarked. These counts agree modulo four if and only if an odd number of marked words give decompositions into two connected spanning 2-regular graphs.
-/

namespace Q3798TurnParity
open Q3798Graph Q3798Plane Q3798Fourier Finset
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 3200

variable {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4)
    (hc : G.Connected) (p s t : G.edgeSet)

include reg hc in
lemma row_one (v : I)
    (hp : p∈star G v) (hs : s∈star G v) (ht : t∈star G v)
    (ps : p≠s) (pt : p≠t) (st : s≠t)
    (r : I → F) (rv : r v=0) (rs : ∑ i,r i=0)
    (x : pinned G p) (xs : x.val s=0) (xt : x.val t=1)
    (goodx : dec x.val∈parts G tour) :
    (∑ y : pinned G p,
      if (y.val s=0 ∧ y.val t=1) ∧ bd G (x.val*y.val)=r then 1 else (0:ℕ)) = 1 := by
  classical
  let C := coding G reg p hc
  have good : Q3798Plane.good C x := (good_parts G reg p hc x).mpr goodx
  have nx : x≠0 := by intro a; subst x; exact zero_ne_one xt
  have K : (univ.filter fun y => compat (C.X x) (C.X y)) = {x,0} := by
    apply eq_of_subset_of_card_le _ _ |>.symm
    · intro y hy
      rw [mem_insert,mem_singleton] at hy
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rcases hy with rfl|rfl
      · intro i; exact det_self _
      · intro i; rw [c0]; simp [det]
    · have eq := good.2
      rw [sum_boole,Nat.cast_id] at eq
      rw [eq,card_pair nx]
  let B := fun y : pinned G p => bd G (x.val*y.val)
  let L := fun y : pinned G p => B y + Pi.single v (y.val t)
  have recover (y : pinned G p) (u : I → F) (a : F) (hu : ∑ i,u i=0)
      (eq : L y = u + Pi.single v a) : y.val t=a ∧ B y=u := by
    have w := congrArg (fun f : I → F => ∑ i,f i) eq
    have wt : y.val t=a := by
      simpa [L,B,sum_add_distrib,bd_sum,hu,Pi.single_apply] using w
    refine ⟨wt,add_right_cancel (b:=Pi.single v a) ?_⟩
    simpa only [L,wt] using eq
  have li : Function.Injective L := by
    intro y z e
    obtain ⟨et,eb⟩ := recover y (B z) (z.val t) (bd_sum G _) e
    have q : compat (C.X x) (C.X (y+z)) := by
      have q0 : B (y+z)=0 := by
        change bd G (x.val*(y.val+z.val))=0
        rw [mul_add,bd_add]
        change B y+B z=0
        rw [eb,dbl]
      intro i
      rw [show det (C.X x i) (C.X (y+z) i)=B (y+z) i from
        local_det G reg _ _ (pin_bd G p x) (pin_bd G p (y+z)) i,q0]
      rfl
    have hy : y+z∈({x,0} : Finset (pinned G p)) := by
      rw [←K]
      exact mem_filter.mpr ⟨mem_univ _,q⟩
    rw [mem_insert,mem_singleton] at hy
    rcases hy with h|h
    · have en : (y+z).val t=0 := by change y.val t+z.val t=0; rw [et,dbl]
      rw [h,xt] at en
      exact (one_ne_zero en).elim
    exact add_right_cancel (h.trans (dbl z).symm)
  have bij : Function.Bijective L := by
    apply (Fintype.bijective_iff_injective_and_card L).mpr
    exact ⟨li,by rw [order G reg p hc,Fintype.card_fun,ZMod.card]⟩
  obtain ⟨y,hy⟩ := bij.2 (r+Pi.single v 1)
  obtain ⟨yt,yb⟩ := recover y r 1 rs hy
  have local0 := (pin_local G reg p hc v s t hp hs ht ps pt st).1
  have ny : C.X y v≠0 := by
    intro h
    exact one_ne_zero (yt.symm.trans ((local0 y).mp h).2)
  have xy : det (C.X x v) (C.X y v)=0 :=
    (local_det G reg _ _ (pin_bd G p x) (pin_bd G p y) v).trans
      ((congrFun yb v).trans rv)
  have eq := (by decide : ∀ u w : P, u≠0 → w≠0 → det u w=0 → u=w)
    _ _ (good.1 v) ny xy
  have zz : C.X (x+y) v=0 := by rw [C.ad,Pi.add_apply,eq,dbl]
  have ys := ((local0 (x+y)).mp zz).1
  change x.val s+y.val s=0 at ys
  rw [xs,zero_add] at ys
  rw [sum_boole,Nat.cast_id]
  have f : (univ.filter fun z : pinned G p =>
        (z.val s=0 ∧ z.val t=1) ∧ bd G (x.val*z.val)=r)={y} := by
    ext z
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · rintro ⟨⟨_,a⟩,b⟩
      apply li
      have h : B z=r := b
      rw [hy]
      simp only [L,h,a]
    · rintro rfl
      exact ⟨⟨ys,yt⟩,yb⟩
  rw [f,card_singleton]

end Q3798TurnParity

open Q3798Graph Q3798Fourier Finset in
open scoped Classical in
theorem quartic_turn_balance_iff_odd_slice {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4)
    (hc : G.Connected) (n : 5 ≤ Fintype.card I)
    (v : I) (p s t : G.edgeSet)
    (hp : p∈star G v) (hs : s∈star G v) (ht : t∈star G v)
    (ps : p≠s) (pt : p≠t) (st : s≠t)
    (r : I → F) (rv : r v=0) (rs : ∑ i,r i=0) (nr : r≠0)
    (m : Nat.card (unord (drop G v) SimpleGraph.IsTree)%4=2)
    (h : pinned G p → Prop) :
    let D := fun x y : pinned G p =>
        (x.val s=0 ∧ x.val t=1) ∧ (y.val s=0 ∧ y.val t=1) ∧ bd G (x.val*y.val)=r
    ((∑ x,∑ y, if D x y ∧ h x ∧ h y then 1 else (0:ℕ)) % 4 =
      (∑ x,∑ y, if D x y ∧ ¬ h x ∧ ¬ h y then 1 else (0:ℕ)) % 4) ↔
    (∑ x : pinned G p, if x.val s=0 ∧ x.val t=1 ∧ h x ∧ dec x.val∈parts G tour
      then 1 else (0:ℕ)) % 2 = 1 := by
  classical
  let D := fun x y : pinned G p =>
    (x.val s=0 ∧ x.val t=1) ∧ (y.val s=0 ∧ y.val t=1) ∧ bd G (x.val*y.val)=r
  have sym (x y) : D y x ↔ D x y := by
    simp only [D,mul_comm y.val x.val]
    tauto
  have mass : (∑ x,∑ y, if D x y then 1 else (0:ℕ))%4=2 :=
    (quartic_turn_intersection_residue G reg hc n v p s t hp hs ht ps pt st r rv rs nr).trans m
  let w := fun x y => if h x ∧ D x y then 1 else (0:ℕ)
  have pair (x y) : (if D x y then 1 else (0:ℕ)) +
      (if D x y ∧ h x ∧ h y then 1 else 0) =
      (if D x y ∧ ¬ h x ∧ ¬ h y then 1 else 0) + (w x y+w y x) := by
    by_cases a : h x <;> by_cases b : h y <;> by_cases c : D x y <;> simp [w,sym x y,a,b,c]
  have add := sum_congr (s₁:=univ) (s₂:=univ) rfl fun x _ =>
    sum_congr (s₁:=univ) (s₂:=univ) rfl fun y _ => pair x y
  simp only [sum_add_distrib] at add
  have flip : (∑ x,∑ y,w y x) = ∑ x,∑ y,w x y := sum_comm
  rw [flip] at add
  let f := fun x : pinned G p =>
    if x.val s=0 ∧ x.val t=1 ∧ h x ∧ dec x.val∈parts G tour then 1 else (0:ℕ)
  have par (x) : ((∑ y,w x y : ℕ) : ZMod 2) = (f x : ZMod 2) := by
    by_cases a : x.val s=0
    · by_cases b : x.val t=1
      · by_cases k : h x
        · by_cases g : dec x.val∈parts G tour
          · simpa only [f,w,D,a,b,k,g,true_and,ite_true] using
              congrArg (Nat.cast (R:=ZMod 2))
                (Q3798TurnParity.row_one G reg hc p s t v hp hs ht ps pt st r rv rs x a b g)
          · have even := not_not.mp (mt (Q3798Boundary.extract G reg hc p s t n v
              hp hs ht ps pt st r x a b) g)
            have z := (ZMod.natCast_eq_zero_iff _ 2).mpr even
            simpa only [f,w,D,a,b,k,g,true_and,ite_false,Nat.cast_zero] using z
        simp [f,w,k]
      simp [f,w,D,b]
    simp [f,w,D,a]
  have e : (∑ x,∑ y,w x y)%2 = (∑ x,f x)%2 := by
    change Nat.ModEq 2 _ _
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_sum,Nat.cast_sum (f:=f)]
    exact sum_congr rfl fun x _ => par x
  have arithmetic (A B C W Z : ℕ) (u : A%4=2) (j : A+B=C+(W+W)) (i : W%2=Z%2) :
      (B%4=C%4 ↔ Z%2=1) := by omega
  exact arithmetic _ _ _ _ _ mass add e
