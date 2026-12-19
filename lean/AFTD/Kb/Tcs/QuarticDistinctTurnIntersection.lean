import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticIntersectionModEight
import AFTD.Kb.Tcs.QuarticTriangleEdgePins
import AFTD.Kb.Tcs.QuarticBinaryTransitionCongruence
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticDeletedRootMass
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.QuarticSelfDualLineCount
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Code

/-!
# quartic_distinct_turn_intersection

Topic: graphs   Node: cdabdd475793

Provenance: original. Related work: OP-3798. The distinct-turn companion to quartic_turn_intersection_residue. See also https://rainwangphy.github.io/aftd-platform/blog/2026-12-19-op-3798/ for that earlier result and https://arxiv.org/abs/2304.05299 Theorem 5.17 for the deleted-vertex tree count. Experiments 68750, 68799, 68811.

In a finite connected simple quartic graph G of order n at least five, fix distinct edges p,s,t at v and a binary vertex vector r with r(v)=1 and coordinate sum zero. Count ordered pairs X,Y of even edge sets avoiding p whose intersection has boundary r. Require X to avoid s and contain t, and Y to contain s and avoid t. Modulo four the result is (n−1) times the number of unordered partitions of G minus v into two spanning trees.
-/

open Finset
set_option maxHeartbeats 450000
set_option maxRecDepth 3500
namespace Q3798Eighth
open Q3798Graph Q3798Plane Q3798Fourier
open scoped Classical
noncomputable section
variable {V : Type} [AddCommGroup V] [Module F V] [Fintype V]
    (a : V → P) (b : V → V → Prop)

def part (i j : P) : ℕ := ∑ x,∑ y, if a x=i ∧ a y=j ∧ b x y then 1 else 0

lemma six (aa : ∀ x y, a (x+y)=a x+a y) (sym : ∀ x y,b x y ↔ b y x)
    (shear : ∀ x y,b x (y+x) ↔ b x y)
    (good : ∀ x y,b x y → a x≠0 ∧ a y≠0 ∧ a x≠a y) :
    (∑ x,∑ y, if b x y then 1 else (0:ℕ)) = 6*part a b (0,1) (1,0) := by
  let d (i j : P) (x y : V) := if a x=i ∧ a y=j ∧ b x y then 1 else (0:ℕ)
  have sw (i j) : part a b i j=part a b j i := by
    unfold part
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
      if_congr (by rw [sym y x];tauto) rfl rfl
  have sh (i j) : part a b i j=part a b i (j+i) := by
    refine sum_congr rfl fun x _ => Fintype.sum_equiv (Equiv.addRight x) _ _ ?_
    intro y
    by_cases h : a x=i <;> simp [h,aa,shear]
  let i : P := (0,1)
  let j : P := (1,0)
  let k : P := (1,1)
  have dec (x y : V) :
      (if b x y then 1 else (0:ℕ)) = d i j x y + d j i x y + d i k x y +
        d k i x y + d j k x y + d k j x y := by
    by_cases h : b x y
    · simp only [d,h,if_true,and_true]
      exact (by decide : ∀ u v : P, u≠0 ∧ v≠0 ∧ u≠v →
        (1:ℕ)=(if u=i ∧ v=j then 1 else 0)+(if u=j ∧ v=i then 1 else 0)+
        (if u=i ∧ v=k then 1 else 0)+(if u=k ∧ v=i then 1 else 0)+
        (if u=j ∧ v=k then 1 else 0)+(if u=k ∧ v=j then 1 else 0)) _ _ (good x y h)
    simp [h,d]
  simp_rw [dec,sum_add_distrib]
  change part a b i j + part a b j i + part a b i k + part a b k i + part a b j k +
      part a b k j = 6 * part a b i j
  have ik : part a b i k=part a b i j := by rw [sh i j,show j+i=k by decide]
  have jk : part a b j k=part a b j i := by rw [sh j i,show i+j=k by decide]
  rw [sw k i,sw k j,ik,jk,sw j i]
  omega

lemma mass_even {I : Type} [Fintype I] [DecidableEq I] (C : Code I V)
    (n : 5≤Fintype.card I) (v : I) : 2 * mass C v=0 := by
  rw [mass,mul_sum]
  refine sum_eq_zero fun x _ => ?_
  by_cases h : C.X x v=0
  · rw [if_pos h,←first_mass C n v x h]
    exact small_mark C x v h n
  rw [if_neg h,mul_zero]

lemma reduce6 (x h m : ℕ) (e : 2*(m:D)=0)
    (z : 6*(x:R)=2*(h:R)*(m:R)) : (x:D)=(h:D)*(m:D) := by
  have a : lift4 (3*(x:D))=lift4 ((h:D)*(m:D)) := by
    rw [show (3:D)=(↑(3:ℕ):D) by decide,←Nat.cast_mul,←Nat.cast_mul,lift_nat,lift_nat,
      Nat.cast_mul,Nat.cast_mul, Nat.cast_ofNat,←mul_assoc,←mul_assoc,
      show (2:R)*3=6 by decide]
    exact z
  have inj : Function.Injective lift4 := by
    intro x y
    exact (by decide : ∀ u v:D,lift4 u=lift4 v → u=v) x y
  exact (by decide : ∀ x h m:D,2*m=0 → 3*x=h*m → x=h*m) _ _ _ e (inj a)

end
end Q3798Eighth

open Finset Q3798Graph Q3798Fourier in
open scoped Classical in
theorem quartic_distinct_turn_intersection {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4)
    (hc : G.Connected) (n : 5≤Fintype.card I)
    (v : I) (p s t : G.edgeSet)
    (hp : p∈Q3798Graph.star G v) (hs : s∈Q3798Graph.star G v) (ht : t∈Q3798Graph.star G v)
    (ps : p≠s) (pt : p≠t) (st : s≠t)
    (r : I → F) (rv : r v=1) (rs : ∑ i,r i=0) :
    (∑ x : pinned G p, ∑ y : pinned G p,
      if (x.val s=0 ∧ x.val t=1) ∧ (y.val s=1 ∧ y.val t=0) ∧
        bd G (x.val*y.val)=r then 1 else (0:ℕ)) % 4 =
    ((Fintype.card I-1)*Nat.card (unord (drop G v) SimpleGraph.IsTree)) % 4 := by
  open Q3798Eighth Q3798Plane in
    let C := coding G reg p hc
    let a := fun x : pinned G p => (x.val s,x.val t)
    let b := fun x y : pinned G p => bd G (x.val*y.val)=r
    have sym (x y) : b x y ↔ b y x := by unfold b;rw [mul_comm]
    have sh (x y) : b x (y+x) ↔ b x y := by
      change bd G (x.val*(y.val+x.val))=r ↔ _
      rw [mul_add,bd_add,diagonal,add_zero]
    have nz (x y : pinned G p) (e : b x y) : a x≠0 := by
      intro h
      have z := (pin_local G reg p hc v s t hp hs ht ps pt st).1 x
      have j : C.X x v=0 := z.mpr (Prod.mk.inj h)
      have d : det (C.X x v) (C.X y v)=bd G (x.val*y.val) v :=
        local_det G reg _ _ (pin_bd G p x) (pin_bd G p y) v
      change bd G (x.val*y.val)=r at e
      rw [e,rv,j,show det 0 (C.X y v)=0 from (by decide : ∀ i:P,det 0 i=0) _] at d
      exact zero_ne_one d
    have aa (x y) : a (x+y)=a x+a y := rfl
    have g (x y) (e : b x y) : a x≠0 ∧ a y≠0 ∧ a x≠a y := by
      refine ⟨nz x y e,nz y x ((sym x y).mp e),fun h => ?_⟩
      apply nz (y+x) x ((sym x _).mp ((sh x y).mpr e))
      rw [aa,h,dbl]
    have eq := six a b aa sym sh g
    have nr : r≠0 := fun h => by rw [h] at rv;exact zero_ne_one rv
    have z := quartic_intersection_mod_eight G reg hc n v p hp r rs nr
    have e' : 6*(Q3798Eighth.part a b (0,1) (1,0):R) =
        2*((Fintype.card I-1:ℕ):R)*(Nat.card (unord (drop G v) SimpleGraph.IsTree):R) := by
      refine Eq.trans ?_ z
      rw [show (6:R)=(↑(6:ℕ):R) by decide,←Nat.cast_mul,←eq]
      simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      exact if_congr Iff.rfl rfl rfl
    have m := mass_even C n v
    rw [show mass C v=_ from graph_mass G reg hc p n v hp] at m
    have u := reduce6 _ _ _ m e'
    rw [←Nat.cast_mul] at u
    have w := (ZMod.natCast_eq_natCast_iff _ _ 4).mp u
    refine Eq.trans ?_ w
    apply congrArg (fun q : ℕ => q%4)
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    split <;> split <;> first | rfl | (exfalso; simp only [a,b,Prod.mk.injEq] at *; contradiction)
