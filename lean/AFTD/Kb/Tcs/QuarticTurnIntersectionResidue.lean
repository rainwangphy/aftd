import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticAlternatingFiberModFour
import AFTD.Kb.Tcs.QuarticTriangleEdgePins
import AFTD.Kb.Tcs.QuarticDeletedRootMass
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.QuarticBinaryTransitionCongruence
import AFTD.Kb.Tcs.QuarticSelfDualLineCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# quartic_turn_intersection_residue

Topic: graphs   Node: ae33ecd32934

Provenance: original. Related work: OP-3798, proposed here from op3440_pinned_tour_parity. Compare arXiv:2304.05299 Theorem 5.17 for the tree count and https://www.dpmms.cam.ac.uk/~agt2/HC.pdf Theorem 2.1 for edge-pair parity. Pin p to zero. Compare intersection boundary fibers on the linear spaces with s zero and with both s,t zero. Omit two redundant boundary equations to apply the alternating fiber congruence to both spaces. Swapping and adding the words identify the three nonzero t-label pairs. Subtract the zero-label contribution, which is the deleted tree mass, and divide by three modulo four.

Let G be a connected simple 4-regular graph on a finite type of at least five vertices. Choose a vertex v, three distinct incident edges p,s,t, and a nonzero binary vertex vector r with r(v)=0 and coordinate sum zero over the binary field. Count ordered pairs x,y of binary edge functions of zero boundary (even at every vertex), both zero on p and s and one on t, for which the pointwise product x*y has boundary r. This count modulo four equals the number modulo four of unordered partitions of the edges of the induced graph G-v into two spanning trees.
-/

open Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 3600

namespace Q3798Boundary
open Q3798Fourier Q3798Plane Q3798Pins
open scoped Classical
noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module F V] [Fintype V]
    (C : Code I V)

def countAt (P : V → Prop) (t : I → F) : ℕ :=
  ∑ x, ∑ y, if P x ∧ P y ∧ (∀ i, det (C.X x i) (C.X y i)=t i) then 1 else 0

lemma restrict_count {W : Type} [AddCommGroup W] [Module F W] [Fintype W]
    (v : I) (n : 5 ≤ Fintype.card I)
    (f : V → W) (af : ∀ x y, f (x+y)=f x+f y)
    (dim : Module.finrank F W ≤ 2)
    (localZero : ∀ x y, f x=0 → f y=0 → det (C.X x v) (C.X y v)=0)
    (t : I → F) (tv : t v=0) (ts : ∑ i, t i=0) (nt : t ≠ 0) :
    countAt C (fun x => f x=0) t % 4 = edges C (fun x => f x=0) % 4 := by
  let g : V →ₗ[F] W := {
    toFun := f
    map_add' := af
    map_smul' := by
      intro c x
      have z : f 0=0 := by have a := af 0 0;rw [zero_add] at a;exact add_left_cancel (a.symm.trans (add_zero _).symm)
      rcases (by decide : ∀ c:F,c=0 ∨ c=1) c with rfl|rfl <;> simp [z]}
  let K := LinearMap.ker g
  have k0 (x : K) : f x.val=0 := x.property
  have low : Fintype.card I ≤ Module.finrank F K+2 := by
    have a := LinearMap.finrank_range_add_finrank_ker g
    have b := Submodule.finrank_le (LinearMap.range g)
    have h := C.size
    rw [Q3798Fourier.count V] at h
    have e := Nat.pow_right_injective (by decide : 2≤(2:ℕ)) h
    unfold K;omega
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (univ.erase v).card by simp;omega)
  let D := (univ.erase v).erase j
  have hD : D.card+2 = Fintype.card I := by
    unfold D
    rw [card_erase_of_mem hj,card_erase_of_mem (mem_univ _),card_univ];omega
  let L := ↥D → F
  let b (x y : K) : I → F := fun i => det (C.X x.val i) (C.X y.val i)
  let B : K →ₗ[F] K →ₗ[F] L := LinearMap.mk₂ F (fun x y i => b x y i.val)
    (by intros;unfold L;funext i;simp only [b,Submodule.coe_add,C.ad,Pi.add_apply];rw [det_symm,det_add];congr 1 <;> apply det_symm )
    (by intro c x y; rcases (by decide : ∀ c:F,c=0 ∨ c=1) c with rfl|rfl <;> unfold L <;> funext i <;> simp [b,c0,det])
    (by intros;unfold L;funext i;simp [b,C.ad,det_add])
    (by intro c x y; rcases (by decide : ∀ c:F,c=0 ∨ c=1) c with rfl|rfl <;> unfold L <;> funext i <;> simp [b,c0,det])
  let res (u : I → F) : L := fun i => u i.val
  have test (u w : I → F) (hu : u v=0) (hw : w v=0) (su : ∑ i, u i=0)
      (sw : ∑ i, w i=0) (eq : res u=res w) : u=w := by
    have off (i) (h : i≠j) : u i=w i := by
      by_cases hi : i=v
      · subst i;rw [hu,hw]
      exact congrFun eq (⟨i,mem_erase.mpr ⟨h,mem_erase.mpr ⟨hi,mem_univ _⟩⟩⟩ : ↥D)
    ext i
    by_cases h : i=j
    · subst i
      have e := su.trans sw.symm
      rw [←add_sum_erase _ _ (mem_univ j),←add_sum_erase univ w (mem_univ j),
        sum_congr (s₁:=univ.erase j) (s₂:=univ.erase j) rfl
          (fun i hi => off i (mem_erase.mp hi).1)] at e
      exact add_right_cancel e
    exact off i h
  have key (u : I → F) (uv : u v=0) (us : ∑ i, u i=0) (x y : K) :
      B x y=res u ↔ ∀ i, b x y i=u i :=
    ⟨fun h => congrFun (test _ _ (localZero x y (k0 x) (k0 y)) uv (C.iso x y) us h),
     fun h => congrArg res (funext h)⟩
  have d : Module.finrank F L ≤ Module.finrank F K := by
    unfold L;rw [Module.finrank_pi,Fintype.card_coe];omega
  have u : res t ≠ 0 := fun h => nt (test t 0 tv rfl ts (by simp) h)
  have k := quartic_alternating_fiber_mod_four B
    (fun x y => funext fun i => det_symm _ _) (fun x => funext fun i => det_self _)
    (by change 3≤Module.finrank F K; omega) d (res t) u
  have convK (r : V → ℕ) : ∑ x : K, r x.val=∑ x : V, if f x=0 then r x else 0 := by
    rw [←sum_filter]
    apply sum_bij (fun x _ => x.val)
    · exact fun x _ => mem_filter.mpr ⟨mem_univ _,k0 x⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro x hx
      exact ⟨⟨x,(mem_filter.mp hx).2⟩,mem_univ _,rfl⟩
    · intros;rfl
  have convertSum (z : I → F) (zv : z v=0) (zs : ∑ i,z i=0) :
      (∑ x : K, ∑ y : K, if B x y=res z then 1 else (0:ℕ)) =
        countAt C (fun x => f x=0) z := by
    simp_rw [key z zv zs]
    let P (x y : V) := ∀ i, det (C.X x i) (C.X y i)=z i
    have inner (x : V) := convK (fun y => if P x y then 1 else 0)
    change (∑ x : K, ∑ y : K, if P x.val y.val then 1 else (0:ℕ))=_
    simp_rw [inner]
    rw [convK (fun x => ∑ y, if f y=0 then (if P x y then 1 else 0) else 0)]
    unfold countAt
    refine sum_congr rfl fun x _ => ?_
    by_cases h : f x=0 <;> simp [h,P,ite_and]
  have ce : edges C (fun x => f x=0) = countAt C (fun x => f x=0) 0 := by
    unfold edges countAt
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases z : f x=0 ∧ f y=0 ∧ ∀ i, det (C.X x i) (C.X y i)=0 <;> simp only [compat,Pi.zero_apply,z,if_false]
  rw [ce]
  rw [←convertSum t tv ts, ←convertSum 0 rfl (by simp)]
  convert k using 1 <;> congr 1 <;> refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_ <;> split_ifs <;> first | rfl | contradiction

def Bslice (r : I → F) (a p : V → F) (i j : F) :=
  ∑ x, ∑ y, if a x=0 ∧ a y=0 ∧ (∀ i, det (C.X x i) (C.X y i)=r i) ∧ p x=i ∧ p y=j then 1 else (0:ℕ)

omit [DecidableEq I] in
lemma orbitB (r : I → F) (a p : V → F)
    (ha : ∀ x y, a (x+y)=a x+a y) (hp : ∀ x y, p (x+y)=p x+p y) :
    countAt C (fun x => a x=0) r =
      countAt C (fun x => a x=0 ∧ p x=0) r + 3*countAt C (fun x => a x=0 ∧ p x=1) r := by
  have s : Bslice C r a p 0 1=Bslice C r a p 1 0 := by
    unfold Bslice
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    apply if_congr _ rfl rfl
    simp_rw [det_symm (C.X y _) (C.X x _)]
    tauto
  have t : Bslice C r a p 1 1=Bslice C r a p 1 0 := by
    unfold Bslice
    refine sum_congr rfl fun x _ => ?_
    rw [←Equiv.sum_comp (Equiv.addRight x)]
    refine sum_congr rfl fun y _ => ?_
    simp only [Equiv.coe_addRight,ha,hp]
    have comp : (∀ i, det (C.X x i) (C.X (y+x) i)=r i) ↔ (∀ i, det (C.X x i) (C.X y i)=r i) := by
      simp [C.ad,det_add,det_self]
    simp only [comp]
    by_cases b : a x=0 <;> by_cases c : p x=1 <;> simp [b,c]

  have part (i : F) : Bslice C r a p i i = countAt C (fun x => a x=0 ∧ p x=i) r := by
    unfold Bslice countAt
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    split_ifs <;> first | rfl | tauto
  have m : countAt C (fun x => a x=0) r =
      Bslice C r a p 0 0+Bslice C r a p 0 1+Bslice C r a p 1 0+Bslice C r a p 1 1 := by
    unfold countAt Bslice
    simp only [←sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rcases (by decide : ∀ t:F,t=0 ∨ t=1) (p x) with h|h <;>
      rcases (by decide : ∀ t:F,t=0 ∨ t=1) (p y) with k|k <;> simp [h,k]
  rw [m,s,←t,part,part];omega

end
end Q3798Boundary

open scoped Classical in
theorem quartic_turn_intersection_residue {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4)
    (hc : G.Connected) (n : 5 ≤ Fintype.card I)
    (v : I) (p s t : G.edgeSet)
    (hp : p∈Q3798Graph.star G v) (hs : s∈Q3798Graph.star G v) (ht : t∈Q3798Graph.star G v)
    (ps : p≠s) (pt : p≠t) (st : s≠t)
    (r : I → Q3798Fourier.F) (rv : r v=0) (rs : ∑ i,r i=0) (nr : r≠0) :
    (∑ x : Q3798Graph.pinned G p, ∑ y : Q3798Graph.pinned G p,
      if (x.val s=0 ∧ x.val t=1) ∧ (y.val s=0 ∧ y.val t=1) ∧
        Q3798Graph.bd G (x.val*y.val)=r then 1 else (0:ℕ)) % 4 =
    Nat.card (Q3798Graph.unord (Q3798Graph.drop G v) SimpleGraph.IsTree) % 4 := by
  classical
  let C := Q3798Graph.coding G reg p hc
  let a := fun x : Q3798Graph.pinned G p => x.val s
  let b := fun x : Q3798Graph.pinned G p => x.val t
  have za : Q3798Pins.lineZero C a v :=
    Q3798Graph.pin_line G reg p hc v p s hp hs ps a
      (fun x e => (Q3798Graph.pin_bit G p x).trans e.symm)
  have root := (Q3798Graph.pin_local G reg p hc v s t hp hs ht ps pt st).1
  have w := Q3798Boundary.restrict_count C v n a (fun _ _ => rfl)
    (by rw [Module.finrank_self];omega) za r rv rs nr
  have k := Q3798Boundary.restrict_count C v n (fun x => C.X x v)
    (by intros;rw [C.ad];rfl)
    (by change Module.finrank Q3798Fourier.F (Q3798Fourier.F × Q3798Fourier.F) ≤ 2
        rw [Module.finrank_prod,Module.finrank_self])
    (by intro x y hx hy;rw [hx,hy,Q3798Plane.det_self]) r rv rs nr
  have o := Q3798Boundary.orbitB C r a b (fun _ _ => rfl) (fun _ _ => rfl)
  rw [←show (fun x => C.X x v=0)=(fun x => a x=0 ∧ b x=0) from funext (fun x => propext (root x))] at o
  have dv : 4 ∣ Q3798Pins.edges C (fun x => a x=0) := by
    apply Q3798Pins.div_edges C a (fun _ _ => rfl) {v}
    · rw [Module.finrank_self,card_singleton]
    · rw [card_singleton];omega
    intro i h
    rw [mem_singleton] at h;subst i;exact za
  have mass : (Q3798Pins.edges C (fun x => C.X x v=0):ZMod 4) =
        (Nat.card (Q3798Graph.unord (Q3798Graph.drop G v) SimpleGraph.IsTree):ZMod 4) := by
    simp only [Q3798Pins.edges,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    exact quartic_deleted_root_mass G reg p hc v hp n
  have m := (ZMod.natCast_eq_natCast_iff _ _ _).mp mass
  have e : (∑ x : Q3798Graph.pinned G p, ∑ y : Q3798Graph.pinned G p,
      if (x.val s=0 ∧ x.val t=1) ∧ (y.val s=0 ∧ y.val t=1) ∧
        Q3798Graph.bd G (x.val*y.val)=r then 1 else (0:ℕ)) =
      Q3798Boundary.countAt C (fun x => a x=0 ∧ b x=1) r := by
    unfold Q3798Boundary.countAt
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have d (i) : Q3798Plane.det (C.X x i) (C.X y i) = Q3798Graph.bd G (x.val*y.val) i :=
      Q3798Graph.local_det G reg _ _ (Q3798Graph.pin_bd G p x) (Q3798Graph.pin_bd G p y) i
    simp only [a,b,d,funext_iff]
  rw [e]
  change Q3798Pins.edges C (fun x => C.X x v=0)%4 =
    Nat.card (Q3798Graph.unord (Q3798Graph.drop G v) SimpleGraph.IsTree)%4 at m
  omega
