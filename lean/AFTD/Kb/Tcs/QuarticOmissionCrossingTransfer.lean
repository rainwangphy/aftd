import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticTurnOfBalancedIntersections
import AFTD.Kb.Tcs.QuarticPairFlexibilityOfThreeDeletions
import AFTD.Kb.Tcs.QuarticTriangleEdgePins
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.QuarticBinaryTransitionCongruence
import AFTD.Kb.Tcs.QuarticSelfDualLineCount
import AFTD.Kb.Tcs.QuarticThreeEdgeParity
import AFTD.Kb.Tcs.QuarticDeletedRootMass
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.QuarticHalfCrossingIdentity
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Code

/-!
# quartic_omission_crossing_transfer

Topic: graphs   Node: 0d9e3424e8fa

Provenance: helper lemma. OP-3798, proposed here from the restricted compatibility counts. Compare https://www.dpmms.cam.ac.uk/~agt2/HC.pdf Theorem 2.1 on pair parity, arXiv:2304.05299 Theorem 5.17 on tree partitions, and the three-edge parity identity in this campaign.

For a connected simple quartic graph on at least five vertices, pin an incident edge p of a vertex v to zero. Suppose the unordered two-tree partition count of G minus v is two modulo four. Use the binary code C of even edge sets with that pin, represented locally by the two incident bit differences. The form is the sum of local determinants. For a test word z the weight of x is half the number of nonzero local determinants with z, reduced modulo two. For a site i and local vector y, the omission is the sum of weights of pinned words x zero at i and compatible with exactly two pinned words whose values at i have determinant zero with y. Compatibility means all local determinants vanish. For any family u of local vectors and any bit b, sum the weights of the pinned words x whose two colors are Hamilton cycles and whose form with u is b. This sum in the binary field equals the form of z with u plus the sum over sites i of the omissions for i and u(i).
-/

open Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 3800
namespace Q3798Cross
open Q3798Graph Q3798Plane Q3798Fourier Q3798Pins
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 4) (p : G.edgeSet) (hc : G.Connected)

def omission {V : Type} [AddCommGroup V] [Module F V] [Fintype V] (C : Code I V)
    (i : I) (y : P) (z : V) : F :=
  ∑ x, if C.X x i=0 ∧ row C (atSite C i y) x=2 then phi C z x else 0

def testWeight (x z : pinned G p) : F :=
  if dec x.val ∈ parts G tour then phi (coding G reg p hc) z x else 0

lemma mass_eq (n : 5≤Fintype.card I) (v : I) (hp : p∈star G v)
    (m : Nat.card (unord (drop G v) SimpleGraph.IsTree)%4=2) (i : I) :
    let C := coding G reg p hc
    edges C (fun x => C.X x i=0)%4=2 := by
  intro C
  have t (u : I) : (edges C (fun x => C.X x u=0) : ZMod 4)=mass C u := by
    simp only [edges,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mass,bucket]
    refine sum_congr rfl fun x _ => ?_
    by_cases a : C.X x u=0 <;> simp [a]
  have r : (edges C (fun x => C.X x i=0):ZMod 4) =
      (Nat.card (unord (drop G v) SimpleGraph.IsTree):ZMod 4) := by
    rw [t i,masses C n i v,←t v]
    simp only [edges,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    exact quartic_deleted_root_mass G reg p hc v hp n
  exact Eq.trans ((ZMod.natCast_eq_natCast_iff _ _ _).mp r) m

lemma correct (n : 5≤Fintype.card I) (x : pinned G p) (nx : x≠0) :
    row (coding G reg p hc) (fun _ => 0) x=2 ↔ dec x.val ∈ parts G tour := by
  have e : row (coding G reg p hc) (fun _ => 0) x =
      ∑ y, if compat ((coding G reg p hc).X x) ((coding G reg p hc).X y)
          then (1:ℕ) else 0 := by simp [row]
  rw [e]
  exact ⟨parts_of_two G reg p hc n x nx,fun h => ((good_parts G reg p hc x).mpr h).2⟩

lemma zero_phi (z : pinned G p) : phi (coding G reg p hc) z 0=0 := by
  simp [phi,crossings,atSite,c0,det]

lemma untreated (n : 5≤Fintype.card I) (z : pinned G p) :
    ∑ x, testWeight G reg p hc x z=0 := by
  rw [←total_tally (coding G reg p hc) n z,val_tally]
  refine sum_congr rfl fun x _ => ?_
  by_cases nx : x=0
  · subst x;simp [testWeight,zero_phi]
  simp only [testWeight,true_and,correct G reg p hc n x nx]

lemma local_sum (n : 5≤Fintype.card I) (v : I) (hp : p∈star G v)
    (m : Nat.card (unord (drop G v) SimpleGraph.IsTree)%4=2)
    (i : I) (y : P) (z : pinned G p) :
    let C := coding G reg p hc
    (∑ x, atSite C i y x * testWeight G reg p hc x z) =
      atSite C i y z + omission C i y z := by
  intro C
  let a := atSite C i y
  have h : (∑ x, if a x=0 ∧ row C a x=2 then phi C z x else 0) = a z := by
    by_cases e : y=0
    · subst y
      have r : a=(fun _ => 0) := by ext;simp [a,atSite,det]
      rw [r,←val_tally]
      exact total_tally C n z
    exact quartic_half_crossing_identity C n i y e (mass_eq G reg p hc n v hp m i) z
  change (∑ x, a x * testWeight G reg p hc x z) = a z + omission C i y z
  have ex (q : F) : q=q+∑ x, testWeight G reg p hc x z := by
    rw [untreated G reg p hc n z,add_zero]
  rw [←h,omission,←sum_add_distrib,ex (∑ x, a x * testWeight G reg p hc x z),←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases nx : x=0
  · subst x
    have r : phi C z 0=0 := zero_phi G reg p hc z
    simp [testWeight,r,zero_phi]
  by_cases flat : C.X x i=0
  · have no : dec x.val∉parts G tour := fun e =>
      ((good_parts G reg p hc x).mpr e).1 i flat
    have ax : a x=0 := by simp [a,atSite,flat,det]
    change a x * _ + _ = _ + (if C.X x i=0 ∧ row C a x=2 then phi C z x else 0)
    simp only [testWeight,if_neg no,mul_zero,zero_add,ax,flat,true_and,add_zero,dbl]
  by_cases ax : a x=0
  · have e : row C a x = row C (fun _ => 0) x := by
      unfold row
      refine sum_congr rfl fun w _ => if_congr ⟨fun h => ⟨rfl,h.2⟩,fun h => ⟨?_,h.2⟩⟩ rfl rfl
      exact (by decide : ∀ r s t:P,r≠0 → det r s=0 → det r t=0 → det t s=0)
        (C.X x i) y (C.X w i) flat ax (h.2 i)
    have r : row C (fun _ => 0) x=2 ↔ dec x.val ∈ parts G tour := correct G reg p hc n x nx
    simp only [ax,zero_mul,zero_add,true_and,e,r,flat,false_and,if_false,add_zero]
    rfl
  have h1 : a x=1 := ((by decide : ∀ t:F, t=0 ∨ t=1) _).resolve_left ax
  simp only [h1,one_mul,dbl,ax,one_ne_zero,false_and,if_false,flat,add_zero]

end
end Q3798Cross

open Q3798Graph Q3798Plane Q3798Fourier Q3798Cross in
open scoped Classical in
theorem quartic_omission_crossing_transfer {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4) (p : G.edgeSet)
    (hc : G.Connected) (n : 5≤Fintype.card I) (v : I) (hp : p∈star G v)
    (m : Nat.card (unord (drop G v) SimpleGraph.IsTree)%4=2)
    (u : I → P) (z : pinned G p) (b : F) :
    let C := coding G reg p hc
    (∑ x : pinned G p, if dec x.val ∈ parts G tour ∧ form (C.X x) u=b
      then phi C z x else 0) =
    form (C.X z) u + ∑ i, omission C i (u i) z := by
  intro C
  have k := sum_congr (s₁:=(univ : Finset I)) rfl
    (fun i _ => local_sum G reg p hc n v hp m i (u i) z)
  change (∑ i, ∑ x, atSite C i (u i) x * testWeight G reg p hc x z) =
    ∑ i, (atSite C i (u i) z + omission C i (u i) z) at k
  rw [sum_comm,sum_add_distrib] at k
  simp_rw [←sum_mul] at k
  have e (x) : (∑ i,atSite C i (u i) x) = form (C.X x) u := rfl
  simp_rw [e] at k
  rw [←k]
  have zero : (1+b) * (∑ x, testWeight G reg p hc x z)=0 := by
    rw [untreated G reg p hc n z,mul_zero]
  have ex (q:F) : q=q+(1+b) * (∑ x, testWeight G reg p hc x z) := by rw [zero,add_zero]
  rw [ex (∑ x, form (C.X x) u * testWeight G reg p hc x z),mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [←add_mul]
  by_cases a : dec x.val ∈ parts G tour
  · have f : ∀ q b:F, q+(1+b)=(if q=b then 1 else 0) := by decide
    simp only [a,true_and,testWeight,if_true,f,ite_mul,one_mul,zero_mul]
    rfl
  simp [a,testWeight]
