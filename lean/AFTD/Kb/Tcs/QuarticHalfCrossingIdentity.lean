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
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.C

/-!
# quartic_half_crossing_identity

Topic: graphs   Node: a915a449a9e0

Provenance: helper lemma. OP-3798, proposed here from the restricted compatibility counts. Compare https://www.dpmms.cam.ac.uk/~agt2/HC.pdf Theorem 2.1 on pair parity, arXiv:2304.05299 Theorem 5.17 on tree partitions, and the three-edge parity identity in this campaign.

In a self-dual binary additive code on at least five sites, call two words compatible when all local determinants vanish. Assume the number of ordered compatible pairs both zero at a given site v is two modulo four. Fix a nonzero local vector y there and restrict to words x whose value at v has zero determinant with y. For any codeword z sum, over restricted x compatible with exactly two restricted words, half the number of sites where x and z have nonzero local determinant. In the binary field this sum equals the determinant of the value of z at v with y.
-/

open Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 3800
namespace Q3798Cross
open Q3798Graph Q3798Plane Q3798Fourier Q3798Pins
open scoped Classical
noncomputable section
variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module F V] [Fintype V]
    (C : Code I V)

def atSite (i : I) (y : P) (x : V) : F := det (C.X x i) y

def crossings (z x : V) :=
  ∑ i, if atSite C i (C.X z i) x ≠ 0 then (1:ℕ) else 0

def phi (z x : V) : F := ↑(crossings C z x / 2)

lemma crosses_even (z x : V) : 2 ∣ crossings C z x := by
  rw [←ZMod.natCast_eq_zero_iff]
  simp only [crossings,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  have u (a : F) : (if a≠0 then (1:F) else 0)=a := by decide +revert
  simp_rw [u]
  exact C.iso x z

lemma plus_site (i : I) (y : P) (x w : V) :
    atSite C i y (x+w)=atSite C i y x+atSite C i y w := by
  rw [atSite,C.ad,Pi.add_apply,add_det];rfl

lemma line_site (i : I) (y : P) (hy : y≠0) : lineZero C (atSite C i y) i := by
  intro x w h k
  exact (by decide : ∀ a b c : P, c≠0 → det a c=0 → det b c=0 → det a b=0)
    _ _ y hy h k

lemma site_four (n : 5≤Fintype.card I) (i : I) (y : P) :
    4 ∣ edges C (fun x => atSite C i y x=0) := by
  by_cases e : y=0
  · subst y
    simpa [atSite,det] using total_four C n
  apply div_edges C (atSite C i y) (plus_site C i y) {i}
  · rw [Module.finrank_self,card_singleton]
  · rw [card_singleton];omega
  intro j hj
  rw [mem_singleton] at hj
  subst j
  exact line_site C _ _ e

lemma thin (a : V → F) (ha : ∀ x w,a (x+w)=a x+a w) (x : V) (nx : x≠0)
    (ax : a x=0) (h : ¬4 ∣ row C a x) : row C a x=2 := by
  let f (y : V) : F × (I → F) := (a y,fun i => det (C.X x i) (C.X y i))
  have ad (y z) : f (y+z)=f y+f z := by
    apply Prod.ext
    · exact ha y z
    funext i
    simp [f,C.ad,det_add]
  have t (y) : f y=0 ↔ a y=0 ∧ compat (C.X x) (C.X y) := by
    simp only [f,Prod.mk_eq_zero,compat,funext_iff,Pi.zero_apply]
  obtain ⟨d,e,_⟩ := kernel_size f ad
  simp_rw [t] at e
  have k : row C a x=2^d := e
  rw [k] at h ⊢
  have up : d<2 := by
    by_contra! l
    exact h (show 2^2 ∣ (2:ℕ)^d from pow_dvd_pow 2 l)
  interval_cases d
  · rw [sum_boole,Nat.cast_id,pow_zero] at e
    obtain ⟨y,ky⟩ := card_eq_one.mp e
    have m (z : V) (az : a z=0) (hz : compat (C.X x) (C.X z)) : z=y := by
      rw [←mem_singleton,←ky]
      exact mem_filter.mpr ⟨mem_univ _,az,hz⟩
    have az : a 0=0 := by have q := ha 0 0;rw [zero_add,dbl] at q;exact q
    exact absurd ((m x ax (by intro i;rw [det_self])).trans
      (m 0 az (by intro i;rw [c0];simp [det])).symm) nx
  rfl

def tally (a : V → F) (z : V) :=
  ∑ x, if a x=0 ∧ row C a x=2 then crossings C z x/2 else 0

lemma weighted (a : V → F) (ha : ∀ x w,a (x+w)=a x+a w) (z : V) :
    (∑ i, outside C a (atSite C i (C.X z i))) % 8 = (4*tally C a z)%8 := by
  unfold outside tally
  rw [sum_comm,mul_sum]
  have split (x) : (∑ i, if a x=0 ∧ atSite C i (C.X z i) x ≠ 0 then row C a x else 0) =
      if a x=0 then crossings C z x * row C a x else 0 := by
    by_cases h : a x=0
    · simp [h,crossings,sum_mul,ite_mul]
    simp [h]
  simp_rw [split]
  suffices aux : ∀ S : Finset V, (∑ x∈S, if a x=0 then crossings C z x * row C a x else 0)%8 =
      (∑ x∈S, 4*(if a x=0 ∧ row C a x=2 then crossings C z x/2 else 0))%8 by
    exact aux _
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [sum_insert hx,sum_insert hx,Nat.add_mod,Nat.add_mod (4*_)]
    congr 2
    · by_cases u : x=0
      · subst x
        simp [crossings,atSite,c0,det]
      by_cases ax : a x=0
      · by_cases b : 4 ∣ row C a x
        · have e : row C a x≠2 := by omega
          have d : 8 ∣ crossings C z x * row C a x := Nat.mul_dvd_mul (crosses_even C z x) b
          simp [ax,e,Nat.mod_eq_zero_of_dvd d]
        have e := thin C a ha x u ax b
        have c := crosses_even C z x
        simp only [ax,e,if_true,true_and]
        omega
      simp [ax]


lemma cross_flat (n : 5≤Fintype.card I) (v i : I) (y u : P) (hy : y≠0)
    (m : edges C (fun x => C.X x v=0)%4=2) :
    outside C (atSite C v y) (atSite C i u) % 8 =
      if i=v ∧ det u y≠0 then 4 else 0 := by
  let a := atSite C v y
  let p := atSite C i u
  have t := site_four C n v y
  have o := orbit C a p (plus_site C _ _) (plus_site C _ _)
  change 4 ∣ edges C (fun x => a x=0) at t
  change outside C a p %8=_
  by_cases hu : u=0
  · subst u
    simp [p,outside,atSite,det]
  by_cases iv : i=v
  · subst i
    by_cases d : det u y=0
    · have k : u=y := (by decide : ∀ u y:P,u≠0 → y≠0 → det u y=0 → u=y) u y hu hy d
      subst u
      simp [p,a,outside,det_self]
    have q : (fun x => a x=0 ∧ p x=0)=(fun x => C.X x v=0) := by
      funext x
      exact propext ((by decide : ∀ r u y:P, det u y≠0 →
        (det r y=0 ∧ det r u=0 ↔ r=0)) _ _ _ d)
    rw [q] at o
    rw [if_pos ⟨rfl,d⟩]
    omega
  have r := two C v i iv a p (plus_site C _ _) (plus_site C _ _)
    (line_site C _ _ hy) (line_site C _ _ hu) n
  rw [if_neg (fun h => iv h.1)]
  omega

lemma val_tally (a : V → F) (z : V) :
    (tally C a z : F) =
      ∑ x, if a x=0 ∧ row C a x=2 then phi C z x else 0 := by
  simp only [tally,phi,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]

lemma total_tally (n : 5≤Fintype.card I) (z : V) :
    (tally C (fun _ => 0) z : F)=0 := by
  have w := weighted C (fun _ => 0) (by simp) z
  have h : 8 ∣ ∑ i, outside C (fun _ => 0) (atSite C i (C.X z i)) := by
    apply dvd_sum
    intro i _
    have p := orbit C (fun _ => 0) (atSite C i (C.X z i)) (by simp) (plus_site C _ _)
    simp only [true_and] at p
    have e := site_four C n i (C.X z i)
    have b := total_four C n
    omega
  rw [ZMod.natCast_eq_zero_iff]
  omega

end
end Q3798Cross

open Q3798Plane Q3798Fourier Q3798Pins Q3798Cross in
open scoped Classical in
theorem quartic_half_crossing_identity {I V : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module F V] [Fintype V] (C : Code I V)
    (n : 5≤Fintype.card I) (v : I) (y : P) (hy : y≠0)
    (m : edges C (fun x => C.X x v=0)%4=2) (z : V) :
    (∑ x, if atSite C v y x=0 ∧ row C (atSite C v y) x=2
      then phi C z x else 0) = atSite C v y z := by
  let a := atSite C v y
  rw [←val_tally]
  have w := weighted C a (plus_site C _ _) z
  have h : 8 ∣ ∑ i ∈ univ.erase v, outside C a (atSite C i (C.X z i)) := by
    apply dvd_sum
    intro i hi
    exact Nat.dvd_of_mod_eq_zero ((cross_flat C n v i y (C.X z i) hy m).trans
      (if_neg (fun h => (mem_erase.mp hi).1 h.1)))
  rw [←add_sum_erase _ _ (mem_univ v),Nat.add_mod,Nat.mod_eq_zero_of_dvd h,add_zero,
    Nat.mod_mod,show outside C a (atSite C v (C.X z v))%8=_ from
      cross_flat C n v v y (C.X z v) hy m] at w
  change (tally C a z : F)=det (C.X z v) y
  rcases (by decide : ∀ x:F,x=0 ∨ x=1) (det (C.X z v) y) with e|e
  · rw [e,ZMod.natCast_eq_zero_iff]
    simp [e] at w
    omega
  rw [e]
  simp [e] at w
  exact (ZMod.natCast_eq_natCast_iff _ 1 2).mpr (show (tally C a z)%2=1%2 by omega) |>.trans (Nat.cast_one)
