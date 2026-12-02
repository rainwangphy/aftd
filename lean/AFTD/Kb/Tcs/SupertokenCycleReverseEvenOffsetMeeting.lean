import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenCycleEvenOffsetMeeting
import AFTD.Kb.Tcs.SupertokenCycleTwoEndedEscapeCounterexample
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting
import AFTD.Kb.Tcs.G

/-!
# supertoken_cycle_reverse_even_offset_meeting

Topic: graphs   Node: c27d27f4b272

Provenance: helper lemma. Independent routing argument for the odd-cycle diameter question, Conjecture 4.5 of arXiv:2611.06275 (OP-1169).

In the marked one-vacancy interval profile, the two clockwise labels can meet on a geodesic when the offset measured from the other end of the arc is even.
-/

open SimpleGraph Finset Fin.CommRing TokenCycleBalanced
namespace BoundaryIntervalSymmetry
variable {n k s : ℕ} [NeZero n]
def mirror (a : Fin n) (x : C n k s) : C n k s :=
  ⟨fun i => a-x.val i,fun v => by
    have eq : (univ.filter fun i => a-x.val i=v)=(univ.filter fun i => x.val i=a-v) := by
      ext i; simp only [mem_filter,mem_univ,true_and]; constructor <;> intro q <;> linear_combination -q
    rw [eq]; exact x.property _⟩

def hom (hn : 2 ≤ n) (a : Fin n) : supertoken_graph (cycleGraph n) k s →g supertoken_graph (cycleGraph n) k s where
  toFun := mirror a
  map_rel' := by
    rintro x y ⟨i,adj,rest⟩
    refine ⟨i,?_,fun j hj => congrArg (a-·) (rest j hj)⟩
    apply (SupertokenBarriers.step_cases hn _ _).mpr
    change a-y.val i=a-x.val i+1 ∨ a-y.val i=a-x.val i-1
    rcases (SupertokenBarriers.step_cases hn _ _).mp adj with q|q
    · right; rw [q]; abel
    · left; rw [q]; abel

theorem twice (a : Fin n) (x : C n k s) : mirror a (mirror a x)=x := by
  apply Subtype.ext; funext i; change a-(a-x.val i)=x.val i; abel

theorem reflectArc {l : ℕ} (hl : l<n) (d : Fin n) :
    d.val ≤ l ↔ (((l:Fin n)-d).val ≤ l) := by
  have lv : (l:Fin n).val=l := Nat.mod_eq_of_lt hl
  by_cases le : d≤(l:Fin n)
  · rw [Fin.sub_val_of_le le,lv]
    change d.val≤_ at le; rw [lv] at le; omega
  · have lt := lt_of_not_ge le
    rw [Fin.coe_sub_iff_lt.mpr lt,lv]
    change _<d.val at lt; rw [lv] at lt; have := d.isLt; omega

end BoundaryIntervalSymmetry
open BoundaryIntervalSymmetry

theorem supertoken_cycle_reverse_even_offset_meeting (m k l h : ℕ) (hm : 2 ≤ m)
    (hl : h < l) (bound : l+2 ≤ 2*m+1) (even : (l-1-h)%2=0)
    (x y : {g : Fin k→Fin (2*m+1) // ∀ v, (univ.filter fun i => g i=v).card ≤ 2})
    (vac : k+1=(2*m+1)*2)
    (A : Finset (Fin k)) (e f : Fin k) (ea : e∈A) (fa : f∈A)
    (e0 : x.val e=0) (f0 : x.val f= -1)
    (pos : ∀ i∈A, y.val i=x.val i+(m:Fin (2*m+1)))
    (neg : ∀ i∉A, y.val i=x.val i-(m:Fin (2*m+1)))
    (profile : ∀ v, (A.filter fun i => x.val i=v).card=
      if ((h:Fin (2*m+1))-v).val ≤ l then 1 else 2) :
    ∃ (z : {g : Fin k→Fin (2*m+1) // ∀ v, (univ.filter fun i => g i=v).card ≤ 2})
      (p : (supertoken_graph (cycleGraph (2*m+1)) k 2).Walk x z)
      (q : (supertoken_graph (cycleGraph (2*m+1)) k 2).Walk z y),
      z.val e=z.val f ∧ p.length+q.length=k*m := by
  classical
  let a : Fin (2*m+1) := (m:Fin (2*m+1))-1
  let j := l-1-h
  have jc : (j:Fin (2*m+1))=(l:Fin (2*m+1))-1-h := by
    dsimp only [j]; rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
  have pc (v) : pop A (mirror a y).val v=pop A x.val (-1-v) := by
    apply congrArg Finset.card; ext i
    by_cases hi : i∈A
    · simp only [mem_filter,hi,true_and]; change a-y.val i=v ↔ _
      rw [pos i hi]; dsimp only [a]; constructor <;> intro q <;> linear_combination -q
    · simp [hi]
  have pc' (v) : pop A (mirror a y).val v=if ((j:Fin (2*m+1))-v).val ≤ l then 1 else 2 := by
    rw [pc]; change (A.filter _).card=_; rw [profile]
    have sym := reflectArc (n:=2*m+1) (by omega : l<2*m+1) ((h:Fin (2*m+1))-(-1-v))
    have dif : (l:Fin (2*m+1))-((h:Fin (2*m+1))-(-1-v))=(j:Fin (2*m+1))-v := by rw [jc]; abel
    rw [dif] at sym; simp only [sym]
  have hn : 2 ≤ 2*m+1 := by omega
  obtain ⟨u,p,q,meet,cost⟩ := supertoken_cycle_even_offset_meeting m k l j (j/2) hm (by dsimp [j]; omega) bound
    (by dsimp [j]; omega) (mirror a y) (mirror a x) vac A f e fa ea
    (by change a-y.val f=0; rw [pos f fa,f0]; dsimp [a]; abel)
    (by change a-y.val e= -1; rw [pos e ea,e0]; dsimp [a]; abel)
    (by intro i hi; change a-x.val i=a-y.val i+_; rw [pos i hi]; abel)
    (by intro i hi; change a-x.val i=a-y.val i-_; rw [neg i hi]; abel) pc'
  have xx : (hom hn a) (mirror a x)=x := twice a x
  have yy : (hom hn a) (mirror a y)=y := twice a y
  let p' := (q.reverse.map (hom hn a)).copy xx rfl
  let q' := (p.reverse.map (hom hn a)).copy rfl yy
  refine ⟨(hom hn a) u,p',q',congrArg (a-·) meet.symm,?_⟩
  have lp : p'.length=q.length := by
    dsimp only [p']; rw [Walk.length_copy,Walk.length_map,Walk.length_reverse]
  have lq : q'.length=p.length := by
    dsimp only [q']; rw [Walk.length_copy,Walk.length_map,Walk.length_reverse]
  rw [lp,lq,add_comm,cost]
