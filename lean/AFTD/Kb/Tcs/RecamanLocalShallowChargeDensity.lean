import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanShallowChargeFactorExclusions
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.RecamanShallowAreaAssignment
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.NatSegment

/-!
# recaman_local_shallow_charge_density

Topic: combinatorics   Node: 01bebd0e9e17

Provenance: original. Related work: OP-2872, https://arxiv.org/html/2612.03291v1 §§5, 7 and 9.

On any interval of a finite walk, twice its length minus five times its signed displacement is at most 19 plus 26 times the number of descents there unpaid by any shallow target of the walk.
-/

namespace ShallowFrontier

def boundaryBlocks : List (List Bool) := [[true],[false,true,true,true],[false,false,true,true,true,true,false,true,true,true]]
def incomplete : List (List Bool) := [[],[false],[false,true],[false,true,true],[false,false],[false,false,true],[false,false,true,true],[false,false,true,true,true],[false,false,true,true,true,true],[false,false,true,true,true,true,true],[false,false,true,true,true,true,false],[false,false,true,true,true,true,false,true],[false,false,true,true,true,true,false,true,true],[false,false,true,true,true,false],[false,false,true,true,true,false,true],[false,false,true,true,true,false,true,true],[false,false,true,true,true,false,false],[false,false,true,true,true,false,false,true],[false,false,true,true,true,false,false,true,true],[false,false,true,true,true,false,false,true,true,true],[false,false,true,true,true,false,false,true,true,true,true],[false,false,true,true,true,false,false,true,true,true,false],[false,false,true,true,true,false,false,true,true,true,false,true],[false,false,true,true,true,false,false,true,true,true,false,true,true]]

def cost (w : List Bool) : ℤ := (w.map (fun b => if b then (-3:ℤ) else 7)).sum

@[simp] theorem cost_append (x y : List Bool) : cost (x++y)=cost x+cost y := by
  simp [cost]

theorem incomplete_cost : incomplete.all (fun x => decide (cost x ≤ 19)) = true := by decide +kernel

theorem block_cost : boundaryBlocks.all (fun x => decide (cost x ≤ 0)) = true := by decide +kernel

theorem transition_table : incomplete.all (fun x => [false,true].all (fun b =>
    let y := x++[b]
    !clear y.reverse none || decide (y∈boundaryBlocks ∨ y∈incomplete))) = true := by
  set_option maxRecDepth 8192 in decide +kernel

theorem transition {x : List Bool} (hx : x∈incomplete) (b : Bool)
    (ok : clear (x++[b]).reverse none=true) : x++[b]∈boundaryBlocks ∨ x++[b]∈incomplete := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp transition_table x hx) b
    (show b∈[false,true] by cases b <;> decide)
  change (!clear (x++[b]).reverse none || decide _) = true at h
  simpa only [ok,Bool.not_true,Bool.false_or,decide_eq_true_eq] using h

end ShallowFrontier

namespace ShallowFrontier

def freeAt {N : ℕ} (u : Fin (N+1) → ℤ) (i : ℕ) : Prop := ∃ d : Fin N, d.val=i ∧ free u d

noncomputable def vacancies {N : ℕ} (u : Fin (N+1) → ℤ) (a n : ℕ) : ℕ := by
  classical
  exact ∑ k ∈ Finset.range n, if freeAt u (a+k) then 1 else 0

theorem vacancies_add {N : ℕ} (u : Fin (N+1) → ℤ) (a n m : ℕ) :
    vacancies u a (n+m)=vacancies u a n+vacancies u (a+n) m := by
  classical
  unfold vacancies
  rw [Finset.sum_range_add]
  simp only [Nat.add_assoc]

theorem without_vacancies {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (a n : ℕ) (bd : a+n≤ N)
    (no : ∀ d : Fin N, a≤ d.val → d.val< a+n → ¬free u d) :
    cost (segment u a n) ≤ 19 := by
  classical
  have inv (k : ℕ) (kn : k≤ n) : ∃ p∈incomplete, p <:+ segment u a k ∧ cost (segment u a k)≤ cost p := by
    induction k with
    | zero => exact ⟨[],by decide,by simp [segment],by simp [segment]⟩
    | succ k ih =>
      obtain ⟨p,mp,⟨old,eo⟩,cp⟩ := ih (by omega)
      let b := signAt u (a+k)
      let y := p++[b]
      have sy : y <:+ segment u a (k+1) := ⟨old,by rw [seg_succ,←eo,List.append_assoc]⟩
      obtain ⟨yl,yp⟩ := seg_suff u a (k+1) y sy
      let l := a+(k+1-y.length)
      have hl : l+y.length=a+(k+1) := by dsimp [l]; omega
      have ok := clear_under_one_exception u hu l y.length y.length (by omega)
        (fun d ds de fr => (no d (by dsimp [l] at ds; omega) (by omega) fr).elim)
      change segment u l y.length=y at yp
      simp only [lt_self_iff_false,if_false,yp] at ok
      have cc : cost (segment u a (k+1))≤ cost y := by
        rw [seg_succ]
        change cost (segment u a k++[b])≤ cost (p++[b])
        simpa only [cost_append] using add_le_add_left cp (cost [b])
      rcases transition mp b ok with good|fragment
      · have nonpos := of_decide_eq_true (List.all_eq_true.mp block_cost y good)
        exact ⟨[],by decide,by simp,cc.trans nonpos⟩
      · exact ⟨y,fragment,sy,cc⟩
  obtain ⟨p,mp,_,ineq⟩ := inv n le_rfl
  exact ineq.trans (of_decide_eq_true (List.all_eq_true.mp incomplete_cost p mp))

theorem density {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) (a n : ℕ) (bd : a+n≤ N) :
    cost (segment u a n) ≤ 19+26*(vacancies u a n : ℤ) := by
  classical
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases marked : ∃ k< n, freeAt u (a+k)
    · obtain ⟨k,kn,hit⟩ := marked
      let r := n-(k+1)
      have eq : n=(k+1)+r := by dsimp [r]; omega
      have pre := ih k kn a (by omega)
      have tail := ih r (by dsimp [r]; omega) (a+(k+1)) (by omega)
      have unit : vacancies u (a+k) 1=1 := by simp only [vacancies,Finset.sum_range_one,Nat.add_zero,if_pos hit]
      have vc := vacancies_add u a (k+1) r
      rw [←eq,vacancies_add u a k 1,unit] at vc
      have cc := seg_add u a (k+1) r
      rw [←eq,seg_succ u a k] at cc
      have price : cost [signAt u (a+k)] ≤ 7 := by
        cases signAt u (a+k) <;> decide
      rw [cc,cost_append,cost_append,vc]
      push_cast
      omega
    · have no (d : Fin N) (sd : a≤ d.val) (dn : d.val< a+n) : ¬ free u d := by
        intro fr
        exact marked ⟨d.val-a,by omega,d,by omega,fr⟩
      have h := without_vacancies u hu a n bd no
      omega

theorem cost_mass (w : List Bool) :
    cost w.reverse = 2*(w.length:ℤ)-5*(sigRev w).1 := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [List.reverse_cons,cost_append,ih]
    cases b <;> simp [cost,sigRev] <;> ring

end ShallowFrontier

theorem recaman_interval_density_from_unreserved_descents {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (a n : ℕ) (bd : a+n≤ N) :
    2*(n:ℤ)-5*(ShallowFrontier.H u (a+n)-ShallowFrontier.H u a) ≤
      19+26*(ShallowFrontier.vacancies u a n : ℤ) := by
  have obs := congrArg Prod.fst (ShallowFrontier.observe u hu a n bd)
  have id := ShallowFrontier.cost_mass (ShallowFrontier.segment u a n).reverse
  simp only [List.reverse_reverse,List.length_reverse,ShallowFrontier.seg_len,obs] at id
  rw [←id]
  exact ShallowFrontier.density u hu a n bd

theorem recaman_witness_lag_bound_unreserved_descents {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (s : Fin (N+1)) (t : Fin N) (w : finite_walk_witness u s t) :
    t.val-s.val ≤ 12+13*ShallowFrontier.vacancies u s.val (t.val-s.val) := by
  have st : s.val< t.val := w.1
  have e : s.val+(t.val-s.val)=t.val := by omega
  have h := recaman_interval_density_from_unreserved_descents u hu s.val (t.val-s.val) (by have := t.isLt; omega)
  rw [e] at h
  simp only [ShallowFrontier.H,ShallowFrontier.point_cast,ShallowFrontier.point_index,w.2.1] at h
  omega

theorem recaman_interval_unreserved_descent_count {N : ℕ} (u : Fin (N+1) → ℤ)
    (i j : Fin (N+1)) (ij : i≤ j) :
    ShallowFrontier.vacancies u i.val (j.val-i.val) =
    (((finite_walk_down_steps u) \ (recaman_shallow_witness_targets u).image (recaman_shallow_area_assignment u)).filter
      (fun d : Fin N => i≤ d.castSucc ∧ d.castSucc< j)).card := by
  classical
  let D := ((finite_walk_down_steps u) \ (recaman_shallow_witness_targets u).image (recaman_shallow_area_assignment u)).filter
    (fun d : Fin N => i≤ d.castSucc ∧ d.castSucc< j)
  let T := (Finset.range (j.val-i.val)).filter (fun k => ShallowFrontier.freeAt u (i.val+k))
  have count : ShallowFrontier.vacancies u i.val (j.val-i.val) = T.card := by
    simp only [ShallowFrontier.vacancies,T,Finset.card_filter]
  have image : D.image (fun d : Fin N => d.val-i.val)=T := by
    ext k
    constructor
    · intro h
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨free,lo,hi⟩ := Finset.mem_filter.mp hd
      change i.val≤ d.val at lo
      change d.val< j.val at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),d,by omega,Finset.mem_sdiff.mp free⟩
    · intro hk
      obtain ⟨mem,d,dk,free⟩ := Finset.mem_filter.mp hk
      have klt := Finset.mem_range.mp mem
      change i.val≤ j.val at ij
      refine Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr free,?_,?_⟩,?_⟩
      · change i.val ≤ d.val; omega
      · change d.val < j.val; omega
      · omega
  rw [count,←image]
  apply Finset.card_image_of_injOn
  intro a ha b hb eq
  have la : i.val≤ a.val := (Finset.mem_filter.mp ha).2.1
  have lb : i.val≤ b.val := (Finset.mem_filter.mp hb).2.1
  apply Fin.ext
  change a.val-i.val=b.val-i.val at eq
  omega

theorem recaman_local_shallow_charge_density {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (i j : Fin (N+1)) (ij : i≤ j) :
    2*((j.val:ℤ)-(i.val:ℤ))-5*(u j-u i) ≤
      19+26*((((finite_walk_down_steps u) \ (recaman_shallow_witness_targets u).image (recaman_shallow_area_assignment u)).filter
        (fun d : Fin N => i≤ d.castSucc ∧ d.castSucc< j)).card:ℤ) := by
  have le : i.val≤ j.val := ij
  have sum : i.val+(j.val-i.val)=j.val := by omega
  have h := recaman_interval_density_from_unreserved_descents u hu i.val (j.val-i.val) (by rw [sum]; have := j.isLt; omega)
  rw [sum,recaman_interval_unreserved_descent_count u i j ij] at h
  simpa only [ShallowFrontier.H,ShallowFrontier.point_index,Nat.cast_sub le] using h
