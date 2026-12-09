import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanProgramAllSuffixWitnesses
import AFTD.Kb.Tcs.RecamanWitnessOfCumulativeAreas
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.RecamanWordDisplacementArea
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# recaman_balanced_witness_density_approaches_half

Topic: combinatorics   Node: 770ce1766258

Provenance: original. Related work: OP-2872; arXiv:2612.03291v1 §§3 and 7. Balanced zero-area word construction and computation 57013.

For each nonnegative integer c there exists a finite unit-step integer walk which ends where it began and in which more than the fraction c/(2c+1) of all steps are witnessed rises. Thus the fraction can approach one half in balanced walks.
-/

namespace RecamanBalancedDensity
open RecamanProgram

def wordPower (a : List Bool) : Nat → List Bool
  | 0 => []
  | n+1 => a ++ wordPower a n

theorem repeat_add (a : List Bool) (n m : Nat) : wordPower a (n+m) = wordPower a n ++ wordPower a m := by
  induction n with
  | zero => simp [wordPower]
  | succ n ih => simp [Nat.succ_add,wordPower,ih,List.append_assoc]

@[simp] theorem repeat_length (a : List Bool) (n : Nat) : (wordPower a n).length=n*a.length := by
  induction n with
  | zero => simp [wordPower]
  | succ n ih => simp [wordPower,ih,Nat.succ_mul,Nat.add_comm]

theorem repeat_sig (a : List Bool) (h : sig a=(0,0)) (n : Nat) : sig (wordPower a n)=(0,0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wordPower,append,h,ih]; simp

@[simp] theorem loops_len (b : Bool) (n : Nat) : (loops b n).length=2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [loops,ih]; omega

theorem loops_add (b : Bool) (i j : Nat) : loops b (i+j)=loops b i++loops b j := by
  induction i with
  | zero => simp [loops]
  | succ i ih => simp [Nat.succ_add,loops,ih]

def pit : Nat → List Bool
  | 0 => []
  | d+1 => [false]++pit d++[true]

@[simp] theorem pit_len (d : Nat) : (pit d).length=2*d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [pit,ih]; omega

theorem pit_sig (d : Nat) : sig (pit d)=(0,-(d:Int)^2) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    show sig (([false]++pit d)++[true])=_
    rw [append,append,ih]
    norm_num [sig,recaman_word_displacement_area,Nat.cast_succ]
    ring

def period (n d : Nat) := ([true] ++ loops true n ++ [false]) ++ pit d
def base (n : Nat) := loops true (3*n) ++ loops false (3*n)
def path (n d m : Nat) := base n ++ wordPower (period n d) m

@[simp] theorem period_len (n d : Nat) : (period n d).length=2*n+2*d+2 := by
  simp [period]; omega

@[simp] theorem base_len (n : Nat) : (base n).length=12*n := by simp [base]; omega

theorem period_sig (n d : Nat) (h : (d:Int)^2=3*(n:Int)+1) : sig (period n d)=(0,0) := by
  unfold period
  rw [append,append,append,loop_value,pit_sig]
  norm_num [sig,recaman_word_displacement_area]
  linarith

theorem base_sig (n : Nat) : sig (base n)=(0,0) := by
  rw [base,append,loop_value,loop_value]; simp

def heights (v : List Bool) (i : Fin (v.length+1)) := (sig (v.take i.val)).1

theorem walk (v : List Bool) : finite_walk v.length (heights v) := by
  intro i
  have h:=congrArg Prod.fst (step_values v i)
  change (heights v i.succ) = (heights v i.castSucc)+(if v[i.val] then (1:Int) else -1) at h
  change heights v i.succ=heights v i.castSucc+1 ∨ heights v i.succ=heights v i.castSucc-1
  cases e : v[i.val] <;> simp [e] at h <;> omega

theorem mark (v s t sr tr : List Bool) (a : Int)
    (hs : v=s++sr) (ht : v=t++true::tr) (lt : s.length<t.length)
    (ss : sig s=(0,a+1)) (st : sig t=(1,a)) :
    ∃ ix : Fin v.length, ix.val=t.length ∧ ix∈finite_walk_witnessed_up_steps (heights v) := by
  classical
  let ix : Fin v.length := ⟨t.length,by simp [ht]⟩
  let j : Fin (v.length+1) := ⟨s.length,by simp [hs]⟩
  let A (i : Fin (v.length+1)) := (sig (v.take i.val)).2
  have src : v.take j.val=s := by change v.take s.length=s; rw [hs,List.take_left]
  have tar : v.take ix.val=t := by change v.take t.length=t; rw [ht,List.take_left]
  have after : v.take (ix.val+1)=t++[true] := by
    change v.take (t.length+1)=t++[true]
    have eq : v=(t++[true])++tr := by simpa [List.append_assoc] using ht
    have len : t.length+1=(t++[true]).length := by simp
    rw [len,eq,List.take_left]
  refine ⟨ix,rfl,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,j,?_⟩⟩
  · change (sig (v.take (ix.val+1))).1=(sig (v.take ix.val)).1+1
    rw [after,tar,append,st]; rfl
  · apply (recaman_witness_of_cumulative_areas (heights v) A (fun i => congrArg Prod.snd (step_values v i)) j ix).mpr
    refine ⟨lt,?_,?_⟩
    · change (sig (v.take ix.val)).1=(sig (v.take j.val)).1+1
      rw [tar,src,ss,st]; rfl
    · change (sig (v.take ix.val)).2-(sig (v.take j.val)).2-_* (sig (v.take j.val)).1= -1
      rw [tar,src,ss,st]; simp

end RecamanBalancedDensity

namespace RecamanBalancedDensity
open RecamanProgram

theorem many_marks (n d m : Nat) (h : (d:Int)^2=3*(n:Int)+1) :
    m*n ≤ (finite_walk_witnessed_up_steps (heights (path n d m))).card := by
  classical
  let p := period n d
  let v := path n d m
  let target (j : Fin m × Fin n) := ((base n).length+j.1.val*p.length)+(1+2*j.2.val)
  have marked (j : Fin m × Fin n) :
      ∃ ix : Fin v.length, ix.val=target j ∧ ix∈finite_walk_witnessed_up_steps (heights v) := by
    let i := j.2.val
    let q := j.1.val
    have ih : i<n := j.2.isLt
    have qh : q < m := j.1.isLt
    have ih' : i+1+(n-(i+1))=n := by omega
    have qh' : q+1+(m-(q+1))=m := by omega
    let s := loops true (3*i+1)
    let t := ((base n++wordPower p q)++[true])++loops true i
    have slen : s.length=2*(3*i+1) := loops_len _ _
    have tlen : t.length=target j := by simp [t,target,q,i]; ring
    have sl : ∃ rest, v=s++rest := by
      have hn : 3*i+1+(3*n-(3*i+1))=3*n := by omega
      have hloop := loops_add true (3*i+1) (3*n-(3*i+1))
      rw [hn] at hloop
      exact ⟨loops true (3*n-(3*i+1))++loops false (3*n)++wordPower p m,by
        simp only [v,path,base,hloop,s,List.append_assoc,p]⟩
    have tl : ∃ rest, v=t++true::rest := by
      have hr : wordPower p m=wordPower p q++p++wordPower p (m-(q+1)) := by
        calc
          wordPower p m = wordPower p (q+(m-(q+1)+1)) := congrArg (wordPower p) (by omega)
          _ = _ := by rw [repeat_add,wordPower,List.append_assoc]
      have hl : loops true n=loops true i++true::false::loops true (n-(i+1)) := by
        have hh : i+(n-(i+1)+1)=n := by omega
        rw [← hh,loops_add]
        congr 1
        rw [hh]
        rfl
      refine ⟨[false]++loops true (n-(i+1))++[false]++pit d++wordPower p (m-(q+1)),?_⟩
      change base n++wordPower p m=_
      rw [hr]
      simp [t,p,period,hl,List.append_assoc]
    obtain ⟨sr,hs⟩ := sl
    obtain ⟨tr,ht⟩ := tl
    have ts : sig t=(1,3*(i:Int)) := by
      unfold t
      rw [append,append,append,base_sig,repeat_sig _ (period_sig n d h),loop_value]
      norm_num [sig,recaman_word_displacement_area]
      ring
    obtain ⟨ix,l,yes⟩ := mark v s t sr tr (3*(i:Int)) hs ht (by
      rw [slen,tlen]; dsimp [target]; rw [base_len]; dsimp [i] at *; omega) (by
        dsimp [s]; rw [loop_value]; simp) ts
    exact ⟨ix,l.trans tlen,yes⟩
  choose f idx hit using marked
  have before (x y : Fin m × Fin n) (lt : x.1.val<y.1.val) : target x<target y := by
    have H := Nat.mul_le_mul_right p.length (show x.1.val+1≤y.1.val by omega)
    rw [Nat.add_mul,one_mul] at H
    have bound : 1+2*x.2.val<p.length := by dsimp [p]; rw [period_len]; have := x.2.isLt; omega
    dsimp [target]; omega
  have inj : Function.Injective f := by
    intro x y eq
    have same : target x=target y := (idx x).symm.trans ((congrArg Fin.val eq).trans (idx y))
    have first : x.1.val=y.1.val := by
      rcases lt_trichotomy x.1.val y.1.val with lt|e|gt
      · have := before x y lt; omega
      · exact e
      · have := before y x gt; omega
    apply Prod.ext (Fin.ext first)
    apply Fin.ext
    dsimp [target] at same; rw [first] at same; omega
  have card := Finset.card_le_card_of_injOn (s:=Finset.univ) (t:=finite_walk_witnessed_up_steps (heights v))
    f (fun x _ => hit x) (fun _ _ _ _ e => inj e)
  simpa using card

theorem length_eq (n d m : Nat) : (path n d m).length=12*n+m*(2*n+2*d+2) := by simp [path]
theorem balanced (n d m : Nat) (h : (d:Int)^2=3*(n:Int)+1) :
    heights (path n d m) 0=heights (path n d m) (Fin.last _) := by
  simp only [heights,Fin.val_zero,List.take_zero,Fin.val_last,List.take_length]
  rw [path,append,base_sig,repeat_sig _ (period_sig n d h)]; rfl
end RecamanBalancedDensity

theorem recaman_balanced_witness_density_approaches_half (c : Nat) :
    ∃ (N : Nat) (u : Fin (N+1) → Int), finite_walk N u ∧ u 0=u (Fin.last N) ∧
      c*N < (2*c+1)*(finite_walk_witnessed_up_steps u).card := by
  let k := 4*c+1
  let n := 3*k*k+2*k
  let d := 3*k+1
  let m := 12*c*n+1
  have sq : (d:Int)^2=3*(n:Int)+1 := by dsimp [d,n]; push_cast; ring
  let v := RecamanBalancedDensity.path n d m
  refine ⟨v.length,RecamanBalancedDensity.heights v,RecamanBalancedDensity.walk v,
    RecamanBalancedDensity.balanced n d m sq,?_⟩
  have count := RecamanBalancedDensity.many_marks n d m sq
  have large : c*(2*d+2)+1≤n := by dsimp [d,n,k]; nlinarith
  have bound := Nat.mul_le_mul_left m large
  have strict : c*(12*n + m*(2*n+2*d+2)) < (2*c+1)*(m*n) := by
    have more : 12*c*n < m := by dsimp [m]; omega
    nlinarith only [bound,more]
  rw [← RecamanBalancedDensity.length_eq n d m] at strict
  exact lt_of_lt_of_le strict (Nat.mul_le_mul_left _ count)
