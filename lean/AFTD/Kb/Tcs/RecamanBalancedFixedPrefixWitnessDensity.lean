import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanBalancedWitnessDensityApproachesHalf
import AFTD.Kb.Tcs.RecamanWitnessOfCumulativeAreas
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.RecamanWordDisplacementArea
import AFTD.Kb.Tcs.RecamanProgramAllSuffixWitnesses
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.M

/-!
# recaman_balanced_fixed_prefix_witness_density

Topic: combinatorics   Node: b510059ea7b7

Provenance: original. Related work: OP-2872, arXiv:2612.03291v1 §§7.2, 8. Fixed-period boundary sensitivity for the height-band proof route.

For every nonnegative integer c there is a prefix length B such that, for every separation K, some finite balanced unit-step walk has more than the fraction c/(2c+1) of all its steps at indices t at least B+K which are witnessed rises and for which every witness starts strictly before B. In particular a fixed lag can miss a proportion arbitrarily close to half of all steps.
-/

namespace RecamanBalancedDensity
open RecamanProgram

def apex (n : Nat) : List Bool := ([true]++loops true n)++[false]

theorem apex_sig (n : Nat) : sig (apex n)=(0,3*(n:Int)+1) := by
  rw [apex,append,append,loop_value]
  norm_num [sig,recaman_word_displacement_area]; ring

theorem head_sig (b : Bool) (w : List Bool) :
    (sig (b::w)).1 = (if b then (1:Int) else -1)+(sig w).1 := rfl

theorem cut_left (x y : List Bool) (i : Nat) (hi : i  ≤  x.length) :
    (x++y).take i=x.take i := by simp [List.take_append,Nat.sub_eq_zero_of_le hi]

theorem cut_right (x y : List Bool) (i : Nat) (hi : x.length  ≤  i) :
    (x++y).take i=x++y.take (i-x.length) := by simp [List.take_append,List.take_of_length_le hi]

theorem loops_above (n i : Nat) : 0 ≤ (sig ((loops true n).take i)).1 := by
  induction n generalizing i with
  | zero => simp [loops,sig,recaman_word_displacement_area]
  | succ n ih =>
    cases i with
    | zero => simp [loops,sig,recaman_word_displacement_area]
    | succ i =>
      cases i with
      | zero => simp [loops,sig,recaman_word_displacement_area]
      | succ i => simpa [loops,head_sig] using ih i

theorem pit_below (d i : Nat) : (sig ((pit d).take i)).1 ≤ 0 ∧
    ((sig ((pit d).take i)).1=0 → i=0 ∨ (pit d).length ≤ i) := by
  induction d generalizing i with
  | zero => simp [pit,sig,recaman_word_displacement_area]
  | succ d ih =>
    cases i with
    | zero => simp [sig,recaman_word_displacement_area]
    | succ i =>
      by_cases hi : i ≤ (pit d).length
      · have cut : ((pit (d+1)).take (i+1))=false::((pit d).take i) := by
          change false::((pit d++[true]).take i)=_
          rw [cut_left _ _ _ hi]
        rw [cut,head_sig]
        have h := (ih i).1
        simp only [Bool.false_eq_true,↓reduceIte]
        omega
      · have ends : (pit (d+1)).length ≤ i+1 := by simp only [pit_len] at *; omega
        rw [List.take_of_length_le ends,pit_sig]
        exact ⟨le_rfl,fun _ => Or.inr ends⟩

theorem apex_zero (n i : Nat) (h : (sig ((apex n).take i)).1=0) :
    (sig ((apex n).take i)).2=0 ∨ (sig ((apex n).take i)).2=3*(n:Int)+1 := by
  cases i with
  | zero => exact Or.inl rfl
  | succ i =>
    by_cases hi : i ≤ (loops true n).length
    · have cut : (apex n).take (i+1)=true::(loops true n).take i := by
        change true::((loops true n++[false]).take i)=_
        rw [cut_left _ _ _ hi]
      rw [cut,head_sig] at h
      have b:=loops_above n i
      simp at h; omega
    · have ends : (apex n).length ≤ i+1 := by simp [apex] at *;omega
      rw [List.take_of_length_le ends,apex_sig]; exact Or.inr rfl

theorem period_zero (n d i : Nat) (h : (d:Int)^2=3*(n:Int)+1)
    (hz : (sig ((period n d).take i)).1=0) :
    (sig ((period n d).take i)).2=0 ∨ (sig ((period n d).take i)).2=3*(n:Int)+1 := by
  change (sig ((apex n++pit d).take i)).1=0 at hz
  change (sig ((apex n++pit d).take i)).2=0 ∨ _
  by_cases hi : i ≤ (apex n).length
  · have eq := cut_left (apex n) (pit d) i hi
    change (sig ((apex n++pit d).take i)).2=0 ∨ (sig ((apex n++pit d).take i)).2=_
    rw [eq] at hz ⊢
    exact apex_zero n i hz
  · have eq := cut_right (apex n) (pit d) i (by omega)
    change (sig ((apex n++pit d).take i)).2=0 ∨ (sig ((apex n++pit d).take i)).2=_
    rw [eq,append,apex_sig] at hz ⊢
    simp only [zero_add,mul_zero,add_zero] at hz ⊢
    rcases (pit_below d (i-(apex n).length)).2 hz with z|late
    · simp [z,sig,recaman_word_displacement_area]
    · rw [List.take_of_length_le late,pit_sig]; left; dsimp; linarith

theorem periodic_zero (n d m i : Nat) (h : (d:Int)^2=3*(n:Int)+1)
    (hz : (sig ((wordPower (period n d) m).take i)).1=0) :
    (sig ((wordPower (period n d) m).take i)).2=0 ∨
    (sig ((wordPower (period n d) m).take i)).2=3*(n:Int)+1 := by
  induction m generalizing i with
  | zero => exact Or.inl (by simp [wordPower,sig,recaman_word_displacement_area])
  | succ m ih =>
    simp only [wordPower] at hz ⊢
    by_cases hi : i ≤ (period n d).length
    · rw [cut_left _ _ _ hi] at hz ⊢
      exact period_zero n d i h hz
    · rw [cut_right _ _ _ (by omega),append,period_sig _ _ h] at hz ⊢
      simp only [zero_add,mul_zero,add_zero] at hz ⊢
      exact ih _ hz

theorem after_base (n d m i : Nat) (h : (d:Int)^2=3*(n:Int)+1)
    (hi : (base n).length ≤ i) (hz : (sig ((path n d m).take i)).1=0) :
    (sig ((path n d m).take i)).2=0 ∨ (sig ((path n d m).take i)).2=3*(n:Int)+1 := by
  rw [path,cut_right _ _ _ hi,append,base_sig] at hz ⊢
  simp only [zero_add,mul_zero,add_zero] at hz ⊢
  exact periodic_zero _ _ _ _ h hz

open Classical in
noncomputable def earlySources {N : Nat} (u : Fin (N+1) → Int) (B K : Nat) : Finset (Fin N) :=
  (finite_walk_witnessed_up_steps u).filter (fun t => B+K≤t.val ∧ ∀ s, finite_walk_witness u s t → s.val<B)
theorem many_early_sources (n d m K : Nat) (h : (d:Int)^2=3*(n:Int)+1) :
    m*n ≤ (earlySources (heights (path n d (K+m))) (base n).length K).card := by
  classical
  let p := period n d
  let M := K+m
  let v := path n d M
  let target (j : Fin m × Fin n) := ((base n).length+(K+j.1.val)*p.length)+(1+2*j.2.val)
  have marked (j : Fin m × Fin n) :
      ∃ ix : Fin v.length, ix.val=target j ∧ ix∈earlySources (heights v) (base n).length K := by
    let i := j.2.val
    let q := K+j.1.val
    have ih : i<n := j.2.isLt
    have qh : q < M := Nat.add_lt_add_left j.1.isLt K
    have ih' : i+1+(n-(i+1))=n := by omega
    have qh' : q+1+(M-(q+1))=M := by omega
    let s := loops true (3*i+1)
    let t := ((base n++wordPower p q)++[true])++loops true i
    have slen : s.length=2*(3*i+1) := loops_len _ _
    have tlen : t.length=target j := by simp [t,target,q,i]; ring
    have sl : ∃ rest, v=s++rest := by
      have hn : 3*i+1+(3*n-(3*i+1))=3*n := by omega
      have hloop := loops_add true (3*i+1) (3*n-(3*i+1))
      rw [hn] at hloop
      exact ⟨loops true (3*n-(3*i+1))++loops false (3*n)++wordPower p M,by
        simp only [v,path,base,hloop,s,List.append_assoc,p]⟩
    have tl : ∃ rest, v=t++true::rest := by
      have hr : wordPower p M=wordPower p q++p++wordPower p (M-(q+1)) := by
        calc
          wordPower p M = wordPower p (q+(M-(q+1)+1)) := congrArg (wordPower p) (by omega)
          _ = _ := by rw [repeat_add,wordPower,List.append_assoc]
      have hl : loops true n=loops true i++true::false::loops true (n-(i+1)) := by
        have hh : i+(n-(i+1)+1)=n := by omega
        rw [← hh,loops_add]
        congr 1
        rw [hh]
        rfl
      refine ⟨[false]++loops true (n-(i+1))++[false]++pit d++wordPower p (M-(q+1)),?_⟩
      change base n++wordPower p M=_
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
    refine ⟨ix,l.trans tlen,Finset.mem_filter.mpr ⟨yes,?_,?_⟩⟩
    · have pp : 1≤p.length := by simp [p]
      have low := Nat.mul_le_mul_left (K+j.1.val) pp
      rw [l,tlen]; dsimp [target]; omega
    · intro z witness
      by_contra! late
      have form : sig (v.take ix.val)=(1,3*(i:Int)) := by
        rw [l,ht,List.take_left]; exact ts
      let areas (x : Fin (v.length+1)) := (sig (v.take x.val)).2
      obtain ⟨_,height,area⟩ := (recaman_witness_of_cumulative_areas (heights v) areas
        (fun x => congrArg Prod.snd (step_values v x)) z ix).mp witness
      change (sig (v.take ix.val)).1=(sig (v.take z.val)).1+1 at height
      rw [form] at height
      have zero : (sig (v.take z.val)).1=0 := by dsimp at height; omega
      change (sig (v.take ix.val)).2-(sig (v.take z.val)).2-_* (sig (v.take z.val)).1= -1 at area
      rw [form,zero] at area
      simp only [mul_zero,sub_zero] at area
      rcases after_base n d M z.val h late zero with lo|up
      · change (sig (v.take z.val)).2=0 at lo; omega
      · change (sig (v.take z.val)).2=3*(n:Int)+1 at up; omega
  choose f idx hit using marked
  have before (x y : Fin m × Fin n) (lt : x.1.val<y.1.val) : target x<target y := by
    have H := Nat.mul_le_mul_right p.length (show (K+x.1.val)+1≤K+y.1.val by omega)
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
  have card := Finset.card_le_card_of_injOn (s:=Finset.univ) (t:=earlySources (heights v) (base n).length K)
    f (fun x _ => hit x) (fun _ _ _ _ e => inj e)
  simpa using card

end RecamanBalancedDensity

open Classical in
theorem recaman_balanced_fixed_prefix_witness_density (c : Nat) :
    ∃ B : Nat, ∀ K : Nat, ∃ (N : Nat) (u : Fin (N+1) → Int), finite_walk N u ∧
      u 0 = u (Fin.last N) ∧ c*N < (2*c+1)*((finite_walk_witnessed_up_steps u).filter
        (fun t => B+K ≤ t.val ∧ ∀ s, finite_walk_witness u s t → s.val < B)).card := by
  let k := 4*c+1
  let n := 3*k*k+2*k
  let d := 3*k+1
  refine ⟨(RecamanBalancedDensity.base n).length,?_⟩
  intro K
  let m := c*(12*n+K*(2*n+2*d+2))+1
  let v := RecamanBalancedDensity.path n d (K+m)
  have sq : (d:Int)^2=3*(n:Int)+1 := by dsimp [d,n]; ring
  refine ⟨v.length,RecamanBalancedDensity.heights v,RecamanBalancedDensity.walk v,
    RecamanBalancedDensity.balanced n d (K+m) sq,?_⟩
  have count := RecamanBalancedDensity.many_early_sources n d m K sq
  have large : c*(2*d+2)+1≤n := by dsimp [d,n,k]; nlinarith
  have bound := Nat.mul_le_mul_left m large
  have more : c*(12*n+K*(2*n+2*d+2)) < m := by dsimp [m]; omega
  have strict : c*(12*n+(K+m)*(2*n+2*d+2)) < (2*c+1)*(m*n) := by nlinarith only [bound,more]
  rw [← RecamanBalancedDensity.length_eq n d (K+m)] at strict
  exact lt_of_lt_of_le strict (Nat.mul_le_mul_left _ count)
