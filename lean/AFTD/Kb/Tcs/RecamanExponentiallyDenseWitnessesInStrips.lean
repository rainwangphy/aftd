import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanBalancedWitnessDensityApproachesHalf
import AFTD.Kb.Tcs.RecamanProgramAllSuffixWitnesses
import AFTD.Kb.Tcs.RecamanWitnessOfCumulativeAreas
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.RecamanWordDisplacementArea
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Rate

/-!
# recaman_exponentially_dense_witnesses_in_strips

Topic: combinatorics   Node: a9277581035a

Provenance: original. Related work: OP-2872; arXiv:2612.03291v1 §§7.1–7.2. Bounded-height extremal question for the witness–descent inequality.

For every natural h there are arbitrarily long closed sign walks entirely in the interval from −h−1 to 2 in which at least the fraction 1−(2/3)^h of all rises are witnessed.
-/

namespace RecamanNestedDensity
open RecamanProgram RecamanBalancedDensity
open Classical

def possible (p : List Bool) : Prop := ∃ l r : List Bool, p=l++r ∧ sig r=(1,-1)
noncomputable def flag (p : List Bool) (b : Bool) : Nat := if b=true ∧ possible p then 1 else 0
noncomputable def tally : List Bool → List Bool → Nat
  | _,[] => 0
  | p,b::w => flag p b+tally (p++[b]) w

theorem tally_add (p x y : List Bool) : tally p (x++y)=tally p x+tally (p++x) y := by
  induction x generalizing p with
  | nil => simp [tally]
  | cons b x ih =>
    simp [tally,ih,List.append_assoc,Nat.add_assoc]

theorem flag_mono (a p : List Bool) (b : Bool) : flag p b ≤ flag (a++p) b := by
  unfold flag
  split_ifs with h g
  all_goals try omega
  exfalso
  obtain ⟨hb,l,r,e,hr⟩:=h
  exact g ⟨hb,a++l,r,by rw [e,List.append_assoc],hr⟩

theorem tally_mono (a p w : List Bool) : tally p w ≤ tally (a++p) w := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih =>
    simp only [tally,List.append_assoc]
    exact Nat.add_le_add (flag_mono _ _ _) (ih _)

theorem extend (p w : List Bool) : tally [] w ≤ tally p w := by simpa using tally_mono p [] w

theorem repetitions (p w : List Bool) (n : Nat) :
    n*tally [] w ≤ tally p (wordPower w n) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [wordPower,tally_add,Nat.succ_mul,Nat.add_comm (n*tally [] w)]
    exact Nat.add_le_add (extend _ _) (ih _)

theorem prefix_flag {s p : List Bool} {a : Int} (pref : s <+: p)
    (ss : sig s=(0,a+1)) (sp : sig p=(1,a)) : flag p true=1 := by
  obtain ⟨r,e⟩ := pref
  have eq : sig (s++r)=(1,a) := by simpa [e] using sp
  rw [append,ss] at eq
  have one := congrArg Prod.fst eq
  have minus := congrArg Prod.snd eq
  simp only [zero_add,mul_zero,add_zero] at one minus
  have poss : possible p := ⟨s,r,e.symm,Prod.ext one (by omega)⟩
  simp [flag,poss]

theorem tally_sum (p w : List Bool) :
    tally p w = ∑ i : Fin w.length, flag (p++w.take i.val) w[i.val] := by
  induction w generalizing p with
  | nil => simp [tally]
  | cons b w ih =>
    rw [tally,ih]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp [List.append_assoc]

theorem actual {v : List Bool} (i : Fin v.length)
    (b : v[i.val]=true) (can : possible (v.take i.val)) :
    i∈finite_walk_witnessed_up_steps (heights v) := by
  obtain ⟨l,r,e,good⟩:=can
  have sz : l.length+r.length=i.val := by
    simpa [List.length_take,Nat.min_eq_left i.isLt.le] using congrArg List.length e.symm
  have nz : 0<r.length := by
    by_contra! z
    have nil : r=[] := List.length_eq_zero_iff.mp (by omega)
    rw [nil] at good
    norm_num [sig,recaman_word_displacement_area] at good
  let s : Fin (v.length+1) := ⟨l.length,by have := i.isLt;omega⟩
  have src : v.take s.val=l := by
    change v.take l.length=l
    have cut := congrArg (List.take l.length) e
    simpa [List.take_take,Nat.min_eq_left (show l.length ≤ i.val by omega)] using cut
  let A (j : Fin (v.length+1)) := (sig (v.take j.val)).2
  have h:=congrArg Prod.fst (step_values v i)
  change heights v i.succ=heights v i.castSucc+(if v[i.val] then (1:Int) else -1) at h
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [b] using h,s,?_⟩
  apply (recaman_witness_of_cumulative_areas (heights v) A (fun j => congrArg Prod.snd (step_values v j)) s i).mpr
  have target := append l r
  rw [good] at target
  have gap : (i.val:Int)-(s.val:Int)=(r.length:Int) := by
    change (i.val:Int)-(l.length:Int)=(r.length:Int)
    omega
  refine ⟨show l.length < i.val by omega,?_,?_⟩
  · change (sig (v.take i.val)).1=(sig (v.take s.val)).1+1
    rw [e,target,src]
  · change (sig (v.take i.val)).2-(sig (v.take s.val)).2-((i.val:Int)-(s.val:Int))*(sig (v.take s.val)).1= -1
    rw [e,target,src,gap];simp;ring

theorem count_actual (v : List Bool) : tally [] v ≤ (finite_walk_witnessed_up_steps (heights v)).card := by
  classical
  rw [tally_sum]
  let W := finite_walk_witnessed_up_steps (heights v)
  calc
    _ ≤ ∑ i : Fin v.length, (if i∈W then 1 else 0) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [List.nil_append,flag]
      split_ifs with p g
      all_goals try omega
      exact (g (actual i p.1 p.2)).elim
    _ = _ := by simp [W]

end RecamanNestedDensity

namespace RecamanNestedDensity
open RecamanProgram RecamanBalancedDensity
def wrap (b : Bool) (w : List Bool) := ([b]++w)++[!b]
def upper (n : Nat) := wrap true (loops true n)
def lowerCopy (w : List Bool) := wrap false (wordPower w 3)
def nestedPeriod (w : List Bool) := upper w.length ++ lowerCopy w
def growWord (w : List Bool) (m : Nat) := base w.length ++ wordPower (nestedPeriod w) m

theorem upper_sig (n : Nat) : sig (upper n)=(0,3*(n:Int)+1) := by
  rw [upper,wrap,append,append,loop_value]
  norm_num [sig,recaman_word_displacement_area];ring

theorem lower_sig (w : List Bool) (hz : sig w=(0,0)) : sig (lowerCopy w)=(0,-3*(w.length:Int)-1) := by
  rw [lowerCopy,wrap,append,append,repeat_sig _ hz]
  norm_num [sig,recaman_word_displacement_area];ring

theorem period_neutral (w : List Bool) (hz : sig w=(0,0)) : sig (nestedPeriod w)=(0,0) := by
  rw [nestedPeriod,append,upper_sig,lower_sig w hz]
  simp

theorem grow_neutral (w : List Bool) (hz : sig w=(0,0)) (m : Nat) : sig (growWord w m)=(0,0) := by
  rw [growWord,append,base_sig,repeat_sig _ (period_neutral w hz)];simp

theorem grow_length (w : List Bool) (m : Nat) : (growWord w m).length=12*w.length+m*(5*w.length+4) := by
  simp only [growWord,nestedPeriod,upper,lowerCopy,wrap,List.length_append,repeat_length,loops_len,base_len,List.length_cons,List.length_nil];ring

theorem many_loops (p : List Bool) (n : Nat)
    (hit : ∀ i<n,flag (p++loops true i) true=1) : n  ≤  tally p (loops true n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have old := ih (fun i hi => hit i (Nat.lt_succ_of_lt hi))
    have last := hit n (Nat.lt_succ_self n)
    rw [loops_add true n 1,tally_add]
    change n+1  ≤  tally p (loops true n)+(flag (p++loops true n) true+_)
    omega

theorem upper_reward (n : Nat) (p : List Bool) (hp : base n <+: p) (hz : sig p=(0,0)) :
    n  ≤  tally p (upper n) := by
  have marks (i : Nat) (hi : i<n) : flag ((p++[true])++loops true i) true=1 := by
    let s:=loops true (3*i+1)
    have le : 3*i+1 ≤ 3*n := by omega
    have eq := loops_add true (3*i+1) (3*n-(3*i+1))
    rw [Nat.add_sub_of_le le] at eq
    have hs : s <+: base n := ⟨loops true (3*n-(3*i+1))++loops false (3*n),by
      simp [s,base,eq,List.append_assoc]⟩
    have q : p <+: (p++[true])++loops true i := ⟨[true]++loops true i,by simp [List.append_assoc]⟩
    apply prefix_flag ((hs.trans hp).trans q) (a:=3*(i:Int))
    · simp [s,loop_value]
    · rw [append,append,hz,loop_value]
      norm_num [sig,recaman_word_displacement_area];ring
  have gain := many_loops (p++[true]) n marks
  unfold upper wrap
  rw [tally_add,tally_add]
  omega

theorem lower_reward (w p : List Bool) : 3*tally [] w  ≤  tally p (lowerCopy w) := by
  have gain:=repetitions (p++[false]) w 3
  rw [lowerCopy,wrap,tally_add,tally_add]
  omega

theorem grow_reward (w : List Bool) (hz : sig w=(0,0)) (m : Nat) :
    m*(w.length+3*tally [] w)  ≤  tally [] (growWord w m) := by
  let P:=nestedPeriod w
  have repeats (k : Nat) (p : List Bool) (hp : base w.length <+: p) (zero : sig p=(0,0)) :
      k*(w.length+3*tally [] w)  ≤  tally p (wordPower P k) := by
    induction k generalizing p with
    | zero => simp
    | succ k ih =>
      have first : w.length+3*tally [] w  ≤  tally p P := by
        change _  ≤  tally p (upper w.length++lowerCopy w)
        rw [tally_add]
        exact Nat.add_le_add (upper_reward _ _ hp zero) (lower_reward _ _)
      have tail : base w.length <+: p++P := hp.trans ⟨P,rfl⟩
      have val : sig (p++P)=(0,0) := by rw [append,zero,period_neutral w hz];simp
      have later:=ih (p++P) tail val
      rw [wordPower,tally_add,Nat.succ_mul]
      omega
  have cnt:=repeats m (base w.length) (⟨[],List.append_nil _⟩) (base_sig _)
  change _  ≤  tally [] (base w.length++wordPower P m)
  rw [tally_add];simp only [List.nil_append];omega

def within (a b : Int) (w : List Bool) := ∀ i : Nat, a  ≤  (sig (w.take i)).1 ∧ (sig (w.take i)).1  ≤  b

theorem within_append {a b : Int} {x y : List Bool} (hx : within a b x) (hy : within a b y)
    (zero : (sig x).1=0) : within a b (x++y) := by
  intro i
  by_cases lo : i ≤ x.length
  · simpa [List.take_append,Nat.sub_eq_zero_of_le lo] using hx i
  · have l : x.length ≤ i := by omega
    rw [List.take_append,List.take_of_length_le l,append,zero]
    simpa using hy (i-x.length)

theorem within_power {a b : Int} {w : List Bool} (h : within a b w) (zero : (sig w).1=0) (k : Nat) :
    within a b (wordPower w k) := by
  induction k with
  | zero => intro i;simpa [wordPower,sig,recaman_word_displacement_area] using h 0
  | succ k ih => exact within_append h ih zero

theorem within_loops (b : Bool) (n : Nat) : within (if b then 0 else -1) (if b then 1 else 0) (loops b n) := by
  intro i
  induction n generalizing i with
  | zero => cases b <;> simp [loops,sig,recaman_word_displacement_area]
  | succ n ih =>
    cases i with
    | zero => cases b <;> simp [sig,recaman_word_displacement_area]
    | succ i =>
      cases i with
      | zero => cases b <;> simp [loops,sig,recaman_word_displacement_area]
      | succ i =>
        cases b <;> simpa [loops,sig,recaman_word_displacement_area] using ih i

theorem within_wrap {a b : Int} (s : Bool) {w : List Bool} (wh : within a b w) (zero : (sig w).1=0) :
    let v : Int := if s then 1 else -1
    within (min 0 (a+v)) (max 0 (b+v)) (wrap s w) := by
  intro v i
  cases i with
  | zero => simp [sig,recaman_word_displacement_area]
  | succ i =>
    by_cases hi : i ≤ w.length
    · have cut : (wrap s w).take (i+1)=s::w.take i := by
        change s::((w++[!s]).take i)=_
        simp [List.take_append,Nat.sub_eq_zero_of_le hi]
      rw [cut]
      change min 0 (a+v)  ≤  v+(sig (w.take i)).1 ∧ v+(sig (w.take i)).1  ≤  max 0 (b+v)
      have h:=wh i
      exact ⟨(min_le_right _ _).trans (by omega),(show v+(sig (w.take i)).1 ≤ b+v by omega).trans (le_max_right _ _)⟩
    · have fin : (wrap s w).length  ≤  i+1 := by simp [wrap];omega
      rw [List.take_of_length_le fin,wrap,append,append,zero]
      cases s <;> simp [sig,recaman_word_displacement_area]

theorem base_bounds (n : Nat) : within (-1) 2 (base n) := by
  apply within_append
  · intro i;have l:=within_loops true (3*n) i;simp at l;omega
  · intro i;have l:=within_loops false (3*n) i;simp at l;omega
  · rw [loop_value]

theorem grow_bounds {d : Nat} {w : List Bool} (wh : within (-(d:Int)-1) 2 w) (zero : sig w=(0,0)) (m : Nat) :
    within (-(d:Int)-2) 2 (growWord w m) := by
  have cover : within (-(d:Int)-2) 2 (nestedPeriod w) := by
    apply within_append
    · have v := within_wrap true (within_loops true w.length) (show (sig (loops true w.length)).1=0 by rw [loop_value])
      intro i;have e:=v i
      change _  ≤  (sig ((upper w.length).take i)).1 ∧ _ at e
      norm_num [upper] at e ⊢
      omega
    · have z : (sig (wordPower w 3)).1=0 := by rw [repeat_sig _ zero]
      have v:=within_wrap false (within_power wh (by rw [zero]) 3) z
      intro i; have e:=v i
      change _  ≤  (sig ((lowerCopy w).take i)).1 ∧ _ at e
      simp only [Bool.false_eq_true,↓reduceIte] at e
      change _ ≤ (sig ((lowerCopy w).take i)).1 ∧ (sig ((lowerCopy w).take i)).1 ≤ _ at e
      omega
    · rw [upper_sig]
  apply within_append _ (within_power cover (by rw [period_neutral _ zero]) m) (by rw [base_sig])
  intro i;have e:=base_bounds w.length i;omega
end RecamanNestedDensity

namespace RecamanNestedDensity
open RecamanProgram RecamanBalancedDensity

theorem construction (h : Nat) : ∃ w : List Bool,
    0<w.length ∧ sig w=(0,0) ∧ within (-(h:Int)-1) 2 w ∧
    3^h*w.length ≤ 2^h*w.length+2*3^h*tally [] w := by
  induction h with
  | zero =>
    refine ⟨base 1,by simp,base_sig _,?_,by simp⟩
    simpa using base_bounds 1
  | succ h ih =>
    obtain ⟨w,pos,zero,bounds,rate⟩ := ih
    let A:=3^h
    let B:=2^h
    let q:=24*A
    let m:=72*A
    let v:=wordPower w q
    let n:=v.length
    have nval : n=q*w.length := repeat_length _ _
    have val : sig v=(0,0) := repeat_sig _ zero _
    have vlim : within (-(h:Int)-1) 2 v := within_power bounds (by rw [zero]) _
    have vpre : q*tally [] w ≤ tally [] v := repetitions [] w q
    have qp : 0<q := by dsimp [q,A];positivity
    have nl : q ≤ n := by rw [nval]; simpa only [Nat.mul_one] using Nat.mul_le_mul_left q pos
    have scaled : A*n ≤ B*n+2*A*tally [] v := by
      change A*w.length ≤ B*w.length+2*A*tally [] w at rate
      have orig:=Nat.mul_le_mul_left q rate
      have extra:=Nat.mul_le_mul_left (2*A) vpre
      rw [nval]
      nlinarith only [orig,extra]
    have gain : m*(n+3*tally [] v) ≤ tally [] (growWord v m) := grow_reward _ val _
    have size : (growWord v m).length=12*n+m*(5*n+4) := grow_length _ _
    have bp : 1 ≤ B := Nat.one_le_pow _ _ (by decide)
    have full : 36*A*n+12*A*m ≤ B*m*n := by
      have nn : 24*A*m ≤ n*m := Nat.mul_le_mul_right m nl
      have mm : 72*A*n=m*n := rfl
      have bb:=Nat.mul_le_mul_right (m*n) bp
      nlinarith only [nn,mm,bb]
    refine ⟨growWord v m,by rw [size];omega,grow_neutral _ val _,?_,?_⟩
    · simpa only [Nat.cast_succ,show -((h:Int)+1)-1= -(h:Int)-2 by ring] using grow_bounds vlim val m
    · rw [size,pow_succ,pow_succ]
      change (A*3)*(12*n+m*(5*n+4)) ≤ (B*2)*(12*n+m*(5*n+4)) + 2*(A*3)*tally [] (growWord v m)
      have compensate:=Nat.mul_le_mul_left (9*m) scaled
      have earned:=Nat.mul_le_mul_left (6*A) gain
      nlinarith only [full,compensate,earned,Nat.zero_le (B*n),Nat.zero_le (B*m)]
end RecamanNestedDensity

theorem recaman_exponentially_dense_witnesses_in_strips (h L : Nat) :
    ∃ (N : Nat) (u : Fin (N+1) → Int), L < N ∧ finite_walk N u ∧ u 0=u (Fin.last N) ∧
      (∀ i, -(h:Int)-1 ≤ u i ∧ u i ≤ 2) ∧
      3^h*N ≤ 2^h*N+2*3^h*(finite_walk_witnessed_up_steps u).card := by
  obtain ⟨w,pos,zero,lim,rate⟩:=RecamanNestedDensity.construction h
  let v:=RecamanBalancedDensity.wordPower w (L+1)
  have nval : v.length=(L+1)*w.length := RecamanBalancedDensity.repeat_length _ _
  have neutral : RecamanProgram.sig v=(0,0) := RecamanBalancedDensity.repeat_sig _ zero _
  have times : L<v.length := by
    rw [nval];have low:=Nat.mul_le_mul_left (L+1) pos;omega
  refine ⟨v.length,RecamanBalancedDensity.heights v,times,RecamanBalancedDensity.walk v,?_,?_,?_⟩
  · simp only [RecamanBalancedDensity.heights,Fin.val_zero,List.take_zero,Fin.val_last,List.take_length]
    rw [neutral];rfl
  · exact fun i => RecamanNestedDensity.within_power lim (by rw [zero]) (L+1) i.val
  · have cnt : (L+1)*RecamanNestedDensity.tally [] w ≤ (finite_walk_witnessed_up_steps (RecamanBalancedDensity.heights v)).card :=
      (RecamanNestedDensity.repetitions [] w (L+1)).trans (RecamanNestedDensity.count_actual v)
    have scaled:=Nat.mul_le_mul_left (L+1) rate
    have final:=Nat.mul_le_mul_left (2*3^h) cnt
    have nums : 3^h*v.length ≤ 2^h*v.length+2*3^h*(finite_walk_witnessed_up_steps (RecamanBalancedDensity.heights v)).card := by
      nlinarith only [scaled,final,congrArg ((3^h)*·) nval,congrArg ((2^h)*·) nval]
    exact nums
