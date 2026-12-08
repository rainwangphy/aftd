import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanSharpTaggedIntervalDensity
import AFTD.Kb.Tcs.RecamanShallowAreaPartialMatching
import AFTD.Kb.Tcs.RecamanShallowTaggedFactorExclusions
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.RecamanShallowChargeFactorExclusions
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.RecamanLevelArea
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.RecamanExactAreaCharge
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.RecamanShallowAreaAssignment
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.G

/-!
# recaman_shallow_witness_three_tenths

Topic: combinatorics   Node: de0b1e200ec9

Provenance: original. Related work: OP-2872, https://arxiv.org/html/2612.03291v1, §§7.1 and 7.3. The paper gives the extremal ten-step word for the full count and its error-removal argument. The bound for shallow witnessed rises is new.

In every finite sign walk, at most three tenths of all steps are shallow witnessed rises. A rise is shallow when the interval from its latest witness contains no drawdown of three.
-/

namespace RecamanShallowCopies
open ShallowTag ShallowFrontier

theorem weight_count (w : List Char) : ShallowTag.weight w=10*(w.count 'P':ℤ)-3*(w.length:ℤ) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    by_cases eq : c='P' <;> simp [ShallowTag.weight,gain,List.count_cons,eq] at ih ⊢ <;> omega

theorem tagged_iff {N : Nat} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) (d : Fin N) :
    tag u d.val='P' ↔ paid u d := by
  classical
  have unique : (∃ e : Fin N,e.val=d.val ∧ paid u e) ↔ paid u d := by
    constructor
    · rintro ⟨e,eq,hd⟩
      exact (Fin.ext eq : e=d) ▸ hd
    · exact fun hd => ⟨d,rfl,hd⟩
  by_cases pos : paid u d
  · obtain ⟨t,ht,e⟩ := Finset.mem_image.mp pos
    have edge := ((recaman_shallow_area_partial_matching u hu).2 t ht).1
    rw [e] at edge
    have down := (Finset.mem_filter.mp edge).2
    have no : signAt u d.val=false := by simp [signAt,H,point_cast,point_succ,down] <;> omega
    simp [tag,no,unique,pos]
  · cases h : signAt u d.val <;> simp [tag,unique,pos,h]

theorem counted (f : Nat → Char) (n : Nat) :
    ((List.range n).map f).count 'P'=((Finset.range n).filter (fun k => f k='P')).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.count_append,Finset.range_add_one,Finset.filter_insert]
    by_cases yes : f n='P' <;> simp [yes,ih,Finset.mem_filter]

theorem coarse {N : Nat} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) :
    10*(recaman_shallow_witness_targets u).card ≤ 3*N+23 := by
  classical
  let T:=recaman_shallow_witness_targets u
  let P:=T.image (recaman_shallow_area_assignment u)
  have byTime : P.image Fin.val=(Finset.range N).filter (fun k => tag u k='P') := by
    ext k
    constructor
    · rintro he
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr d.isLt,(tagged_iff u hu d).mpr hd⟩
    · intro he
      obtain ⟨bound,yes⟩ := Finset.mem_filter.mp he
      let d : Fin N:=⟨k,Finset.mem_range.mp bound⟩
      exact Finset.mem_image.mpr ⟨d,(tagged_iff u hu d).mp yes,rfl⟩
  have cardP : P.card=T.card := Finset.card_image_of_injOn (recaman_shallow_area_partial_matching u hu).1
  have actual : (tags u 0 N).count 'P'=T.card := by
    change ((List.range N).map (fun i => tag u (0+i))).count 'P'=_
    simp only [Nat.zero_add]
    rw [counted,←byTime,Finset.card_image_of_injective _ Fin.val_injective,cardP]
  have bound := local_paid_weight u hu 0 N (by omega)
  rw [weight_count,actual,tags_len] at bound
  change 10*T.card ≤ 3*N+23
  omega

def vertex {n m : Nat} (a : Nat) (bd : a+n ≤ m) (i : Fin (n+1)) : Fin (m+1) :=
  ⟨a+i.val,by have := i.isLt; omega⟩
def target {n m : Nat} (a : Nat) (bd : a+n ≤ m) (t : Fin n) : Fin m :=
  ⟨a+t.val,by have := t.isLt; omega⟩

theorem target_cast {n m : Nat} (a : Nat) (bd : a+n ≤ m) (t : Fin n) :
    (target a bd t).castSucc=vertex a bd t.castSucc := rfl
theorem target_succ {n m : Nat} (a : Nat) (bd : a+n ≤ m) (t : Fin n) :
    (target a bd t).succ=vertex a bd t.succ := Fin.ext (by dsimp [target,vertex]; omega)

theorem preimage {n m : Nat} (a : Nat) (bd : a+n ≤ m) (s t : Fin (n+1))
    (i : Fin (m+1)) (lo : vertex a bd s ≤ i) (hi : i ≤ vertex a bd t) :
    ∃ j : Fin (n+1),s ≤ j ∧ j ≤ t ∧ vertex a bd j=i := by
  change a+s.val ≤ i.val at lo
  change i.val ≤ a+t.val at hi
  let j : Fin (n+1):=⟨i.val-a,by have := t.isLt; omega⟩
  refine ⟨j,?_,?_,Fin.ext ?_⟩
  · change s.val ≤ i.val-a; omega
  · change i.val-a ≤ t.val; omega
  · change a+(i.val-a)=i.val; omega

theorem copy_witness {n m : Nat} (a : Nat) (bd : a+n ≤ m)
    (u : Fin (n+1) → ℤ) (v : Fin (m+1) → ℤ) (c : ℤ) (copy : ∀ i,v (vertex a bd i)=u i+c)
    (s : Fin (n+1)) (t : Fin n) (w : finite_walk_witness u s t) :
    finite_walk_witness v (vertex a bd s) (target a bd t) := by
  have st : s.val<t.val := w.1
  refine ⟨by change a+s.val<a+t.val; omega,?_,?_⟩
  · rw [target_cast,copy,copy,w.2.1]; ring
  · rw [←w.2.2,target_cast]
    symm
    apply Finset.sum_bij (fun i _ => vertex a bd i)
    · intro i hi
      obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hi
      exact Finset.mem_Ico.mpr ⟨Nat.add_le_add_left (show s.val ≤ i.val from lo) a,
        Nat.add_lt_add_left (show i.val<t.val from up) a⟩
    · intro i _ j _ eq
      apply Fin.ext
      exact Nat.add_left_cancel (congrArg Fin.val eq : a+i.val=a+j.val)
    · intro j hj
      obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hj
      obtain ⟨i,low,_,eq⟩ := preimage a bd s t.castSucc j lo hi.le
      refine ⟨i,Finset.mem_Ico.mpr ⟨low,?_⟩,eq⟩
      rw [←eq] at hi
      exact Nat.lt_of_add_lt_add_left (show a+i.val<a+t.val from hi)
    · intro i _
      rw [copy,copy]; ring

theorem copy_shallow {n m : Nat} (a : Nat) (bd : a+n ≤ m)
    (u : Fin (n+1) → ℤ) (v : Fin (m+1) → ℤ) (c : ℤ) (copy : ∀ i,v (vertex a bd i)=u i+c)
    (t : Fin n) (ht : t∈recaman_shallow_witness_targets u) :
    target a bd t∈recaman_shallow_witness_targets v := by
  classical
  obtain ⟨hit,s,sw,_,low⟩ := Finset.mem_filter.mp ht
  have up := (Finset.mem_filter.mp hit).2.1
  let x:=target a bd t
  have witness := copy_witness a bd u v c copy s t sw
  let S:=Finset.univ.filter (fun i => finite_walk_witness v i x)
  have mem (i) (h : finite_walk_witness v i x) : i∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  have non : S.Nonempty := ⟨vertex a bd s,mem _ witness⟩
  let z:=S.max' non
  have hz : finite_walk_witness v z x := (Finset.mem_filter.mp (Finset.max'_mem S non)).2
  have best (i) (h : finite_walk_witness v i x) : i ≤ z := Finset.le_max' S i (mem i h)
  have xu : v x.succ=v x.castSucc+1 := by
    dsimp only [x]; rw [target_succ,target_cast,copy,copy,up]; ring
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,xu,z,hz⟩,z,hz,best,?_⟩
  intro i j zi ij jt
  change j ≤ vertex a bd t.castSucc at jt
  have si := (best _ witness).trans zi
  obtain ⟨p,sp,_,rfl⟩ := preimage a bd s t.castSucc i si (ij.trans jt)
  obtain ⟨q,_,qt,rfl⟩ := preimage a bd s t.castSucc j (si.trans ij) jt
  have pq : p ≤ q := Nat.le_of_add_le_add_left (show a+p.val ≤ a+q.val from ij)
  have within := low p q sp pq qt
  rw [copy,copy]; omega

def twice {n : Nat} (u : Fin (n+1) → ℤ) (i : Fin (n+n+1)) : ℤ :=
  if first : i.val ≤ n then u ⟨i.val,by omega⟩
  else u ⟨i.val-n,by have := i.isLt; omega⟩+(u (Fin.last n)-u 0)

theorem twice_head {n : Nat} (u : Fin (n+1) → ℤ) (i : Fin (n+1)) :
    twice u (vertex 0 (show 0+n ≤ n+n by omega) i)=u i+0 := by
  have b : (vertex 0 (show 0+n ≤ n+n by omega) i).val ≤ n := by
    change 0+i.val ≤ n; have := i.isLt; omega
  simp only [twice,dif_pos b,add_zero]
  congr 1
  apply Fin.ext; simp [vertex]

theorem twice_tail {n : Nat} (u : Fin (n+1) → ℤ) (i : Fin (n+1)) :
    twice u (vertex n (show n+n ≤ n+n from le_rfl) i)=u i+(u (Fin.last n)-u 0) := by
  by_cases z : i.val=0
  · have eq : i=0 := Fin.ext z
    subst i
    simp [twice,vertex]
    exact congrArg u (Fin.ext rfl)
  · have b : ¬(vertex n (show n+n ≤ n+n from le_rfl) i).val ≤ n := by
      change ¬n+i.val ≤ n; omega
    simp only [twice,dif_neg b]
    congr 1
    apply congrArg u
    apply Fin.ext; simp [vertex]

theorem twice_walk {n : Nat} (u : Fin (n+1) → ℤ) (hu : finite_walk n u) :
    finite_walk (n+n) (twice u) := by
  intro t
  have h := t.isLt
  have fromCopy (a : Nat) (bd : a+n ≤ n+n) (i : Fin n) (e : t=target a bd i)
      (c : ℤ) (copy : ∀ v,twice u (vertex a bd v)=u v+c) :
      twice u t.succ=twice u t.castSucc+1 ∨ twice u t.succ=twice u t.castSucc-1 := by
    rw [e,target_succ,target_cast,copy,copy]
    rcases hu i with up|down <;> omega
  by_cases first : t.val<n
  · let i : Fin n:=⟨t.val,first⟩
    exact fromCopy 0 (by omega) i (Fin.ext (by simp [target,i])) 0 (twice_head u)
  · let i : Fin n:=⟨t.val-n,by omega⟩
    exact fromCopy n le_rfl i (Fin.ext (by change t.val=n+(t.val-n); omega)) _ (twice_tail u)

theorem double_count {n : Nat} (u : Fin (n+1) → ℤ) :
    2*(recaman_shallow_witness_targets u).card ≤ (recaman_shallow_witness_targets (twice u)).card := by
  classical
  let T:=recaman_shallow_witness_targets u
  let bd : 0+n ≤ n+n := by omega
  let f:=target 0 bd
  let g:=target n (show n+n ≤ n+n from le_rfl)
  have inj (a : Nat) (bound : a+n ≤ n+n) : Function.Injective (target a bound) := by
    intro i j h; exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h : a+i.val=a+j.val))
  have disj : Disjoint (T.image f) (T.image g) := by
    apply Finset.disjoint_left.mpr
    intro d l r
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp l
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp r
    have e : n+j.val=0+i.val := congrArg Fin.val eq
    have := i.isLt
    omega
  have sub : T.image f ∪ T.image g ⊆ recaman_shallow_witness_targets (twice u) := by
    apply Finset.union_subset
    · intro d hd
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hd
      exact copy_shallow 0 bd u _ _ (twice_head u) i hi
    · intro d hd
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hd
      exact copy_shallow n le_rfl u _ _ (twice_tail u) i hi
  have le := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint disj,Finset.card_image_of_injective _ (inj 0 bd),
    Finset.card_image_of_injective _ (inj n le_rfl)] at le
  change 2*T.card ≤ _
  omega

def slack : Nat → Nat | 0 => 23 | k+1 => slack k/2

theorem half_error (k : Nat) {N : Nat} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) :
    10*(recaman_shallow_witness_targets u).card ≤ 3*N+slack k := by
  induction k generalizing N with
  | zero => exact coarse u hu
  | succ k ih =>
    have cap := ih (twice u) (twice_walk u hu)
    have many := double_count u
    rw [slack]
    omega

end RecamanShallowCopies

theorem recaman_shallow_witness_three_tenths {N : Nat} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) :
    10*(recaman_shallow_witness_targets u).card ≤ 3*N := by
  simpa only [show RecamanShallowCopies.slack 5=0 from rfl,Nat.add_zero] using
    RecamanShallowCopies.half_error 5 u hu
