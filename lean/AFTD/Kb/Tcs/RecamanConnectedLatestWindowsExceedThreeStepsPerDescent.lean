import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.RecamanWitnessOfCumulativeAreas
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# recaman_connected_latest_windows_exceed_three_steps_per_descent

Topic: combinatorics   Node: f15973ef1e88

Provenance: original. Related work: OP-2872, arXiv:2612.03291 §7; refutes the connected latest-window horizon proposed in the AFTD campaign. Experiments 56810 and 57001.

For every natural m there is a finite sign walk of length 31m with exactly 10m descents. Every internal cut lies strictly after the start and at or before the target of some witnessed rise, with that start the latest witness at its target. Hence connected latest witness windows have no length bound of three times the descent count plus any fixed constant.
-/

namespace RecamanConnectedPeriod

def profile : List Int := [0,-1,-2,-3,-4,-3,-2,-1,0,1,2,3,4,3,2,1,2,3,4,5,6,7,6,5,6,7,8,9,8,9,10]
def height (n : Nat) : Int := 11*((n/31:Nat):Int)+profile[n%31]?.getD 0

theorem shift (q n : Nat) : height (31*q+n)=11*(q:Int)+height n := by
  have hd : (31*q+n)/31=q+n/31 := by omega
  have hm : (31*q+n)%31=n%31 := by omega
  simp only [height,hd,hm,Nat.cast_add]
  ring

theorem edge (n : Nat) : height (n+1)=height n+1 ∨ height (n+1)=height n-1 := by
  have localEdge : ∀ i : Fin 31, height (i.val+1)=height i.val+1 ∨ height (i.val+1)=height i.val-1 := by decide +kernel
  let i : Fin 31 := ⟨n%31,by omega⟩
  have e := localEdge i
  have a : n=31*(n/31)+i.val := by dsimp [i];omega
  have b : n+1=31*(n/31)+(i.val+1) := by omega
  rw [b,shift,show height n=11*((n/31:Nat):Int)+height i.val from a ▸ by rw [shift]; congr 2 <;> omega]
  rcases e with h|h <;> omega

def area : Nat → Int
  | 0 => 0
  | n+1 => area n + height n

def relative (s : Nat) : Nat → Int
  | 0 => 0
  | n+1 => relative s n + height (s+n)-height s

theorem area_rel (s d : Nat) : area (s+d)=area s+(d:Int)*height s+relative s d := by
  induction d with
  | zero => simp [relative]
  | succ d ih =>
    rw [Nat.add_succ,area,relative,ih,Nat.cast_succ]
    ring

theorem rel_shift (q s d : Nat) : relative (31*q+s) d=relative s d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [relative,ih,Nat.add_assoc,shift]; ring

def good (s d : Nat) : Prop := 0 < d ∧ height (s+d)=height s+1 ∧ relative s d= -1
instance (s d : Nat) : Decidable (good s d) := by unfold good; infer_instance

theorem good_shift (q s d : Nat) : good (31*q+s) d ↔ good s d := by
  simp only [good,Nat.add_assoc,shift,rel_shift]
  omega

def latest (s d : Nat) : Prop :=
  height (s+d+1)=height (s+d)+1 ∧ good s d ∧
  ∀ i : Fin d, ¬good (s+i.val+1) (d-(i.val+1))
instance (s d : Nat) : Decidable (latest s d) := by unfold latest; infer_instance

theorem latest_shift (q s d : Nat) (h : latest s d) : latest (31*q+s) d := by
  obtain ⟨up,g,short⟩ := h
  refine ⟨?_,(good_shift ..).mpr g,?_⟩
  · rw [show 31*q+s+d+1=31*q+(s+d+1) by omega,show 31*q+s+d=31*q+(s+d) by omega,shift,shift]
    omega
  · intro i
    rw [show 31*q+s+i.val+1=31*q+(s+i.val+1) by omega,good_shift]
    exact short i

theorem windows (m j : Nat) (pos : 0 < j) (bound : j < 31*m) :
    ∃ s d, s < j ∧ j ≤ s+d ∧ s+d < 31*m ∧ latest s d := by
  let q:=j/31
  let r:=j%31
  have eq : j=31*q+r := by dsimp [q,r];omega
  have hr : r < 31 := Nat.mod_lt _ (by decide)
  have hq : q < m := by omega
  by_cases zero : r=0
  · have qq : 0 < q := by omega
    exact ⟨31*(q-1)+27,11,by omega,by omega,by omega,
      latest_shift (q-1) 27 11 (by decide +kernel)⟩
  by_cases a : r ≤ 15
  · exact ⟨31*q+0,15,by omega,by omega,by omega,latest_shift q 0 15 (by decide +kernel)⟩
  by_cases b : r ≤ 23
  · exact ⟨31*q+12,11,by omega,by omega,by omega,latest_shift q 12 11 (by decide +kernel)⟩
  by_cases c : r ≤ 28
  · exact ⟨31*q+21,7,by omega,by omega,by omega,latest_shift q 21 7 (by decide +kernel)⟩
  exact ⟨31*q+27,3,by omega,by omega,by omega,latest_shift q 27 3 (by decide +kernel)⟩

def walk (N : Nat) (i : Fin (N+1)) := height i.val

theorem real_witness {N} (s : Fin (N+1)) (t : Fin N) :
    finite_walk_witness (walk N) s t ↔ good s.val (t.val-s.val) := by
  rw [recaman_witness_of_cumulative_areas (walk N) (fun i => area i.val) (fun _ => rfl)]
  change (s.val < t.val ∧ height t.val=height s.val+1 ∧
    area t.val-area s.val-((t.val:Int)-s.val)*height s.val= -1) ↔ _
  unfold good
  by_cases hh : s.val < t.val
  · have h : s.val+(t.val-s.val)=t.val := by omega
    have ar:=area_rel s.val (t.val-s.val)
    rw [h,Nat.cast_sub hh.le] at ar
    rw [h]
    constructor
    · rintro ⟨_,up,one⟩
      exact ⟨by omega,up,by linarith only [ar,one]⟩
    · rintro ⟨_,up,one⟩
      exact ⟨hh,up,by linarith only [ar,one]⟩
  · simp [hh, Nat.sub_eq_zero_of_le (by omega : t.val ≤ s.val)]

def down (i : Nat) : Nat := if height (i+1)=height i-1 then 1 else 0

theorem count (m : Nat) : (∑ i ∈ Finset.range (31*m),down i)=10*m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,ih]
    have eq (i : Nat) : down (31*m+i)=down i := by
      have iff : 11*(m:Int)+height (i+1)=11*(m:Int)+height i-1 ↔ height (i+1)=height i-1 := by omega
      simp only [down,Nat.add_assoc,shift,iff]
    simp_rw [eq]
    have block : (∑ i ∈ Finset.range 31,down i)=10 := by decide +kernel
    rw [block,Nat.mul_succ]

theorem count_real (m : Nat) :
    (finite_walk_down_steps (walk (31*m))).card=10*m := by
  classical
  change (Finset.univ.filter (fun i : Fin (31*m) => height (i.val+1)=height i.val-1)).card=_
  calc
    _ = ∑ i : Fin (31*m), down i.val := by simp [down,Finset.sum_boole]
    _ = _ := by rw [Fin.sum_univ_eq_sum_range,count]
end RecamanConnectedPeriod

theorem recaman_connected_latest_windows_exceed_three_steps_per_descent (m : Nat) :
    ∃ u : Fin (31*m+1) → Int, finite_walk (31*m) u ∧
      (finite_walk_down_steps u).card=10*m ∧
      ∀ j : Nat, 0 < j → j < 31*m →
        ∃ (s : Fin (31*m+1)) (t : Fin (31*m)), s.val < j ∧ j ≤ t.val ∧
          u t.succ=u t.castSucc+1 ∧ finite_walk_witness u s t ∧
          ∀ z, finite_walk_witness u z t → z ≤ s := by
  let u:=RecamanConnectedPeriod.walk (31*m)
  refine ⟨u,fun t => RecamanConnectedPeriod.edge t.val,RecamanConnectedPeriod.count_real m,?_⟩
  intro j pos bound
  obtain ⟨s,d,left,right,last,up,g,short⟩ := RecamanConnectedPeriod.windows m j pos bound
  let a : Fin (31*m+1) := ⟨s,by omega⟩
  let t : Fin (31*m) := ⟨s+d,last⟩
  refine ⟨a,t,left,right,up,(RecamanConnectedPeriod.real_witness a t).mpr ?_,?_⟩
  · change RecamanConnectedPeriod.good s (s+d-s)
    simpa using g
  · intro z hz
    have valid:=(RecamanConnectedPeriod.real_witness z t).mp hz
    change RecamanConnectedPeriod.good z.val (s+d-z.val) at valid
    by_contra! after
    have lt : s < z.val := after
    have zd : 0 < s+d-z.val := valid.1
    let i : Fin d := ⟨z.val-s-1,by omega⟩
    have no:=short i
    have he : s+i.val+1=z.val := by dsimp [i];omega
    have dl : d-(i.val+1)=s+d-z.val := by dsimp [i];omega
    exact no (he ▸ dl ▸ valid)
