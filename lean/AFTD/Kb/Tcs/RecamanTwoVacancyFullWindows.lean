import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanRigidPeeling
import AFTD.Kb.Tcs.RecamanDeepTwoVacancyWordCertificate
import AFTD.Kb.Tcs.RecamanShallowTaggedFactorExclusions
import AFTD.Kb.Tcs.RecamanShallowChargeFactorExclusions
import AFTD.Kb.Tcs.RecamanWitnessLengthModFour
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.RecamanLevelArea
import AFTD.Kb.Tcs.RecamanLocalShallowChargeDensity
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.RecamanDeepWindowTwoUnreservedDescents
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.RecamanFloorAreaCharge
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.CslibURMStateExt
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.NatSegment

/-!
# recaman_two_vacancy_full_windows

Topic: combinatorics   Node: 639706adb84d

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, §§5 and 7. The small-window classification and the finite forbidden factors are internal reductions.

The complete latest witness interval of a deep witnessed rise with at most two initially unassigned descents, including the terminal rise, has one of three explicit shallow-tagged words.
-/

namespace RecamanPairSearch
open ShallowFrontier ShallowTag
set_option maxRecDepth 16384

def fullRigidWords : List (List Char) := ["P+++UUPP++++".toList, "UUP++++++PP+".toList, "U+UPP++++P+++PP+".toList]

def fullGoal (s : State) : Bool :=
  let w := ('+'::s.rev).reverse
  !rigidCodes.contains (afterFirstFree w) || fullRigidWords.contains w

def fullCheck : ℕ → State → Bool
  | 0,s => !terminal s || fullGoal s
  | n+1,s => !feasible (n+1) s || alphabet.all (fun c =>
      let q := step s c
      !live q || fullCheck n q)

theorem fullCheck_sound (w : List Char) (s : State) (good : admissible s w)
    (checked : fullCheck w.length s=true) (ended : terminal (scan s w)=true) :
    fullGoal (scan s w)=true := by
  induction w generalizing s with
  | nil =>
    change terminal s=true at ended
    simpa [fullCheck,scan,ended] using checked
  | cons c cs ih =>
    obtain ⟨rem,letter,alive,rest⟩ := good
    simp only [List.length_cons,fullCheck,rem,Bool.not_true,Bool.false_or] at checked
    have child := List.all_eq_true.mp checked c letter
    simp only [alive,Bool.not_true,Bool.false_or] at child
    exact ih _ rest child ended

theorem fullRoot3 : fullCheck 3 root=true := by
  set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in decide +kernel

theorem fullRoot7 : fullCheck 7 root=true := by
  set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in decide +kernel

theorem fullRoot11 : fullCheck 11 root=true := by
  set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in decide +kernel

theorem fullRoot15 : fullCheck 15 root=true := by
  set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in decide +kernel

theorem fullRoot19 : fullCheck 19 root=true := by
  set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in decide +kernel

theorem fullRoot23 : fullCheck 23 root=true := by
  set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in decide +kernel

theorem fullRoot27 : fullCheck 27 root=true := by
  set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in decide +kernel

theorem fullRoot31 : fullCheck 31 root=true := by
  set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in decide +kernel

theorem fullRoot35 : fullCheck 35 root=true := by
  set_option maxRecDepth 65536 in set_option maxHeartbeats 0 in decide +kernel

theorem fullRoots (n : ℕ) (hn : n∈allowedLags) : fullCheck n root=true := by
  simp only [allowedLags,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fullRoot3
  · exact fullRoot7
  · exact fullRoot11
  · exact fullRoot15
  · exact fullRoot19
  · exact fullRoot23
  · exact fullRoot27
  · exact fullRoot31
  · exact fullRoot35

theorem full_window {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (t : Fin N) (hit : t∈finite_walk_witnessed_up_steps u) (deep : t∉recaman_shallow_witness_targets u)
    (s : Fin (N+1)) (w : finite_walk_witness u s t) (latest : ∀ z, finite_walk_witness u z t → z≤ s)
    (two : vacancies u s.val (t.val-s.val)≤ 2) :
    tags u s.val (t.val-s.val+1)∈fullRigidWords := by
  classical
  let a := s.val
  let L := t.val-a
  let X := actual u a
  have st : a< t.val := w.1
  have endEq : a+L=t.val := by dsimp [L]; omega
  have bd : a+L≤ N := by have := t.isLt; omega
  have ws : point N a=s := point_index s
  have wt : point N (a+L)=t.castSucc := by rw [endEq,point_cast]
  have ht : ShallowFrontier.H u (a+L)=ShallowFrontier.H u a+1 := by simpa only [ShallowFrontier.H,ws,wt] using w.2.1
  have atEnd : ShallowFrontier.F u (ShallowFrontier.H u a) (a+L)=ShallowFrontier.F u (ShallowFrontier.H u a) a-1 := by
    simp only [ShallowFrontier.F,ShallowFrontier.H,ws,wt]
    rw [recaman_level_area_difference u (u s) w.1.le,w.2.2]; omega
  have xy (k : ℕ) (kl : k≤ L) : (X k).height=ShallowFrontier.H u (a+k)-ShallowFrontier.H u a ∧
      (X k).area=ShallowFrontier.F u (ShallowFrontier.H u a) (a+k)-ShallowFrontier.F u (ShallowFrontier.H u a) a := by
    obtain ⟨_,hx,ax,_,_,_⟩ := actual_data u hu a k (by omega)
    obtain ⟨h,aEq⟩ := track_xy u hu a 0 k (by omega)
    exact ⟨hx.trans h,ax.trans aEq⟩
  have room (k r : ℕ) (sum : k+r=L) : (X k).unused+vacancies u (a+k) r≤ 2 := by
    have c := (actual_data u hu a k (by omega)).2.2.2.2.2
    change (X k).unused = _ at c
    rw [c,←vacancies_add,sum]
    exact two
  have fits (k r : ℕ) (sum : k+r=L) : feasible r (X k)=true := by
    have sig : sigRev ((segment u (a+k) r).reverse++(segment u a k).reverse)=(1,-1) := by
      rw [←List.reverse_append,←seg_add,sum,observe u hu a L bd,ht,atEnd]
      apply Prod.ext <;> dsimp <;> omega
    have mom := remainingMoment_true (segment u a k).reverse (segment u (a+k) r).reverse sig
    rw [List.length_reverse,seg_len,observe u hu a k (by omega)] at mom
    obtain ⟨h,aEq⟩ := xy k (by omega)
    change remainingMoment r (ShallowFrontier.H u (a+k)-ShallowFrontier.H u a) (ShallowFrontier.F u (ShallowFrontier.H u a) (a+k)-ShallowFrontier.F u (ShallowFrontier.H u a) a)=true at mom
    have den := recaman_interval_density_from_unreserved_descents u hu (a+k) r (by omega)
    rw [Nat.add_assoc,sum,ht] at den
    have remain := room k r sum
    apply Bool.and_eq_true_iff.mpr
    exact ⟨by rwa [h,aEq],decide_eq_true (by omega)⟩
  have stillLive (k : ℕ) (pos : 0< k) (kl : k≤ L) : live (X k)=true := by
    obtain ⟨rev,_,_,_,_,cnt⟩ := actual_data u hu a k (by omega)
    change (X k).rev=_ at rev
    have bound := room k (L-k) (by omega)
    have count : (X k).unused≤ 2 := by omega
    obtain ⟨h,aEq⟩ := xy k kl
    let z := point N (a+k)
    have zv : z.val=a+k := point_val (by omega)
    have sz : s< z := by change a< z.val; omega
    have zt : z≤ t.castSucc := by change z.val≤ t.val; omega
    have no := latest_no_duplicate u s t w latest z sz zt
    have nodup : ¬ ((X k).height=0 ∧ (X k).area=0) := by
      rintro ⟨hw,aw⟩
      apply no
      have ue : ShallowFrontier.H u (a+k)=ShallowFrontier.H u a := by omega
      have ae : ShallowFrontier.F u (ShallowFrontier.H u a) (a+k)=ShallowFrontier.F u (ShallowFrontier.H u a) a := by omega
      simpa only [ShallowFrontier.H,ShallowFrontier.F,ws,z] using And.intro ue ae
    have allowed := permitted_tags u hu a k (by omega)
    simp [live,count,rev,allowed] <;> tauto
  have follow (k r : ℕ) (sum : k+r=L) : admissible (X k) (tags u (a+k) r) := by
    induction r generalizing k with
    | zero => simp [tags,admissible]
    | succ r ih =>
      rw [show r+1=1+r by omega,tags_add,tags_one,List.singleton_append]
      have pos : a+k+1=a+(k+1) := by omega
      rw [pos]
      change feasible ((tags u (a+(k+1)) r).length+1) (X k)=true ∧ tag u (a+k)∈alphabet ∧
        live (step (X k) (tag u (a+k)))=true ∧ admissible (step (X k) (tag u (a+k))) (tags u (a+(k+1)) r)
      have stepX : step (X k) (tag u (a+k))=X (k+1) := (actual_succ u a k).symm
      rw [tags_len,stepX]
      refine ⟨fits k (r+1) sum,?_,stillLive (k+1) (by omega) (by omega),ih (k+1) (by omega)⟩
      have mem := tags_alpha u (a+k) 1 (tag u (a+k)) (by simp [tags_one])
      simp only [ShallowTag.alphabet,RecamanPairSearch.alphabet,List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
      tauto
  have hlen := recaman_witness_lag_bound_unreserved_descents u hu s t w
  have mod := recaman_witness_length_mod_four N u hu s t w
  change L≤ 12+13*vacancies u a L at hlen
  change L%4=3 at mod
  change vacancies u a L≤ 2 at two
  have lag : L∈allowedLags := by simp only [allowedLags,List.mem_cons,List.not_mem_nil,or_false]; omega
  have stay := follow 0 L (by omega)
  have hroot : X 0=root := by simp [X,actual,tags,scan]
  rw [hroot,Nat.add_zero] at stay
  obtain ⟨rev,_,_,_,drop,_⟩ := actual_data u hu a L bd
  change (X L).rev=_ at rev
  change (X L).draw=_ at drop
  have dropThree : 3≤ (X L).draw := by
    by_contra! low
    apply deep
    refine Finset.mem_filter.mpr ⟨hit,s,w,latest,?_⟩
    intro i j si ij jt
    let k := i.val-a
    let q := j.val-a
    have si' : a≤ i.val := si
    have ij' : i.val≤ j.val := ij
    have jt' : j.val≤ t.val := jt
    have ki : a+k=i.val := by dsimp [k]; omega
    have qj : a+q=j.val := by dsimp [q]; omega
    have d := (draw_facts u a 0 L).1 k q (by omega) (by omega)
    have xk := (track_xy u hu a 0 k (by omega)).1
    have xq := (track_xy u hu a 0 q (by omega)).1
    rw [ki] at xk
    rw [qj] at xq
    simp only [ShallowFrontier.H,point_index] at xk xq
    omega
  have finalUp : tag u (a+L)='+' := by
    have h := (Finset.mem_filter.mp hit).2.1
    rw [endEq]
    simp [tag,signAt,ShallowFrontier.H,point_cast,point_succ,h]
  have full : tags u a (L+1)=tags u a L++['+'] := by rw [tags_add,tags_one,finalUp]
  have endOk := permitted_tags u hu a (L+1) (by have := t.isLt; omega)
  rw [full,List.reverse_append] at endOk
  change permitted ('+'::(tags u a L).reverse)=true at endOk
  obtain ⟨lastH,lastA⟩ := xy L le_rfl
  have one : (X L).height=1 := by omega
  have neg : (X L).area= -1 := by omega
  have terminalX : terminal (X L)=true := by simp [terminal,one,neg,dropThree,rev,endOk]
  have score := fullCheck_sound (tags u a L) root stay (fullRoots _ (by simpa using lag)) terminalX
  change fullGoal (X L)=true at score
  unfold fullGoal at score
  rw [rev,List.reverse_cons,List.reverse_reverse,←full] at score
  have known := deep_primitive_rigid u hu t hit deep s w latest two
  change afterFirstFree (tags u a (L+1))∈rigidCodes at known
  simpa only [List.contains_iff_mem.mpr known,Bool.not_true,Bool.false_or,List.contains_iff_mem] using score

end RecamanPairSearch

theorem recaman_two_vacancy_full_windows {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (t : Fin N) (hit : t∈finite_walk_witnessed_up_steps u) (deep : t∉recaman_shallow_witness_targets u)
    (s : Fin (N+1)) (w : finite_walk_witness u s t) (latest : ∀ z, finite_walk_witness u z t → z≤ s)
    (two : ShallowFrontier.vacancies u s.val (t.val-s.val)≤ 2) :
    ShallowTag.tags u s.val (t.val-s.val+1)∈(["P+++UUPP++++".toList, "UUP++++++PP+".toList, "U+UPP++++P+++PP+".toList] : List (List Char)) := by exact RecamanPairSearch.full_window u hu t hit deep s w latest two
