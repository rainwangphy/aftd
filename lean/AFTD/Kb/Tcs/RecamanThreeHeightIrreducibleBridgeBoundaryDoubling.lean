import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanArbitrarySharpBlockConcatenation
import AFTD.Kb.Tcs.RecamanSharpBlockLanguageScore
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.RecamanTwoExtremeDonorsSufficeForPermanentAscentBudget
import AFTD.Kb.Tcs.RecamanWitnessLayerTripledVariation
import AFTD.Kb.Tcs.RecamanPermanentAscentFloorReadingSpacing
import AFTD.Kb.Tcs.RecamanProgramAllSuffixWitnesses
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.RecamanWordDisplacementArea
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.F

/-!
# recaman_three_height_irreducible_bridge_boundary_doubling

Topic: combinatorics   Node: 3e8bd6d952b5

Provenance: original. Related work: OP-2872, arXiv:2612.03291v1 §7. Permanent-ascent decomposition and boundary estimates.

Let x and y be finite words of unit steps from zero, encoded as lists of Booleans with true for a rise and false for a descent. Use RecamanSharp.path for the heights. All heights of x lie between zero and its final height. All heights of y lie between zero and three, its final height is three, and a descent departs each of the heights one, two and three in y. Let roof(w) count descents in w departing its final height. In x followed by a connecting rise, y and a terminal rise, let W be the number of rise positions in y and the terminal rise that have at least one earlier signed-area witness anywhere in this concatenation, counting each such position once. In the notation of RecamanSharp this is score (x++[true]) (y++[true]). Then (roof(y)+1)·2^W ≤ (roof(x)+1)·2^(y.count false).
-/

namespace RecamanThreeLayers
open RecamanProgram RecamanSharp RecamanWordInterface

theorem walk (y : List Bool) : finite_walk y.length (path y) := by
  intro t
  cases h : y[t.val]?.getD false with
  | false => exact Or.inr ((step_direction y t).2.mpr h)
  | true => exact Or.inl ((step_direction y t).1.mpr h)

theorem depart_sum (y : List Bool) (b : Bool) (h : Int) :
    (departures y b h).card=∑ t : Fin y.length, if y[t.val]?.getD false=b ∧ path y t.castSucc=h then 1 else 0 := by
  unfold departures
  rw [Finset.card_filter,←Fin.sum_univ_eq_sum_range]
  rfl

theorem down_formula (y : List Bool) (h : Int) :
    ((finite_walk_down_steps (path y)).filter (fun t => path y t.castSucc=h)).card=(departures y false h).card := by
  classical
  rw [depart_sum]
  unfold finite_walk_down_steps
  rw [Finset.filter_filter,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro t _
  simp only [(step_direction y t).2]

theorem boundary_flux (y : List Bool) (r : Int) (start : 0<r) (high : r≤atHeight y y.length) :
    (departures y true (r-1)).card=(departures y false r).card+1 := by
  classical
  let v (t : Fin (y.length+1)) : Int := if r≤path y t then 1 else 0
  have step (t : Fin y.length) : v t.succ-v t.castSucc =
      (if y[t.val]?.getD false=true ∧ path y t.castSucc=r-1 then (1:Int) else 0)-
      (if y[t.val]?.getD false=false ∧ path y t.castSucc=r then 1 else 0) := by
    have b:=step_direction y t
    cases sign : y[t.val]?.getD false
    · have ht:=b.2.mpr sign
      simp only [v,Bool.false_eq_true,Bool.true_eq_false,eq_self_iff_true,true_and,false_and,↓reduceIte]
      split_ifs <;> omega
    · have ht:=b.1.mpr sign
      simp only [v,Bool.false_eq_true,Bool.true_eq_false,eq_self_iff_true,true_and,false_and,↓reduceIte]
      split_ifs <;> omega
  have sum:=(Fin.sum_univ_succ v).symm.trans (Fin.sum_univ_castSucc v)
  have eq:=Finset.sum_congr (s₁:=(Finset.univ : Finset (Fin y.length))) rfl (fun t _ => step t)
  have toInt (b : Bool) (h : Int) : ((departures y b h).card:Int)=∑ t : Fin y.length,
      if y[t.val]?.getD false=b ∧ path y t.castSucc=h then 1 else 0 := by
    rw [depart_sum];push_cast;rfl
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,←toInt,←toInt] at eq
  have first : v 0=0 := if_neg (by change ¬r≤0;omega)
  have last : v (Fin.last y.length)=1 := if_pos high
  omega

theorem witness_level {y : List Bool} (strip : ∀ i, 0≤path y i ∧ path y i≤3)
    {t : Fin y.length} (mem : t∈finite_walk_witnessed_up_steps (path y)) : path y t.castSucc=2 := by
  classical
  obtain ⟨up,z,hz⟩:=(Finset.mem_filter.mp mem).2
  have low : 0<path y z := by
    by_contra! no
    have nn:=Finset.sum_nonneg (s:=Finset.Ico z t.castSucc)
      (fun i _ => sub_nonneg.mpr (no.trans (strip i).1))
    rw [hz.2.2] at nn;omega
  have cap:=(strip t.succ).2
  have height:=hz.2.1
  omega

theorem triple (y : List Bool) (strip : ∀ i, 0≤path y i ∧ path y i≤3) (top : atHeight y y.length=3) :
    3*score [] y ≤ (departures y false 1).card+2*((departures y false 2).card+1)+1 := by
  classical
  have base:=RecamanTripleVariation.layer (path y) 1 (walk y)
  have weq : (finite_walk_witnessed_up_steps (path y)).filter (fun t => path y t.castSucc=1+1) =
      finite_walk_witnessed_up_steps (path y) := Finset.filter_true_of_mem (fun t ht => witness_level strip ht)
  have deq : (Finset.univ.filter (fun t : Fin y.length => path y t.castSucc=1+1 ∧ path y t.succ=path y t.castSucc-1)) =
      (finite_walk_down_steps (path y)).filter (fun t => path y t.castSucc=2) := by
    ext t
    simp [finite_walk_down_steps,and_comm]
  have fl : (∑ t : Fin y.length, ((1:Int)-path y t.castSucc).toNat)=(departures y true 0).card := by
    rw [depart_sum]
    apply Finset.sum_congr rfl
    intro t _
    have p:=(strip t.castSucc).1
    have n:=(strip t.succ).1
    have e:=step_direction y t
    cases sign : y[t.val]?.getD false
    · have :=e.2.mpr sign
      simp <;> omega
    · have :=e.1.mpr sign
      simp only [true_and];split <;> omega
  rw [weq,deq,fl,score_card,down_formula] at base
  have flux:=boundary_flux y 1 (by decide) (by omega)
  change (departures y true 0).card=_ at flux
  omega

theorem marked_le (y : List Bool) (strip : ∀ i, 0≤path y i ∧ path y i≤3) :
    score [] y ≤ (departures y true 2).card := by
  classical
  rw [←score_card,depart_sum]
  have sub : finite_walk_witnessed_up_steps (path y) ⊆ Finset.univ.filter
      (fun t : Fin y.length => y[t.val]?.getD false=true ∧ path y t.castSucc=2) := by
    intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(step_direction y t).1.mp (Finset.mem_filter.mp ht).2.1,witness_level strip ht⟩
  exact (Finset.card_le_card sub).trans_eq (Finset.card_filter _ _)

theorem parts (y : List Bool) (strip : ∀ i, 0≤path y i ∧ path y i≤3) :
    y.count false=(departures y false 1).card+(departures y false 2).card+(departures y false 3).card := by
  rw [←count_false_sum,←Fin.sum_univ_eq_sum_range,depart_sum,depart_sum,depart_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  have now:=strip t.castSucc
  have next:=strip t.succ
  cases sign : y[t.val]?.getD false
  · have eq:=(step_direction y t).2.mpr sign
    simp only [Bool.false_eq_true,↓reduceIte,true_and]
    split_ifs <;> omega
  · simp

theorem length_eq (y : List Bool) : (y.length:Int)=(sig y).1+2*(y.count false:Int) := by
  induction y with
  | nil => rfl
  | cons b y ih =>
    have eq:=congrArg Prod.fst (append [b] y)
    change (sig (b::y)).1=(sig [b]).1+(sig y).1 at eq
    cases b <;> simp [List.count_cons,sig,recaman_word_displacement_area] at eq ih ⊢ <;> omega
end RecamanThreeLayers

namespace RecamanBridgeBudget

theorem power_bound (s : Nat) (large : 6 ≤ s) : 8*s ≤ 2^s := by
  induction s,large using Nat.le_induction with
  | base => decide
  | succ x hx ih =>
    rw [pow_succ]
    omega

theorem height_three_count {r d f e k n j w : Nat} (hr : 1≤r) (hd : 1≤d) (hf : 1≤f)
    (large : 2≤r ∨ 6≤f+d+r) (roof : w+e=r+1) (floor : j+k=f+1)
    (clock : 3*w≤f+2*(d+1)) (gaps : 3*j≤n+2*(d+1+k)) (distinct : j≤n) :
    (r+1)*2^(j+w+1) ≤ (n+1)*2^(f+d+r) := by
  let s:=d+k+e
  have se : s=d+k+e := rfl
  have b : 8*(r+1) ≤ (n+1)*2^s := by
    by_cases small : s≤5
    · interval_cases s <;> norm_num at * <;> omega
    · have big := power_bound s (by omega)
      have p : 8 ≤ 2^s := by omega
      have more := Nat.mul_le_mul_left n p
      have linear : r+1 ≤ s+n := by omega
      nlinarith only [big,more,linear]
  have ex : j+w+1+s=f+d+r+3 := by omega
  apply Nat.le_of_mul_le_mul_right (c:=2^s) _ (by positivity)
  calc
    ((r+1)*2^(j+w+1))*2^s = (r+1)*2^(j+w+1+s) := by rw [pow_add];ring
    _ = (8*(r+1))*2^(f+d+r) := by rw [ex,pow_add];ring
    _ ≤ ((n+1)*2^s)*2^(f+d+r) := Nat.mul_le_mul_right _ b
    _ = _ := by ring

theorem height_three_loose {r d f e k n j w : Nat} (hr : 1≤r) (hd : 1≤d) (hf : 1≤f)
    (large : 7≤f+d+r) (roof : w+e=r+1) (floor : j+k=f+1)
    (clock : 3*w≤f+2*(d+1)+1) (gaps : 3*j≤n+2*(d+1+k)) (distinct : j≤n) :
    (r+1)*2^(j+w+1) ≤ (n+1)*2^(f+d+r) := by
  let s:=d+k+e
  have se : s=d+k+e := rfl
  have b : 8*(r+1) ≤ (n+1)*2^s := by
    by_cases small : s≤5
    · interval_cases s <;> norm_num at * <;> omega
    · have big := power_bound s (by omega)
      have p : 8 ≤ 2^s := by omega
      have more := Nat.mul_le_mul_left n p
      have linear : r+1 ≤ s+n := by omega
      nlinarith only [big,more,linear]
  have ex : j+w+1+s=f+d+r+3 := by omega
  apply Nat.le_of_mul_le_mul_right (c:=2^s) _ (by positivity)
  calc
    ((r+1)*2^(j+w+1))*2^s = (r+1)*2^(j+w+1+s) := by rw [pow_add];ring
    _ = (8*(r+1))*2^(f+d+r) := by rw [ex,pow_add];ring
    _ ≤ ((n+1)*2^s)*2^(f+d+r) := Nat.mul_le_mul_right _ b
    _ = _ := by ring

end RecamanBridgeBudget

namespace RecamanShortReceivers
open RecamanWordInterface RecamanSharp RecamanProgram

def check (y : List Bool) (m D : Nat) : Bool :=
  let F:=demands y
  let ends:=(F.filter (fun t => t+3∉F)).card
  let I:=score [] y
  (List.range (F.card+1)).all (fun j =>
    let n:=max j (3*j-2*(ends+(F.card-j)))
    decide ((m+1)*2^(I+j)≤(n+1)*2^D))

def words : Int → Nat → List (List Bool)
  | _,0 => [[]]
  | h,n+1 => (if h<3 then (words (h+1) n).map (true::·) else []) ++
      (if 0<h then (words (h-1) n).map (false::·) else [])

def eligible (y : List Bool) : Bool :=
  decide (atHeight y y.length=3 ∧ (departures y false 3).Nonempty ∧
      (departures y false 1).Nonempty ∧ (departures y false 2).Nonempty)

def allGood (n : Nat) : Bool :=
  (words 0 n).all (fun y => !(eligible y) || check (y++[true]) (departures y false 3).card (y.count false))

set_option maxHeartbeats 20000000 in
theorem table : (List.range 16).all allGood=true := by decide +kernel
end RecamanShortReceivers

namespace RecamanShortReceivers
open RecamanWordInterface RecamanSharp RecamanProgram
theorem sound (x y : List Bool) (roof : ∀ i, path x i≤path x (Fin.last x.length))
    (pos : ∀ i≤y.length, 0≤atHeight y i) (m D : Nat) (checked : check y m D=true) :
    (m+1)*2^(score (x++[true]) y)≤((roofDown x).card+1)*2^D := by
  let S:=positiveStock x
  let T:=demands y
  let j:=(S∩T).card
  let e:=(T.filter (fun x => x+3∉T)).card
  let n:=max j (3*j-2*(e+(T.card-j)))
  have jf : j≤T.card := Finset.card_le_card Finset.inter_subset_right
  have jmem : j∈List.range ((demands y).card+1) := List.mem_range.mpr (Nat.lt_succ_of_le jf)
  have verdict := List.all_eq_true.mp checked j jmem
  have arithmetic : (m+1)*2^(score [] y+j) ≤ (n+1)*2^D := of_decide_eq_true verdict
  have st : (T \ S).card=T.card-j := by
    rw [Finset.card_sdiff]
  have z:=RecamanBridgeBudget.reading_gaps S T (spaced y pos) (positive_fill x roof)
  rw [st] at z
  change 3*j ≤ S.card+2*(e+(T.card-j)) at z
  have js : j≤S.card := Finset.card_le_card Finset.inter_subset_left
  have sc : S.card≤(roofDown x).card := Finset.card_image_le.trans (positive_card x roof)
  have upper : n≤(roofDown x).card := by dsimp only [n];omega
  rw [true_count _ _ (nonnegative_suffix _ roof) pos]
  exact arithmetic.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right upper _))

theorem in_words (y : List Bool) (h : Int) (strip : ∀ i≤y.length, 0≤h+atHeight y i ∧ h+atHeight y i≤3) :
    y∈words h y.length := by
  induction y generalizing h with
  | nil => simp [words]
  | cons b ys ih =>
    have shifted (i : Nat) : atHeight (b::ys) (i+1)=(if b then 1 else -1)+atHeight ys i := by
      change (sig ([b]++ys.take i)).1=_
      rw [append]
      cases b <;> rfl
    have near:=strip 1 (by simp)
    rw [shifted 0] at near
    have zero : atHeight ys 0=0 := rfl
    rw [zero] at near
    have tail (i : Nat) (hi : i≤ys.length) : 0≤h+atHeight (b::ys) (i+1) ∧ h+atHeight (b::ys) (i+1)≤3 := strip (i+1) (by simp [hi])
    simp only [shifted] at tail
    rw [List.length_cons,words,List.mem_append]
    cases b
    · right
      have pos : 0<h := by simp at near;omega
      rw [if_pos pos,List.mem_map]
      exact ⟨ys,ih (h-1) (fun i hi => by have :=tail i hi;simp at this;omega),rfl⟩
    · left
      have lt : h<3 := by simp at near;omega
      rw [if_pos lt,List.mem_map]
      exact ⟨ys,ih (h+1) (fun i hi => by have :=tail i hi;simp at this;omega),rfl⟩

theorem short_sound (y : List Bool) (len : y.length≤15) (strip : ∀ i≤y.length, 0≤atHeight y i ∧ atHeight y i≤3)
    (accept : eligible y=true) :
    check (y++[true]) (departures y false 3).card (y.count false)=true := by
  have cert := List.all_eq_true.mp table y.length (List.mem_range.mpr (by omega))
  have row:=List.all_eq_true.mp cert y (in_words y 0 (by simpa using strip))
  simpa [accept] using row
end RecamanShortReceivers

namespace RecamanThreeLayers
open RecamanProgram RecamanSharp RecamanWordInterface

theorem at_before (y : List Bool) (i : Nat) (hi : i≤y.length) :
    atHeight (y++[true]) i=atHeight y i := by simp [atHeight,List.take_append_of_le_length hi]

theorem top_next (y : List Bool) : atHeight (y++[true]) (y++[true]).length=atHeight y y.length+1 := by
  simp only [atHeight,List.take_length,append]
  rfl

theorem dep_before (y : List Bool) (h : Int) (different : atHeight y y.length≠h) :
    departures (y++[true]) true h=departures y true h := by
  ext i
  simp only [departures,Finset.mem_filter,Finset.mem_range,List.length_append,List.length_singleton]
  by_cases lt : i<y.length
  · simp [lt,lt.le,List.getElem?_append_left lt,at_before y i lt.le]
  · by_cases eq : i=y.length
    · subst i;simp [at_before,different]
    · have no : ¬i<y.length+1 := by omega
      simp [lt,no]

theorem main (x y : List Bool) (donor : ∀ i, path x i≤path x (Fin.last x.length))
    (top : atHeight y y.length=3) (strip : ∀ i, 0≤path y i ∧ path y i≤3)
    (cross : ∀ h : Int, 1≤h → h≤3 → ∃ t∈finite_walk_down_steps (path y), path y t.castSucc=h) :
    ((roofDown y).card+1)*2^(score (x++[true]) (y++[true]))≤((roofDown x).card+1)*2^(y.count false) := by
  classical
  let z:=y++[true]
  let f:=(departures y false 1).card
  let d:=(departures y false 2).card
  let r:=(departures y false 3).card
  let n:=(roofDown x).card
  let T:=demands z
  let S:=positiveStock x
  let j:=(S∩T).card
  let k:=(T \ S).card
  let w:=score [] y
  have numeric (i : Nat) (hi : i≤y.length) : 0≤atHeight y i ∧ atHeight y i≤3 := strip ⟨i,by omega⟩
  have ztop : atHeight z z.length=4 := by rw [top_next,top];decide
  have pos (i : Nat) (hi : i≤z.length) : 0≤atHeight z i := by
    by_cases earlier : i≤y.length
    · rw [at_before y i earlier];exact (numeric i earlier).1
    · have len : z.length=y.length+1 := by simp [z]
      have eq : i=z.length := by omega
      rw [eq,ztop];decide
  have roof : (roofDown y).card=r := by
    unfold roofDown
    change ((finite_walk_down_steps (path y)).filter (fun t => path y t.castSucc=atHeight y y.length)).card=_
    rw [top,down_formula]
  have each (h : Int) (lo : 1≤h) (hi : h≤3) : (departures y false h).Nonempty := by
    rw [←Finset.card_pos,←down_formula,Finset.card_pos]
    obtain ⟨t,tm,lev⟩:=cross h lo hi
    exact ⟨t,Finset.mem_filter.mpr ⟨tm,lev⟩⟩
  have hf : 1≤f := Finset.card_pos.mpr (each 1 (by decide) (by decide))
  have hd : 1≤d := Finset.card_pos.mpr (each 2 (by decide) (by decide))
  have hr : 1≤r := Finset.card_pos.mpr (each 3 (by decide) (by decide))
  have D : y.count false=f+d+r := parts y strip
  rw [roof]
  by_cases big : 7≤f+d+r
  · have flux0 : (departures y true 0).card=f+1 := boundary_flux y 1 (by decide) (by omega)
    have flux1 : (departures y true 1).card=d+1 := boundary_flux y 2 (by decide) (by omega)
    have flux2 : (departures y true 2).card=r+1 := boundary_flux y 3 (by decide) (by omega)
    have n0 : (departures z true 0).card=f+1 := (congrArg Finset.card (dep_before y 0 (by omega))).trans flux0
    have n1 : (departures z true 1).card=d+1 := (congrArg Finset.card (dep_before y 1 (by omega))).trans flux1
    have Tsz : T.card=f+1 := (demand_card z pos).trans n0
    have inter : j+k=f+1 := by
      have eq:=Finset.card_sdiff_add_card_inter T S
      rw [Finset.inter_comm] at eq
      change k+j=T.card at eq
      omega
    have price := floor_gap_bound x z donor pos (by omega)
    change 3*j≤n+2*((departures z true 1).card+k) at price
    rw [n1] at price
    have jn : j≤n := (Finset.card_le_card (Finset.inter_subset_left : S∩T⊆S)).trans
      (Finset.card_image_le.trans (positive_card x donor))
    have wle : w≤r+1 := (marked_le y strip).trans_eq flux2
    let e:=r+1-w
    have we : w+e=r+1 := by dsimp only [e];omega
    have clock:=triple y strip top
    have num:=RecamanBridgeBudget.height_three_loose hr hd hf big we inter clock price jn
    have plus : score [] z≤w+1 := by
      rw [score_append]
      have small : score ([]++y) [true]≤1 := by
        unfold score
        simp only [List.length_singleton,Finset.sum_range_one]
        split <;> omega
      change w+score ([]++y) [true]≤w+1
      omega
    have usingStock:=true_count x z (nonnegative_suffix _ donor) pos
    change score (x++[true]) z=score [] z+j at usingStock
    change (r+1)*2^(score (x++[true]) z)≤(n+1)*2^(y.count false)
    rw [D]
    apply le_trans _ num
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  · have len:=length_eq y
    have height : (sig y).1=3 := by simpa [atHeight] using top
    have short : y.length≤15 := by omega
    have eligible : RecamanShortReceivers.eligible y=true := by
      unfold RecamanShortReceivers.eligible
      exact decide_eq_true ⟨top,each 3 (by decide) (by decide),each 1 (by decide) (by decide),each 2 (by decide) (by decide)⟩
    have tab:=RecamanShortReceivers.short_sound y short numeric eligible
    exact RecamanShortReceivers.sound x z donor pos r (y.count false) tab
end RecamanThreeLayers

theorem recaman_three_height_irreducible_bridge_boundary_doubling (x y : List Bool)
    (donor : ∀ i, 0 ≤ RecamanSharp.path x i ∧ RecamanSharp.path x i ≤ RecamanSharp.path x (Fin.last x.length))
    (top : RecamanSharp.path y (Fin.last y.length)=3)
    (strip : ∀ i, 0 ≤ RecamanSharp.path y i ∧ RecamanSharp.path y i ≤ 3)
    (cross : ∀ h : Int, 1 ≤ h → h ≤ 3 → ∃ d ∈ finite_walk_down_steps (RecamanSharp.path y),
      RecamanSharp.path y d.castSucc=h) :
    let roof (w : List Bool) := ((finite_walk_down_steps (RecamanSharp.path w)).filter
      (fun t => RecamanSharp.path w t.castSucc=RecamanSharp.path w (Fin.last w.length))).card
    (roof y+1)*2^(RecamanSharp.score (x++[true]) (y++[true])) ≤ (roof x+1)*2^(y.count false) := by
  exact RecamanThreeLayers.main x y (fun i => (donor i).2) top strip cross
