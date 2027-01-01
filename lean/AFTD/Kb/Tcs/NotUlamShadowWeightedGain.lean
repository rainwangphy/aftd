import AFTD.Prelude
import AFTD.Kb.Tcs.NotUlamNoDropProjectionSum
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamPivotFamily
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamDesignConditioned
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# not_ulam_shadow_weighted_gain

Topic: combinatorics   Node: ecdce1c6f1f5

Provenance: helper lemma. IN-3731, helper for ulam_anticode_conjecture. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 §6 Problem 2. Another failure of the averaging approach to ulam_anticode_conjecture. Experiments 97539, 97541, 97542 and 97548. The function shadow records all ordered comparisons off one letter.

For inclusion-maximal Ulam anticodes with d positive and d+2<n where no deletion lowers the diameter bound, weight each label by the number of distinct projected words after deleting it. The weighted average of the largest number of distinct traces of mutual distance at most d−1 need not exceed the family size divided by n.
-/

namespace UPivot
open UBound Finset

def comparisonTrace (x : X) (a : Word 7) :=
  fun i j : X => decide (i ≠ x ∧ j ≠ x ∧ pos a i < pos a j)

-- Move the deleted letter to the outer end of its side of the pivot.
-- The other letters retain their relative order.
private def outer (p : X) : X → X :=
  ![![0,1,2,3,4,5,6], ![1,0,2,3,4,5,6], ![1,2,0,3,4,5,6],
    ![0,1,2,3,4,5,6], ![0,1,2,3,6,4,5], ![0,1,2,3,4,6,5],
    ![0,1,2,3,4,5,6]] p

private lemma trace_rep (x : X) (hx : x ≠ 6) (a : Word 7) (ha : a ∈ F) :
    ∃ b ∈ F, (b.symm x = 0 ∨ b.symm x = 6) ∧ comparisonTrace x b = comparisonTrace x a := by
  have bij : ∀ p i j : X, outer p i = outer p j → i = j := by decide +kernel
  have keep : ∀ p i : X, outer p i < outer p 3 ↔ i < 3 := by decide +kernel
  have ord : ∀ p i j : X, i ≠ p → j ≠ p → (outer p i < outer p j ↔ i < j) := by
    decide +kernel
  have endpt : ∀ p : X, p ≠ 3 → outer p p = 0 ∨ outer p p = 6 := by decide +kernel
  let p := a.symm x
  let e := Equiv.ofBijective (outer p)
    (Finite.injective_iff_bijective.mp (fun _ _ => bij p _ _))
  let b := (a.symm.trans e).symm
  have bp (i : X) : b.symm i = outer p (a.symm i) := rfl
  have hp : p ≠ 3 := fun eq => hx (a.symm.injective (eq.trans (pivot a ha).symm))
  refine ⟨b,?_,endpt p hp,?_⟩
  · obtain ⟨r,h⟩ := (memF a).mp ha
    refine (memF b).mpr ⟨r,fun i => ?_⟩
    rw [← h i]
    unfold pref
    rw [bp,bp,pivot a ha]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,keep])
  funext i j
  by_cases hi : i = x
  · simp [comparisonTrace,hi]
  by_cases hj : j = x
  · simp [comparisonTrace,hj]
  apply Bool.eq_iff_iff.mpr
  simp only [comparisonTrace,decide_eq_true_eq,ne_eq,hi,hj,not_false_eq_true,true_and]
  exact ord p _ _ (a.symm.injective.ne hi) (a.symm.injective.ne hj)

-- With the deleted letter at an end, the pivot's rank in the trace
-- determines which end it was.  Thus a trace has a unique representative.
private lemma trace_rep_unique {x : X} (hx : x ≠ 6) {a b : Word 7}
    (ha : a ∈ F) (hb : b ∈ F)
    (ea : a.symm x = 0 ∨ a.symm x = 6) (eb : b.symm x = 0 ∨ b.symm x = 6)
    (eq : comparisonTrace x a = comparisonTrace x b) : a = b := by
  have cmp (i j : X) (hi : i ≠ x) (hj : j ≠ x) :
      pos a i < pos a j ↔ pos b i < pos b j := by
    have h := congrFun (congrFun eq i) j
    simpa [comparisonTrace,hi,hj] using (Bool.eq_iff_iff.mp h)
  let left (w : Word 7) := univ.filter fun i => pos w i < pos w 6
  have sz (w : Word 7) (hw : w ∈ F) : (left w).card = 3 := by
    exact (count_preceding w 6).trans (congrArg Fin.val (pivot w hw))
  have side : pos a x < pos a 6 ↔ pos b x < pos b 6 := by
    constructor
    · intro h
      have sub : left b ⊆ left a := by
        intro i hi
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        by_cases d : i = x
        · exact d.symm ▸ h
        exact (cmp i 6 d hx.symm).mpr (mem_filter.mp hi).2
      have E : left b = left a := eq_of_subset_of_card_le sub (by rw [sz a ha,sz b hb])
      exact (mem_filter.mp (show x ∈ left b by rw [E]; exact mem_filter.mpr ⟨mem_univ _,h⟩)).2
    · intro h
      have sub : left a ⊆ left b := by
        intro i hi
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        by_cases d : i = x
        · exact d.symm ▸ h
        exact (cmp i 6 d hx.symm).mp (mem_filter.mp hi).2
      have E : left a = left b := eq_of_subset_of_card_le sub (by rw [sz a ha,sz b hb])
      exact (mem_filter.mp (show x ∈ left a by rw [E]; exact mem_filter.mpr ⟨mem_univ _,h⟩)).2
  have same (i j : X) : pos a i < pos a j ↔ pos b i < pos b j := by
    by_cases e : i = j
    · simp [e]
    have ai := a.symm.injective.ne e
    have bi := b.symm.injective.ne e
    unfold pos at side ⊢
    rw [pivot a ha,pivot b hb] at side
    by_cases hi : i = x
    · subst i; omega
    by_cases hj : j = x
    · subst j; omega
    exact cmp i j hi hj
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro i
  apply Fin.ext
  change pos a i = pos b i
  rw [← count_preceding a i,← count_preceding b i]
  exact congrArg Finset.card (filter_congr fun y _ => same y i)

lemma trace_count (x : X) (hx : x ≠ 6) : (F.image (comparisonTrace x)).card = 120 := by
  let S := (univ : Finset Z).filter fun i => position i x = 0 ∨ position i x = 6
  have sz : ∀ y : X, y ≠ 6 →
      ((univ : Finset Z).filter fun i => position i y = 0 ∨ position i y = 6).card = 120 := by
    decide +kernel
  have E : F.image (comparisonTrace x) = S.image (fun i => comparisonTrace x (row i)) := by
    ext t
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      obtain ⟨b,hb,u,v⟩ := trace_rep x hx a ha
      rw [rowsF] at hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,u⟩,v⟩
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨row i,member i,rfl⟩
  rw [E,card_image_of_injOn]
  · exact sz x hx
  intro i hi j hj h
  exact inj (trace_rep_unique hx (member i) (member j) (mem_filter.mp hi).2 (mem_filter.mp hj).2 h)

end UPivot

namespace UPivot
open Finset UBound

-- The ten-tuples in experiment 97548 form three orbits of length twelve.
-- Nine bits per address in the enumeration of F and its inverse.
private def chartRow (c : Fin 36) (j : Bl) : Z :=
  ⟨((0xb24ddb0245a0ccd08ea99e1f28d850c1002739ce1b2aa5f1154b4e373b63000a10b51403a0bbc6ce3b01054c676101d351714c6dcc3c9d1c88166101f2c48455bd8b6e7490f58f5e33559e0064d8dc04fa2e219ea7a98c883f57223f028b0742e4f31e27d84151f282eab6ae4154026f1922459a603a49c5cc17fae2a4bd7f49952631c2559c819d856b25690b784a52651d6582179931f10e1897930a824b4159105fcbe99002d0a832db95425174775c2c246507c316cd69aa8628da0f1be0c9634b307e173f312aae92bc04ed4b49cfab8cf270d5bea21ccf24a5444d01a55a6bb24e09c2183166a36ed8e22c315cb412479a25e06f44f976be0e91b50c222522d68a5172872a304360598a7f21035b9121644d7932983b8761baa38074ea482167f16b2b565744722c87d280c21e3b4a65a9de488040d090b17bc3d32c8ac4cc082829ca6729d0e960ee629046a922f7dc218c9e8e1f48c6405aed812e2c86906327ebb20a5f47d0c224a569b69ee28688d293d268416e26b3c55a66b00955a30735465187ba35340a4b81520e2e19b2bd415d >>> (9*(10*c.val+j.val))) % 512) % 360, by omega⟩

private def chartAddr (i : Z) : ℕ :=
  (0xbcd0c7674b4c61d4344ca000ad84a81da4b8c4996a6bafbe4fb0610d4014d5581607a066602d02601352e8ea232ab838a677cdc8b56b300d868f251c2366f6b0c124e530b3c8c5c7f3d94b0343c69d63f86440b2379d0f81d4d9e1902cc1391d12ad8273803ec66556d9c3a082f4527c4681d64d47dbdc57161dc82bae127cba3a8c719560925a31ba9c2a659a16913964e4fe5fa2080086a54ba92e7568302ab654fb10c4860aa8422da563c602ba2bb9d3c4c948e4f2b64a4fdf8316bd4df0711942a24fa0cb1505634c978a1140142046d997d51eadc2b506a2834c2a18401458e0889c91cf49add472f1e41d57cae046713d82b80d66d2546542d478cd3016c1de1593c2dc6d3206472235e20ac5ccffabcd80a9d5f53c447b0a03d7761a049d90347a1010b0014379151f96b4c5e4259bb024a423ba1010b87aac36e204091b651480d6a5174d9de85355c9765538369a54ef3915155452b10b1bf5a1e3f6947349b4a7648ac061d3640f211c9338cafc867e360b9a25b5c1e9dd1582b244a1a63a20ec9a19c3522539f4901249a4484274c >>> (9*i.val)) % 512

private def chartId (i : Z) : Fin 36 := ⟨(chartAddr i / 10) % 36, by omega⟩
private def chartSlot (i : Z) : Bl := ⟨chartAddr i % 10, by omega⟩

private lemma chartRec (i : Z) : chartRow (chartId i) (chartSlot i) = i := by
  revert i
  decide +kernel

private def chartOrbit (c : Fin 36) : Fin 3 := ⟨c.val / 12, by omega⟩
private def chartRep (b : Fin 3) : Fin 36 := ⟨12*b.val, by omega⟩

-- Undo the common relabeling of all ten words.
private def chartBack (c : Fin 36) (x : X) : X :=
  ⟨((0xd2b40eb1307032b581b13c44a9e68197116359306cc9912e688b34a991ac688 >>> (3*(7*(c.val % 12)+x.val))) % 8) % 7, by omega⟩

private lemma chartMove (c : Fin 36) (j : Bl) (x : X) :
    position (chartRow c j) x =
      position (chartRow (chartRep (chartOrbit c)) j) (chartBack c x) := by
  revert c j x
  decide +kernel

-- At each letter record the length minus one of a longest common
-- subsequence ending there. Only separation of common pairs is used.
private def chartRank (b : Fin 3) (i j : Bl) (x : X) : Fin 3 :=
  ⟨((0x141a4255062408549242910065195481506800044211126865802502150a6065905425510800012614851181466124941612844189112498400058855a2458120250816414085a194851621000191058916056091a00524980246055a2644000042414426245981429140846611605891090000114851a1584401950a4925202581544245200005025a4651958194161420609189151a1409000184052059054a1164168019815611a466100000000110250296244059119484920854696064408000610995052490915a4958060059815029842000181451690984009448606584558919506050000408116458816586491a404059492516902000010a541890945095481446509142611644294000498519840a118048496924009620418926100012405485641482158051216584251198490000060616845469801606592450950285485818000190458199816115a405205180590568464100000001a504a5146455818406841924641122069400004a014805a49881580591065052514a51280000109846450844825118462526551914804260000428589940614285125069558169246450a10001492440942141091626101881421189952480005019814611901268416014825018440940600016195429216649191044614285085814586400060251256411941462544941098465429809000100648812514995069458901248591254018000 >>> (2*(7*(10*(10*b.val+i.val)+j.val)+x.val))) % 4) % 3, by omega⟩

private lemma chartRankSep (b : Fin 3) (i j : Bl) (h : i ≠ j) (x y : X) :
    position (chartRow (chartRep b) i) x < position (chartRow (chartRep b) i) y →
    position (chartRow (chartRep b) j) x < position (chartRow (chartRep b) j) y →
    chartRank b i j x ≠ chartRank b i j y := by
  revert x y
  revert h
  revert b i j
  decide +kernel

private lemma chartUnique (c : Fin 36) (i j : Bl)
    (h : 7 - 3 ≤ ulam_lcs 7 (row (chartRow c i)) (row (chartRow c j))) : i = j := by
  by_contra ne
  obtain ⟨D,sub,eq,agree⟩ := deletion (row (chartRow c i)) (row (chartRow c j)) univ
  rw [dist_univ] at eq
  let r (x : X) := chartRank (chartOrbit c) i j (chartBack c x)
  have sep (x : X) (hx : x ∈ univ \ D) (y : X) (hy : y ∈ univ \ D)
      (lt : position (chartRow c i) x < position (chartRow c i) y) : r x ≠ r y := by
    have gt : position (chartRow c j) x < position (chartRow c j) y :=
      (agree x hx y hy).mp lt
    rw [chartMove c i x,chartMove c i y] at lt
    rw [chartMove c j x,chartMove c j y] at gt
    exact chartRankSep _ _ _ ne _ _ lt gt
  have bound : (univ \ D).card ≤ (univ : Finset (Fin 3)).card := by
    refine card_le_card_of_injOn r (fun _ _ => mem_univ _) ?_
    intro x hx y hy e
    rcases lt_trichotomy (position (chartRow c i) x) (position (chartRow c i) y) with l|l|l
    · exact (sep x hx y hy l e).elim
    · exact (row (chartRow c i)).symm.injective l
    · exact (sep y hy x hx l e.symm).elim
  rw [card_sdiff_of_subset sub,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin] at bound
  omega

lemma chart_bound (G : Fam 7) (sub : G ⊆ F) (anti3 : Anti G 3) : G.card ≤ 36 := by
  classical
  let S := univ.filter fun i : Z => row i ∈ G
  have incl : G ⊆ S.image row := by
    intro w hw
    have hf := sub hw
    rw [rowsF] at hf
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hw⟩,rfl⟩
  have bound : S.card ≤ (univ : Finset (Fin 36)).card := by
    refine card_le_card_of_injOn chartId (fun _ _ => mem_univ _) ?_
    intro i hi j hj e
    change chartId i = chartId j at e
    have a := (mem_filter.mp hi).2
    have b := (mem_filter.mp hj).2
    change row i ∈ G at a
    change row j ∈ G at b
    rw [← chartRec i,e] at a
    rw [← chartRec j] at b
    have same := chartUnique (chartId j) (chartSlot i) (chartSlot j) (anti3 _ a _ b)
    rw [← chartRec i,← chartRec j,e,same]
  rw [card_univ,Fintype.card_fin] at bound
  exact (card_le_card incl).trans (card_image_le.trans bound)

end UPivot

namespace UDouble
open UBound Finset

abbrev Y := Fin 8
def emb (b : Bool) (i : Fin 7) : Y := if i = 6 ∧ b then 7 else i.castSucc

lemma order_of_positions {n : ℕ} (f : Fin n → ℕ) (inj : Function.Injective f) :
    ∃ w : Word n, ∀ x y, pos w x < pos w y ↔ f x < f y := by
  let r (x : Fin n) := univ.filter fun y => f y < f x
  have bound (x : Fin n) : (r x).card < n := by
    have le : r x ⊂ univ := (ssubset_iff_of_subset (subset_univ _)).mpr
      ⟨x,mem_univ _,by simp [r]⟩
    simpa using card_lt_card le
  let g (x : Fin n) : Fin n := ⟨(r x).card, bound x⟩
  have strict {x y : Fin n} (h : f x < f y) : g x < g y := by
    have sub : r x ⊆ r y := fun _ hm => mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp hm).2.trans h⟩
    exact card_lt_card ((ssubset_iff_of_subset sub).mpr
      ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩,by simp [r]⟩)
  have gi : Function.Injective g := by
    intro x y eq
    rcases lt_trichotomy (f x) (f y) with h|h|h
    · exact ((strict h).ne eq).elim
    · exact inj h
    · exact ((strict h).ne eq.symm).elim
  refine ⟨(Equiv.ofBijective g (Finite.injective_iff_bijective.mp gi)).symm,?_⟩
  intro x y
  change g x < g y ↔ _
  refine ⟨fun h => lt_of_not_ge (fun le => ?_),strict⟩
  rcases le.eq_or_lt with e|e
  · exact h.ne (congrArg g (inj e.symm))
  · exact (strict e).not_ge h.le


lemma eq_of_all {n : ℕ} {a c : Word n} (h : ∀ i j, pos a i < pos a j ↔ pos c i < pos c j) :
    a = c := by
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro i
  apply Fin.ext
  change pos a i = pos c i
  rw [← count_preceding a i,← count_preceding c i]
  exact congrArg Finset.card (filter_congr fun j _ => h j i)

def shrink (x : Y) : Fin 7 := ⟨min x.val 6, by omega⟩

lemma shr (b : Bool) (i : Fin 7) : shrink (emb b i) = i := by
  revert b i
  decide +kernel

def key (a : Word 7) (x : Y) : ℕ := 2 * pos a (shrink x) + if x = 7 then 1 else 0

lemma ki (a : Word 7) : Function.Injective (key a) := by
  intro i j eq
  unfold key at eq
  have e : shrink i = shrink j :=
    a.symm.injective (Fin.ext (show pos a (shrink i) = pos a (shrink j) by split_ifs at eq <;> omega))
  have h : ∀ x y : Y, shrink x = shrink y → (x = 7 ↔ y = 7) → x = y := by decide +kernel
  apply h i j e
  rw [e] at eq
  split_ifs at eq <;> simp_all

noncomputable def liftW (a : Word 7) := (order_of_positions (key a) (ki a)).choose

lemma cmp (a : Word 7) (x y : Y) :
    pos (liftW a) x < pos (liftW a) y ↔ key a x < key a y :=
  (order_of_positions (key a) (ki a)).choose_spec _ _

lemma em (a : Word 7) (b : Bool) (i j : Fin 7) :
    pos (liftW a) (emb b i) < pos (liftW a) (emb b j) ↔ pos a i < pos a j := by
  by_cases eq : i = j
  · simp [eq]
  have ne : pos a i ≠ pos a j := fun h => eq (a.symm.injective (Fin.ext h))
  rw [cmp,key,key,shr,shr]
  split_ifs <;> omega

lemma lift_inj : Function.Injective liftW := by
  intro a c eq
  apply eq_of_all
  intro i j
  rw [← em a false,← em c false,eq]

lemma strict (a : Word 7) : pos (liftW a) 6 < pos (liftW a) 7 := by
  rw [cmp]
  change 2 * pos a 6 + 0 < 2 * pos a 6 + 1
  omega

lemma ex (x : Y) : (x ≠ 7 → emb false (shrink x) = x) ∧
    (x ≠ 6 → emb true (shrink x) = x) := by
  revert x
  decide +kernel

lemma inj (b : Bool) : Function.Injective (emb b) :=
  Function.LeftInverse.injective (g:=shrink) (shr b)

open UBound Finset

noncomputable def D : Fam 8 := univ.filter fun a =>
  a.symm 6 < a.symm 7 ∧ ∃ b : UPivot.Bl, ∀ i : Fin 7, i ≠ 6 →
    (decide (a.symm i.castSucc < a.symm 6) = UPivot.front b i ∧
     decide (a.symm i.castSucc < a.symm 7) = UPivot.front b i)

lemma memD (a : Word 8) : a ∈ D ↔
    a.symm 6 < a.symm 7 ∧ ∃ b : UPivot.Bl, ∀ i : Fin 7, i ≠ 6 →
      (decide (a.symm i.castSucc < a.symm 6) = UPivot.front b i ∧
       decide (a.symm i.castSucc < a.symm 7) = UPivot.front b i) := by
  rw [D,mem_filter, and_iff_right (mem_univ _)]

lemma anti : Anti D 4 := by
  intro a ha e he
  obtain ⟨a67,b,hb⟩ := (memD a).mp ha
  obtain ⟨e67,c,hc⟩ := (memD e).mp he
  obtain ⟨x,y,hx,hy,bx,cx,by',cy⟩ := UPivot.cross b c
  rw [← (hb x hx).1,decide_eq_true_eq] at bx
  rw [← (hc x hx).1,decide_eq_true_eq] at cx
  rw [← (hb y hy).2,decide_eq_false_iff_not] at by'
  rw [← (hc y hy).2,decide_eq_false_iff_not] at cy
  have yn : y.castSucc ≠ (7 : Y) := (by decide +kernel : ∀ z : Fin 7, z.castSucc ≠ (7 : Y)) y
  have ay := lt_of_le_of_ne (le_of_not_gt by') (Ne.symm (a.symm.injective.ne yn))
  have ey := lt_of_le_of_ne (le_of_not_gt cy) (Ne.symm (e.symm.injective.ne yn))
  have xy : x.castSucc ≠ y.castSucc :=
    fun h => ((bx.trans a67).trans ay).ne (congrArg a.symm h)
  have eq : Same a e {x.castSucc,6,7,y.castSucc} := by
    intro i hi j hj
    simp only [mem_insert,mem_singleton] at hi hj
    simp only [pos,Fin.lt_def] at bx cx ay ey a67 e67 ⊢
    rcases hi with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl <;> omega
  have dist := dist_le (U := univ \ ({x.castSucc,6,7,y.castSucc} : Pool 8)) (S:=univ)
    (eq.mono (by simp))
  rw [dist_univ,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at dist
  have x6 : x.castSucc ≠ (6 : Y) := (by decide +kernel : ∀ z : Fin 7, z ≠ 6 → z.castSucc ≠ (6 : Y)) x hx
  have x7 : x.castSucc ≠ (7 : Y) := (by decide +kernel : ∀ z : Fin 7, z.castSucc ≠ (7 : Y)) x
  have y6 : y.castSucc ≠ (6 : Y) := (by decide +kernel : ∀ z : Fin 7, z ≠ 6 → z.castSucc ≠ (6 : Y)) y hy
  have size : ({x.castSucc,6,7,y.castSucc} : Pool 8).card = 4 := by
    simp [x6,x7,xy,Ne.symm y6,Ne.symm yn]
  omega

private def avoids (p : Fin 7 → Bool) : Prop :=
  ∃ b : UPivot.Bl, (∀ x, x ≠ 6 → p x = UPivot.front b x) ∨
     (∀ x, x ≠ 6 → UPivot.front b x → p x = false) ∨
     (∀ x, x ≠ 6 → UPivot.front b x = false → p x)

-- A successful comparison at both cuts forces the same block by inclusion.
private lemma outsider (a : Word 8) (ha : a ∉ D) :
    ∃ b : UPivot.Bl, ¬ a.symm 6 < a.symm 7 ∨
       (∀ i : Fin 7, i ≠ 6 → UPivot.front b i → ¬ a.symm i.castSucc < a.symm 6) ∨
       (∀ i : Fin 7, i ≠ 6 → UPivot.front b i = false → a.symm i.castSucc < a.symm 7) := by
  by_contra hn
  have ord : a.symm 6 < a.symm 7 := by
    by_contra h
    exact hn ⟨0,Or.inl h⟩
  have test : ∀ i j k l m n : Bool, avoids ![i,j,k,l,m,n,false] := by
    unfold avoids
    decide +kernel
  have good (z : Y) (h6 : a.symm 6 ≤ a.symm z) (h7 : a.symm z ≤ a.symm 7) :
      ∃ b : UPivot.Bl, ∀ i : Fin 7, i ≠ 6 →
        decide (a.symm i.castSucc < a.symm z) = UPivot.front b i := by
    let p (i : Fin 7) : Bool := if i = 6 then false else decide (a.symm i.castSucc < a.symm z)
    have e : ![p 0,p 1,p 2,p 3,p 4,p 5,false] = p := by
      funext i
      fin_cases i <;> rfl
    have hh : avoids p := e ▸ test (p 0) (p 1) (p 2) (p 3) (p 4) (p 5)
    obtain ⟨b,h|h|h⟩ := hh
    · exact ⟨b,fun i hi => by simpa [p,hi] using h i hi⟩
    · exfalso
      refine hn ⟨b,Or.inr (Or.inl ?_)⟩
      intro i hi hbi lt
      have neg := h i hi hbi
      simp [p,hi,lt_of_lt_of_le lt h6] at neg
    · exfalso
      refine hn ⟨b,Or.inr (Or.inr ?_)⟩
      intro i hi hbi
      have lt : a.symm i.castSucc < a.symm z := by
        simpa [p,hi] using h i hi hbi
      exact lt.trans_le h7
  obtain ⟨b,hb⟩ := good 6 le_rfl ord.le
  obtain ⟨c,hc⟩ := good 7 ord.le le_rfl
  have rigid : ∀ i j : UPivot.Bl, (∀ x : Fin 7, x ≠ 6 →
      UPivot.front i x → UPivot.front j x) → i = j := by decide +kernel
  have bc : b = c := by
    apply rigid
    intro i hi hit
    rw [← hb i hi,decide_eq_true_eq] at hit
    rw [← hc i hi,decide_eq_true_eq]
    exact hit.trans ord
  subst c
  exact ha ((memD a).mpr ⟨ord,b,fun i hi => ⟨hb i hi,hc i hi⟩⟩)

private lemma realize (f : Y → ℕ) (inj : Function.Injective f) :
    ∃ w : Word 8, ∀ x y, pos w x < pos w y ↔ f x < f y := by
  let r (x : Y) := univ.filter fun y => f y < f x
  have bound (x : Y) : (r x).card < 8 := by
    have le : r x ⊂ univ := (ssubset_iff_of_subset (subset_univ _)).mpr
      ⟨x,mem_univ _,by simp [r]⟩
    simpa using card_lt_card le
  let g (x : Y) : Y := ⟨(r x).card, bound x⟩
  have strict {x y : Y} (h : f x < f y) : g x < g y := by
    have sub : r x ⊆ r y := fun _ hm => mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp hm).2.trans h⟩
    exact card_lt_card ((ssubset_iff_of_subset sub).mpr
      ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩,by simp [r]⟩)
  have gi : Function.Injective g := by
    intro x y eq
    rcases lt_trichotomy (f x) (f y) with h|h|h
    · exact ((strict h).ne eq).elim
    · exact inj h
    · exact ((strict h).ne eq.symm).elim
  refine ⟨(Equiv.ofBijective g (Finite.injective_iff_bijective.mp gi)).symm,?_⟩
  intro x y
  change g x < g y ↔ _
  refine ⟨fun h => lt_of_not_ge (fun le => ?_),strict⟩
  rcases le.eq_or_lt with e|e
  · exact h.ne (congrArg g (inj e.symm))
  · exact (strict e).not_ge h.le

private def level (b : UPivot.Bl) (x : Y) : ℕ :=
  if x = 6 then 1 else if x = 7 then 2 else
    if UPivot.front b ⟨x.val % 7, Nat.mod_lt _ (by decide)⟩ then 0 else 3

private lemma levelOrd : ∀ b : UPivot.Bl, ∀ i : Fin 7, i ≠ 6 →
    level b i.castSucc = if UPivot.front b i then 0 else 3 := by decide +kernel

private lemma levelFacts : ∀ b : UPivot.Bl, ∀ x : Y,
    level b x < 4 ∧ (level b x = 1 → x = 6) ∧ (level b x = 2 → x = 7) ∧
    (level b x = 0 → ∃ i : Fin 7, i ≠ 6 ∧ i.castSucc = x ∧ UPivot.front b i) ∧
    (level b x = 3 → ∃ i : Fin 7, i ≠ 6 ∧ i.castSucc = x ∧ UPivot.front b i = false) := by
  decide +kernel

lemma maximal (a : Word 8) (ha : a ∉ D) : ¬ Anti (insert a D) 4 := by
  intro ok
  obtain ⟨b,exc⟩ := outsider a ha
  let key (x : Y) := 8 * level b x + (7 - pos a x)
  have small (x : Y) : pos a x < 8 := (a.symm x).isLt
  have ki : Function.Injective key := by
    intro x y eq
    have := small x
    have := small y
    unfold key at eq
    exact a.symm.injective (Fin.ext (show pos a x = pos a y by omega))
  obtain ⟨w,cmp⟩ := realize key ki
  have six : level b 6 = 1 := rfl
  have seven : level b 7 = 2 := rfl
  have wD : w ∈ D := by
    apply (memD w).mpr
    refine ⟨?_,b,fun i hi => ?_⟩
    · apply (cmp 6 7).mpr
      unfold key
      omega
    · constructor <;> apply Bool.eq_iff_iff.mpr <;> rw [decide_eq_true_eq]
      · change pos w i.castSucc < pos w 6 ↔ _
        rw [cmp]
        unfold key
        rw [levelOrd b i hi]
        cases h : UPivot.front b i <;> simp <;> omega
      · change pos w i.castSucc < pos w 7 ↔ _
        rw [cmp]
        unfold key
        rw [levelOrd b i hi]
        cases h : UPivot.front b i <;> simp <;> omega
  obtain ⟨E,sub,eq,agree⟩ := deletion a w univ
  rw [dist_univ] at eq
  have bound := ok a (mem_insert_self _ _) w (mem_insert_of_mem wD)
  let T : Pool 8 := univ \ E
  have sz : 4 ≤ T.card := by
    unfold T
    rw [card_sdiff_of_subset sub,card_univ,Fintype.card_fin]
    omega
  have increase (x : Y) (hx : x ∈ T) (y : Y) (hy : y ∈ T) (px : a.symm x < a.symm y) :
      level b x < level b y := by
    have e := (cmp x y).mp ((agree x hx y hy).mp px)
    unfold key at e
    change pos a x < pos a y at px
    have := small y
    omega
  have li : Set.InjOn (level b) ↑T := by
    intro x hx y hy h
    rcases lt_trichotomy (a.symm x) (a.symm y) with lt|eq'|gt
    · exact ((increase x hx y hy lt).ne h).elim
    · exact a.symm.injective eq'
    · exact ((increase y hy x hx gt).ne h.symm).elim
  have img : T.image (level b) = range 4 := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨x,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (levelFacts b x).1
    · rw [card_range,card_image_of_injOn li]
      exact sz
  have get (i : ℕ) (hi : i < 4) : ∃ x ∈ T, level b x = i := by
    apply mem_image.mp
    rw [img]
    exact mem_range.mpr hi
  obtain ⟨x,hx,lx⟩ := get 0 (by decide)
  obtain ⟨u,hu,lu⟩ := get 1 (by decide)
  obtain ⟨v,hv,lv⟩ := get 2 (by decide)
  obtain ⟨y,hy,ly⟩ := get 3 (by decide)
  have eu := (levelFacts b u).2.1 lu
  have ev := (levelFacts b v).2.2.1 lv
  subst u
  subst v
  obtain ⟨i,hi,rfl,bi⟩ := (levelFacts b x).2.2.2.1 lx
  obtain ⟨j,hj,rfl,bj⟩ := (levelFacts b y).2.2.2.2 ly
  have less (r : Y) (hr : r ∈ T) (s : Y) (hs : s ∈ T) (h : level b r < level b s) :
      a.symm r < a.symm s := by
    rcases lt_trichotomy (a.symm r) (a.symm s) with lt|eq'|gt
    · exact lt
    · exact (h.ne (congrArg (level b) (a.symm.injective eq'))).elim
    · exact (h.not_ge (increase s hs r hr gt).le).elim
  rcases exc with he|he|he
  · exact he (less 6 hu 7 hv (by omega))
  · exact he i hi bi (less i.castSucc hx 6 hu (by omega))
  · exact (less 7 hv j.castSucc hy (by omega)).not_ge (he j hj bj).le

end UDouble

namespace UDouble
open UBound Finset
variable {a c : Word 7}

lemma lift_mem (ha : a ∈ UPivot.F) : liftW a ∈ D := by
  obtain ⟨u,h⟩ := (UPivot.memF a).mp ha
  refine (memD _).mpr ⟨strict a,u,?_⟩
  intro i hi
  have m (b : Bool) : decide ((liftW a).symm i.castSucc < (liftW a).symm (emb b 6)) =
      UPivot.front u i := by
    rw [← h,UPivot.pref]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq]
    have e := em a b i 6
    rw [show emb b i = i.castSucc by simp [emb,hi]] at e
    exact e
  exact ⟨m false,m true⟩

lemma imageD : D = UPivot.F.image liftW := by
  refine Subset.antisymm ?_ (image_subset_iff.mpr fun _ h => lift_mem h)
  intro w hw
  obtain ⟨p,u,h⟩ := (memD w).mp hw
  obtain ⟨a,ma⟩ := order_of_positions (fun i => pos w (emb false i)) (by
    intro i j e
    exact inj false (w.symm.injective (Fin.ext e)))
  have ha : a ∈ UPivot.F := by
    refine (UPivot.memF a).mpr ⟨u,?_⟩
    intro i
    by_cases hi : i = 6
    · subst i
      have e : ∀ v : UPivot.Bl, UPivot.front v 6 = false := by decide +kernel
      simp [UPivot.pref,e]
    rw [← (h i hi).1,UPivot.pref]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq]
    have e := ma i 6
    rw [show emb false i = i.castSucc by simp [emb]] at e
    exact e
  refine mem_image.mpr ⟨a,ha,eq_of_all ?_⟩
  have cross (i : Y) (hi : i ≠ 7) (hj : i ≠ 6) :
      pos w i < pos w 6 ↔ pos w i < pos w 7 := by
    have k : shrink i ≠ 6 := (by decide +kernel : ∀ z : Y, z ≠ 7 → z ≠ 6 → shrink z ≠ 6) i hi hj
    have e := h _ k
    have e' : (shrink i).castSucc = i := by simpa [emb] using (ex i).1 hi
    rw [e'] at e
    exact decide_eq_decide.mp (e.1.trans e.2.symm)
  have eq0 (i j : Y) (hi : i ≠ 7) (hj : j ≠ 7) :
      pos (liftW a) i < pos (liftW a) j ↔ pos w i < pos w j := by
    have e := (em a false (shrink i) (shrink j)).trans (ma _ _)
    rwa [(ex i).1 hi,(ex j).1 hj] at e
  have eq7 (i : Y) : pos (liftW a) i < pos (liftW a) 7 ↔ pos w i < pos w 7 := by
    by_cases hi : i = 7
    · simp [hi]
    by_cases hj : i = 6
    · subst i
      exact iff_of_true (strict _) p
    have e := (em a true (shrink i) 6).trans (ma _ _)
    rw [(ex i).2 hj,(ex i).1 hi] at e
    exact e.trans (cross i hi hj)
  intro i j
  by_cases hj : j = 7
  · subst j; exact eq7 i
  by_cases hi : i = 7
  · subst i
    have n₁ : pos (liftW a) 7 ≠ pos (liftW a) j :=
      fun e => hj ((liftW a).symm.injective (Fin.ext e.symm))
    have n₂ : pos w 7 ≠ pos w j := fun e => hj (w.symm.injective (Fin.ext e.symm))
    have e := eq7 j
    omega
  exact eq0 i j hi hj

lemma size : D.card = 360 := by
  rw [imageD,card_image_of_injective _ lift_inj,UPivot.size]

def cut {n : ℕ} (x : Fin n) := (univ \ {x} : Pool n)

lemma lower (b : Bool) (T : Pool 7) (S : Pool 8) (sub : ∀ i ∈ T, emb b i ∈ S) :
    UBound.dist a c T ≤ UBound.dist (liftW a) (liftW c) S := by
  obtain ⟨U,_,eq,agree⟩ := deletion (liftW a) (liftW c) S
  let V := T.filter fun i => emb b i ∈ U
  have le : V.card ≤ U.card := card_le_card_of_injOn (emb b)
    (fun i hi => (mem_filter.mp hi).2) (inj b).injOn
  refine (dist_le (U:=V) (S:=T) ?_).trans (le.trans eq.le)
  have aux (i) (h : i ∈ T \ V) : emb b i ∈ S \ U := by
    obtain ⟨t,v⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨sub i t,fun e => v (mem_filter.mpr ⟨t,e⟩)⟩
  intro i hi j hj
  rw [← em a b i j,← em c b i j]
  exact agree _ (aux _ hi) _ (aux _ hj)

def shadow {n : ℕ} (x : Fin n) (a : Word n) :=
  fun i j : Fin n => decide (i ≠ x ∧ j ≠ x ∧ pos a i < pos a j)

lemma same_iff {n : ℕ} {x : Fin n} {w z : Word n} :
    shadow x w = shadow x z ↔ Same w z (cut x) := by
  simp only [Same,cut,mem_sdiff,mem_univ,mem_singleton,true_and]
  constructor
  · intro e i hi j hj
    have h := congrFun (congrFun e i) j
    simpa [shadow,hi,hj] using (Bool.eq_iff_iff.mp h)
  intro h
  funext i j
  by_cases l : i = x
  · simp [shadow,l]
  by_cases r : j = x
  · simp [shadow,r]
  simp [shadow,l,r,h i l j r]

lemma outside {x : Y} (hx : shrink x ≠ 6) :
    shadow x (liftW a) = shadow x (liftW c) ↔
      UPivot.comparisonTrace (shrink x) a = UPivot.comparisonTrace (shrink x) c := by
  change shadow x (liftW a) = shadow x (liftW c) ↔ shadow (shrink x) a = shadow (shrink x) c
  rw [same_iff,same_iff]
  simp only [Same,cut,mem_sdiff,mem_univ,mem_singleton,true_and]
  constructor
  · intro e i hi j hj
    have h (k) (hk : k ≠ shrink x) : emb false k ≠ x :=
      fun u => hk ((shr false k).symm.trans (congrArg shrink u))
    simpa only [em] using e _ (h i hi) _ (h j hj)
  intro e i hi j hj
  have h (k : Y) (hk : k ≠ x) : shrink k ≠ shrink x := by
    revert hx hk
    exact (by decide +kernel : ∀ y z : Y, shrink y ≠ 6 → z ≠ y → shrink z ≠ shrink y) x k
  by_cases t : shrink i = shrink j
  · rw [cmp,cmp]
    simp only [key,t,add_lt_add_iff_left]
  have ne (w : Word 7) : pos w (shrink i) ≠ pos w (shrink j) :=
    fun u => t (w.symm.injective (Fin.ext u))
  have m := e _ (h i hi) _ (h j hj)
  have l := ne a
  have r := ne c
  rw [cmp,cmp]
  unfold key
  split_ifs <;> omega

def center (x : Y) := shrink x = 6

lemma avoid {x : Y} (hx : center x) : ∃ b, ∀ i ∈ (univ : Pool 7), emb b i ∈ cut x := by
  have test : ∀ y : Y, shrink y = 6 → ∃ b : Bool, ∀ i : Fin 7, emb b i ≠ y := by decide +kernel
  obtain ⟨b,h⟩ := test x hx
  exact ⟨b,fun i _ => by simp [cut,h i]⟩

lemma center_inj {x : Y} (hx : center x) :
    Function.Injective (fun w : Word 7 => shadow x (liftW w)) := by
  obtain ⟨b,h⟩ := avoid hx
  intro w z e
  apply eq_of_all
  intro i j
  rw [← em w b,← em z b]
  exact same_iff.mp e _ (h i (mem_univ _)) _ (h j (mem_univ _))

lemma same_fibers {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    {S : Finset α} {f : α → β} {g : α → γ}
    (eq : ∀ u v, f u = f v ↔ g u = g v) : (S.image f).card = (S.image g).card := by
  classical
  have r (b : β) (h : b ∈ S.image f) : ∃ a ∈ S, f a = b := mem_image.mp h
  choose u hu he using r
  apply card_bij (fun b h => g (u b h))
  · intro b h; exact mem_image_of_mem _ (hu b h)
  · intro b h c k e
    exact (he b h).symm.trans (((eq _ _).mpr e).trans (he c k))
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
    refine ⟨f a,mem_image_of_mem _ ha,?_⟩
    exact (eq _ _).mp (he _ _)

lemma count (x : Y) : (D.image (shadow x)).card = if shrink x = 6 then 360 else 120 := by
  classical
  rw [imageD,image_image]
  split
  next h =>
    change (UPivot.F.image (fun w => shadow x (liftW w))).card = 360
    rw [card_image_of_injective _ (center_inj h),UPivot.size]
  next h =>
    rw [← UPivot.trace_count _ h]
    apply same_fibers
    intro a c
    exact outside h

lemma out_lower {x : Y} (h : shrink x ≠ 6) :
    UBound.dist a c (cut (shrink x)) ≤ UBound.dist (liftW a) (liftW c) (cut x) := by
  apply lower false
  intro i hi
  have e : i ≠ shrink x := by simpa [cut] using hi
  simp only [cut,mem_sdiff,mem_univ,mem_singleton,true_and]
  exact fun v => e ((shr false i).symm.trans (congrArg shrink v))

lemma center_lower {x : Y} (h : center x) :
    UBound.dist a c univ ≤ UBound.dist (liftW a) (liftW c) (cut x) := by
  obtain ⟨b,hb⟩ := avoid h
  exact lower b _ _ hb

lemma nodrop (x : Y) : ∃ a ∈ D, ∃ e ∈ D, UBound.dist a e (cut x) = 4 := by
  have aux : ∃ a ∈ UPivot.F, ∃ c ∈ UPivot.F, 4 ≤ UBound.dist (liftW a) (liftW c) (cut x) := by
    obtain ⟨a,ha,c,hc,h⟩ := UPivot.nodrop (shrink x)
    refine ⟨a,ha,c,hc,h ▸ ?_⟩
    by_cases hx : shrink x = 6
    · exact (dist_mono a c (subset_univ _)).trans (center_lower hx)
    exact out_lower hx
  obtain ⟨a,ha,c,hc,le⟩ := aux
  refine ⟨_,lift_mem ha,_,lift_mem hc,le_antisymm ?_ le⟩
  exact (dist_mono _ _ (subset_univ _)).trans
    (dist_of_lcs (anti _ (lift_mem ha) _ (lift_mem hc)))

lemma cap (G : Fam 8) (x : Y) (sub : G ⊆ D)
    (ok : ∀ i ∈ G, ∀ j ∈ G, i ≠ j →
        0 < UBound.dist i j (cut x) ∧ UBound.dist i j (cut x) < 4) :
    G.card ≤ if shrink x = 6 then 36 else 48 := by
  let H := UPivot.F.filter (fun a => liftW a ∈ G)
  have hs : H ⊆ UPivot.F := filter_subset _ _
  have im : G ⊆ H.image liftW := by
    intro i hi
    have m := sub hi
    rw [imageD] at m
    obtain ⟨a,ha,rfl⟩ := mem_image.mp m
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hi⟩,rfl⟩
  have mem (a) (ha : a ∈ H) : liftW a ∈ G := (mem_filter.mp ha).2
  refine ((card_le_card im).trans card_image_le).trans ?_
  split
  next h =>
    apply UPivot.chart_bound H hs
    intro a ha c hc
    by_cases ne : a = c
    · subst c
      have e := UPivot.agrees_zero a a univ (Same.refl _ _)
      rw [dist_univ] at e
      omega
    have k := (ok _ (mem _ ha) _ (mem _ hc) (lift_inj.ne ne)).2
    have le := (center_lower (a:=a) (c:=c) h).trans_lt k
    rw [dist_univ] at le
    omega
  next h =>
    apply UPivot.ordinary H _ h
    refine ⟨hs,?_⟩
    intro a ha c hc ne
    obtain ⟨l,r⟩ := ok _ (mem _ ha) _ (mem _ hc) (lift_inj.ne ne)
    refine ⟨?_,UPivot.triple_of ((out_lower h).trans_lt r)⟩
    intro m
    have e := (outside (a:=a) (c:=c) h).mpr (same_iff.mpr m)
    have le := dist_le (U:=∅) (a:=liftW a) (b:=liftW c) (S:=cut x)
      (by simpa using same_iff.mp e)
    simp at le
    omega

end UDouble
open UDouble UBound Finset

theorem not_ulam_shadow_weighted_gain :
    ¬ (∀ (n d : ℕ) (hd : 0 < d) (hn : d+2 < n) (F : Fam n)
    (anti : Anti F d) (maximal : ∀ i ∉ F, ¬ Anti (insert i F) d)
    (nodrop : ∀ x : Fin n, ∃ i ∈ F, ∃ j ∈ F, UBound.dist i j (univ \ {x}) = d),
    ∃ G : Fin n → Fam n,
      F.card * (∑ x, (F.image (shadow x)).card) <
        n * (∑ x, (F.image (shadow x)).card * (G x).card) ∧
      ∀ x : Fin n, G x ⊆ F ∧ ∀ i ∈ G x, ∀ j ∈ G x, i ≠ j →
        0 < UBound.dist i j (univ \ {x}) ∧ UBound.dist i j (univ \ {x}) < d) := by
  intro h
  obtain ⟨G,big,H⟩ := h 8 4 (by decide) (by decide) D UDouble.anti UDouble.maximal UDouble.nodrop
  have b := sum_le_sum (s:=univ) fun x _ => Nat.mul_le_mul_left (D.image (shadow x)).card
    (cap (G x) x (H x).1 (H x).2)
  have e := big.trans_le (Nat.mul_le_mul_left _ b)
  simp only [UDouble.size,UDouble.count] at e
  revert e
  decide +kernel
