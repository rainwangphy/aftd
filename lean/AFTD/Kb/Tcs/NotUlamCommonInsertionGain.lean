import AFTD.Prelude
import AFTD.Kb.Tcs.NotUlamShadowWeightedGain
import AFTD.Kb.Tcs.UlamPivotFamily
import AFTD.Kb.Tcs.UlamProjectLayoutLink
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDesignConditioned

/-!
# not_ulam_common_insertion_gain

Topic: combinatorics   Node: 357bf427580d

Provenance: original. Related work: IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/insert-4048.md

The following assertion is false. For every n≥t≥5 and every inclusion-maximal family F of permutations of n labels with pairwise common subsequences of length at least t, there is a family G of permutations of n+1 labels with common subsequences of length at least t+1 in pairs and (t+1)|G|≥(n+1)|F|, such that deleting the final label in the alphabet from each member of G gives the order of some member of F.
-/

set_option maxHeartbeats 1650000

namespace UTrip
open UBound Finset UPivot

def num (z : UPivot.Z) (x : Fin 9) : ℕ :=
  if x.val ≥ 6 then x.val - 3 else
    let p := (UPivot.position z ⟨x.val % 7, by omega⟩).val
    if p < 3 then p else p + 2

-- Keep the first two pivots when b is false and the last two otherwise.
private def slot (b : Bool) (i : Fin 8) : Fin 9 :=
  if 6 ≤ i.val ∧ b then ⟨i.val + 1, by omega⟩ else i.castSucc

private def keep (b : Bool) : Fin 8 ↪ Fin 9 :=
  ⟨slot b,fun i j => (by decide +kernel :
    ∀ d : Bool, ∀ x y : Fin 8, slot d x = slot d y → x = y) b i j⟩

private lemma pairs (x y : Fin 9) :
    (x = 6 ∧ y = 8) ∨ (x = 8 ∧ y = 6) ∨
    ∃ (b : Bool) (i j : Fin 8), keep b i = x ∧ keep b j = y := by
  revert x y
  decide +kernel

-- Compare each of the four position ranges separately.
private def shape (b : Bool) (m k : ℕ) : Prop :=
  (m < 3 ∧ k = 2*m) ∨ (m = 3 + b.toNat ∧ k = 6) ∨
  (m = 4 + b.toNat ∧ k = 7) ∨ (6 ≤ m ∧ k+4 = 2*m)

private lemma shape_num (z : Z) (b : Bool) (i : Fin 8) :
    shape b (num z (keep b i)) (UDouble.key (row z) i) := by
  change shape b (num z (keep b i))
    (2 * (position z (UDouble.shrink i)).val + if i = 7 then 1 else 0)
  unfold shape
  revert z b i
  decide +kernel

private lemma shape_order {b : Bool} {m n k l : ℕ} (h : shape b m k) (g : shape b n l) :
    (m < n ↔ k < l) ∧ (m = n → k = l) := by
  have small : b.toNat ≤ 1 := by cases b <;> decide
  unfold shape at h g
  omega

private lemma num_inj (z : Z) : Function.Injective (num z) := by
  intro x y eq
  rcases pairs x y with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨b,i,j,rfl,rfl⟩
  · change (3 : ℕ) = 5 at eq
    omega
  · change (5 : ℕ) = 3 at eq
    omega
  exact congrArg (keep b) (UDouble.ki (row z)
    ((shape_order (shape_num z b i) (shape_num z b j)).2 eq))

private lemma num_bound (z : Z) (x : Fin 9) : num z x < 9 := by
  have h := (position z ⟨x.val % 7, by omega⟩).isLt
  simp only [num]
  split_ifs <;> omega

noncomputable def base (z : UPivot.Z) : Word 9 :=
  (Equiv.ofBijective (fun x => (⟨num z x,num_bound z x⟩ : Fin 9))
    (Finite.injective_iff_bijective.mp (fun _ _ eq => num_inj z (congrArg Fin.val eq)))).symm

lemma num_base (z : UPivot.Z) (x : Fin 9) : pos (base z) x = num z x := rfl

noncomputable def fam : Fam 9 := univ.image base

private lemma project_base (b : Bool) (z : Z) :
    UGapRestrict.proj (keep b) (base z) = UDouble.liftW (row z) := by
  apply UDouble.eq_of_all
  intro i j
  rw [UGapRestrict.proj_lt,num_base,num_base,UDouble.cmp]
  exact (shape_order (shape_num z b i) (shape_num z b j)).1

lemma size : fam.card = 360 := by
  have hi : Function.Injective base := by
    intro i j eq
    apply UPivot.inj
    apply UDouble.lift_inj
    rw [← project_base false,← project_base false,eq]
  rw [fam,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

private lemma project_fam (b : Bool) :
    fam.image (UGapRestrict.proj (keep b)) = UDouble.D := by
  rw [fam,image_image,UDouble.imageD,UPivot.rowsF,image_image]
  exact image_congr (fun z _ => project_base b z)

private lemma restrict_anti (e : Fin 8 ↪ Fin 9) (G : Fam 9) (h : Anti G 4) :
    Anti (G.image (UGapRestrict.proj e)) 4 := by
  intro u hu v hv
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hv
  obtain ⟨D,_,dc,agree⟩ := deletion a c univ
  let E := univ.filter fun i => e i ∈ D
  have small : E.card ≤ D.card := card_le_card_of_injOn e
    (fun i hi => (mem_filter.mp hi).2) e.injective.injOn
  have same : Same (UGapRestrict.proj e a) (UGapRestrict.proj e c) (univ \ E) := by
    apply (UGapRestrict.same e _ a c).mpr
    refine agree.mono ?_
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨iu,ne⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun hd => ne (mem_filter.mpr ⟨iu,hd⟩)⟩
  have bound := (UBound.dist_le same).trans (small.trans (dc.le.trans
    (dist_of_lcs (h _ ha _ hc))))
  rw [dist_univ] at bound
  omega

private lemma projected_row (a : Word 9) (ok : Anti (insert a fam) 4) (b : Bool) :
    ∃ z : Z, UGapRestrict.proj (keep b) a = UDouble.liftW (row z) := by
  have h := restrict_anti (keep b) _ ok
  rw [image_insert,project_fam] at h
  have mem : UGapRestrict.proj (keep b) a ∈ UDouble.D := by
    by_contra out
    exact UDouble.maximal _ out h
  rw [UDouble.imageD,UPivot.rowsF,image_image] at mem
  obtain ⟨z,_,eq⟩ := mem_image.mp mem
  exact ⟨z,eq.symm⟩

lemma maximal (a : Word 9) (ha : a ∉ fam) : ¬ Anti (insert a fam) 4 := by
  intro ok
  obtain ⟨z,h⟩ := projected_row a ok false
  obtain ⟨w,g⟩ := projected_row a ok true
  have overlap (i : Fin 7) :
      keep false (UDouble.emb true i) = keep true (UDouble.emb false i) := by
    revert i
    decide +kernel
  have zw : z = w := by
    apply UPivot.inj
    apply UDouble.eq_of_all
    intro i j
    rw [← UDouble.em (row z) true,← UDouble.em (row w) false,← h,← g,
      UGapRestrict.proj_lt,UGapRestrict.proj_lt,overlap,overlap]
  subst w
  have both (b : Bool) : UGapRestrict.proj (keep b) a = UDouble.liftW (row z) := by
    cases b
    · exact h
    · exact g
  have strict (b : Bool) : pos a (keep b 6) < pos a (keep b 7) := by
    rw [← UGapRestrict.proj_lt,both]
    exact UDouble.strict _
  have a68 : pos a 6 < pos a 8 := lt_trans (strict false) (strict true)
  have z68 : pos (base z) 6 < pos (base z) 8 := by
    rw [num_base,num_base]
    exact (by decide : (3 : ℕ) < 5)
  apply ha
  refine mem_image.mpr ⟨z,mem_univ _,UDouble.eq_of_all ?_⟩
  intro x y
  rcases pairs x y with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨b,i,j,rfl,rfl⟩
  · exact iff_of_true z68 a68
  · exact iff_of_false z68.asymm a68.asymm
  rw [← UGapRestrict.proj_lt,← UGapRestrict.proj_lt,project_base,both]

end UTrip
namespace UTrip
open UBound Finset UPivot

private lemma trip_sides (z : Z) (x y : X) (hx : x ≠ 6) (hy : y ≠ 6)
    (hl : (row z).symm x < (row z).symm 6)
    (hr : ¬ (row z).symm y < (row z).symm 6) :
    pos (base z) x.castSucc.castSucc < 3 ∧ 5 < pos (base z) y.castSucc.castSucc := by
  have hy' := lt_of_le_of_ne (le_of_not_gt hr) (Ne.symm ((row z).symm.injective.ne hy))
  rw [pivot _ (member z)] at hl hy'
  have px : (position z x).val < 3 := hl
  have py : 3 < (position z y).val := hy'
  have ordinary (i : X) (hi : i ≠ 6) :
      num z i.castSucc.castSucc =
        if (position z i).val < 3 then (position z i).val else (position z i).val + 2 := by
    have small : ¬ i.val ≥ 6 := (by decide +kernel : ∀ w : X, w ≠ 6 → ¬ w.val ≥ 6) i hi
    have back : (⟨i.val % 7, by omega⟩ : X) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    simp only [num, Fin.val_castSucc, if_neg small, back]
  rw [num_base, num_base, ordinary _ hx, ordinary _ hy, if_pos px, if_neg py.not_gt]
  omega

private lemma trip_agree (a b : Word 9) (x y : Fin 9)
    (ax : pos a x < 3) (ay : 5 < pos a y)
    (bx : pos b x < 3) (by' : 5 < pos b y)
    (a6 : pos a 6 = 3) (a7 : pos a 7 = 4) (a8 : pos a 8 = 5)
    (b6 : pos b 6 = 3) (b7 : pos b 7 = 4) (b8 : pos b 8 = 5) :
    Same a b {x,6,7,8,y} := by
  intro i hi j hj
  simp only [mem_insert, mem_singleton] at hi hj
  rcases hi with rfl|rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl|rfl <;> omega

lemma anti : Anti fam 4 := by
  intro a ha e he
  rw [fam] at ha he
  obtain ⟨i, _, rfl⟩ := mem_image.mp ha
  obtain ⟨j, _, rfl⟩ := mem_image.mp he
  obtain ⟨b,hb⟩ := (memF _).mp (member i)
  obtain ⟨c,hc⟩ := (memF _).mp (member j)
  obtain ⟨x,y,hx,hy,bx,cx,by',cy⟩ := UPivot.cross b c
  have hxy : x ≠ y := fun eq => Bool.false_ne_true (by'.symm.trans ((congrArg (front b) eq).symm.trans bx))
  rw [← hb,pref,decide_eq_true_eq] at bx
  rw [← hc,pref,decide_eq_true_eq] at cx
  rw [← hb,pref,decide_eq_false_iff_not] at by'
  rw [← hc,pref,decide_eq_false_iff_not] at cy
  obtain ⟨ix,iy⟩ := trip_sides i x y hx hy bx by'
  obtain ⟨jx,jy⟩ := trip_sides j x y hx hy cx cy
  have p6 (z : Z) : pos (base z) 6 = 3 := num_base z 6
  have p7 (z : Z) : pos (base z) 7 = 4 := num_base z 7
  have p8 (z : Z) : pos (base z) 8 = 5 := num_base z 8
  have eq := trip_agree (base i) (base j) _ _ ix iy jx jy (p6 i) (p7 i) (p8 i)
    (p6 j) (p7 j) (p8 j)
  have d := dist_le (U := univ \ ({x.castSucc.castSucc,6,7,8,y.castSucc.castSucc} : Pool 9))
    (S := univ) (eq.mono (by simp))
  rw [dist_univ, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at d
  have size : ∀ u v : X, u ≠ 6 → v ≠ 6 → u ≠ v →
      ({u.castSucc.castSucc,6,7,8,v.castSucc.castSucc} : Pool 9).card = 5 := by decide +kernel
  rw [size x y hx hy hxy] at d
  omega

end UTrip

namespace UTrip
open UBound Finset

def afterCut (p c : ℕ) := if p < c then p else p + 1

private lemma count_last {n : ℕ} (p : Fin (n+1) → Prop) [DecidablePred p] :
    (univ.filter p).card =
      if p (Fin.last n) then (univ.filter fun i : Fin n => p i.castSucc).card + 1
      else (univ.filter fun i : Fin n => p i.castSucc).card := by
  rw [Fin.univ_castSuccEmb, filter_cons, apply_ite Finset.card, card_cons, filter_map, card_map]
  rfl

lemma load_cut {n : ℕ} (a : Word (n+1)) (w : Word n)
    (h : ∀ i j : Fin n, pos a i.castSucc < pos a j.castSucc ↔ pos w i < pos w j)
    (i : Fin n) : pos a i.castSucc = afterCut (pos w i) (pos a (Fin.last n)) := by
  have eq : (univ.filter fun j : Fin n => pos a j.castSucc < pos a i.castSucc).card =
      pos w i := by
    rw [← count_preceding w i]
    exact congrArg Finset.card (filter_congr fun j _ => h j i)
  have ca := count_preceding a i.castSucc
  rw [count_last, eq] at ca
  have ne : pos a i.castSucc ≠ pos a (Fin.last n) :=
    fun e => Fin.castSucc_ne_last i (pos_inj a e)
  unfold afterCut
  split_ifs at ca ⊢ <;> omega

end UTrip
namespace UTrip
open Finset UBound UPivot

-- Reuse the ten-tuples of experiment 97548.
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


private def revertName (c : Fin 36) (x : Fin 9) : Fin 9 :=
  if x.val ≥ 6 then x else (chartBack c ⟨x.val%7, by omega⟩).castSucc.castSucc

private def atRow (b : Fin 3) (i : Bl) (x : Fin 9) : ℕ :=
  num (chartRow (chartRep b) i) x

private lemma move (c : Fin 36) (i : Bl) (x : Fin 9) :
    num (chartRow c i) x = atRow (chartOrbit c) i (revertName c x) := by
  revert c i x
  decide +kernel

-- The three rank tables and insertion colors were computed in experiment 103180.
private def level (b : Fin 3) (i j : Bl) (x : Fin 9) : Fin 5 :=
  ⟨((0xd120151a20424b4403046880202d122111a20484344000c6890612d122005a2402a00000006882040d104111a31028b4600046890040d124091a30030b4610096881092d10408000000034442816888090d106005a20c30344422168804c0d112021a20182344104468885020000001a26080b4494846882600d110011a24080344c2016880202d188145a22024344c1010000000d184101a25084344c00968c0210d190001a2442234600046883002d125211a3082000000006881080d120811a30220b4618016881210d120081a20c3034413006894210d10210000000034412206890640d126021a2000634490246888442d110011a26004b44820468824400000001a24010b45420a6890612d180185a20130344810068c0210d181105a2419034480210000000d180801a24400b4610096889010d130805a3200034618016893010d150829a3010000000000000000d104011a24012344c0886880098d104185a22022344402068920c4d130029a20802000000068c0408d184901a2442234408416894888d126001a30000b4618016890048d180810000000346004868904a8d101181a20002344822068c00c2d180825a26044346124068c00900000001a2008034413086898200d130941a3088434642006880098d122111a2412a34401000000000d102425a2018234408486890212d122005a20830b44084168808c0d104c21a2048480000006884602d106181a2009034418006888088d129111a20002344c1006880608d108c0400000034442006892202d130805a2201034498006890440d130941a20424344186068884000000001a28030344c80868920c4d180005a30030b4611086890212d100481a24880b4500600000000d184021a26005346180168c0412d190801a24400b4418006898402d132021a3080400000000000000d190901a2222434483086892600d180801a2a020346110868c2010d110401a3212000000006889000d122001a2542134608016898002d184101a30900b4442416888890d11200000000034408606883082d102021a22010b4410606882842d110a25a24184344880068810c00000001a20480b45085168800c0d120481a24110b4403116892600d12a109a20c20b4409010000000d122111a2080234481016880408d104c11a3010034608016881010d142145a2442200000006890018d180121a30106344004468a8080d130005a22010b4400606882008d120030000000344a0616892048d110131a30884346104068820c0d120481a24080b46004868940c20000001a30010b44110968c2010d184805a20a10b4482216880408d180831a2481234600210000000d100031a2208034442416888512d100c45a2098234400446888098d104425a200060000000 >>> (3*(9*(10*(10*b.val+i.val)+j.val)+x.val))) % 8) % 5, by omega⟩

private def color (b : Fin 3) (i k : Bl) : Fin 13 :=
  ⟨((0x5374a91cb2374a260b1c04a8b762356ac9857b03420b91c58610bc725964cb9543807ab5216ca9488623104a79987654321060c82173b40123974b65a7c5086921cb50a21473b469705ca8587a63b24923a14c9806134b86a5c749123b08ca9876543210042531a689b987a62013256387b9a48a0172536b61b203749a730a9584b6ab04296785349b6801521258409a379876543210 >>> (4*(10*(10*b.val+i.val)+k.val))) % 16) % 13, by omega⟩

private lemma separate (b : Fin 3) (i j : Bl) (ne : i ≠ j) (x y : Fin 9) :
    atRow b i x < atRow b i y → atRow b j x < atRow b j y →
    level b i j x ≠ level b i j y := by
  revert b i j ne x y
  decide +kernel

private lemma center (b : Fin 3) (i j : Bl) (x : Fin 9) :
    level b i j x = 3 → atRow b i x = 5 ∧ atRow b j x = 5 := by
  revert b i j x
  decide +kernel

private lemma unique (b : Fin 3) (i k l : Bl) : color b i k = color b i l → k = l := by
  revert b i k l
  decide +kernel

private lemma miss (b : Fin 3) (i j : Bl) (ne : i ≠ j) (k l : Bl)
    (cl : color b i k = color b j l) :
    ∃ r : Fin 5, ∀ x : Fin 9, level b i j x = r →
      (atRow b i x < 5 ↔ atRow b j x < 5) →
      ¬ (atRow b i x < k.val ↔ atRow b j x < l.val) := by
  revert b i j ne k l cl
  decide +kernel

private def Fits (a : Word 10) (c : Fin 36) (i k : Bl) : Prop :=
  pos a 9 = k.val ∧
  ∀ x : Fin 9, pos a x.castSucc = afterCut (num (chartRow c i) x) k.val

private lemma before {a : Word 10} {c : Fin 36} {i k : Bl} (ha : Fits a c i k)
    (x : Fin 9) : pos a x.castSucc < pos a 9 ↔
      atRow (chartOrbit c) i (revertName c x) < k.val := by
  rw [ha.2,ha.1,move,afterCut]
  split <;> omega

private lemma order {a : Word 10} {c : Fin 36} {i k : Bl} (ha : Fits a c i k)
    (x y : Fin 9) : pos a x.castSucc < pos a y.castSucc ↔
      atRow (chartOrbit c) i (revertName c x) <
      atRow (chartOrbit c) i (revertName c y) := by
  rw [ha.2,ha.2,move,move,afterCut,afterCut]
  split_ifs <;> omega

private lemma collision {a d : Word 10} {c : Fin 36} {i j k l : Bl} (ha : Fits a c i k)
    (hd : Fits d c j l) (h : 10 - 4 ≤ ulam_lcs 10 a d)
    (cl : color (chartOrbit c) i k = color (chartOrbit c) j l) : a = d := by
  by_cases ne : i = j
  · subst j
    have kl := unique _ _ _ _ cl
    subst l
    apply Equiv.symm_bijective.injective
    apply Equiv.ext
    intro x
    apply Fin.ext
    change pos a x = pos d x
    rcases (by decide +kernel : ∀ y : Fin 10, y = 9 ∨ ∃ z : Fin 9, y = z.castSucc) x
      with rfl|⟨z,rfl⟩
    · exact ha.1.trans hd.1.symm
    · exact (ha.2 _).trans (hd.2 _).symm
  exfalso
  obtain ⟨D,sub,eq,agree⟩ := deletion a d univ
  rw [dist_univ] at eq
  let E := univ.filter fun x : Fin 9 => x.castSucc ∈ univ \ D
  let b := chartOrbit c
  let f (x : Fin 9) := level b i j (revertName c x)
  have same (x : Fin 9) (hx : x ∈ E) (y : Fin 9) (hy : y ∈ E) :
      atRow b i (revertName c x) < atRow b i (revertName c y) ↔
      atRow b j (revertName c x) < atRow b j (revertName c y) := by
    rw [← order ha,← order hd]
    exact agree _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2
  have hi : Set.InjOn f (↑E) := by
    intro x hx y hy eq'
    rcases lt_trichotomy (a.symm x.castSucc) (a.symm y.castSucc) with lt|e|gt
    · have z := (order ha x y).mp lt
      exact (separate _ _ _ ne _ _ z ((same x hx y hy).mp z) eq').elim
    · exact Fin.castSucc_injective _ (a.symm.injective e)
    · have z := (order ha y x).mp gt
      exact (separate _ _ _ ne _ _ z ((same y hy x hx).mp z) eq'.symm).elim
  have le : E.card ≤ 5 := by
    have := card_le_univ (E.image f)
    rwa [card_image_of_injOn hi,Fintype.card_fin] at this
  have large : 6 ≤ (univ \ D).card := by
    rw [card_sdiff_of_subset sub,card_univ,Fintype.card_fin]
    omega
  have ct : (univ \ D).card = if (9 : Fin 10) ∈ univ \ D then E.card + 1 else E.card := by
    simpa only [show Fin.last 9 = (9 : Fin 10) by decide, E, filter_mem_eq_inter, univ_inter] using
      (count_last (n:=9) (fun x => x ∈ univ \ D))
  rw [ct] at large
  split at large
  · rename_i nine
    have full : E.image f = univ := eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_image_of_injOn hi,card_univ,Fintype.card_fin]
      omega)
    have find (r : Fin 5) : ∃ x ∈ E, f x = r := mem_image.mp (by rw [full]; exact mem_univ _)
    obtain ⟨y,hy,ey⟩ := find 3
    obtain ⟨px,py⟩ := center b i j (revertName c y) ey
    obtain ⟨r,hr⟩ := miss _ _ _ ne _ _ cl
    obtain ⟨x,hx,ex⟩ := find r
    have s := same x hx y hy
    rw [px,py] at s
    apply hr _ ex s
    rw [← before ha,← before hd]
    exact agree _ (mem_filter.mp hx).2 _ nine
  · omega

lemma inserted (G : Fam 10) (ok : Anti G 4)
    (sub : ∀ a ∈ G, ∃ w ∈ fam, ∀ i j : Fin 9,
      pos a i.castSucc < pos a j.castSucc ↔ pos w i < pos w j) :
    G.card ≤ 468 := by
  classical
  have rep (a : Word 10) (ha : a ∈ G) : ∃ c i k, Fits a c i k := by
    obtain ⟨w,hw,hw'⟩ := sub a ha
    obtain ⟨z,_,rfl⟩ := mem_image.mp hw
    refine ⟨chartId z,chartSlot z,a.symm 9,rfl,?_⟩
    intro x
    rw [chartRec]
    exact load_cut a (base z) hw' x
  choose! c i k hk using rep
  let key (a : Word 10) := (c a,color (chartOrbit (c a)) (i a) (k a))
  have bound : G.card ≤ (univ : Finset (Fin 36 × Fin 13)).card := by
    refine card_le_card_of_injOn key (fun _ _ => mem_univ _) ?_
    intro a ha d hd e
    have same : c a = c d := congrArg Prod.fst e
    have cl : color (chartOrbit (c a)) (i a) (k a) =
        color (chartOrbit (c d)) (i d) (k d) := congrArg Prod.snd e
    have h := hk a ha
    rw [same] at h cl
    exact collision h (hk d hd) (ok a ha d hd) cl
  simpa using bound

end UTrip

open UBound Finset

theorem not_ulam_common_insertion_gain :
    ¬ (∀ (n t : ℕ), 5 ≤ t → t ≤ n → ∀ F : Fam n, Anti F (n-t) →
      (∀ a : Word n, a ∉ F → ¬ Anti (insert a F) (n-t)) →
      ∃ G : Fam (n+1), Anti G (n-t) ∧ (n+1)*F.card ≤ (t+1)*G.card ∧
        ∀ a ∈ G, ∃ w ∈ F, ∀ i j : Fin n,
          pos a i.castSucc < pos a j.castSucc ↔ pos w i < pos w j) := by
  intro all
  obtain ⟨G,ok,gain,sub⟩ := all 9 5 (by decide) (by decide) UTrip.fam UTrip.anti UTrip.maximal
  have := UTrip.inserted G ok sub
  rw [UTrip.size] at gain
  omega
