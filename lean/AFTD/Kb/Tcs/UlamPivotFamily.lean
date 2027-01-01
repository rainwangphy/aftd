import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamDesignConditioned
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_pivot_family

Topic: combinatorics   Node: 2f89ccfd0c57

Provenance: helper lemma. IN-3731, helper for ulam_anticode_conjecture. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 §6 Problem 2. The maximal anticode used in not_ulam_no_drop_projection_sum. Experiment 97306.

The orders with the letter 6 between one of ten allowed triples and its complement form a 360-element inclusion-maximal family of Ulam diameter at most four on seven letters.
-/

namespace UPivot
open UBound Finset

abbrev X := Fin 7
abbrev P := X → X
abbrev Bl := Fin 10

-- The ten allowed sets of three letters before the pivot 6.
def front (b : Bl) (x : X) : Bool :=
  ( ![7,11,22,25,28,37,42,44,49,50] b : ℕ).testBit x.val

def pref (p : P) (x : X) : Bool := decide (p x < p 6)

def allowed (p : P) : Bool := decide (∃ b : Bl, ∀ x : X, pref p x = front b x)

noncomputable def F : Fam 7 := univ.filter fun a => allowed a.symm

lemma memF (a : Word 7) : a ∈ F ↔ ∃ b : Bl, ∀ x, pref a.symm x = front b x := by
  simp [F,allowed]

lemma pivot (a : Word 7) (ha : a ∈ F) : a.symm 6 = 3 := by
  obtain ⟨b,hb⟩ := (memF a).mp ha
  have size : ∀ i : Bl, (univ.filter fun x => front i x).card = 3 := by decide +kernel
  apply Fin.ext
  change pos a 6 = 3
  rw [← count_preceding]
  have eq : (univ.filter fun i => pos a i < pos a 6) = (univ.filter fun i => front b i) := by
    apply Finset.filter_congr
    intro i _
    rw [← hb,pref,decide_eq_true_eq]
    rfl
  rw [eq,size]

lemma cross (b c : Bl) :
    ∃ x y : X, x ≠ 6 ∧ y ≠ 6 ∧ front b x ∧ front c x ∧
      front b y = false ∧ front c y = false := by
  revert b c
  decide +kernel

lemma anti : Anti F 4 := by
  intro a ha e he
  obtain ⟨b,hb⟩ := (memF a).mp ha
  obtain ⟨c,hc⟩ := (memF e).mp he
  obtain ⟨x,y,hx,hy,bx,cx,by',cy⟩ := cross b c
  rw [← hb,pref,decide_eq_true_eq] at bx
  rw [← hc,pref,decide_eq_true_eq] at cx
  rw [← hb,pref,decide_eq_false_iff_not] at by'
  rw [← hc,pref,decide_eq_false_iff_not] at cy
  have ay := lt_of_le_of_ne (le_of_not_gt by') (Ne.symm (a.symm.injective.ne hy))
  have ey := lt_of_le_of_ne (le_of_not_gt cy) (Ne.symm (e.symm.injective.ne hy))
  have hxy : x ≠ y := fun he => (bx.trans ay).ne (congrArg a.symm he)
  have eq : Same a e {x,6,y} := by
    intro i hi j hj
    simp only [mem_insert,mem_singleton] at hi hj
    simp only [pos,Fin.lt_def] at bx cx ay ey ⊢
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> omega
  have dist := dist_le (U := univ \ ({x,6,y} : Pool 7)) (S:=univ)
    (eq.mono (by simp))
  rw [dist_univ,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at dist
  have size : ({x,6,y} : Pool 7).card = 3 := by simp [hx,hxy,Ne.symm hy]
  omega

def tailPos (p : P) : List X := [p 0,p 1,p 2,p 3,p 4,p 5]
def readP (l : List X) : P := fun x => l[x.val]?.getD 3
def posLists : List (List X) :=
  ([0,1,2,4,5,6] : List X).permutations'.filter fun l => allowed (readP l)

lemma size_le : F.card ≤ 360 := by
  have count : posLists.length = 360 := by decide +kernel
  have recover (p : P) (hp : p 6 = 3) : readP (tailPos p) = p := by
    funext x
    fin_cases x <;> first | rfl | exact hp.symm
  refine (card_le_card_of_injOn (fun a : Word 7 => tailPos a.symm)
    (t:=posLists.toFinset) ?_ ?_).trans ((List.toFinset_card_le _).trans count.le)
  · intro a ha
    change tailPos a.symm ∈ posLists.toFinset
    rw [List.mem_toFinset,posLists,List.mem_filter]
    constructor
    · apply List.mem_permutations'.mpr
      have p := Equiv.Perm.map_finRange_perm a.symm
      change List.Perm (tailPos a.symm ++ [a.symm 6]) [0,1,2,3,4,5,6] at p
      rw [pivot a ha] at p
      have aux : List.Perm ([0,1,2,3,4,5,6] : List X) ([0,1,2,4,5,6] ++ [3]) := by
        decide +kernel
      exact (List.perm_append_right_iff _).mp (p.trans aux)
    · rw [recover a.symm (pivot a ha)]
      exact (mem_filter.mp ha).2
  · intro a ha e he h
    have z := congrArg readP h
    rw [recover a.symm (pivot a ha), recover e.symm (pivot e he)] at z
    exact Equiv.symm_bijective.injective (Equiv.ext (congrFun z))

def unpack (n : ℕ) (x : X) : X := ⟨(n >>> (3*x.val)) % 8 % 7, by omega⟩

def codes (i : Z) : ℕ :=
  (0x60cab30665583728c197262157310ad58a54cc62a56295a310d598872ac5394622373111d58a8ccc646562a3a3161c988a9cc458d62ac63225599132ac8b94644b9382959c18aae8c54684a7342635a1718d0971660573302d59a14cce0a56685a3305599832acd194708573842d5d214cf10a57485a3845c9a80dcd40756a833358195aa0e8d414e6a0c6b54631ca314cc42e6621ab350999c84acd43466c1939a829ab062cc546662c2b35611e9510c1b1660e8ab0755183354c1b3260e95306e8983ac4c62ac6298b318c558c6a8c646c625393131a98d0d4c5c626353130a5398531ac2b0e61686b0ae3185a98c550e63286b19531852e2c29a961598b0b4a585742c2d6162558b132a58b162c68a962e50b1aa859162cc8d15646aa3226a991664c8d2a645d1323589c055ce02b5741533c0a95d0568f02ac701b9380ea9d0664f032a741d13c0d89c08dce0475742333c1195d08e8f046c7442b3c2155e14a8d0b0e68686b43531c151ce0c8d744473c2235d1918f0a8c684d4b42cc5a1a52d0ba1686b0b815c5c0b52e853178294ba1685e0ac2ce0ac6688b3384559c2a8f10ac708d53a44c9e2254e91a2788b13581b1c40dce2075750333c8195d40e8f206c6a887358435ac298e614a760c53d0529dc214f510a710b8b886a5d4262f2129750d0bc8585ca322e6151760c8bd0545dc222f5111672163328c999854ce82a66e1133a889c285ce143574a133c5095d2868f142c70d0b387055d302cf181574e0a3c6851a845cd42356a913358895aa468d622c711173888d5d444cf22257511a3c88b1c541ce2c0d754073ca035d5818f2a0c72e053b3029e9414ee80a7ac053528c5a9852d68296ae10b5a885cb822e6a1176608bd2845dd022f5811654a332a6159560ccad05655c232b5119aa0cce505672a2346519a330ad1b0668e82b46e11a3a88e1a8670e42ba6219e310ae9c8478d42350d19a870ad53066b182b54e11ac688e5382731a13b0e09e8684ee3027a98138a919c588aea84679422bab111e5488e5c42735213b3109e9484ee8427ac21395605cca82ec5817a2a0bb9405eaa02e5c8173540bb3205e9502ee8817ac40b2a5c195350cab306569432ae8195ac0ccab0666543362c19d150cdca0675503465c1a3350d1b3068e94346e81a3ac0e157070ad43a54c1e2a50e95a078ab0388dc1c4750ea330791943a8e81e46c0e5390731a83b0e41e86a0ee3107a9883529c1a98d0d58706b434357181ad4c0e5c50735283b3141e94a0ee8507ac28395621cca90ec5887a2a43b9421eaa10e5c88735443b3221dd110f5888 >>> (21*i.val)) % 2097152

def position (i : Z) : P := unpack (codes i)

private lemma bij (i : Z) : Function.Bijective (position i) := by
  have h : ∀ j : Z, ∀ x y : X, position j x = position j y → x = y := by decide +kernel
  exact Finite.injective_iff_bijective.mp fun _ _ => h i _ _

noncomputable def row (i : Z) : Word 7 := (Equiv.ofBijective (position i) (bij i)).symm

lemma rpos (i : Z) : (row i).symm.toFun = position i := rfl

lemma inj : Function.Injective row := by
  let encode (p : P) : ℕ :=
    (p 0).val + 8*((p 1).val + 8*((p 2).val + 8*((p 3).val + 8*((p 4).val +
      8*((p 5).val + 8*(p 6).val)))))
  have ok : ∀ i : Z, encode (position i) = codes i := by unfold encode; decide +kernel
  have test : ∀ i j : Z, codes i = codes j → i = j := by decide +kernel
  intro i j e
  apply test i j
  rw [← ok,← ok,← rpos,← rpos,e]

lemma member (i : Z) : row i ∈ F := by
  have h : ∀ j : Z, allowed (position j) := by decide +kernel
  exact mem_filter.mpr ⟨mem_univ _,h i⟩

lemma size : F.card = 360 := by
  have sub : univ.image row ⊆ F := image_subset_iff.mpr fun i _ => member i
  have le := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at le
  exact le_antisymm size_le le

lemma rowsF : F = univ.image row := by
  have sub : univ.image row ⊆ F := image_subset_iff.mpr fun i _ => member i
  exact (eq_of_subset_of_card_le sub (by
    rw [size, card_image_of_injective _ inj,card_univ,Fintype.card_fin])).symm

end UPivot

namespace UPivot
open Finset UBound

def away (x : X) := (univ \ {x} : Pool 7)
def triple (a e : Word 7) (x : X) : Prop :=
  ∃ u v w : X, u ≠ x ∧ v ≠ x ∧ w ≠ x ∧
    a.symm u < a.symm v ∧ a.symm v < a.symm w ∧ e.symm u < e.symm v ∧ e.symm v < e.symm w

def Good (G : Fam 7) (x : X) : Prop :=
  G ⊆ F ∧ ∀ a ∈ G, ∀ e ∈ G, a ≠ e → ¬ Same a e (away x) ∧ triple a e x

lemma ordered (a e : Word 7) {T : Pool 7} (sz : 3 ≤ T.card) (agree : Same a e T) :
    ∃ u ∈ T, ∃ v ∈ T, ∃ w ∈ T,
    a.symm u < a.symm v ∧ a.symm v < a.symm w ∧ e.symm u < e.symm v ∧ e.symm v < e.symm w := by
  obtain ⟨u,hu,hmin⟩ := T.exists_min_image (pos a) (card_pos.mp (by omega))
  have er : (T.erase u).card = T.card - 1 := card_erase_of_mem hu
  obtain ⟨v,hv,hmid⟩ := (T.erase u).exists_min_image (pos a) (card_pos.mp (by omega))
  have er' : ((T.erase u).erase v).card = (T.erase u).card - 1 := card_erase_of_mem hv
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ((T.erase u).erase v).card by omega)
  obtain ⟨wv,we⟩ := mem_erase.mp hw
  obtain ⟨vu,vt⟩ := mem_erase.mp hv
  have wt := (mem_erase.mp we).2
  have uv : pos a u < pos a v :=
    lt_of_le_of_ne (hmin v vt) fun h => vu (a.symm.injective (Fin.ext h.symm))
  have vw : pos a v < pos a w :=
    lt_of_le_of_ne (hmid w we) fun h => wv (a.symm.injective (Fin.ext h.symm))
  exact ⟨u,hu,v,vt,w,wt,uv,vw,(agree u hu v vt).mp uv,(agree v vt w wt).mp vw⟩

lemma triple_of {a e : Word 7} {x : X} (h : UBound.dist a e (away x) < 4) :
    triple a e x := by
  obtain ⟨D,sub,eq,agree⟩ := deletion a e (away x)
  have sz : (away x).card = 6 := by
    rw [away,card_sdiff_of_subset (subset_univ _),card_singleton,card_univ,Fintype.card_fin]
  obtain ⟨u,hu,v,hv,w,hw,H⟩ := ordered a e (T:=away x \ D)
    (by rw [card_sdiff_of_subset sub,sz,eq]; omega) agree
  have n (z : X) (hz : z ∈ away x \ D) : z ≠ x := by
    have hx := (mem_sdiff.mp (mem_sdiff.mp hz).1).2
    exact fun he => hx (mem_singleton.mpr he)
  exact ⟨u,v,w,n u hu,n v hv,n w hw,H⟩

lemma agrees_zero (a e : Word 7) (S : Pool 7) (h : Same a e S) :
    UBound.dist a e S = 0 := by
  have le := dist_le (U:=∅) (S:=S) (a:=a) (b:=e) (by simpa using h)
  simpa using le

lemma good_of (G : Fam 7) (x : X) (sub : G ⊆ F)
    (h : ∀ a ∈ G, ∀ e ∈ G, a ≠ e → 0 < UBound.dist a e (away x) ∧
      UBound.dist a e (away x) < 4) : Good G x := by
  refine ⟨sub,?_⟩
  intro a ha e he ne
  obtain ⟨lo,hi⟩ := h a ha e he ne
  exact ⟨fun f => lo.ne' (agrees_zero _ _ _ f),triple_of hi⟩

end UPivot

namespace UPivot
open UBound Finset

private def avoids (p : X → Bool) : Prop :=
  ∃ b : Bl, (∀ x, p x = front b x) ∨
     (∀ x, front b x → p x = false) ∨ (∀ x, x ≠ 6 → front b x = false → p x)

private lemma outsider (a : Word 7) (ha : a ∉ F) :
    ∃ b : Bl, (∀ x, front b x → pref a.symm x = false) ∨
      (∀ x, x ≠ 6 → front b x = false → pref a.symm x) := by
  have test : ∀ i j k l m n : Bool, avoids ![i,j,k,l,m,n,false] := by
    unfold avoids
    decide +kernel
  let p : X → Bool := pref a.symm
  have e : ![p 0,p 1,p 2,p 3,p 4,p 5,false] = p := by
    funext x
    fin_cases x <;> first | rfl | simp [p,pref]
  have hh : avoids p := e ▸ test (p 0) (p 1) (p 2) (p 3) (p 4) (p 5)
  obtain ⟨b,h⟩ := hh
  exact ⟨b,h.resolve_left (fun eq => ha ((memF a).mpr ⟨b,eq⟩))⟩

-- Every strict numerical key on the seven letters realizes an order.
private lemma realize (f : X → ℕ) (inj : Function.Injective f) :
    ∃ w : Word 7, ∀ x y, pos w x < pos w y ↔ f x < f y := by
  let r (x : X) := univ.filter fun y => f y < f x
  have bound (x : X) : (r x).card < 7 := by
    have le : r x ⊂ univ := (ssubset_iff_of_subset (subset_univ _)).mpr
      ⟨x,mem_univ _,by simp [r]⟩
    simpa using card_lt_card le
  let g (x : X) : X := ⟨(r x).card, bound x⟩
  have strict {x y : X} (h : f x < f y) : g x < g y := by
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

def level (b : Bl) (x : X) : ℕ := if x = 6 then 1 else if front b x then 0 else 2

lemma maximal (a : Word 7) (ha : a ∉ F) : ¬ Anti (insert a F) 4 := by
  intro ok
  obtain ⟨b,exc⟩ := outsider a ha
  let key (x : X) := 7 * level b x + (6 - pos a x)
  have small (x : X) : pos a x < 7 := (a.symm x).isLt
  have ki : Function.Injective key := by
    intro x y eq
    have := small x
    have := small y
    unfold key at eq
    exact a.symm.injective (Fin.ext (show pos a x = pos a y by omega))
  obtain ⟨w,cmp⟩ := realize key ki
  have wF : w ∈ F := by
    apply (memF w).mpr
    refine ⟨b,fun x => ?_⟩
    have e : key 6 = 7 + (6 - pos a 6) := by simp [key,level]
    have fb : front b 6 = false := (by decide +kernel : ∀ i : Bl, front i 6 = false) b
    apply Bool.eq_iff_iff.mpr
    rw [pref,decide_eq_true_eq]
    change pos w x < pos w 6 ↔ _
    rw [cmp,e]
    by_cases h : x = 6
    · subst x
      rw [e,fb]
      simp
    cases t : front b x <;> simp [key,level,h,t] <;> omega
  obtain ⟨D,sub,eq,agree⟩ := deletion a w univ
  rw [dist_univ] at eq
  have bound := ok a (mem_insert_self _ _) w (mem_insert_of_mem wF)
  obtain ⟨i,hi,j,hj,k,hk,h1,h2,h3,h4⟩ := ordered a w
    (T:=univ \ D) (by rw [card_sdiff_of_subset sub,card_univ,Fintype.card_fin]; omega) agree
  have increase (x y : X) (px : a.symm x < a.symm y) (py : w.symm x < w.symm y) :
      level b x < level b y := by
    have e := (cmp x y).mp py
    unfold key at e
    change pos a x < pos a y at px
    have := small y
    omega
  have l := increase i j h1 h3
  have r := increase j k h2 h4
  have top (x : X) : level b x ≤ 2 := by unfold level; split_ifs <;> decide
  have ti := top k
  have eqj : j = 6 := by
    have mid : level b j = 1 := by omega
    by_contra h
    cases e : front b j <;> simp [level,h,e] at mid
  subst j
  rcases exc with he|he
  · have bi : front b i := by
      have l' : level b i = 0 := by omega
      by_contra! h
      simp [level,h] at l'
      split at l' <;> contradiction
    have := he i bi
    simp [pref,h1] at this
  · have kn : k ≠ 6 := by exact fun z => h2.ne (congrArg a.symm z.symm)
    have bk : front b k = false := by
      have r' : level b k = 2 := by omega
      cases h : front b k <;> simp [level,h,kn] at *
    exact h2.not_ge (of_decide_eq_true (he k kn bk)).le

end UPivot

open UBound Finset UPivot

theorem ulam_pivot_family :
    UPivot.F.card = 360 ∧ Anti UPivot.F 4 ∧ ∀ a ∉ UPivot.F, ¬ Anti (insert a UPivot.F) 4 := by
  exact ⟨UPivot.size,UPivot.anti,UPivot.maximal⟩
