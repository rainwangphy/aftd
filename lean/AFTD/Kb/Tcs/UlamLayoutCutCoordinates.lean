import AFTD.Prelude
import AFTD.Kb.Tcs.UlamPacketPair
import AFTD.Kb.Tcs.UlamFiveListLinks
import AFTD.Kb.Tcs.UlamProjectLayoutLink
import AFTD.Kb.Tcs.UlamCutPathBound
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamFullLayoutRigidity
import AFTD.Kb.Tcs.UlamLayoutExpansionThin
import AFTD.Kb.Tcs.UlamTransitiveChartCount
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.UlamFiveListEncode
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt

/-!
# ulam_layout_cut_coordinates

Topic: combinatorics   Node: 6d0209fb1f5c

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/powers-3959.md

Fix a set S of t≥39 marks in n letters and d=n−t. There is an enumeration e of the ordinary labels, a bijection g from ordinary orders and nondecreasing cut profiles to the layout representatives at S, and a permutation J of those representatives. The ordinary projection of g(a,x) is a. For every ordinary order a and profiles x,y identical or differing in just one coordinate, g(a,x) is linked to J applied to g(a,y).
-/

set_option maxHeartbeats 900000
namespace UGapGrid
open UBound UPacket UGapSpin UGapCuts UGapRestrict Finset
open scoped Classical
noncomputable section
variable {n d t : ℕ} {S : Pool n}

structure Index (S : Pool n) (d t : ℕ) where
  o : Fin d ≃ ↥(univ \ S : Pool n)
  m : Fin t ≃o ↥S

variable (I : Index S d t)
def ord : Fin d ↪ Fin n :=
  ⟨fun j => (I.o j).val, fun _ _ h => I.o.injective (Subtype.ext h)⟩

lemma ordinary (j) : ord I j ∉ S := (mem_sdiff.mp (I.o j).property).2

lemma all_ord {x} (xs : x ∉ S) : ∃ j, ord I j = x :=
  ⟨I.o.symm ⟨x,by simp [xs]⟩,congrArg Subtype.val (I.o.apply_symm_apply _)⟩

lemma all_m {x} (xs : x ∈ S) : ∃ i, (I.m i).val = x :=
  ⟨I.m.symm ⟨x,xs⟩,congrArg Subtype.val (I.m.apply_symm_apply _)⟩

lemma pos_ord (p : Word n) (j : Fin d) :
    pos (UGapRestrict.proj (ord I) p) j = rk p (univ \ S) (ord I j) := by
  rw [← count_preceding (UGapRestrict.proj (ord I) p) j]
  refine card_bij (fun k _ => ord I k) ?_ (fun i _ l _ h => (ord I).injective h) ?_
  · intro k hk
    exact mem_filter.mpr ⟨(I.o k).property,(proj_lt _ _ _ _).mp (mem_filter.mp hk).2⟩
  intro x hx
  obtain ⟨xs,xl⟩ := mem_filter.mp hx
  obtain ⟨k,rfl⟩ := all_ord I (mem_sdiff.mp xs).2
  exact ⟨k,mem_filter.mpr ⟨mem_univ _,(proj_lt _ _ _ _).mpr xl⟩,rfl⟩

lemma mark_lt {p} (hp : p ∈ reps S) (i k : Fin t) :
    pos p (I.m i).val < pos p (I.m k).val ↔ i < k := by
  rw [rep_iff.mp hp _ (I.m i).property _ (I.m k).property]
  change (I.m i).val.val < (I.m k).val.val ↔ _
  exact I.m.lt_iff_lt

def cuts (p : ↥(reps S)) : Profile d t := by
  have size : (univ \ S : Pool n).card = d := by
    simpa only [Fintype.card_coe,Fintype.card_fin] using (Fintype.card_congr I.o).symm
  refine ⟨fun i => ⟨rk p.val (univ \ S) (I.m i).val,
    Nat.lt_succ_of_le ((rk_bound _ _ _).trans_eq size)⟩,?_⟩
  intro i j ij
  rcases ij.eq_or_lt with rfl|lt
  · exact le_rfl
  exact rk_mono ((mark_lt I p.property i j).mpr lt).le

def read (p : ↥(reps S)) : Word d × Profile d t :=
  (UGapRestrict.proj (ord I) p.val,cuts I p)

lemma crossing (p : ↥(reps S)) (j i) :
    pos p.val (ord I j) < pos p.val (I.m i).val ↔
      pos (read I p).1 j < ((read I p).2.val i).val := by
  change _ ↔ pos (UGapRestrict.proj _ _) _ < rk _ _ _
  rw [pos_ord]
  exact ⟨rk_strict (I.o j).property,pos_of_rk⟩

lemma read_inj : Function.Injective (read I) := by
  intro p q eq
  have a := congrArg Prod.fst eq
  have go (x : Fin n) (y : Fin n) : pos p.val x < pos p.val y ↔ pos q.val x < pos q.val y := by
    by_cases xs : x ∈ S
    · obtain ⟨i,rfl⟩ := all_m I xs
      by_cases ys : y ∈ S
      · obtain ⟨k,rfl⟩ := all_m I ys
        rw [mark_lt I p.property,mark_lt I q.property]
      obtain ⟨j,rfl⟩ := all_ord I ys
      have u := crossing I p j i
      rw [eq,← crossing] at u
      have ne (w : Word n) : pos w (I.m i).val ≠ pos w (ord I j) :=
        fun e => ys ((pos_inj w e) ▸ xs)
      have := ne p.val
      have := ne q.val
      omega
    obtain ⟨j,rfl⟩ := all_ord I xs
    by_cases ys : y ∈ S
    · obtain ⟨i,rfl⟩ := all_m I ys
      rw [crossing,crossing,eq]
    obtain ⟨k,rfl⟩ := all_ord I ys
    change UGapRestrict.proj (ord I) p.val = UGapRestrict.proj (ord I) q.val at a
    rw [← proj_lt (ord I) p.val,← proj_lt (ord I) q.val,a]
  exact Subtype.ext (fill _ _ ∅ (fun x _ y _ => go x y) (by simp))


lemma read_surj : Function.Surjective (read I) := by
  rintro ⟨a,x⟩
  let key (z : Fin n) :=
    if h : z ∈ S then
      let i := I.m.symm ⟨z,h⟩
      (x.val i).val * (t+1) + i.val
    else pos a (I.o.symm ⟨z,by simp [h]⟩) * (t+1) + t
  have ko (j) : key (ord I j) = pos a j * (t+1) + t := by
    simp only [key,dif_neg (ordinary I j)]
    change pos a (I.o.symm (I.o j)) * _ + _ = _
    rw [Equiv.symm_apply_apply]
  have km (i) : key (I.m i).val = (x.val i).val * (t+1) + i.val := by
    simp [key,(I.m i).property]
  obtain ⟨p,hp⟩ := UChart.realizing key
  have step (u v : ℕ) (h : u < v) : u*(t+1) + t < v*(t+1) := by
    have z := Nat.mul_le_mul_right (t+1) h
    rw [Nat.succ_mul] at z
    omega
  have mi (i k : Fin t) (lt : i < k) : pos p (I.m i).val < pos p (I.m k).val := by
    apply hp
    rw [km,km]
    have z := Nat.mul_le_mul_right (t+1) (show (x.val i).val ≤ (x.val k).val from x.property lt.le)
    omega
  have rep : p ∈ reps S := by
    apply rep_iff.mpr
    intro u hu v hv
    obtain ⟨i,rfl⟩ := all_m I hu
    obtain ⟨k,rfl⟩ := all_m I hv
    change _ ↔ (I.m i).val.val < (I.m k).val.val
    rw [show (I.m i).val.val < (I.m k).val.val ↔ i < k from I.m.lt_iff_lt]
    refine ⟨fun h => ?_,mi i k⟩
    rcases lt_trichotomy i k with l|rfl|l
    · exact l
    · exact (lt_irrefl _ h).elim
    exact (h.asymm (mi _ _ l)).elim
  let w : ↥(reps S) := ⟨p,rep⟩
  have oq : (read I w).1 = a := by
    have lift (j k) (lt : pos a j < pos a k) : pos p (ord I j) < pos p (ord I k) := by
      apply hp
      rw [ko,ko]
      have := step _ _ lt
      omega
    apply fill _ _ ∅ _ (by simp)
    intro j _ k _
    change pos (UGapRestrict.proj (ord I) p) j < pos (UGapRestrict.proj (ord I) p) k ↔ _
    rw [proj_lt]
    refine ⟨fun h => ?_,lift j k⟩
    rcases lt_trichotomy (pos a j) (pos a k) with l|e|l
    · exact l
    · obtain rfl := pos_inj a e
      exact (lt_irrefl _ h).elim
    exact (h.asymm (lift _ _ l)).elim
  refine ⟨w,Prod.ext oq (Subtype.ext (funext fun i => Fin.ext ?_))⟩
  change ((read I w).2.val i).val = (x.val i).val
  have cutsEq (r : ℕ) (hr : r < d) : r < ((read I w).2.val i).val ↔ r < (x.val i).val := by
    let j := a ⟨r,hr⟩
    have pj : pos a j = r := by simp [pos,j]
    have c := crossing I w j i
    rw [oq,pj] at c
    rw [← c]
    change pos p (ord I j) < pos p (I.m i).val ↔ _
    constructor
    · intro h
      by_contra! bad
      have le := Nat.mul_le_mul_right (t+1) bad
      exact h.asymm (hp _ _ (by rw [km,ko,pj]; omega))
    intro h
    exact hp _ _ (by rw [ko,km,pj]; have := step _ _ h; omega)
  rcases lt_trichotomy ((read I w).2.val i).val (x.val i).val with l|e|l
  · exact (lt_irrefl _ ((cutsEq _ (by omega)).mpr l)).elim
  · exact e
  exact (lt_irrefl _ ((cutsEq _ (by omega)).mp l)).elim

def word : Word d × Profile d t ≃ ↥(reps S) :=
  (Equiv.ofBijective (read I) ⟨read_inj I,read_surj I⟩).symm

lemma read_word (a : Word d) (x : Profile d t) : read I (word I (a,x)) = (a,x) :=
  (word I).symm_apply_apply _


lemma proj_word (a : Word d) (x : Profile d t) :
    UGapRestrict.proj (ord I) (word I (a,x)).val = a :=
  congrArg Prod.fst (read_word I a x)

lemma outside (a : Word d) (x y : Profile d t) :
    Same (word I (a,x)).val (word I (a,y)).val (univ \ S) := by
  intro u hu v hv
  obtain ⟨j,rfl⟩ := all_ord I (mem_sdiff.mp hu).2
  obtain ⟨k,rfl⟩ := all_ord I (mem_sdiff.mp hv).2
  rw [← proj_lt (ord I) _ j k,← proj_lt (ord I) (word I (a,y)).val j k,proj_word,proj_word]

lemma near_rk (a : Word d) (x y : Profile d t) (near : Near x y) (u : Fin n) (us : u ∉ S) :
    rk (word I (a,x)).val S u ≤ rk (word I (a,y)).val S u + 1 := by
  obtain ⟨j,rfl⟩ := all_ord I us
  obtain ⟨i,hi⟩ := near
  let p := (word I (a,x)).val
  let q := (word I (a,y)).val
  let A := S.filter fun z => pos p z < pos p (ord I j)
  let B := S.filter fun z => pos q z < pos q (ord I j)
  have sub : A ⊆ insert (I.m i).val B := by
    intro z hz
    obtain ⟨zs,zp⟩ := mem_filter.mp hz
    obtain ⟨k,rfl⟩ := all_m I zs
    by_cases ki : k = i
    · subst k; exact mem_insert_self _ _
    have u := crossing I (word I (a,x)) j k
    have v := crossing I (word I (a,y)) j k
    rw [read_word] at u v
    change pos p (ord I j) < pos p (I.m k).val ↔ pos a j < (x.val k).val at u
    change pos q (ord I j) < pos q (I.m k).val ↔ pos a j < (y.val k).val at v
    rw [hi k ki] at u
    refine mem_insert_of_mem (mem_filter.mpr ⟨zs,?_⟩)
    have ne : pos q (I.m k).val ≠ pos q (ord I j) :=
      fun e => us ((pos_inj q e) ▸ zs)
    exact lt_of_le_of_ne (le_of_not_gt (fun l => zp.asymm (u.mpr (v.mp l)))) ne
  exact (card_le_card sub).trans (card_insert_le _ _)

end
end UGapGrid
open UBound UGapSpin UGapCuts UGapGrid UGapNeighbors UPacket Finset
open scoped Classical

theorem ulam_layout_cut_coordinates {n d t : ℕ} (S : Pool n) (st : S.card = t)
    (dn : d = n-t) (ht : 39 ≤ t) :
    ∃ (e : Fin d ↪ Fin n) (g : Word d × UGapCuts.Profile d t ≃ ↥(reps S))
      (J : ↥(reps S) ≃ ↥(reps S)),
      univ.image e = univ \ S ∧
      (∀ a x, UGapRestrict.proj e (g (a,x)).val = a) ∧
      ∀ a x y, x = y ∨ UGapCuts.Near x y →
        UGapNeighbors.Linked S (g (a,x)).val (J (g (a,y))).val := by
  have sd : (univ \ S : Pool n).card = d := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,st,dn]
  let I : UGapGrid.Index S d t := ⟨((univ \ S : Pool n).orderIsoOfFin sd).toEquiv,S.orderIsoOfFin st⟩
  obtain ⟨f,c,rng,hc,far,inj,rev⟩ :=
    UPacket.shuffle (m:=S.card) (h:=7) (by omega)
  have ex (p : ↥(reps S)) : ∃ q : ↥(reps S), Sends S f p.val q.val := by
    obtain ⟨q,co,s⟩ := arrange p.val 1 S f rng
    exact ⟨⟨q,rep_iff.mpr co.symm⟩,s⟩
  choose J send using ex
  have ji : Function.Injective J := by
    intro p q e
    have u := send p
    rw [e] at u
    exact Subtype.ext (recover ((rep_iff.mp p.property).trans (rep_iff.mp q.property).symm)
      u (send q) inj)
  refine ⟨UGapGrid.ord I,UGapGrid.word I,Equiv.ofBijective J
    (Finite.injective_iff_bijective.mp ji),?_,UGapGrid.proj_word I,?_⟩
  · ext z
    simp only [mem_image,mem_univ,true_and,mem_sdiff]
    exact ⟨fun ⟨j,e⟩ => e ▸ UGapGrid.ordinary I j,UGapGrid.all_ord I⟩
  intro a x y near
  let p := (UGapGrid.word I (a,x)).val
  let q := (UGapGrid.word I (a,y)).val
  let w := (J (UGapGrid.word I (a,y))).val
  have go : Sends S f q w := send _
  change UGapNeighbors.Linked S p w
  let col : UGapFive.Outside S → Fin 5 := fun z =>
    ⟨c (rk q S z.val),(hc _ (rk_bound _ _ _)).trans (by decide)⟩
  apply UGapFive.force_marks col
  · intro z l eq lt
    have qlt : pos q z.val < pos q l.val :=
      (UGapGrid.outside I a x y _ z.property _ l.property).mp lt
    have cz : c (rk q S z.val) = c (rk q S l.val) := congrArg Fin.val eq
    have zs := (mem_sdiff.mp z.property).2
    have ls := (mem_sdiff.mp l.property).2
    rcases (rk_mono (S:=S) qlt.le).eq_or_lt with e|h
    · exact go.2 _ zs _ ls e qlt
    apply pos_of_rk (S:=S)
    rw [go.1 _ ls,go.1 _ zs]
    exact rev _ (rk_bound _ _ _) _ (rk_bound _ _ _) cz h
  intro z
  have zs := (mem_sdiff.mp z.property).2
  rw [go.1 _ zs]
  have m := far _ (rk_bound q S z.val)
  rcases near with rfl|h
  · change _ ∨ _
    unfold p q at *
    omega
  have u : rk p S z.val ≤ rk q S z.val + 1 := UGapGrid.near_rk I a x y h _ zs
  have v : rk q S z.val ≤ rk p S z.val + 1 :=
    UGapGrid.near_rk I a y x (by obtain ⟨i,hi⟩ := h; exact ⟨i,fun j hj => (hi j hj).symm⟩) _ zs
  omega
