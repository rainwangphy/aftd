import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanHeightBandCertificateImpliesCapacity
import AFTD.Kb.Tcs.RecamanArbitrarySharpBlockConcatenation
import AFTD.Kb.Tcs.RecamanSharpBlockLanguageScore
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.RecamanWordDisplacementArea
import AFTD.Kb.Tcs.RecamanProgramAllSuffixWitnesses
import AFTD.Kb.Tcs.G

/-!
# recaman_permanent_ascent_floor_reading_spacing

Topic: combinatorics   Node: a2b12e309e15

Provenance: helper lemma. OP-2872; arXiv:2612.03291v1 §7. Area readings at a permanent ascent. AFTD extremal-donor reduction.

Let x end at its maximum and let the nonnegative word y end at height at least two. Let S be the positive ceiling deficits available from x and T the readings required by rises from the floor of y. Three times the number of matched readings is at most the number of ceiling descents of x plus twice the sum of the number of rises of y from height one and the number of unmet readings.
-/

namespace RecamanBridgeBudget

theorem reading_gaps (S T : Finset Nat)
    (spacing : ∀ x∈T, ∀ y∈T, x<y → x+3≤y)
    (fill : ∀ x∈S, x+3∈S → x+1∈S ∧ x+2∈S) :
    3*(S∩T).card ≤ S.card+2*((T.filter (fun x => x+3∉T)).card+(T \ S).card) := by
  classical
  let A:=S∩T
  let G:=A.filter (fun x => x+3∈A)
  let E:=T.filter (fun x => x+3∉T)
  let B:=(A \ G) \ E
  have gsub : G⊆A := Finset.filter_subset _ _
  have AtoT : A⊆T := Finset.inter_subset_right
  have AtoS : A⊆S := Finset.inter_subset_left
  have edge (x : Nat) (hx : x∈G) : x∈A ∧ x+3∈A := Finset.mem_filter.mp hx
  have bmap : B.card≤(T \ S).card := by
    apply Finset.card_le_card_of_injOn (fun x : Nat => x+3)
    · intro x hx
      obtain ⟨ar,ne⟩:=Finset.mem_sdiff.mp hx
      obtain ⟨xa,ng⟩:=Finset.mem_sdiff.mp ar
      have xt : x+3∈T := by
        by_contra missing
        exact ne (Finset.mem_filter.mpr ⟨AtoT xa,missing⟩)
      exact Finset.mem_sdiff.mpr ⟨xt,fun xs => ng (Finset.mem_filter.mpr ⟨xa,Finset.mem_inter.mpr ⟨xs,xt⟩⟩)⟩
    · intro a _ b _ eq;change a+3=b+3 at eq;omega
  have upper : A \ G ⊆ E ∪ B := by
    intro x hx
    by_cases he : x∈E
    · exact Finset.mem_union_left _ he
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,he⟩)
  have rest := (Finset.card_le_card upper).trans (Finset.card_union_le _ _)
  have partition := Finset.card_sdiff_add_card_eq_card gsub
  let one:=G.image (fun x => x+1)
  let two:=G.image (fun x => x+2)
  have sep {x y : Nat} (hx : x∈A) (hy : y∈A) : x=y ∨ x+3≤y ∨ y+3≤x := by
    rcases lt_trichotomy x y with h|h|h
    · exact Or.inr (Or.inl (spacing x (AtoT hx) y (AtoT hy) h))
    · exact Or.inl h
    · exact Or.inr (Or.inr (spacing y (AtoT hy) x (AtoT hx) h))
  have d1 : Disjoint A one := by
    apply Finset.disjoint_left.mpr
    intro y hy hit
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hit
    rcases sep (edge _ hx).1 hy with e|l|r <;> omega
  have d2 : Disjoint (A∪one) two := by
    apply Finset.disjoint_left.mpr
    intro y hy hit
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hit
    rcases Finset.mem_union.mp hy with ha|ho
    · rcases sep (edge _ hx).1 ha with e|l|r <;> omega
    · obtain ⟨z,hz,e⟩:=Finset.mem_image.mp ho
      rcases sep (edge _ hx).1 (edge _ hz).1 with h|l|r <;> omega
  have sub : (A∪one)∪two ⊆ S := by
    intro y hy
    rcases Finset.mem_union.mp hy with hw|ht
    · rcases Finset.mem_union.mp hw with ha|ho
      · exact AtoS ha
      · obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ho
        exact (fill x (AtoS (edge _ hx).1) (AtoS (edge _ hx).2)).1
    · obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ht
      exact (fill x (AtoS (edge _ hx).1) (AtoS (edge _ hx).2)).2
  have count:=Finset.card_le_card sub
  have o : one.card=G.card := Finset.card_image_of_injective _ (by intro a b e;change a+1=b+1 at e;omega)
  have t : two.card=G.card := Finset.card_image_of_injective _ (by intro a b e;change a+2=b+2 at e;omega)
  rw [Finset.card_union_of_disjoint d2,Finset.card_union_of_disjoint d1,o,t] at count
  change 3*A.card ≤ S.card+2*(E.card+(T \ S).card)
  omega
end RecamanBridgeBudget

namespace RecamanCeilingStock
open RecamanExcursionBand RecamanBandMomentsPhys
open Classical

def readings {N : Nat} (w : Walk N) (c : Nat) : Finset Nat :=
  ((Finset.range (c+1)).filter (fun t => w.h t=0)).image (fun t => (w.a t 0-w.a c 0).toNat)

theorem falls {N : Nat} (w : Walk N) {c : Nat} (bound : c ≤ N) (roof : ∀ i ≤ c, w.h i ≤ 0)
    {i j : Nat} (le : i ≤ j) (jc : j ≤ c) : w.a j 0 ≤ w.a i 0 := by
  induction j,le using Nat.le_induction with
  | base => rfl
  | succ z iz ih =>
    have zl : z < c := by omega
    have e:=w.areaStep z (by omega) 0
    have h:=roof z (by omega)
    have p:=ih (by omega)
    simp only [Nat.cast_zero,sub_zero] at e
    omega

theorem gap_shape {N : Nat} (w : Walk N) {p t : Nat} (far : p+1 < t) (tn : t ≤ N)
    (hp : w.h p=0) (ht : w.h t=0) (inside : ∀ z, p < z → z < t → w.h z < 0) :
    let B:=w.a p 0-w.a t 0
    B=1 ∨ B=4 ∨ B=7 ∨ B=9 ∨ B=10 ∨ 12 ≤ B := by
  obtain ⟨x,hx,time⟩:=Phys.excursionMoment w far tn hp ht inside
  obtain ⟨e,a⟩:=x
  have eq:=time 0
  have phys:=hx.2
  change 2*a+e ≤ e*e at phys
  change w.a p 0-w.a t 0=(((1+2*0)*1+(3+2*0)*e+2*a:Nat):Int) at eq
  push_cast at eq
  dsimp only
  by_cases hi : 4 ≤ e
  · right;right;right;right;right;omega
  · interval_cases e <;> norm_num at * <;> omega

theorem short_gap {N : Nat} (w : Walk N) {c p t : Nat} (bound : c ≤ N) (roof : ∀ i ≤ c, w.h i ≤ 0)
    (pt : p < t) (tc : t ≤ c) (hp : w.h p=0) (ht : w.h t=0)
    (small : w.a p 0-w.a t 0 ≤ 3) : ∃ z, p ≤ z ∧ z < t ∧ w.h z=0 ∧ w.a z 0=w.a t 0+1 := by
  let S:=(Finset.range t).filter (fun z => w.h z=0)
  have pm : p∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr pt,hp⟩
  let z:=S.max' ⟨p,pm⟩
  have zm : z∈S := Finset.max'_mem S _
  obtain ⟨zt0,zero⟩:=Finset.mem_filter.mp zm
  have zt:=Finset.mem_range.mp zt0
  have pz : p ≤ z := Finset.le_max' S p pm
  have interior (i : Nat) (zi : z < i) (it : i < t) : w.h i < 0 := by
    have upper:=roof i (by omega)
    by_contra! h
    have mem : i∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr it,by omega⟩
    exact zi.not_ge (Finset.le_max' S i mem)
  have far : z+1 < t := by
    by_contra! h
    have eq : z+1=t := by omega
    have d:=w.edge z (by omega)
    rw [eq,ht,zero] at d;omega
  have shape:=gap_shape w far (tc.trans bound) zero ht interior
  have drop:=falls w bound roof pz (by omega)
  exact ⟨z,pz,zt,zero,by dsimp at shape;omega⟩

theorem fill {N : Nat} (w : Walk N) {c : Nat} (bound : c ≤ N) (roof : ∀ i ≤ c, w.h i ≤ 0)
    (x : Nat) (low : x∈readings w c) (high : x+3∈readings w c) :
    x+1∈readings w c ∧ x+2∈readings w c := by
  obtain ⟨t,tm,tx⟩:=Finset.mem_image.mp low
  obtain ⟨p,pm,py⟩:=Finset.mem_image.mp high
  obtain ⟨tmem,ht⟩:=Finset.mem_filter.mp tm
  obtain ⟨pmem,hp⟩:=Finset.mem_filter.mp pm
  have tc : t ≤ c := by have := Finset.mem_range.mp tmem;omega
  have pc : p ≤ c := by have := Finset.mem_range.mp pmem;omega
  have dt:=falls w bound roof tc (le_refl c)
  have dp:=falls w bound roof pc (le_refl c)
  change (w.a t 0-w.a c 0).toNat=x at tx
  change (w.a p 0-w.a c 0).toNat=x+3 at py
  have pt : p < t := by by_contra! no;have := falls w bound roof no pc;omega
  obtain ⟨z,pz,zt,hz,zx⟩:=short_gap w bound roof pt tc hp ht (by omega)
  have pz' : p < z := lt_of_le_of_ne pz (by intro eq;subst z;omega)
  obtain ⟨v,pv,vz,hv,vx⟩:=short_gap w bound roof pz' (by omega) hp hz (by omega)
  constructor
  · exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hz⟩,
      show (w.a z 0-w.a c 0).toNat=x+1 by omega⟩
  · exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hv⟩,
      show (w.a v 0-w.a c 0).toNat=x+2 by omega⟩
end RecamanCeilingStock

namespace RecamanWordInterface
open RecamanProgram RecamanSharp

def stock (x : List Bool) : Finset Int :=
  ((x.tails.filter (fun z => (sig z).1=0)).map (fun z => -(sig z).2)).toFinset

def need (p : List Bool) : Int := 1+(sig p).2+p.length

def suffixNonnegative (x : List Bool) : Prop := ∀ z : List Bool, z <:+ x → 0 ≤ (sig z).1

theorem stock_iff (x : List Bool) (a : Int) :
    a∈stock x ↔ ∃ z : List Bool, z <:+ x ∧ (sig z).1=0 ∧ -(sig z).2=a := by
  simp [stock, List.mem_filter, List.mem_map, and_assoc]

theorem middle (z p : List Bool) :
    sig ((z++[true])++p) =
    ((sig z).1+1+(sig p).1,(sig z).2+(sig z).1+(sig p).2+(p.length:Int)*((sig z).1+1)) := by
  rw [append,append]
  simp [sig,recaman_word_displacement_area]

theorem query_cut (x p : List Bool) (before : suffixNonnegative x) (after : 0≤(sig p).1) :
    query ((x++[true])++p)=true ↔ query p=true ∨ (sig p).1=0 ∧ need p∈stock x := by
  constructor
  · intro yes
    obtain ⟨v,hv,hit⟩ := (query_true _).mp yes
    rcases decomp (p:=x++[true]) (x:=p) hv with pv|⟨u,ux,vu⟩
    · exact Or.inl ((query_true _).mpr ⟨v,pv,hit⟩)
    rcases decomp (p:=x) (x:=[true]) ux with single|⟨z,zx,uz⟩
    · have choices : u=[] ∨ u=[true] := by
        have a: u∈([true]:List Bool).tails := (List.mem_tails _ _).mpr single
        simpa [List.tails,or_comm] using a
      rcases choices with e|e
      · subst u
        have eq : v=p := by simpa using vu
        exact Or.inl ((query_true _).mpr ⟨p,List.suffix_refl _,eq ▸ hit⟩)
      · subst u
        have singletonHit : sig (([]++[true])++p)=(1,-1) := by simpa [vu] using hit
        rw [middle] at singletonHit
        have h:=congrArg Prod.fst singletonHit
        have a:=congrArg Prod.snd singletonHit
        change (0:Int)+1+(sig p).1=1 at h
        change 0+0+(sig p).2+(p.length:Int)*(0+1)= -1 at a
        right
        refine ⟨by omega,(stock_iff _ _).mpr ⟨[],by simp,rfl,?_⟩⟩
        change -(0:Int)=1+(sig p).2+p.length
        linarith
    · right
      rw [vu,uz,middle] at hit
      have h:=congrArg Prod.fst hit
      have a:=congrArg Prod.snd hit
      change (sig z).1+1+(sig p).1=1 at h
      change (sig z).2+(sig z).1+(sig p).2+(p.length:Int)*((sig z).1+1)= -1 at a
      have zpos:=before z zx
      have zd : (sig z).1=0 := by omega
      rw [zd] at a
      refine ⟨by omega,(stock_iff _ _).mpr ⟨z,zx,zd,?_⟩⟩
      unfold need;linarith
  · rintro (yes|⟨hp,member⟩)
    · obtain ⟨v,⟨u,uv⟩,hit⟩:=(query_true _).mp yes
      exact (query_true _).mpr ⟨v,⟨(x++[true])++u,by simp only [List.append_assoc,uv]⟩,hit⟩
    · obtain ⟨z,⟨front,eq⟩,zh,za⟩:=(stock_iff _ _).mp member
      refine (query_true _).mpr ⟨(z++[true])++p,⟨front,by simp only [←List.append_assoc,eq]⟩,?_⟩
      rw [middle,zh,hp]
      unfold need at za
      apply Prod.ext <;> simp only <;> linarith

theorem nonnegative_suffix (x : List Bool)
    (roof : ∀ i, path x i ≤ path x (Fin.last x.length)) : suffixNonnegative x := by
  rintro z ⟨p,eq⟩
  subst x
  let i : Fin ((p++z).length+1):=⟨p.length,by simp⟩
  have h:=roof i
  change (sig ((p++z).take p.length)).1 ≤ (sig ((p++z).take (p++z).length)).1 at h
  rw [List.take_left,List.take_length,append] at h
  dsimp only at h
  omega

def importedFlag (S : Finset Int) (p : List Bool) : Bool :=
  decide ((sig p).1=0 ∧ need p∈S)

def scoreWith (S : Finset Int) (y : List Bool) : Nat :=
  ∑ i ∈ Finset.range y.length,
    if y[i]?.getD false && (query (y.take i) || importedFlag S (y.take i)) then 1 else 0

theorem score_cut (x y : List Bool) (before : suffixNonnegative x)
    (after : ∀ i<y.length, 0≤(sig (y.take i)).1) :
    score (x++[true]) y=scoreWith (stock x) y := by
  unfold score scoreWith
  apply Finset.sum_congr rfl
  intro i hi
  have eq : query ((x++[true])++y.take i)=
      (query (y.take i) || importedFlag (stock x) (y.take i)) := by
    apply Bool.eq_iff_iff.mpr
    rw [query_cut _ _ before (after _ (Finset.mem_range.mp hi))]
    simp [importedFlag]
  rw [eq]
end RecamanWordInterface

namespace RecamanWordInterface
open RecamanProgram RecamanSharp
def wordWalk (x : List Bool) : RecamanExcursionBand.Walk x.length where
  h := fun i => (sig (x.take i)).1-(sig x).1
  a := fun i r => (sig (x.take i)).2-(i:Int)*((sig x).1+r)
  good := fun _ => false
  edge := by
    intro i hi
    have d:=congrArg Prod.fst (step_values x ⟨i,hi⟩)
    change (sig (x.take (i+1))).1=(sig (x.take i)).1+(if x[i] then 1 else -1) at d
    cases b : x[i] <;> simp only [b,Bool.false_eq_true,↓reduceIte] at d <;> omega
  areaStep := by
    intro i hi r
    have d:=congrArg Prod.snd (step_values x ⟨i,hi⟩)
    change (sig (x.take (i+1))).2=(sig (x.take i)).2+(sig (x.take i)).1 at d
    rw [d];push_cast;ring
  witness := by simp

theorem roofAt {x : List Bool} (high : ∀ i, path x i ≤ path x (Fin.last x.length)) (i : Nat) (hi : i≤x.length) :
    (wordWalk x).h i≤0 := by
  have h:=high ⟨i,by omega⟩
  change (sig (x.take i)).1 ≤ (sig (x.take x.length)).1 at h
  change (sig (x.take i)).1-(sig x).1≤0
  rw [List.take_length] at h;omega

theorem area_tail (p z : List Bool) (zh : (sig z).1=0) :
    (wordWalk (p++z)).a p.length 0-(wordWalk (p++z)).a (p++z).length 0= -(sig z).2 := by
  change (sig ((p++z).take p.length)).2-_ - ((sig ((p++z).take (p++z).length)).2-_) = _
  rw [List.take_left,List.take_length]
  simp only [append,List.length_append,zh,Nat.cast_add,Nat.cast_zero,add_zero]
  ring

theorem reading_iff (x : List Bool) (roof : ∀ i, path x i ≤ path x (Fin.last x.length)) (a : Nat) :
    (a:Int)∈stock x ↔ a∈RecamanCeilingStock.readings (wordWalk x) x.length := by
  constructor
  · intro ha
    obtain ⟨z,⟨p,eq⟩,zh,za⟩:=(stock_iff _ _).mp ha
    subst x
    refine Finset.mem_image.mpr ⟨p.length,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simp),?_⟩,?_⟩
    · change (sig ((p++z).take p.length)).1-(sig (p++z)).1=0
      simp [append,zh]
    · rw [area_tail _ _ zh,za];simp
  · intro ha
    obtain ⟨i,mem,eq⟩:=Finset.mem_image.mp ha
    obtain ⟨hl,hi⟩:=Finset.mem_filter.mp mem
    have il:=Finset.mem_range.mp hl
    let p:=x.take i
    let z:=x.drop i
    have full : p++z=x := List.take_append_drop _ _
    have lp : p.length=i := by change (x.take i).length=i;rw [List.length_take,Nat.min_eq_left (show i≤x.length by omega)]
    have zh : (sig z).1=0 := by
      have e:=congrArg Prod.fst (append p z)
      rw [full] at e
      change (sig (x.take i)).1-(sig x).1=0 at hi
      change (sig x).1=(sig (x.take i)).1+(sig z).1 at e
      omega
    have pos:=RecamanCeilingStock.falls (wordWalk x) (le_refl x.length) (roofAt roof) (show i≤x.length by omega) (le_refl _)
    have dif:=area_tail p z zh
    rw [full,lp] at dif
    change ((wordWalk x).a i 0-(wordWalk x).a x.length 0).toNat=a at eq
    exact (stock_iff _ _).mpr ⟨z,⟨p,full⟩,zh,by omega⟩

theorem stock_fill (x : List Bool) (roof : ∀ i, path x i ≤ path x (Fin.last x.length)) (a : Nat)
    (lo : (a:Int)∈stock x) (hi : ((a+3:Nat):Int)∈stock x) :
    ((a+1:Nat):Int)∈stock x ∧ ((a+2:Nat):Int)∈stock x := by
  have f:=RecamanCeilingStock.fill (wordWalk x) (le_refl x.length) (roofAt roof) a
    ((reading_iff _ roof _).mp lo) ((reading_iff _ roof _).mp hi)
  exact ⟨(reading_iff _ roof _).mpr f.1,(reading_iff _ roof _).mpr f.2⟩

noncomputable def roofDown (x : List Bool) : Finset (Fin x.length) :=
  (finite_walk_down_steps (path x)).filter (fun t => path x t.castSucc=path x (Fin.last x.length))

theorem positive_card (x : List Bool) (roof : ∀ i, path x i ≤ path x (Fin.last x.length)) :
    ((stock x).filter (0<·)).card ≤ (roofDown x).card := by
  classical
  let f (t : Fin x.length) : Int := -(sig (x.drop t.val)).2
  have sub : (stock x).filter (0<·) ⊆ (roofDown x).image f := by
    intro a ha
    obtain ⟨am,pos⟩:=Finset.mem_filter.mp ha
    obtain ⟨z,⟨p,eq⟩,zh,za⟩:=(stock_iff _ _).mp am
    have zl : 0<z.length := by
      by_contra! e
      have e0:=List.length_eq_zero_iff.mp (show z.length=0 by omega)
      subst z
      change -(0:Int)=a at za
      omega
    have il : p.length<x.length := by rw [←eq,List.length_append];omega
    let t : Fin x.length:=⟨p.length,il⟩
    have ht : path x t.castSucc=path x (Fin.last x.length) := by
      change (sig (x.take p.length)).1=(sig (x.take x.length)).1
      rw [List.take_length,←eq,List.take_left,append,zh,add_zero]
    have ds : path x t.succ=path x t.castSucc-1 := by
      have hi:=roof t.succ
      have step:=congrArg Prod.fst (step_values x t)
      change path x t.succ=path x t.castSucc+(if x[t.val] then 1 else -1) at step
      rw [←ht] at hi
      cases b : x[t.val] <;> simp only [b,Bool.false_eq_true,↓reduceIte] at step <;> omega
    have mem : t∈roofDown x := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ds⟩,ht⟩
    refine Finset.mem_image.mpr ⟨t,mem,?_⟩
    change -(sig (x.drop p.length)).2=a
    rw [←eq,List.drop_left,za]
  exact (Finset.card_le_card sub).trans Finset.card_image_le
end RecamanWordInterface

namespace RecamanWordInterface
open RecamanProgram RecamanSharp
def atHeight (y : List Bool) (i : Nat) := (sig (y.take i)).1
def readAt (y : List Bool) (i : Nat) : Int := 1+(sig (y.take i)).2+i
def departures (y : List Bool) (b : Bool) (h : Int) : Finset Nat :=
  (Finset.range y.length).filter (fun i => y[i]?.getD false=b ∧ atHeight y i=h)
def demands (y : List Bool) := (departures y true 0).image (fun i => (readAt y i).toNat)
def positiveStock (x : List Bool) := ((stock x).filter (0<·)).image Int.toNat

theorem stockNat (x : List Bool) (a : Nat) : a∈positiveStock x ↔ 0<a ∧ (a:Int)∈stock x := by
  constructor
  · intro h
    obtain ⟨v,vh,va⟩:=Finset.mem_image.mp h
    obtain ⟨mem,pos⟩:=Finset.mem_filter.mp vh
    have e : (a:Int)=v := by omega
    exact ⟨by omega,e ▸ mem⟩
  · rintro ⟨pos,mem⟩
    exact Finset.mem_image.mpr ⟨(a:Int),Finset.mem_filter.mpr ⟨mem,by omega⟩,by simp⟩

theorem positive_fill (x : List Bool) (roof : ∀ i, path x i ≤ path x (Fin.last x.length)) :
    ∀ a∈positiveStock x, a+3∈positiveStock x → a+1∈positiveStock x ∧ a+2∈positiveStock x := by
  intro a ha ht
  obtain ⟨pos,mem⟩:=(stockNat _ _).mp ha
  have z:=stock_fill x roof a mem ((stockNat _ _).mp ht).2
  exact ⟨(stockNat _ _).mpr ⟨by omega,z.1⟩,(stockNat _ _).mpr ⟨by omega,z.2⟩⟩

theorem nextH (y : List Bool) (i : Nat) (iy : i<y.length) :
    atHeight y (i+1)=atHeight y i+(if y[i]?.getD false then 1 else -1) := by
  have h:=congrArg Prod.fst (step_values y ⟨i,iy⟩)
  simpa [atHeight,List.getElem?_eq_getElem iy] using h

theorem nextR (y : List Bool) (i : Nat) (iy : i<y.length) :
    readAt y (i+1)=readAt y i+1+atHeight y i := by
  have h:=congrArg Prod.snd (step_values y ⟨i,iy⟩)
  change (sig (y.take (i+1))).2=(sig (y.take i)).2+(sig (y.take i)).1 at h
  unfold readAt atHeight
  rw [h];push_cast;ring

theorem gainR (y : List Bool) (pos : ∀ i≤y.length, 0≤atHeight y i) (i j : Nat)
    (ij : i≤j) (jy : j≤y.length) : readAt y i+(j:Int)-i≤readAt y j := by
  induction j,ij using Nat.le_induction with
  | base => omega
  | succ s h ih =>
    rw [nextR _ _ (by omega)]
    have := pos s (by omega)
    have := ih (by omega)
    omega

theorem read_pos (y : List Bool) (pos : ∀ i≤y.length, 0≤atHeight y i) (i : Nat) (iy : i≤y.length) : 0<readAt y i := by
  have a:=gainR y pos 0 i (Nat.zero_le _) iy
  have e : readAt y 0=1 := rfl
  omega

theorem floor_pair (y : List Bool) {i : Nat} (mem : i∈departures y true 0) :
    i<y.length ∧ atHeight y i=0 ∧ atHeight y (i+1)=1 := by
  obtain ⟨inrng,b,h⟩:=Finset.mem_filter.mp mem
  have iy:=Finset.mem_range.mp inrng
  refine ⟨iy,h,?_⟩
  rw [nextH _ _ iy,b,h];decide

theorem spaced (y : List Bool) (pos : ∀ i≤y.length, 0≤atHeight y i) :
    ∀ a∈demands y, ∀ b∈demands y, a<b → a+3≤b := by
  rintro a am b bm ab
  obtain ⟨i,im,rfl⟩:=Finset.mem_image.mp am
  obtain ⟨j,jm,rfl⟩:=Finset.mem_image.mp bm
  obtain ⟨il,iz,ip⟩:=floor_pair y im
  obtain ⟨jl,jz,_⟩:=floor_pair y jm
  have ri:=read_pos y pos i il.le
  have rj:=read_pos y pos j jl.le
  have ij : i<j := by
    by_contra! h
    have := gainR y pos j i h il.le
    omega
  have far : i+2≤j := by
    by_contra! h
    have eq : i+1=j := by omega
    rw [eq,jz] at ip;contradiction
  have p:=nextR y i il
  have q:=nextR y (i+1) (by omega)
  change readAt y (i+2)=readAt y (i+1)+1+atHeight y (i+1) at q
  change (readAt y i).toNat+3≤(readAt y j).toNat
  have z:=gainR y pos (i+2) j far jl.le
  omega

theorem read_injective (y : List Bool) (pos : ∀ i≤y.length, 0≤atHeight y i)
    {i j : Nat} (iy : i≤y.length) (jy : j≤y.length)
    (eq : (readAt y i).toNat=(readAt y j).toNat) : i=j := by
  have a:=read_pos y pos i iy
  have b:=read_pos y pos j jy
  rcases le_total i j with le|le
  · have := gainR y pos i j le jy;omega
  · have := gainR y pos j i le iy;omega

theorem demand_card (y : List Bool) (pos : ∀ i≤y.length, 0≤atHeight y i) :
    (demands y).card=(departures y true 0).card := by
  apply Finset.card_image_of_injOn
  intro i hi j hj eq
  exact read_injective y pos (floor_pair _ hi).1.le (floor_pair _ hj).1.le eq

end RecamanWordInterface

namespace RecamanWordInterface
open RecamanProgram RecamanSharp

theorem ends (y : List Bool) (pos : ∀ i≤y.length, 0≤atHeight y i)
    (finish : 2≤atHeight y y.length) :
    ((demands y).filter (fun a => a+3∉demands y)).card ≤ (departures y true 1).card := by
  classical
  let T:=demands y
  let Z:=T.filter (fun a => a+3∉T)
  have get (a : Nat) (ha : a∈Z) : ∃ i, i∈departures y true 0 ∧ (readAt y i).toNat=a := by
    obtain ⟨mem,_⟩:=Finset.mem_filter.mp ha
    exact Finset.mem_image.mp mem
  choose f fm fr using get
  let g (a : Nat) := if h : a∈Z then f a h+1 else 0
  change Z.card≤_
  apply Finset.card_le_card_of_injOn g
  · intro a ha
    change a∈Z at ha
    let i:=f a ha
    have im : i∈departures y true 0 := fm a ha
    have read : (readAt y i).toNat=a := fr a ha
    obtain ⟨il,iz,ip⟩:=floor_pair y im
    have t : i+1<y.length := by
      by_contra! bad
      have eq : i+1=y.length := by omega
      rw [eq] at ip;omega
    have up : y[i+1]?.getD false=true := by
      by_contra! no
      have h:=nextH y (i+1) t
      simp [no,ip] at h
      have nextzero : atHeight y (i+2)=0 := by omega
      have t2 : i+2<y.length := by
        by_contra! bad
        have eq : i+2=y.length := by omega
        rw [eq] at nextzero;omega
      have nextup : y[i+2]?.getD false=true := by
        by_contra nd
        have n:=nextH y (i+2) t2
        rw [nextzero,if_neg nd] at n
        change atHeight y (i+3)= -1 at n
        have p:=pos (i+3) (by omega)
        omega
      have newfloor : i+2∈departures y true 0 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr t2,nextup,nextzero⟩
      have contradiction':= (Finset.mem_filter.mp ha).2
      apply contradiction'
      refine Finset.mem_image.mpr ⟨i+2,newfloor,?_⟩
      have step:=nextR y i il
      have stept:=nextR y (i+1) t
      change readAt y (i+2)=readAt y (i+1)+1+atHeight y (i+1) at stept
      have positive:=read_pos y pos i il.le
      omega
    simp only [g,dif_pos ha]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr t,up,ip⟩
  · intro a ha b hb eq
    change a∈Z at ha
    change b∈Z at hb
    simp only [g,dif_pos ha,dif_pos hb] at eq
    have same : f a ha=f b hb := by omega
    have ia:=fr a ha
    have ib:=fr b hb
    rw [same] at ia
    omega

theorem floor_gap_bound (x y : List Bool) (roof : ∀ i, path x i ≤ path x (Fin.last x.length))
    (pos : ∀ i≤y.length, 0≤atHeight y i) (finish : 2≤atHeight y y.length) :
    let S:=positiveStock x
    let T:=demands y
    3*(S∩T).card ≤ (roofDown x).card + 2*((departures y true 1).card+(T \ S).card) := by
  dsimp only
  have gap:=RecamanBridgeBudget.reading_gaps (positiveStock x) (demands y) (spaced y pos) (positive_fill x roof)
  have c : (positiveStock x).card ≤ (roofDown x).card := Finset.card_image_le.trans (positive_card x roof)
  have e:=ends y pos finish
  omega
end RecamanWordInterface

theorem recaman_permanent_ascent_floor_reading_spacing (x y : List Bool) (roof : ∀ i, RecamanSharp.path x i ≤ RecamanSharp.path x (Fin.last x.length))
    (pos : ∀ i≤y.length, 0≤RecamanWordInterface.atHeight y i) (finish : 2≤RecamanWordInterface.atHeight y y.length) :
    let S:=RecamanWordInterface.positiveStock x
    let T:=RecamanWordInterface.demands y
    3*(S∩T).card ≤ (RecamanWordInterface.roofDown x).card +
      2*((RecamanWordInterface.departures y true 1).card+(T \ S).card) := by
  exact RecamanWordInterface.floor_gap_bound x y roof pos finish
