import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsThreeTightQuota
import AFTD.Kb.GameTheoryEconomics.MmsThreeQuotaRigidity
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsPackFamily
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsMono
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsAppend
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsPerm
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsSplit

/-!
# mms_tight_three_two_one_one

Topic: fair_division   Node: bdb929df319f

Provenance: helper lemma. OP-4106, IN-2838, session 1 of subadditive_half_mms_five. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. See state/campaigns/subadditive_half_mms_five/further.md, first section. Experiments 80599, 80762.

Five rows have five internally disjoint cut classes each covering the same finite ground set. Each row rejects the empty set, accepts at least one side of every split of any of its classes and cannot have two disjoint wins inside one class. If mutually disjoint wins exist with counts 5,2,1 or 3,2,1,1 on distinct rows, then there are disjoint wins for all five rows or disjoint wins with counts 3,3,1 on distinct rows.
-/

namespace MmsNext
open Finset MmsDouble
open scoped Classical
noncomputable section
abbrev I := Fin 5
variable {α : Type} [DecidableEq α] {W : I → Finset α → Prop}
    {C : I → I → Finset α} {a b c d e : I} {S T G U V Z : Finset α}

def P (W : I → Finset α → Prop) (S : Finset α) (l : List I) :=
  mms_pack_slots W ∅ S (l.map fun t => (t,false))

variable {l r : List I}

theorem P.up (s : P W S l) (h : S ⊆ G) : P W G l :=
  mms_pack_slots_mono s h (Subset.refl _)

theorem P.join (s : P W S l) (t : P W T r) (h : Disjoint S T) : P W (S ∪ T) (l ++ r) := by
  unfold P
  rw [List.map_append]
  exact mms_pack_slots_append s t h

theorem P.shuffle (s : P W S l) (h : l.Perm r) : P W S r :=
  mms_pack_slots_perm (h.map _) s

theorem P.pieces (p : P W G (l ++ r)) :
    ∃ S T, S ∪ T ⊆ G ∧ Disjoint S T ∧ P W S l ∧ P W T r := by
  unfold P at p
  rw [List.map_append] at p
  obtain ⟨X,Y,x,y,d,g,h,_⟩ := mms_pack_slots_split p
  exact ⟨X,Y,union_subset x y,d,g,h⟩

theorem one (v : W a S) : P W S [a] := ⟨S,Subset.rfl,v,by simp,trivial⟩

theorem reps {n : ℕ} : P W G (List.replicate n a) ↔ Pack W n a G := by
  unfold P
  rw [List.map_replicate,mms_pack_family]
  constructor
  · rintro ⟨f,w,h⟩
    exact ⟨f,fun i => (w i).2,fun i => (w i).1,h⟩
  rintro ⟨f,w,s,h⟩
  exact ⟨f,fun i => ⟨s i,w i⟩,h⟩

def Five (W : I → Finset α → Prop) (G : Finset α) :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ P W G [a,a,a,a,a,b,b,c]

def Four (W : I → Finset α → Prop) (G : Finset α) :=
  ∃ i j k l, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
    P W G [i,i,i,j,j,k,l]

def Least (W : I → Finset α → Prop) (G : Finset α) :=
  ∀ H ⊆ G, Five W H → G ⊆ H

variable [Fintype α]

structure Bad (W : I → Finset α → Prop) (C : I → I → Finset α) : Prop where
  cut : mms_cut_blocks W C
  ne : ∀ i, ¬ W i ∅
  cov : ∀ i x, ∃ j, x ∈ C i j
  simple : ∀ i j X Y, X ⊆ C i j → Y ⊆ C i j → W i X → W i Y → Disjoint X Y → False
  miss : ¬ P W univ [0,1,2,3,4]
  miss331 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ¬ P W univ [i,i,i,j,j,j,k]

theorem missing (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ∃ e, [a,b,c,d,e].Perm ([0,1,2,3,4] : List I) ∧ a ≠ e ∧ b ≠ e ∧ c ≠ e ∧ d ≠ e := by
  let f := ({a,b,c,d} : Finset I)
  have lt : f.card < (univ : Finset I).card := by
    have bound : f.card ≤ 4 :=
      (card_insert_le ..).trans (Nat.succ_le_succ
        ((card_insert_le ..).trans (Nat.succ_le_succ
          ((card_insert_le ..).trans (Nat.succ_le_succ (card_singleton _).le)))))
    rw [card_univ,Fintype.card_fin]
    omega
  obtain ⟨e,_,he⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  simp [f] at he
  obtain ⟨ea,eb,ec,ed⟩ := he
  refine ⟨e,?_,Ne.symm ea,Ne.symm eb,Ne.symm ec,Ne.symm ed⟩
  let p : I → I := ![a,b,c,d,e]
  have inj : Function.Injective p := by
    intro u v eq
    fin_cases u <;> fin_cases v <;> simp [p] at eq ⊢ <;> grind
  exact Equiv.Perm.ofFn_comp_perm (Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj)) id

theorem Bad.fill (h : Bad W C) (p : P W S [a,b,c,d])
    (ep : [a,b,c,d,e].Perm [0,1,2,3,4]) (t) : W e (C e t ∩ S) := by
  rcases (h.cut e).2 t S with w|w
  · exact w
  exact (h.miss (((p.join (one w) disjoint_sdiff).shuffle ep).up (subset_univ _))).elim

theorem Bad.lift (h : Bad W C) (s : Four W G) : Five W G := by
  obtain ⟨i,j,k,l,ij,ik,il,jk,jl,kl,p⟩ := s
  obtain ⟨u,ep,iu,ju,_⟩ := missing ij ik il jk jl kl
  have perm : ([0,0,0,1,1,2,3] : List I).Perm [0,1,2,3,0,0,1] := by decide
  have pp : P W G ([i,j,k,l] ++ [i,i,j]) := p.shuffle (perm.map ![i,j,k,l,l])
  obtain ⟨X,Y,sub,off,x,y⟩ := pp.pieces
  have fresh : P W X (List.replicate 5 u) := reps.mpr
    ⟨fun t => C u t ∩ X,h.fill x ep,fun _ => inter_subset_right,
      fun _ _ g => Disjoint.mono inter_subset_left inter_subset_left ((h.cut u).1 g)⟩
  exact ⟨u,i,j,iu.symm,ju.symm,ij,(fresh.join y off).up sub⟩

theorem pairwiseOrder (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e) :
    [a,b,c,d,e].Perm ([0,1,2,3,4] : List I) := by
  let p : I → I := ![a,b,c,d,e]
  have inj : Function.Injective p := by
    intro u v eq
    fin_cases u <;> fin_cases v <;> simp [p] at eq ⊢ <;> grind
  exact Equiv.Perm.ofFn_comp_perm (Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj)) id

structure FiveState (W : I → Finset α → Prop) (G : Finset α) (a b c : I)
    (f : I → Finset α) (U V Z : Finset α) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  sub : univ.biUnion f ∪ (U ∪ V ∪ Z) ⊆ G
  win : ∀ i, W a (f i)
  dd : Pairwise fun i j => Disjoint (f i) (f j)
  u : W b U
  v : W b V
  z : W c Z
  off : Disjoint (univ.biUnion f) (U ∪ V ∪ Z)
  uv : Disjoint U V
  uz : Disjoint U Z
  vz : Disjoint V Z

variable {f : I → Finset α}

omit [Fintype α] in
theorem FiveState.swap (s : FiveState W G a b c f U V Z) : FiveState W G a b c f V U Z := by
  refine ⟨s.ab,s.ac,s.bc,?_,s.win,s.dd,s.v,s.u,s.z,?_,s.uv.symm,s.vz,s.uz⟩
  · rw [union_comm V U]; exact s.sub
  rw [union_comm V U]; exact s.off

theorem Bad.three (h : Bad W C) (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (p : P W S [a,a,a,b]) :
    ∃ L : Finset I, L.card = 3 ∧ (∀ t ∈ L, W d (C d t ∩ S)) ∧
      P W (L.biUnion (C d) ∩ S) [d,d,d] := by
  let F := univ.filter fun t => W d (C d t ∩ S)
  have ok : 3 ≤ F.card := by
    by_contra! low
    have size : 3 ≤ (univ \ F).card := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]; omega
    let g := fun t => C d t \ S
    have u : P W ((univ \ F).biUnion g) (List.replicate 3 d) := by
      apply reps.mpr
      apply pick g size (fun _ _ q => Disjoint.mono sdiff_subset sdiff_subset ((h.cut d).1 q))
      · exact fun t q => ((h.cut d).2 t S).resolve_left fun r =>
          (mem_sdiff.mp q).2 (mem_filter.mpr ⟨mem_univ _,r⟩)
      exact fun _ q => subset_biUnion_of_mem _ q
    have off : Disjoint S ((univ \ F).biUnion g) :=
      (disjoint_biUnion_right _ _ _).mpr fun _ _ => disjoint_sdiff
    exact h.miss331 d a b ad.symm bd.symm ab ((u.join p off.symm).up (subset_univ _))
  obtain ⟨L,l,c⟩ := exists_subset_card_eq ok
  refine ⟨L,c,fun t q => (mem_filter.mp (l q)).2,?_⟩
  apply (reps (a := d) (n := 3)).mpr
  apply pick (fun t => C d t ∩ S) c.ge
    (fun _ _ q => Disjoint.mono inter_subset_left inter_subset_left ((h.cut d).1 q))
    (fun _ q => (mem_filter.mp (l q)).2)
  exact fun _ q => inter_subset_inter (subset_biUnion_of_mem _ q) (Subset.refl _)

theorem charge (h : Bad W C) (mn : MmsNext.Least W G)
    (s : FiveState W G a b c f U V Z) (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d)
    (J : Finset I) (cnt : J.card = 3) :
    let K := J.biUnion f ∪ U
    (touch (C d) K).card ≤ 3 ∧ (∀ t ∈ touch (C d) K, W d (C d t ∩ K)) ∧
    P W G [d,d,d,a,a,b,c] := by
  let K := J.biUnion f ∪ U
  let Y := (univ \ J).biUnion f
  let R := Y ∪ (V ∪ Z)
  have k : J.biUnion f ⊆ univ.biUnion f := biUnion_subset_biUnion_of_subset_left f (subset_univ _)
  have y : Y ⊆ univ.biUnion f := biUnion_subset_biUnion_of_subset_left f (subset_univ _)
  have ky : Disjoint (J.biUnion f) Y := by
    refine (disjoint_biUnion_left _ _ _).mpr fun t ht => (disjoint_biUnion_right _ _ _).mpr fun v hv => ?_
    exact s.dd fun g => (mem_sdiff.mp hv).2 (g ▸ ht)
  have sz : 2 ≤ (univ \ J).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,cnt]
  have p : P W (J.biUnion f) (List.replicate 3 a) := reps.mpr (subfamily s.win s.dd cnt.ge)
  have q : P W Y (List.replicate 2 a) := reps.mpr (subfamily s.win s.dd sz)
  have g : K ∪ R ⊆ G := by
    rw [show K ∪ R = J.biUnion f ∪ Y ∪ (U ∪ V ∪ Z) by unfold K R; ac_rfl]
    exact (union_subset_union (union_subset k y) (Subset.refl _)).trans s.sub
  have fg := s.off
  rw [union_assoc] at fg
  obtain ⟨fu,fv⟩ := disjoint_union_right.mp fg
  have off : Disjoint K R := disjoint_union_left.mpr ⟨disjoint_union_right.mpr
    ⟨ky,fv.mono_left k⟩,disjoint_union_right.mpr ⟨fu.symm.mono_right y,disjoint_union_right.mpr ⟨s.uv,s.uz⟩⟩⟩
  have rem : P W R [a,a,b,c] := q.join ((one s.v).join (one s.z) s.vz) (fv.mono_left y)
  obtain ⟨L,num,v,w⟩ := h.three s.ab ad bd (p.join (one s.u) (fu.mono_left k))
  let N := L.biUnion (C d) ∩ K ∪ R
  have sub : N ⊆ G := (union_subset_union inter_subset_right (Subset.refl _)).trans g
  have nxt : P W N [d,d,d,a,a,b,c] := w.join rem (off.mono_left inter_subset_right)
  have back := mn N sub (h.lift ⟨d,a,b,c,ad.symm,bd.symm,cd.symm,s.ab,s.ac,s.bc,nxt⟩)
  have keep : K ⊆ L.biUnion (C d) := by
    intro x hx
    exact (mem_inter.mp ((mem_union.mp (back (g (mem_union_left _ hx)))).resolve_right
      (disjoint_left.mp off hx))).1
  have t := thin (h.cut d).1 keep
  exact ⟨(card_le_card t).trans num.le,fun x m => v x (t m),nxt.up sub⟩

def firstThree : Finset I := {0,1,2}
theorem numFirst : firstThree.card = 3 := by decide

theorem Bad.some (h : Bad W C) (w : W b U) : U.Nonempty :=
  nonempty_iff_ne_empty.mpr fun r => h.ne b (r ▸ w)

theorem sparse (h : Bad W C) (mn : MmsNext.Least W G)
    (s : FiveState W G a b c f U V Z) (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d) :
    (touch (C d) (univ.biUnion f ∪ U)).card ≤ 3 := by
  obtain ⟨z,zU⟩ := h.some s.u
  obtain ⟨t,tz⟩ := h.cov d z
  let g (i : I) := f i ∪ U
  have eq (J : Finset I) (j : J.Nonempty) : J.biUnion g = J.biUnion f ∪ U := by
    ext x
    simp only [mem_biUnion,g,mem_union]
    obtain ⟨i,v⟩ := j
    constructor
    · rintro ⟨r,rj,u|u⟩
      · exact .inl ⟨r,rj,u⟩
      exact .inr u
    rintro (⟨r,rj,x⟩|u)
    · exact ⟨r,rj,Or.inl x⟩
    exact ⟨i,v,Or.inr u⟩
  rw [← eq univ univ_nonempty]
  by_contra! many
  have low (J : Finset I) (n : J.card = 3) :
      (touch (C d) (J.biUnion g)).card ≤ 3 := by
    rw [eq J (card_pos.mp (by omega))]
    exact (charge h mn s ad bd cd J n).1
  have thin := sparseOne (k := 3) (C d) g many (by decide) (by decide) low
  have sub : touch (C d) (univ.biUnion g) ⊆ {t} := by
    intro i hi
    obtain ⟨x,xi,xg⟩ := not_disjoint_iff.mp (touched.mp hi)
    obtain ⟨j,_,xj⟩ := mem_biUnion.mp xg
    have ht : t ∈ touch (C d) (g j) :=
      touched.mpr (not_disjoint_iff.mpr ⟨z,tz,mem_union_right _ zU⟩)
    have hit : i ∈ touch (C d) (g j) := touched.mpr (not_disjoint_iff.mpr ⟨x,xi,xj⟩)
    exact mem_singleton.mpr (card_le_one.mp (thin j) i hit t ht)
  have v := card_le_card sub
  rw [card_singleton] at v
  omega

theorem stocked (h : Bad W C) (mn : MmsNext.Least W G)
    (s : FiveState W G a b c f U V Z) (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d)
    (ae : a ≠ e) (be : b ≠ e) (ce : c ≠ e) (de : d ≠ e) :
    ∀ t, ∃ H, H ⊆ G ∧ H ⊆ C d t ∧ W d H := by
  have play := (charge h mn s ae be ce firstThree numFirst).2.2
  have perm : ([0,0,0,1,1,2,3] : List I).Perm [0,1,2,3,0,0,1] := by decide
  have pp : P W G ([e,a,b,c] ++ [e,e,a]) := play.shuffle (perm.map ![e,a,b,c,c])
  obtain ⟨X,Y,sub,off,x,y⟩ := pp.pieces
  have w := h.fill x (pairwiseOrder ae.symm be.symm ce.symm de.symm s.ab s.ac ad s.bc bd cd)
  exact fun t => ⟨_,inter_subset_right.trans (subset_union_left.trans sub),inter_subset_left,w t⟩

theorem separate (h : Bad W C) (mn : MmsNext.Least W G)
    (s : FiveState W G a b c f U V Z) (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d)
    (full : ∀ t, ∃ H, H ⊆ G ∧ H ⊆ C d t ∧ W d H)
    (t : I) (ht : ¬ Disjoint (C d t) (univ.biUnion f ∪ U)) :
    Disjoint (C d t) (V ∪ Z) := by
  let X := univ.biUnion f ∪ U
  let L := univ \ touch (C d) X
  have size : 2 ≤ L.card := by
    have l : (touch (C d) X).card ≤ 3 := sparse h mn s ad bd cd
    unfold L
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  choose g sub lab win using full
  let M := L.biUnion g
  have gM : M ⊆ G := biUnion_subset.mpr fun i _ => sub i
  have off : Disjoint M X := by
    refine (disjoint_biUnion_left _ _ _).mpr fun i hi => Disjoint.mono_left (lab i) ?_
    exact not_not.mp (mt touched.mpr (mem_sdiff.mp hi).2)
  have free : Disjoint (C d t) M := (disjoint_biUnion_right _ _ _).mpr fun i hi =>
    Disjoint.mono_right (lab i) ((h.cut d).1 (fun eq => (mem_sdiff.mp hi).2
      (eq ▸ touched.mpr ht)))
  have p : P W M (List.replicate 2 d) := reps.mpr
    (pick g size (fun i j ij => Disjoint.mono (lab i) (lab j) ((h.cut d).1 ij))
      (fun i _ => win i) (fun _ q => subset_biUnion_of_mem _ q))
  have r : P W (univ.biUnion f) (List.replicate 5 a) := reps.mpr
    (subfamily s.win s.dd (by simp [I]))
  have dis := s.off
  rw [union_assoc] at dis
  obtain ⟨du,dy⟩ := disjoint_union_right.mp dis
  have gx := s.sub
  rw [union_assoc U V Z] at gx
  rw [← union_assoc] at gx
  obtain ⟨du',mu⟩ := disjoint_union_right.mp off
  have le : (univ.biUnion f ∪ M) ∪ U ⊆ G :=
    union_subset (union_subset (subset_union_left.trans (subset_union_left.trans gx)) gM)
      (subset_union_right.trans (subset_union_left.trans gx))
  have back := mn _ le ⟨a,d,b,ad,s.ab,bd.symm,
    (r.join p du'.symm).join (one s.u) (disjoint_union_left.mpr ⟨du,mu⟩)⟩
  have vx : Disjoint (V ∪ Z) X := disjoint_union_right.mpr
    ⟨dy.symm,disjoint_union_left.mpr ⟨s.uv.symm,s.uz.symm⟩⟩
  refine free.mono_right ?_
  intro x hx
  have q := back (gx (mem_union_right _ hx))
  have nn := disjoint_left.mp vx hx
  exact (mem_union.mp ((mem_union.mp q).resolve_right
    (fun u => nn (mem_union_right _ u)))).resolve_left (fun w => nn (mem_union_left _ w))

theorem finish (h : Bad W C) (mn : MmsNext.Least W G)
    (s : FiveState W G a b c f U V Z) (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d)
    (ae : a ≠ e) (be : b ≠ e) (ce : c ≠ e) (de : d ≠ e) : False := by
  have supp := stocked h mn s ad bd cd ae be ce de
  have full := stocked h mn s ae be ce ad bd cd de.symm
  obtain ⟨x,xu⟩ := h.some s.u
  obtain ⟨t,xt⟩ := h.cov d x
  have hit : t ∈ touch (C d) (firstThree.biUnion f ∪ U) :=
    touched.mpr (not_disjoint_iff.mpr ⟨x,xt,mem_union_right _ xu⟩)
  have fresh := (charge h mn s ad bd cd firstThree numFirst).2.1 t hit
  have out : Disjoint (C d t) (univ.biUnion f ∪ V) := by
    by_contra u
    exact disjoint_left.mp (separate h mn s.swap ad bd cd supp t u) xt (mem_union_left _ xu)
  let M := C d t ∩ (firstThree.biUnion f ∪ U)
  have sub : M ⊆ U := by
    intro y hy
    obtain ⟨r,w⟩ := mem_inter.mp hy
    exact (mem_union.mp w).resolve_left (fun g =>
      disjoint_left.mp out r (mem_union_left _ (biUnion_subset_biUnion_of_subset_left f (subset_univ _) g)))
  obtain ⟨y,hy⟩ := h.some (s.win 0)
  obtain ⟨j,hj⟩ := h.cov e y
  have n : ¬ Disjoint (C e j) (univ.biUnion f) :=
    not_disjoint_iff.mpr ⟨y,hj,mem_biUnion.mpr ⟨0,mem_univ _,hy⟩⟩
  have off := separate h mn s ae be ce full j (fun d => n (d.mono_right subset_union_left))
  have off' := separate h mn s.swap ae be ce full j (fun d => n (d.mono_right subset_union_left))
  let T := M ∪ (V ∪ Z)
  have st : T ⊆ U ∪ V ∪ Z := by
    rw [union_assoc]
    exact union_subset_union sub (Subset.refl _)
  have dt : Disjoint (C e j) T :=
    disjoint_union_right.mpr ⟨off'.mono_right (sub.trans subset_union_left),off⟩
  have q : P W T [d,b,c] := (one fresh).join ((one s.v).join (one s.z) s.vz)
    ((disjoint_union_right.mpr ⟨s.uv,s.uz⟩).mono_left sub)
  have ep : ([a,d,b,c,e] : List I).Perm [0,1,2,3,4] :=
    pairwiseOrder ad s.ab s.ac ae bd.symm cd.symm de s.bc be ce
  have wins (i : I) : W e (C e j ∩ (f i ∪ T)) :=
    h.fill ((one (s.win i)).join q (s.off.mono (subset_biUnion_of_mem _ (mem_univ _)) st)) ep j
  have inc (i : I) : C e j ∩ (f i ∪ T) ⊆ f i := by
    intro z hz
    obtain ⟨m,n⟩ := mem_inter.mp hz
    exact (mem_union.mp n).resolve_right (disjoint_left.mp dt m)
  exact h.simple e j _ _ inter_subset_left inter_subset_left (wins 0) (wins 1)
    (Disjoint.mono (inc 0) (inc 1) (s.dd (by decide)))

theorem contradiction (h : Bad W C) (p : Five W univ) : False := by
  obtain ⟨G,g,m⟩ := exists_min_image ((univ : Finset (Finset α)).filter (Five W)) Finset.card
    ⟨_,mem_filter.mpr ⟨mem_univ _,p⟩⟩
  have mn : MmsNext.Least W G := by
    intro M sub s
    exact (eq_of_subset_of_card_le sub (m M (mem_filter.mpr ⟨mem_univ _,s⟩))).symm.subset
  obtain ⟨a,b,c,ab,ac,bc,z⟩ := (mem_filter.mp g).2
  obtain ⟨d,ad,bd,cd⟩ := (show ∀ a b c : I, ∃ d, a ≠ d ∧ b ≠ d ∧ c ≠ d by decide) a b c
  obtain ⟨e,_,ae,be,ce,de⟩ := missing ab ac ad bc bd cd
  have form : P W G (List.replicate 5 a ++ [b,b,c]) := z
  obtain ⟨A,H,gh,ah,r,t⟩ := form.pieces
  obtain ⟨f,w,x,dd⟩ := reps.mp r
  have incl : univ.biUnion f ⊆ A := biUnion_subset.mpr fun i _ => x i
  have q : P W H ([b,b] ++ [c]) := t
  obtain ⟨B,Q,bq,dq,u,v⟩ := q.pieces
  obtain ⟨U,hU,wu,_,V,hV,wv,_⟩ := (show mms_pack_slots W ∅ B [(b,false),(b,false)] from u)
  obtain ⟨Z,hZ,wz,_⟩ := (show mms_pack_slots W ∅ Q [(c,false)] from v)
  have incl' : U ∪ V ∪ Z ⊆ H :=
    (union_subset_union (union_subset hU (hV.trans sdiff_subset)) hZ).trans bq
  have s : FiveState W G a b c f U V Z :=
    ⟨ab,ac,bc,(union_subset_union incl incl').trans gh,w,dd,wu,wv,wz,ah.mono incl incl',
      disjoint_left.mpr (fun _ a b => (mem_sdiff.mp (hV b)).2 a),dq.mono hU hZ,
      dq.mono (hV.trans sdiff_subset) hZ⟩
  exact finish h mn s ad bd cd ae be ce de

end
end MmsNext

open Finset MmsNext

theorem mms_tight_three_two_one_one {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    (cut : mms_cut_blocks W C) (ne : ∀ i, ¬ W i ∅)
    (cov : ∀ i x, ∃ j, x ∈ C i j)
    (simple : ∀ i j X Y, X ⊆ C i j → Y ⊆ C i j → W i X → W i Y → Disjoint X Y → False)
    (p : (∃ a b c : Fin 5, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      mms_pack_slots W ∅ Finset.univ ([a,a,a,a,a,b,b,c].map fun t => (t,false))) ∨
      (∃ i j k l : Fin 5, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
        mms_pack_slots W ∅ Finset.univ ([i,i,i,j,j,k,l].map fun t => (t,false)))) :
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun t => (t,false)) ∨
    ∃ i j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      mms_pack_slots W ∅ Finset.univ ([i,i,i,j,j,j,k].map fun t => (t,false)) := by
  change Five W univ ∨ Four W univ at p
  change P W univ [0,1,2,3,4] ∨ ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ P W univ [i,i,i,j,j,j,k]
  by_contra no
  have h : Bad W C :=
    ⟨cut,ne,cov,simple,fun w => no (.inl w),fun i j k ij ik jk w =>
      no (.inr ⟨i,j,k,ij,ik,jk,w⟩)⟩
  exact MmsNext.contradiction h (p.elim id h.lift)
