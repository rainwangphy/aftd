import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.MmsTightThreeTwoOneOne
import AFTD.Kb.GameTheoryEconomics.MmsThreeTightQuota

/-!
# mms_tight_four_three_one_one

Topic: fair_division   Node: d4d6db02d319

Provenance: helper lemma. OP-4106, IN-2838, session 1 of subadditive_half_mms_five. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. Next exchange on the route to 2221. See state/campaigns/subadditive_half_mms_five/further.md, section A different rotation. Experiments 80599 and 81148.

On a finite ground set each of five rows partitions the ground set into five disjoint cut classes. The row does not win on the empty set and wins one side of every cut of each of its classes. Suppose there are mutually disjoint wins with multiplicities 4,3,1,1 on four distinct rows. Then either there is a disjoint win for every row or there are mutually disjoint wins with multiplicities 2,2,2,1 on four distinct rows.
-/

namespace MmsRotate
open Finset MmsDouble MmsNext

variable {α : Type} [DecidableEq α] {W : I → Finset α → Prop} {a : I}

theorem splitTwo {n m : ℕ} {f : Fin n → Finset α}
    (win : ∀ i, W a (f i)) (dd : Pairwise fun i j => Disjoint (f i) (f j))
    (J : Finset (Fin n)) (j : J.card = 2) (nm : n = m + 2) :
    ∃ R, J.biUnion f ∪ R ⊆ univ.biUnion f ∧ Disjoint (J.biUnion f) R ∧
      P W (J.biUnion f) [a,a] ∧ P W R (List.replicate m a) := by
  have size : m ≤ (univ \ J).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, j]
    omega
  have left : P W (J.biUnion f) (List.replicate 2 a) :=
    reps.mpr (subfamily win dd j.ge)
  have right : P W ((univ \ J).biUnion f) (List.replicate m a) :=
    reps.mpr (subfamily win dd size)
  refine ⟨(univ \ J).biUnion f, ?_, ?_, left, right⟩
  · exact union_subset (biUnion_subset_biUnion_of_subset_left f (subset_univ _))
      (biUnion_subset_biUnion_of_subset_left f (subset_univ _))
  · refine (disjoint_biUnion_left _ _ _).mpr fun t ht =>
      (disjoint_biUnion_right _ _ _).mpr fun v hv => ?_
    exact dd fun g => (mem_sdiff.mp hv).2 (g ▸ ht)

end MmsRotate
namespace MmsRotate
open Finset MmsDouble MmsNext
open scoped Classical

variable {α : Type} [DecidableEq α]

theorem smallTouch (D : I → Finset α) (f : I → Finset α) (g : Fin 3 → Finset α)
    (U : Finset α) (big : 3 ≤ (touch D U).card)
    (small : ∀ (J : Finset I) (K : Finset (Fin 3)), J.card = 2 → K.card = 2 →
      (touch D (J.biUnion f ∪ K.biUnion g ∪ U)).card ≤ 4) :
    (touch D (univ.biUnion f ∪ univ.biUnion g ∪ U)).card ≤ 4 := by
  let A := univ.biUnion f ∪ univ.biUnion g ∪ U
  let Z := touch D A \ touch D U
  have z : Z.card ≤ 2 := by
    have sub : touch D U ⊆ touch D A := touch_up subset_union_right
    have top : (touch D A).card ≤ 5 := (card_le_univ _).trans (by simp)
    unfold Z
    rw [card_sdiff_of_subset sub]
    omega
  have hit (t : ↥Z) : ∃ (j : I) (k : Fin 3), ¬ Disjoint (D t) (f j ∪ g k) := by
    obtain ⟨inside, outside⟩ := mem_sdiff.mp t.property
    obtain ⟨x, hx, xa⟩ := not_disjoint_iff.mp (touched.mp inside)
    have du := not_not.mp (mt touched.mpr outside)
    have fg := (mem_union.mp xa).resolve_right (disjoint_left.mp du hx)
    rcases mem_union.mp fg with xf | xg
    · obtain ⟨j, _, xj⟩ := mem_biUnion.mp xf
      exact ⟨j, 0, not_disjoint_iff.mpr ⟨x, hx, mem_union_left _ xj⟩⟩
    · obtain ⟨k, _, xk⟩ := mem_biUnion.mp xg
      exact ⟨0, k, not_disjoint_iff.mpr ⟨x, hx, mem_union_right _ xk⟩⟩
  choose j k meet using hit
  have zj : (univ.image j).card ≤ 2 :=
    card_image_le.trans (by rw [card_univ, Fintype.card_coe]; exact z)
  have zk : (univ.image k).card ≤ 2 :=
    card_image_le.trans (by rw [card_univ, Fintype.card_coe]; exact z)
  obtain ⟨J, sj, _, cj⟩ := exists_subsuperset_card_eq (subset_univ _) zj (by simp [I])
  obtain ⟨K, sk, _, ck⟩ := exists_subsuperset_card_eq (subset_univ _) zk (by simp)
  refine (card_le_card ?_).trans (small J K cj ck)
  intro a ha
  by_cases hu : a ∈ touch D U
  · exact touch_up subset_union_right hu
  let t : ↥Z := ⟨a, mem_sdiff.mpr ⟨ha, hu⟩⟩
  have hj := sj (mem_image_of_mem j (mem_univ t))
  have hk := sk (mem_image_of_mem k (mem_univ t))
  have sub : f (j t) ∪ g (k t) ⊆ J.biUnion f ∪ K.biUnion g :=
    union_subset ((subset_biUnion_of_mem f hj).trans subset_union_left)
      ((subset_biUnion_of_mem g hk).trans subset_union_right)
  exact touched.mpr fun d => meet t (d.mono_right (sub.trans subset_union_left))

end MmsRotate
namespace MmsRotate
open Finset MmsDouble MmsNext
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {W : I → Finset α → Prop}
    {C : I → I → Finset α} {a b c d e : I} {S T G U V Z : Finset α}

def Stocked (W : I → Finset α → Prop) (G : Finset α) :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ P W G [a,a,a,a,a,b,b,b,c,c]

def MinPool (W : I → Finset α → Prop) (G : Finset α) :=
  ∀ H ⊆ G, Stocked W H → G ⊆ H

variable [Fintype α]

structure Blocked (W : I → Finset α → Prop) (C : I → I → Finset α) : Prop where
  cut : mms_cut_blocks W C
  ne : ∀ i, ¬ W i ∅
  miss : ¬ P W univ [0,1,2,3,4]
  no : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ¬ P W univ [i,i,j,j,k,k,l]

theorem Blocked.fresh (h : Blocked W C) (p : P W G [a,a,a,a,b,b,b,c,d])
    (ep : [a,b,c,d,e].Perm [0,1,2,3,4]) :
    P W G [e,e,e,e,e,a,a,a,b,b] ∧ (∀ t, ∃ H, H ⊆ G ∧ H ⊆ C e t ∧ W e H) := by
  have perm : ([0,0,0,0,1,1,1,2,3] : List I).Perm [0,1,2,3,0,0,0,1,1] := by decide
  have pp : P W G ([a,b,c,d] ++ [a,a,a,b,b]) := p.shuffle (perm.map ![a,b,c,d,d])
  obtain ⟨X,Y,sub,off,x,y⟩ := pp.pieces
  have w (t) : W e (C e t ∩ X) := by
    rcases (h.cut e).2 t X with win|win
    · exact win
    exact (h.miss (((x.join (one win) disjoint_sdiff).shuffle ep).up (subset_univ _))).elim
  have fresh : P W X (List.replicate 5 e) := reps.mpr
    ⟨fun t => C e t ∩ X,w,fun _ => inter_subset_right,
      fun _ _ g => Disjoint.mono inter_subset_left inter_subset_left ((h.cut e).1 g)⟩
  exact ⟨(fresh.join y off).up sub,
    fun t => ⟨_,inter_subset_right.trans (subset_union_left.trans sub),inter_subset_left,w t⟩⟩

theorem Blocked.lift (h : Blocked W C) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (p : P W G [a,a,a,a,b,b,b,c,d]) : Stocked W G := by
  obtain ⟨u,ep,au,bu,_⟩ := missing ab ac ad bc bd cd
  exact ⟨u,a,b,au.symm,bu.symm,ab,(h.fresh p ep).1⟩

theorem Blocked.four (h : Blocked W C) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (p : P W S [a,a,b,b,c]) :
    ∃ L : Finset I, L.card = 4 ∧ (∀ t ∈ L, W d (C d t ∩ S)) ∧
      P W (L.biUnion (C d) ∩ S) [d,d,d,d] := by
  let F := univ.filter fun t => W d (C d t ∩ S)
  have ok : 4 ≤ F.card := by
    by_contra! low
    have size : 2 ≤ (univ \ F).card := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]; omega
    let g := fun t => C d t \ S
    have u : P W ((univ \ F).biUnion g) (List.replicate 2 d) := by
      apply reps.mpr
      apply pick g size (fun _ _ q => Disjoint.mono sdiff_subset sdiff_subset ((h.cut d).1 q))
      · exact fun t q => ((h.cut d).2 t S).resolve_left fun r =>
          (mem_sdiff.mp q).2 (mem_filter.mpr ⟨mem_univ _,r⟩)
      exact fun _ q => subset_biUnion_of_mem _ q
    have off : Disjoint S ((univ \ F).biUnion g) :=
      (disjoint_biUnion_right _ _ _).mpr fun _ _ => disjoint_sdiff
    exact h.no d a b c ad.symm bd.symm cd.symm ab ac bc ((u.join p off.symm).up (subset_univ _))
  obtain ⟨L,l,cnt⟩ := exists_subset_card_eq ok
  refine ⟨L,cnt,fun t q => (mem_filter.mp (l q)).2,?_⟩
  apply (reps (a := d) (n := 4)).mpr
  apply pick (fun t => C d t ∩ S) cnt.ge
    (fun _ _ q => Disjoint.mono inter_subset_left inter_subset_left ((h.cut d).1 q))
    (fun _ q => (mem_filter.mp (l q)).2)
  exact fun _ q => inter_subset_inter (subset_biUnion_of_mem _ q) (Subset.refl _)

theorem many (h : Blocked W C) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (w : W c U) (off : Disjoint S T)
    (ut : Disjoint U T) (r : P W T [a,a,a,b,c])
    {L : Finset I} (sz : L.card = 4) (win : ∀ t ∈ L, W d (C d t ∩ S)) :
    3 ≤ (touch (C d) U).card := by
  by_contra! low
  let K := L \ touch (C d) U
  have size : 2 ≤ K.card := by
    have lo := le_card_sdiff (touch (C d) U) L
    unfold K
    omega
  let g := fun t => C d t ∩ S
  have u : P W (K.biUnion g) (List.replicate 2 d) := by
    apply reps.mpr
    apply pick g size (fun _ _ q => Disjoint.mono inter_subset_left inter_subset_left ((h.cut d).1 q))
      (fun t q => win t (mem_sdiff.mp q).1)
    exact fun _ q => subset_biUnion_of_mem _ q
  have ok : Disjoint (K.biUnion g) (U ∪ T) := by
    refine (disjoint_biUnion_left _ _ _).mpr fun i hi => disjoint_union_right.mpr ⟨?_,off.mono_left inter_subset_right⟩
    have du : Disjoint (C d i) U := by
      by_contra x
      exact (mem_sdiff.mp hi).2 (touched.mpr x)
    exact du.mono_left inter_subset_left
  have rr : P W T ([a] ++ [a,a,b,c]) := r
  obtain ⟨_,Y,sub,_,_,y⟩ := rr.pieces
  have q : P W (K.biUnion g ∪ (U ∪ T)) [d,d,c,a,a,b,c] :=
    u.join ((one w).join (y.up (subset_union_right.trans sub)) ut) ok
  have perm : ([0,0,1,2,2,3,1] : List I).Perm [0,0,1,1,2,2,3] := by decide
  exact h.no d c a b cd.symm ad.symm bd.symm ac.symm bc.symm ab
    ((q.shuffle (perm.map ![d,c,a,b,b])).up (subset_univ _))

variable {f : I → Finset α} {g : Fin 3 → Finset α}

structure Layout (W : I → Finset α → Prop) (G : Finset α) (a b c : I)
    (f : I → Finset α) (g : Fin 3 → Finset α) (U V : Finset α) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  sub : univ.biUnion f ∪ univ.biUnion g ∪ (U ∪ V) ⊆ G
  fw : ∀ i, W a (f i)
  fd : Pairwise fun i j => Disjoint (f i) (f j)
  gw : ∀ i, W b (g i)
  gd : Pairwise fun i j => Disjoint (g i) (g j)
  u : W c U
  v : W c V
  fg : Disjoint (univ.biUnion f) (univ.biUnion g)
  off : Disjoint (univ.biUnion f ∪ univ.biUnion g) (U ∪ V)
  uv : Disjoint U V

omit [Fintype α] in
theorem Layout.front (s : Layout W G a b c f g U V) :
    P W (univ.biUnion f ∪ univ.biUnion g) [a,a,a,a,a,b,b,b] := by
  have fw : P W (univ.biUnion f) (List.replicate 5 a) :=
    reps.mpr ⟨f,s.fw,fun t => subset_biUnion_of_mem f (mem_univ _),s.fd⟩
  have gw : P W (univ.biUnion g) (List.replicate 3 b) :=
    reps.mpr ⟨g,s.gw,fun t => subset_biUnion_of_mem g (mem_univ _),s.gd⟩
  exact fw.join gw s.fg

theorem charge (h : Blocked W C) (mn : MinPool W G) (s : Layout W G a b c f g U V)
    (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d)
    (J : Finset I) (K : Finset (Fin 3)) (j : J.card = 2) (k : K.card = 2) :
    (touch (C d) (J.biUnion f ∪ K.biUnion g ∪ U)).card ≤ 4 ∧
    3 ≤ (touch (C d) U).card ∧ P W G [d,d,d,d,a,a,a,b,c] := by
  obtain ⟨A,x,xa,p,q⟩ := splitTwo (m := 3) s.fw s.fd J j rfl
  obtain ⟨B,y,yb,r,t⟩ := splitTwo (m := 1) s.gw s.gd K k rfl
  let X := J.biUnion f
  let Y := K.biUnion g
  let M := X ∪ Y ∪ U
  let R := A ∪ B ∪ V
  have fg : Disjoint (X ∪ A) (Y ∪ B) := s.fg.mono x y
  have lin : X ∪ Y ∪ (A ∪ B) ⊆ univ.biUnion f ∪ univ.biUnion g := by
    rw [show X ∪ Y ∪ (A ∪ B) = X ∪ A ∪ (Y ∪ B) by ac_rfl]
    exact union_subset_union x y
  have sep := s.off.mono_left lin
  obtain ⟨xyu,abv⟩ := disjoint_union_left.mp sep
  obtain ⟨xy,xB⟩ := disjoint_union_right.mp (disjoint_union_left.mp fg).1
  obtain ⟨ay,ab⟩ := disjoint_union_right.mp (disjoint_union_left.mp fg).2
  have off : Disjoint M R := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨xa,xB⟩,disjoint_union_right.mpr ⟨ay.symm,yb⟩⟩,
      (disjoint_union_right.mp xyu).2⟩,
     disjoint_union_right.mpr ⟨(disjoint_union_right.mp abv).1.symm,s.uv⟩⟩
  have ass : P W M [a,a,b,b,c] :=
    (p.join r xy).join (one s.u) (disjoint_union_right.mp xyu).1
  have rem : P W R [a,a,a,b,c] :=
    (q.join t ab).join (one s.v) (disjoint_union_right.mp abv).2
  have sub : M ∪ R ⊆ G := by
    rw [show M ∪ R = X ∪ Y ∪ (A ∪ B) ∪ (U ∪ V) by unfold M R; ac_rfl]
    exact (union_subset_union lin (Subset.refl _)).trans s.sub
  obtain ⟨L,num,w,four⟩ := h.four s.ab s.ac ad s.bc bd cd ass
  let N := L.biUnion (C d) ∩ M ∪ R
  have ng : N ⊆ G := (union_subset_union inter_subset_right (Subset.refl _)).trans sub
  have nxt : P W N [d,d,d,d,a,a,a,b,c] := four.join rem (off.mono_left inter_subset_right)
  have back := mn N ng (h.lift ad.symm bd.symm cd.symm s.ab s.ac s.bc nxt)
  have keep : M ⊆ L.biUnion (C d) := by
    intro z hz
    exact (mem_inter.mp ((mem_union.mp (back (sub (mem_union_left _ hz)))).resolve_right
      (disjoint_left.mp off hz))).1
  exact ⟨(card_le_card (thin (h.cut d).1 keep)).trans num.le,
    many h s.ab s.ac ad s.bc bd cd s.u off (off.mono_left subset_union_right) rem num w,
    nxt.up ng⟩

theorem finish (h : Blocked W C) (mn : MinPool W G) (s : Layout W G a b c f g U V)
    (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d)
    (ae : a ≠ e) (be : b ≠ e) (ce : c ≠ e) (de : d ≠ e) : False := by
  let J : Finset I := {0,1}
  let K : Finset (Fin 3) := {0,1}
  have cj : J.card = 2 := by decide
  have ck : K.card = 2 := by decide
  have p := (charge h mn s ae be ce J K cj ck).2.2
  have stock := (h.fresh p
    (pairwiseOrder ae.symm be.symm ce.symm de.symm s.ab s.ac ad s.bc bd cd)).2
  have large := (charge h mn s ad bd cd J K cj ck).2.1
  let M := univ.biUnion f ∪ univ.biUnion g ∪ U
  have small : (touch (C d) M).card ≤ 4 :=
    smallTouch (C d) f g U large (fun j k q r => (charge h mn s ad bd cd j k q r).1)
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card
    (show (touch (C d) M).card < (univ : Finset I).card from small.trans_lt (by decide))
  obtain ⟨H,hg,hc,w⟩ := stock i
  have off : Disjoint M H := by
    have sep : Disjoint (C d i) M := by
      by_contra hit
      exact hi (touched.mpr hit)
    exact sep.symm.mono_right hc
  have mg : M ⊆ G :=
    (union_subset_union (Subset.refl _) subset_union_left).trans s.sub
  have all : P W M ([a] ++ [a,a,a,a,b,b,b,c]) :=
    s.front.join (one s.u) (disjoint_union_right.mp s.off).1
  obtain ⟨X,Y,sub,xy,q,r⟩ := all.pieces
  have ym : Y ⊆ M := subset_union_right.trans sub
  have shrink := h.lift s.ab s.ac ad s.bc bd cd (r.join (one w) (off.mono_left ym))
  have back := mn (Y ∪ H) (union_subset (ym.trans mg) hg) shrink
  obtain ⟨Z,z,v,_⟩ := (show mms_pack_slots W ∅ X [(a,false)] from q)
  obtain ⟨t,ht⟩ := nonempty_iff_ne_empty.mpr (show Z ≠ ∅ from fun eq => h.ne a (eq ▸ v))
  have xt := z ht
  have mt := sub (mem_union_left _ xt)
  exact (mem_union.mp (back (mg mt))).elim (disjoint_left.mp xy xt) (disjoint_left.mp off mt)

theorem impossible (h : Blocked W C) (p : Stocked W univ) : False := by
  obtain ⟨G,g0,m⟩ := exists_min_image ((univ : Finset (Finset α)).filter (Stocked W)) Finset.card
    ⟨_,mem_filter.mpr ⟨mem_univ _,p⟩⟩
  have mn : MinPool W G := by
    intro M sub s
    exact (eq_of_subset_of_card_le sub (m M (mem_filter.mpr ⟨mem_univ _,s⟩))).symm.subset
  obtain ⟨a,b,c,ab,ac,bc,z⟩ := (mem_filter.mp g0).2
  obtain ⟨d,ad,bd,cd⟩ := (show ∀ a b c : I, ∃ d, a ≠ d ∧ b ≠ d ∧ c ≠ d by decide) a b c
  obtain ⟨e,_,ae,be,ce,de⟩ := missing ab ac ad bc bd cd
  have form : P W G ((List.replicate 5 a ++ List.replicate 3 b) ++ [c,c]) := z
  obtain ⟨S,T,st,off,two,last⟩ := form.pieces
  obtain ⟨A,B,asub,dab,pa,pb⟩ := two.pieces
  obtain ⟨f,fw,fs,fd⟩ := reps.mp pa
  obtain ⟨g,gw,gs,gd⟩ := reps.mp pb
  have i : univ.biUnion f ⊆ A := biUnion_subset.mpr fun k _ => fs k
  have j : univ.biUnion g ⊆ B := biUnion_subset.mpr fun k _ => gs k
  have incl := (union_subset_union i j).trans asub
  obtain ⟨U,hU,wu,_,V,hV,wv,_⟩ := (show mms_pack_slots W ∅ T [(c,false),(c,false)] from last)
  have uv : U ∪ V ⊆ T := union_subset hU (hV.trans sdiff_subset)
  have s : Layout W G a b c f g U V :=
    ⟨ab,ac,bc,(union_subset_union incl uv).trans st,fw,fd,gw,gd,wu,wv,dab.mono i j,off.mono incl uv,
      disjoint_left.mpr (fun _ x y => (mem_sdiff.mp (hV y)).2 x)⟩
  exact finish h mn s ad bd cd ae be ce de

end
end MmsRotate

open Finset MmsNext MmsRotate

theorem mms_tight_four_three_one_one {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    (cut : mms_cut_blocks W C) (ne : ∀ i, ¬ W i ∅)
    (cov : ∀ i x, ∃ j, x ∈ C i j)
    (p : ∃ a b c d : Fin 5, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      mms_pack_slots W ∅ Finset.univ ([a,a,a,a,b,b,b,c,d].map fun x => (x,false))) :
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun x => (x,false)) ∨
    ∃ a b c d : Fin 5, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      mms_pack_slots W ∅ Finset.univ ([a,a,b,b,c,c,d].map fun x => (x,false)) := by
  change P W univ [0,1,2,3,4] ∨
    ∃ i j k l, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ P W univ [i,i,j,j,k,k,l]
  by_contra no
  have h : Blocked W C :=
    ⟨cut,ne,fun w => no (.inl w),fun i j k l ij ik il jk jl kl w =>
      no (.inr ⟨i,j,k,l,ij,ik,il,jk,jl,kl,w⟩)⟩
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,m⟩ := p
  exact MmsRotate.impossible h (h.lift ab ac ad bc bd cd m)
