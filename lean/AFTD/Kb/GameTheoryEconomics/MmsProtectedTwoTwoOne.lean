import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.MmsTightFourThreeOneOne
import AFTD.Kb.GameTheoryEconomics.MmsTightThreeTwoOneOne
import AFTD.Kb.GameTheoryEconomics.MmsThreeTightQuota

/-!
# mms_protected_two_two_one

Topic: fair_division   Node: 8daadbf1374f

Provenance: helper lemma. Step toward subadditive_half_mms_five, OP-4106, IN-2920. Compare arXiv:2612.31277 §4 and arXiv:2502.05141. Protected 221 and the 4311 rotation in state/campaigns/subadditive_half_mms_five.

For five rows each partitioning a finite ground set into five classes, assume each rejects the empty set and wins one side of any split of any of its own classes. Suppose there are disjoint wins of multiplicities 2,2,1 or 4,1,1 or 4,3 on distinct rows, avoiding one whole class of a further row. Then there are disjoint wins for all five rows or disjoint wins of multiplicities 2,2,2,1 on four distinct rows.
-/

namespace MmsGuard
open Finset MmsDouble MmsNext MmsRotate
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {W : I → Finset α → Prop}
    {C : I → I → Finset α} {a b c d e t : I} {S T G U V X : Finset α}

def Roles (a b c d e : I) :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e

def Full (W : I → Finset α → Prop) (e : I) (G : Finset α) :=
  ∃ a b c d, Roles a b c d e ∧ P W G [a,a,a,a,b,b,b]

variable [Fintype α]

theorem share (h : Blocked W C) (safe : Disjoint S (C e t))
    {l : List I} (p : P W (univ \ S) (l ++ l)) : P W (univ \ S) (l ++ [e]) := by
  obtain ⟨X,Y,sub,off,x,y⟩ := p.pieces
  have free : C e t ⊆ univ \ S := subset_sdiff.mpr ⟨subset_univ _,safe.symm⟩
  rcases (h.cut e).2 t X with u|u
  · exact (y.join (one u) (off.symm.mono_right inter_subset_right)).up
      (union_subset (subset_union_right.trans sub) (inter_subset_left.trans free))
  exact (x.join (one u) disjoint_sdiff).up
    (union_subset (subset_union_left.trans sub) (sdiff_subset.trans free))

theorem inside (h : Blocked W C) (S : Finset α) {k m : ℕ} (num : k + m = 6)
    (no : ¬ P W (univ \ S) (List.replicate k c)) :
    ∃ L : Finset I, L.card = m ∧ (∀ i ∈ L, W c (C c i ∩ S)) ∧
      P W (L.biUnion (C c) ∩ S) (List.replicate m c) := by
  let F := univ.filter fun i => W c (C c i ∩ S)
  have ok : m ≤ F.card := by
    by_contra! low
    have size : k ≤ (univ \ F).card := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]; omega
    apply no
    apply reps.mpr
    apply pick (fun i => C c i \ S) size
      (fun _ _ q => Disjoint.mono sdiff_subset sdiff_subset ((h.cut c).1 q))
    · exact fun i q => ((h.cut c).2 i S).resolve_left fun r =>
        (mem_sdiff.mp q).2 (mem_filter.mpr ⟨mem_univ _,r⟩)
    exact fun _ _ => sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
  obtain ⟨L,l,cnt⟩ := exists_subset_card_eq ok
  refine ⟨L,cnt,fun i q => (mem_filter.mp (l q)).2,?_⟩
  apply reps.mpr
  apply pick (fun i => C c i ∩ S) cnt.ge
    (fun _ _ q => Disjoint.mono inter_subset_left inter_subset_left ((h.cut c).1 q))
    (fun _ q => (mem_filter.mp (l q)).2)
  exact fun _ q => inter_subset_inter (subset_biUnion_of_mem _ q) (Subset.refl _)

theorem triple (h : Blocked W C) (n : Roles a b c d e)
    (safe : Disjoint S (C e t)) (p : P W S [a,b,c]) : P W S [d,d,d,d] := by
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have no : ¬ P W (univ \ S) (List.replicate 2 d) := by
    intro q
    have u := share (l := [d]) h safe q
    exact h.miss (((p.join u disjoint_sdiff).shuffle
      (pairwiseOrder ab ac ad ae bc bd be cd ce de)).up (subset_univ _))
  obtain ⟨_,_,_,w⟩ := inside (m := 4) h S rfl no
  exact w.up inter_subset_right

theorem from411 (h : Blocked W C) (n : Roles a b c d e)
    (safe : Disjoint S (C e t)) (p : P W S [a,a,a,a,b,c]) : Full W e S := by
  have perm : ([0,0,0,0,1,2] : List I).Perm [0,1,2,0,0,0] := by decide
  have r : P W S ([a,b,c] ++ [a,a,a]) := p.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨X,Y,sub,off,x,y⟩ := r.pieces
  have z := triple h n (safe.mono_left (subset_union_left.trans sub)) x
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  exact ⟨d,a,b,c,⟨ad.symm,bd.symm,cd.symm,de,ab,ac,ae,bc,be,ce⟩,(z.join y off).up sub⟩

theorem from221 (h : Blocked W C) (n : Roles a b c d e)
    (safe : Disjoint S (C e t)) (p : P W S [a,a,b,b,c]) : Full W e S := by
  have perm : ([0,0,1,1,2] : List I).Perm [0,1,2,0,1] := by decide
  have r : P W S ([a,b,c] ++ [a,b]) := p.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨X,Y,sub,off,x,y⟩ := r.pieces
  have z := triple h n (safe.mono_left (subset_union_left.trans sub)) x
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  exact from411 (a := d) (b := a) (c := b) (d := c) h
    ⟨ad.symm,bd.symm,cd.symm,de,ab,ac,ae,bc,be,ce⟩ safe ((z.join y off).up sub)

theorem limit (h : Blocked W C) (safe : Disjoint G (C e t)) (n : Roles a b c d e)
    (mn : ∀ H ⊆ G, Full W e H → G ⊆ H) (sub : S ∪ T ⊆ G)
    (off : Disjoint S T) (p : P W S [a,a,b,b]) (q : P W T [a,a,b]) :
    (touch (C c) S).card ≤ 2 := by
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have no : ¬ P W (univ \ S) (List.replicate 4 c) := by
    intro z
    have u := share (l := [c,c]) h (safe.mono_left (subset_union_left.trans sub)) z
    exact h.no a b c e ab ac ae bc be ce ((p.join u disjoint_sdiff).up (subset_univ _))
  obtain ⟨L,sz,_,w⟩ := inside (m := 2) h S rfl no
  let H := L.biUnion (C c) ∩ S ∪ T
  have hg : H ⊆ G := (union_subset_union inter_subset_right (Subset.refl _)).trans sub
  have stock : P W H [c,c,a,a,b] := w.join q (off.mono_left inter_subset_right)
  have back := mn H hg (from221 (a := c) (b := a) (c := b) (d := d) h
    ⟨ac.symm,bc.symm,cd,ce,ab,ad,ae,bd,be,de⟩ (safe.mono_left hg) stock)
  have keep : S ⊆ L.biUnion (C c) := by
    intro x hx
    exact (mem_inter.mp ((mem_union.mp (back (sub (mem_union_left _ hx)))).resolve_right
      (disjoint_left.mp off hx))).1
  exact (card_le_card (thin (h.cut c).1 keep)).trans sz.le

omit [Fintype α] in
theorem spread {r n : ℕ} (enough : 2 ≤ r) (C : Fin n → Finset α) (A B : Finset α)
    (f : Fin r → Finset α) (incl : A ⊆ univ.biUnion f ∪ B)
    (b : 1 ≤ (touch C B).card)
    (h : ∀ L : Finset (Fin r), L.card = 2 →
      (touch C (L.biUnion f ∪ B)).card ≤ 2) :
    (touch C A).card ≤ 2 := by
  have le : (touch C B).card ≤ 2 := by
    obtain ⟨L,_,e⟩ := exists_subset_card_eq
      (show 2 ≤ (univ : Finset (Fin r)).card by simp; omega)
    exact (card_le_card (touch_up subset_union_right)).trans (h L e)
  by_contra! big
  let Z := touch C A \ touch C B
  have z : 2 + 1 - (touch C B).card ≤ Z.card := by
    have := le_card_sdiff (touch C B) (touch C A)
    unfold Z
    omega
  obtain ⟨J,u,e⟩ := exists_subset_card_eq z
  have hit (t : ↥J) : ∃ a, ¬ Disjoint (C t) (f a) := by
    obtain ⟨v,w⟩ := mem_sdiff.mp (u t.property)
    obtain ⟨p,q,r⟩ := not_disjoint_iff.mp (touched.mp v)
    have nb := not_not.mp (mt touched.mpr w)
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp ((mem_union.mp (incl r)).resolve_right
      (disjoint_left.mp nb q))
    exact ⟨a,not_disjoint_iff.mpr ⟨p,q,ha⟩⟩
  choose g hg using hit
  have small : (univ.image g).card ≤ 2 := card_image_le.trans (by rw [card_univ,Fintype.card_coe]; omega)
  obtain ⟨L,r,_,c⟩ := exists_subsuperset_card_eq (subset_univ _) small
    (by simp; omega)
  have cov : J ∪ touch C B ⊆ touch C (L.biUnion f ∪ B) := by
    apply union_subset _ (touch_up subset_union_right)
    intro a ha
    let t : ↥J := ⟨a,ha⟩
    have m := r (mem_image_of_mem g (mem_univ t))
    exact touched.mpr fun q => hg t (q.mono_right
      ((subset_biUnion_of_mem f m).trans subset_union_left))
  have count := (card_le_card cov).trans (h L c)
  rw [card_union_of_disjoint (Disjoint.mono_left u sdiff_disjoint)] at count
  omega

theorem packed (h : Blocked W C) (cov : ∀ i x, ∃ j, x ∈ C i j)
    (safe : Disjoint G (C e t)) (n : Roles a b c d e)
    (mn : ∀ H ⊆ G, Full W e H → G ⊆ H)
    (p : P W G [a,a,a,a,b,b,b]) : False := by
  have all : P W G (List.replicate 4 a ++ List.replicate 3 b) := p
  obtain ⟨A,B,sub,off,left,right⟩ := all.pieces
  obtain ⟨f,fw,fs,fd⟩ := reps.mp left
  obtain ⟨g,gw,gs,gd⟩ := reps.mp right
  let F := univ.biUnion f
  let H := univ.biUnion g
  have i : F ⊆ A := biUnion_subset.mpr fun k _ => fs k
  have j : H ⊆ B := biUnion_subset.mpr fun k _ => gs k
  have incl := (union_subset_union i j).trans sub
  have sep : Disjoint F H := off.mono i j
  have low (J : Finset (Fin 4)) (K : Finset (Fin 3)) (cj : J.card = 2) (ck : K.card = 2) :
      (touch (C c) (J.biUnion f ∪ K.biUnion g)).card ≤ 2 := by
    obtain ⟨X,x,dx,u,v⟩ := splitTwo (m := 2) fw fd J cj rfl
    obtain ⟨Y,y,dy,w,z⟩ := splitTwo (m := 1) gw gd K ck rfl
    have xy := sep.mono x y
    obtain ⟨aa,bb⟩ := disjoint_union_left.mp xy
    obtain ⟨jk,jy⟩ := disjoint_union_right.mp aa
    obtain ⟨xk,zz⟩ := disjoint_union_right.mp bb
    have sub' : J.biUnion f ∪ K.biUnion g ∪ (X ∪ Y) ⊆ G := by
      rw [show J.biUnion f ∪ K.biUnion g ∪ (X ∪ Y) =
        J.biUnion f ∪ X ∪ (K.biUnion g ∪ Y) by ac_rfl]
      exact (union_subset_union x y).trans incl
    exact limit h safe n mn sub'
      (disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨dx,jy⟩,
        disjoint_union_right.mpr ⟨xk.symm,dy⟩⟩) (u.join w jk) (v.join z zz)
  have hit (L : Finset α) (good : L.Nonempty) : 1 ≤ (touch (C c) L).card := by
    obtain ⟨x,hx⟩ := good
    obtain ⟨k,hk⟩ := cov c x
    exact card_pos.mpr ⟨k,touched.mpr (not_disjoint_iff.mpr ⟨x,hk,hx⟩)⟩
  have first (K : Finset (Fin 3)) (ck : K.card = 2) :
      (touch (C c) (F ∪ K.biUnion g)).card ≤ 2 := by
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < K.card by omega)
    have some : (g k).Nonempty := nonempty_iff_ne_empty.mpr fun eq => h.ne b (eq ▸ gw k)
    exact spread (r := 4) (by decide) (C c) (F ∪ K.biUnion g) (K.biUnion g) f (Subset.refl _)
      (hit _ (some.mono (subset_biUnion_of_mem g hk))) (fun J cj => low J K cj ck)
  have small : (touch (C c) (F ∪ H)).card ≤ 2 := by
    have some : (f 0).Nonempty := nonempty_iff_ne_empty.mpr fun eq => h.ne a (eq ▸ fw 0)
    apply spread (r := 3) (by decide) (C c) (F ∪ H) F g (by rw [union_comm])
      (hit F (some.mono (subset_biUnion_of_mem f (mem_univ _))))
    intro K ck
    rw [union_comm]
    exact first K ck
  have back := mn (F ∪ H) incl ⟨a,b,c,d,n,by
    have l : P W F (List.replicate 4 a) :=
      reps.mpr ⟨f,fw,fun k => subset_biUnion_of_mem f (mem_univ _),fd⟩
    have r : P W H (List.replicate 3 b) :=
      reps.mpr ⟨g,gw,fun k => subset_biUnion_of_mem g (mem_univ _),gd⟩
    exact l.join r sep⟩
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have no : ¬ P W (univ \ G) (List.replicate 2 c) := by
    intro v
    have u := share (l := [c]) h safe v
    exact MmsRotate.impossible h (h.lift ab ac ae bc be ce
      ((p.join u disjoint_sdiff).up (subset_univ _)))
  obtain ⟨L,sz,w,_⟩ := inside (m := 4) h G rfl no
  have meet : L ⊆ touch (C c) G := by
    intro k hk
    apply touched.mpr
    intro dis
    have eq := disjoint_iff_inter_eq_empty.mp dis
    exact h.ne c (eq ▸ w k hk)
  have count := (card_le_card (meet.trans (touch_up back))).trans small
  omega

theorem impossible (h : Blocked W C) (cov : ∀ i x, ∃ j, x ∈ C i j)
    (safe : Disjoint S (C e t)) (p : Full W e S) : False := by
  obtain ⟨G,hg,least⟩ := exists_min_image (S.powerset.filter (Full W e)) Finset.card
    ⟨_,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),p⟩⟩
  obtain ⟨sub,pack⟩ := mem_filter.mp hg
  have gs := mem_powerset.mp sub
  obtain ⟨a,b,c,d,n,w⟩ := pack
  apply packed h cov (safe.mono_left gs) n _ w
  intro M u r
  exact (eq_of_subset_of_card_le u (least M (mem_filter.mpr
    ⟨mem_powerset.mpr (u.trans gs),r⟩))).symm.subset

end
end MmsGuard

open Finset MmsNext MmsRotate MmsGuard

theorem mms_protected_two_two_one {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    (cut : mms_cut_blocks W C) (ne : ∀ i, ¬ W i ∅)
    (cov : ∀ i x, ∃ j, x ∈ C i j)
    (a b c d e t : Fin 5) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (p : ∃ l ∈ ([[a,a,b,b,c],[a,a,a,a,b,c],[a,a,a,a,b,b,b]] : List (List (Fin 5))),
      mms_pack_slots W ∅ (Finset.univ \ C e t) (l.map fun x => (x,false))) :
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun x => (x,false)) ∨
    ∃ a b c d : Fin 5, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      mms_pack_slots W ∅ Finset.univ ([a,a,b,b,c,c,d].map fun x => (x,false)) := by
  change P W univ [0,1,2,3,4] ∨
    ∃ i j k l, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ P W univ [i,i,j,j,k,k,l]
  by_contra no
  have h : Blocked W C :=
    ⟨cut,ne,fun w => no (.inl w),fun i j k l ij ik il jk jl kl w =>
      no (.inr ⟨i,j,k,l,ij,ik,il,jk,jl,kl,w⟩)⟩
  have n : Roles a b c d e := ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
  have safe : Disjoint (univ \ C e t) (C e t) := disjoint_sdiff.symm
  apply MmsGuard.impossible h cov safe
  obtain ⟨l,hl,w⟩ := p
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl
  · exact from221 h n safe w
  · exact from411 h n safe w
  exact ⟨a,b,c,d,n,w⟩
