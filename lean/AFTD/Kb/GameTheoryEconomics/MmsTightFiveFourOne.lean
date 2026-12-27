import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.MmsProtectedTwoTwoOne
import AFTD.Kb.GameTheoryEconomics.MmsTightThreeTwoOneOne
import AFTD.Kb.GameTheoryEconomics.MmsThreeTightQuota
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsThreeTriplesExchange
import AFTD.Kb.GameTheoryEconomics.MmsThreeTriplesRainbow
import AFTD.Kb.GameTheoryEconomics.MmsPairOrientationNecessary
import AFTD.Kb.GameTheoryEconomics.MmsTightFourThreeOneOne

/-!
# mms_tight_five_four_one

Topic: fair_division   Node: 3a36fd372eb7

Provenance: helper lemma. OP-4106, IN-2979. Step toward subadditive_half_mms_five. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. Further steps in the disjoint-pairs condition. See state/campaigns/subadditive_half_mms_five/two_pairs.md and square.md, experiments 83187, 83200, 83211 and 83261.

On a finite set each of five rows has five internally disjoint classes, each equipped with a monotone self-dual rule. Wins are arbitrary except that any accepted subset of a class must win for its row. For distinct rows a,b,c,d,e suppose a pool G supports disjoint wins with counts (5,4,1,0,0), (5,2,1,1,0) or (3,2,2,1,0) in that order. Then on the full set there are disjoint wins for all five rows or counts 3,3,2 for some three distinct rows.
-/

namespace MmsNarrow
open MmsCube
open Finset MmsNext MmsGuard MmsDouble
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {W : I → Finset α → Prop}
    {C : I → I → Finset α} {R : I → I → Finset α → Prop}
    {a b c d e i j k : I} {T U V G S : Finset α}
variable {X Y : Finset α} [Fintype α]

def High (W : I → Finset α → Prop) (G : Finset α) :=
  ∃ a b c d e, Roles a b c d e ∧ P W G [a,a,a,a,a,b,b,b,b,c]

def Goal (W : I → Finset α → Prop) :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ P W univ [a,a,a,b,b,b,c,c]

theorem replaceFour (h : Counter W C R) (n : Roles a b c d e)
    {L : List I} (p : P W G ([a,b,c,d] ++ L)) :
    P W G ([e,e,e,e,e] ++ L) := by
  obtain ⟨S,T,sub,off,x,y⟩ := p.pieces
  have w : P W S ([a,b,c] ++ [d]) := x
  obtain ⟨H,K,hk,sep,q,u⟩ := w.pieces
  obtain ⟨D,ds,wd,_,_⟩ := (show mms_pack_slots W ∅ K [(d,false)] from u)
  have r (i) : R e i S :=
    h.cover n q wd (sep.mono_right ds) (subset_union_left.trans hk)
      (fun z hz _ => hk (mem_union_right _ (ds hz)))
  have fresh : P W S (List.replicate 5 e) := reps.mpr
    ⟨fun i => C e i ∩ S,fun i => h.loc (r i),fun _ => inter_subset_right,
      fun _ _ g => Disjoint.mono inter_subset_left inter_subset_left (h.hd e g)⟩
  exact (fresh.join y off).up sub

theorem from5211 (h : Counter W C R) (n : Roles a b c d e)
    (p : P W G [a,a,a,a,a,b,b,c,d]) : High W G := by
  have perm : ([0,0,0,0,0,1,1,2,3] : List I).Perm [0,1,2,3,0,0,0,0,1] := by decide
  have r := replaceFour (L := [a,a,a,a,b]) h n (p.shuffle (perm.map ![a,b,c,d,e]))
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  exact ⟨e,a,b,c,d,⟨ae.symm,be.symm,ce.symm,de.symm,ab,ac,ad,bc,bd,cd⟩,r⟩

theorem from3221 (h : Counter W C R) (n : Roles a b c d e)
    (p : P W G [a,a,a,b,b,c,c,d]) : High W G := by
  have perm : ([0,0,0,1,1,2,2,3] : List I).Perm [0,1,2,3,0,0,1,2] := by decide
  have r := replaceFour (L := [a,a,b,c]) h n (p.shuffle (perm.map ![a,b,c,d,e]))
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have g : Roles e a b c d := ⟨ae.symm,be.symm,ce.symm,de.symm,ab,ac,ad,bc,bd,cd⟩
  exact from5211 h g r

theorem no5221 (h : Counter W C R) (n : Roles a b c d e)
    (p : P W G [a,a,a,a,a,b,b,c,c,d]) : False := by
  have perm : ([0,0,0,0,0,1,1,2,2,3] : List I).Perm [0,1,2,3,0,0,0,0,1,2] := by decide
  have r := replaceFour (L := [a,a,a,a,b,c]) h n (p.shuffle (perm.map ![a,b,c,d,e]))
  have K : P W G ([e,e,e,e,a,a,a,a,b,c] ++ [e]) := by
    have pe : ([4,4,4,4,4,0,0,0,0,1,2] : List I).Perm [4,4,4,4,0,0,0,0,1,2,4] := by decide
    exact r.shuffle (pe.map ![a,b,c,d,e])
  obtain ⟨H,_,_,_,q,_⟩ := K.pieces
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  exact MmsCube.impossible h
    ⟨e,a,b,c,d,⟨ae.symm,be.symm,ce.symm,de.symm,ab,ac,ad,bc,bd,cd⟩,q⟩

theorem hits (h : Counter W C R) (d : I) (X : Finset α) {m k : ℕ}
    (num : k + m = 6) (no : ¬ P W (univ \ X) (List.replicate k d)) :
    ∃ L : Finset I, L.card = m ∧ (∀ i ∈ L, R d i X) ∧
      P W (L.biUnion (C d) ∩ X) (List.replicate m d) := by
  let F := univ.filter fun i => R d i X
  have ok : m ≤ F.card := by
    by_contra! low
    have size : k ≤ (univ \ F).card := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      omega
    apply no
    apply reps.mpr
    apply pick (fun i => C d i \ X) size
      (fun _ _ q => Disjoint.mono sdiff_subset sdiff_subset (h.hd d q))
    · intro i hi
      apply h.ok _ _ _ sdiff_subset
      exact Classical.byContradiction fun w =>
        (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,((h.rule d i).2 X).mpr w⟩)
    exact fun _ _ => sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
  obtain ⟨L,l,cnt⟩ := exists_subset_card_eq ok
  have r : ∀ i ∈ L, R d i X := fun i q => (mem_filter.mp (l q)).2
  refine ⟨L,cnt,r,?_⟩
  apply reps.mpr
  apply pick (fun i => C d i ∩ X) cnt.ge
    (fun _ _ q => Disjoint.mono inter_subset_left inter_subset_left (h.hd d q))
    (fun i q => h.loc (r i q))
  exact fun _ q => inter_subset_inter (subset_biUnion_of_mem _ q) (Subset.refl _)

theorem small (h : Counter W C R) (n : Roles a b c d e) (no : ¬ Goal W)
    (mn : ∀ H ⊆ G, High W H → G ⊆ H)
    (x : P W X [a,a,a]) (y : P W Y [b,b]) (xy : Disjoint X Y)
    (s : P W S [a,a,b,b,c]) (off : Disjoint (X ∪ Y) S) (inc : (X ∪ Y) ∪ S ⊆ G) :
    2 ≤ (touch (C d) X).card ∧ (touch (C d) (X ∪ Y)).card ≤ 3 := by
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have no3 : ¬ P W (univ \ (X ∪ Y)) (List.replicate 3 d) := by
    intro t
    have perm : ([0,0,0,1,1,3,3,3] : List I).Perm [0,0,0,3,3,3,1,1] := by decide
    exact no ⟨a,d,b,ad,ab,bd.symm,(((x.join y xy).join t disjoint_sdiff).shuffle
      (perm.map ![a,b,c,d,e])).up (subset_univ _)⟩
  obtain ⟨L,size,win,r⟩ := hits (m := 3) h d _ rfl no3
  constructor
  · by_contra! few
    have count : 2 ≤ (L \ touch (C d) X).card := by
      have := le_card_sdiff (touch (C d) X) L
      omega
    have two : P W Y (List.replicate 2 d) := by
      apply reps.mpr
      apply pick (fun i => C d i ∩ (X ∪ Y)) count
        (fun _ _ q => Disjoint.mono inter_subset_left inter_subset_left (h.hd d q))
        (fun i hi => h.loc (win i (mem_sdiff.mp hi).1))
      intro i hi z hz
      obtain ⟨hz,hg⟩ := mem_inter.mp hz
      exact (mem_union.mp hg).resolve_left fun hx =>
        (mem_sdiff.mp hi).2 (touched.mpr (not_disjoint_iff.mpr ⟨z,hz,hx⟩))
    have perm : ([0,0,0,3,3,0,0,1,1,2] : List I).Perm [0,0,0,0,0,1,1,3,3,2] := by decide
    have n' : Roles a b d c e := ⟨ab,ad,ac,ae,bd,bc,be,cd.symm,de,ce⟩
    exact no5221 h n' (((x.join two xy).join s off).shuffle (perm.map ![a,b,c,d,e]))
  have weak : Disjoint (L.biUnion (C d) ∩ (X ∪ Y)) S := off.mono_left inter_subset_right
  have n' : Roles d a b c e := ⟨ad.symm,bd.symm,cd.symm,de,ab,ac,ae,bc,be,ce⟩
  have back := mn _ ((union_subset_union inter_subset_right (Subset.refl _)).trans inc)
    (from3221 h n' (r.join s weak))
  have cov : X ∪ Y ⊆ L.biUnion (C d) := by
    intro z hz
    exact (mem_inter.mp ((mem_union.mp (back (inc (mem_union_left _ hz)))).resolve_right
      (disjoint_left.mp off hz))).1
  exact (card_le_card (thin (h.hd d) cov)).trans size.le
omit [Fintype α] in
theorem gatherTwoSlots {r n : ℕ} (k : ℕ) (enough : 2 ≤ r) (C : Fin n → Finset α) (A B : Finset α)
    (f : Fin r → Finset α) (incl : A ⊆ univ.biUnion f ∪ B)
    (b : k ≤ (touch C B).card)
    (h : ∀ L : Finset (Fin r), L.card = 2 →
      (touch C (L.biUnion f ∪ B)).card ≤ k+1) :
    (touch C A).card ≤ k+1 := by
  have le : (touch C B).card ≤ k+1 := by
    obtain ⟨L,_,e⟩ := exists_subset_card_eq
      (show 2 ≤ (univ : Finset (Fin r)).card by simp; omega)
    exact (card_le_card (touch_up subset_union_right)).trans (h L e)
  by_contra! big
  let Z := touch C A \ touch C B
  have z : k+1 + 1 - (touch C B).card ≤ Z.card := by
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


theorem endgame (h : Counter W C R) (no : ¬ Goal W)
    (init : High W G) : False := by
  obtain ⟨M,mg,lo⟩ := exists_min_image ((univ : Finset (Finset α)).filter (High W)) Finset.card
    ⟨_,mem_filter.mpr ⟨mem_univ _,init⟩⟩
  have mn : ∀ H ⊆ M, High W H → M ⊆ H := fun H sub hh =>
    (eq_of_subset_of_card_le sub (lo H (mem_filter.mpr ⟨mem_univ _,hh⟩))).symm.subset
  obtain ⟨a,b,c,d,e,n,p⟩ := (mem_filter.mp mg).2
  have perm : ([0,0,0,0,0,1,1,1,1,2] : List I).Perm [0,0,0,0,0,2,1,1,1,1] := by decide
  have raw : P W M ([a,a,a] ++ ([a,a,c] ++ List.replicate 4 b)) :=
    p.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨X,Y,sub,xy,x,y⟩ := raw.pieces
  obtain ⟨Z,B,zb,sep,z,bp⟩ := y.pieces
  obtain ⟨f,w,s,fd⟩ := reps.mp bp
  have inc : univ.biUnion f ⊆ B := biUnion_subset.mpr fun t _ => s t
  have bs := subset_union_right.trans zb
  have zs := subset_union_left.trans zb
  have side (L : Finset (Fin 4)) (l : L.card = 2) :
      2 ≤ (touch (C d) X).card ∧ (touch (C d) (L.biUnion f ∪ X)).card ≤ 3 := by
    obtain ⟨J,r,off,lp,rp⟩ := MmsRotate.splitTwo (m := 2) w fd L l rfl
    have lb := subset_union_left.trans (r.trans inc)
    have jb := subset_union_right.trans (r.trans inc)
    have ly := lb.trans bs
    have jy := jb.trans bs
    have pr : ([0,0,2,1,1] : List I).Perm [0,0,1,1,2] := by decide
    have order : P W (Z ∪ J) [a,a,b,b,c] :=
      (z.join rp (sep.mono_right jb)).shuffle (pr.map ![a,b,c,d,e])
    rw [union_comm (L.biUnion f) X]
    apply small h n no mn x lp (xy.mono_right ly) order
    · exact disjoint_union_left.mpr ⟨xy.mono_right (union_subset zs jy),
        disjoint_union_right.mpr ⟨sep.symm.mono_left lb,off⟩⟩
    exact (union_subset (union_subset_union (Subset.refl _) ly)
      ((union_subset zs jy).trans subset_union_right)).trans sub
  obtain ⟨L,_,l⟩ := exists_subset_card_eq
    (show 2 ≤ (univ : Finset (Fin 4)).card by simp)
  have few := gatherTwoSlots 2 (by decide : 2 ≤ 4) (C d) (univ.biUnion f ∪ X) X f
    (Subset.refl _) (side L l).1 (fun L l => (side L l).2)
  have size : 2 ≤ (univ \ touch (C d) (univ.biUnion f ∪ X)).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have two : P W (univ \ (univ.biUnion f ∪ X)) (List.replicate 2 d) := by
    apply reps.mpr
    apply pick (C d) size (h.hd d)
    · intro t _
      apply h.ok d t _ (Subset.refl _)
      have nw : ¬ R d t ∅ := by
        intro he
        exact (((h.rule d t).2 ∅).mp he) ((h.rule d t).1 _ _ (empty_subset _) he)
      apply ((h.rule d t).2 _).mpr
      simpa using nw
    exact fun t ht => subset_sdiff.mpr ⟨subset_univ _,not_not.mp (mt touched.mpr
      (mem_sdiff.mp ht).2)⟩
  have three : P W (univ.biUnion f) (List.replicate 3 b) :=
    reps.mpr (subfamily w fd (by simp))
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  exact no ⟨b,a,d,ab.symm,bd,ad,
    (((three.join x (xy.symm.mono_left (inc.trans bs))).join two disjoint_sdiff).up
      (subset_univ _))⟩
end
end MmsNarrow

open MmsNext MmsGuard MmsCube MmsNarrow

theorem mms_tight_five_four_one {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    {R : Fin 5 → Fin 5 → Finset α → Prop}
    (hd : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j))
    (ok : ∀ i j X, X ⊆ C i j → R i j X → W i X)
    (G : Finset α) (a b c d e : Fin 5)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (p : ∃ L ∈ ([[a,a,a,a,a,b,b,b,b,c],[a,a,a,a,a,b,b,c,d],[a,a,a,b,b,c,c,d]] :
      List (List (Fin 5))), mms_pack_slots W ∅ G (L.map fun x => (x,false))) :
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun x => (x,false)) ∨
    ∃ i j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      mms_pack_slots W ∅ Finset.univ ([i,i,i,j,j,j,k,k].map fun x => (x,false)) := by
  by_contra bad
  have h : Counter W C R := ⟨hd,hr,ok,fun w => bad (.inl w)⟩
  have no : ¬ Goal W := fun w => bad (.inr w)
  have n : Roles a b c d e := ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
  obtain ⟨L,hl,w⟩ := p
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl
  · exact endgame (G := G) h no ⟨a,b,c,d,e,n,w⟩
  · exact endgame h no (from5211 h n w)
  exact endgame h no (from3221 h n w)
