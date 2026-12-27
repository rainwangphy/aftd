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
import AFTD.Kb.GameTheoryEconomics.MmsFourFourTwoRainbow

/-!
# mms_one_spare_five_four

Topic: fair_division   Node: 8803c4a08b7e

Provenance: helper lemma. OP-4106, IN-2979. Step toward subadditive_half_mms_five. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. Further steps in the disjoint-pairs condition. See state/campaigns/subadditive_half_mms_five/two_pairs.md and square.md, experiments 83187, 83200, 83211 and 83261.

On a finite set each of five rows has five internally disjoint classes, each equipped with a monotone self-dual rule. Wins are arbitrary except that any accepted subset of a class must win for its row. Suppose a,b,c,d,e are all distinct and a pool G supports mutually disjoint wins of counts (3,3,2,0,0), (4,2,2,0,0) or (2,2,2,1,0) in that order. Then the full set supports five disjoint wins, one per row, or nine disjoint wins with five on d and four on e.
-/

namespace MmsSpares
open MmsCube
open Finset MmsNext MmsGuard MmsDouble
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {W : I → Finset α → Prop}
    {C : I → I → Finset α} {R : I → I → Finset α → Prop}
    {a b c d e i j k : I} {T U V G S : Finset α}
variable {X Y : Finset α} [Fintype α]

def Leads (W : I → Finset α → Prop) (d e : I) : Prop :=
  P W univ [d,d,d,d,d,e,e,e,e]

theorem fifth (h : Counter W C R) (x : ∀ i, R e i S) :
    P W S [e,e,e,e,e] :=
  (reps (n := 5)).mpr ⟨fun i => C e i ∩ S,fun i => h.loc (x i),fun _ => inter_subset_right,
      fun _ _ ne => Disjoint.mono inter_subset_left inter_subset_left (h.hd e ne)⟩

theorem transfer (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (bad : ¬ Leads W e d) : ∃ i, R d i T := by
  by_contra! no
  have w (i) : R d i (C d i \ T) :=
    Classical.byContradiction fun y => no i (((h.rule d i).2 T).mpr y)
  have ep := fifth (S := T ∪ (C d 0 \ T)) (e := e) h
    (fun i => h.cover n p (h.ok d 0 _ sdiff_subset (w 0))
      disjoint_sdiff subset_union_left (fun _ hx _ => mem_union_right _ hx))
  have dp : P W ((univ \ T) \ C d 0) [d,d,d,d] :=
    allBut h 0 (fun i _ => (h.rule _ _).1 _ _
      (sdiff_subset_sdiff (subset_univ _) (Subset.refl _)) (w i))
  have off : Disjoint (T ∪ (C d 0 \ T)) ((univ \ T) \ C d 0) :=
    disjoint_union_left.mpr ⟨disjoint_sdiff.mono_right sdiff_subset,
      disjoint_sdiff.mono_left sdiff_subset⟩
  exact bad ((ep.join dp off).up (subset_univ _))


theorem fromHit (h : Counter W C R) (n : Roles a b c d e)
    (p : P W U [a,b,c]) (q : P W T [a,b,c]) (sp : Spare W d e X)
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U)
    (ej : R e j T) (i : I) : ∃ k, k ≠ j ∧ Arrow C R d e T X i k := by
  apply push h n q sp tu.symm xu xt
  intro l _
  apply h.cover (turnRoles n) p (h.loc ej) (tu.symm.mono_right inter_subset_right) subset_union_left
  exact fun _ hz _ => mem_union_right _ (mem_inter.mpr (mem_inter.mp hz).symm)

theorem uniqueLabel (h : Counter W C R) (tu : Disjoint T U) (xt : Disjoint X T)
    (xu : Disjoint X U) (w : Arrow C R d e T X i j) (v : Arrow C R d e U X i k) :
    j = k := by
  by_contra ne
  apply MmsOrientation.intersect (h.rule d i) w v
  intro z _ x y
  rcases mem_union.mp x with x|x <;> rcases mem_union.mp y with y|y
  · exact disjoint_left.mp tu x y
  · exact disjoint_left.mp xt (mem_inter.mp y).1 x
  · exact disjoint_left.mp xu (mem_inter.mp x).1 y
  exact disjoint_left.mp (h.hd e ne) (mem_inter.mp x).2 (mem_inter.mp y).2

theorem reflect (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (sp : Spare W d e X)
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U)
    (f : I → I) (w : ∀ i, Arrow C R d e T X i (f i))
    (v : ∀ i, Arrow C R d e U X i (f i)) (i : I) :
    ∃ l, f l ≠ f i ∧ Arrow C R e d U X (f i) l := by
  have rev : Spare W e d X := by
    intro S xs r
    have perm : ([1,1,1,1,0,0,0,0] : List I).Perm [0,0,0,0,1,1,1,1] := by decide
    exact sp S xs (r.shuffle (perm.map ![d,e,d,e,d]))
  obtain ⟨l,_,z⟩ := push (i := f i) (j := i) h (turnRoles n) q rev tu xt xu
    (fun s ne => step h n p tu xt.symm (v i) ne)
  obtain ⟨k,ne,t⟩ := push (i := l) (j := f i) h n q sp tu xt xu
    (fun s ne => step h (turnRoles n) p tu xt.symm z ne)
  exact ⟨l,fun eq => ne ((uniqueLabel h tu xt xu (w l) t).symm.trans eq),z⟩

theorem needTwo (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (sp : Spare W d e X)
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U)
    (f : I → I) (w : ∀ i, Arrow C R d e T X i (f i))
    (v : ∀ i, Arrow C R d e U X i (f i)) (bad : ¬ Leads W d e)
    (j : I) : ∃ k, k ≠ j ∧ R e k T := by
  let B i := C d i ∩ (T ∪ (X ∩ C e (f i)))
  let S := univ.biUnion B
  have dp : P W S [d,d,d,d,d] := (reps (n := 5)).mpr
    ⟨B,fun i => h.loc (w i),fun i => subset_biUnion_of_mem _ (mem_univ i),
      fun _ _ ne => Disjoint.mono inter_subset_left inter_subset_left (h.hd d ne)⟩
  by_contra! no
  have ep : P W ((univ \ S) \ C e j) [e,e,e,e] := by
    apply allBut h j
    intro k kj
    by_cases freq : ∃ i, f i = k
    · obtain ⟨i,rfl⟩ := freq
      obtain ⟨l,ne,z⟩ := reflect h n p q sp tu xt xu f w v i
      apply (h.rule e _).1 _ _ _ ((mms_self_dual_local (h.rule e _) _).mpr z)
      apply subset_sdiff.mpr
      refine ⟨subset_univ _,disjoint_left.mpr ?_⟩
      intro t ht hs
      obtain ⟨s,_,b⟩ := mem_biUnion.mp hs
      obtain ⟨ed,u⟩ := mem_inter.mp ht
      obtain ⟨dd,r⟩ := mem_inter.mp b
      rcases mem_union.mp u with u|u <;> rcases mem_union.mp r with r|r
      · exact disjoint_left.mp tu r u
      · exact disjoint_left.mp xu (mem_inter.mp r).1 u
      · exact disjoint_left.mp xt (mem_inter.mp u).1 r
      have eq : s = l := Classical.byContradiction fun sl =>
        disjoint_left.mp (h.hd d sl) dd (mem_inter.mp u).2
      subst s
      exact disjoint_left.mp (h.hd e ne) (mem_inter.mp r).2 ed
    have x : R e k (C e k \ T) :=
      Classical.byContradiction fun yy => no k kj (((h.rule e k).2 _).mpr yy)
    apply (h.rule _ _).1 _ _ _ x
    intro t ht
    obtain ⟨ek,nt⟩ := mem_sdiff.mp ht
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hs
    obtain ⟨s,_,b⟩ := mem_biUnion.mp hs
    have y := (mem_union.mp (mem_inter.mp b).2).resolve_left nt
    exact disjoint_left.mp (h.hd e (fun eq => freq ⟨s,eq⟩)) (mem_inter.mp y).2 ek
  exact bad ((dp.join ep (disjoint_sdiff.mono_right sdiff_subset)).up (subset_univ _))


theorem singleSpare (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (sp : Spare W d e X)
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U) : Leads W d e := by
  by_contra bad
  obtain ⟨j,ej⟩ := transfer h (turnRoles n) p bad
  obtain ⟨k,ek⟩ := transfer h (turnRoles n) q bad
  choose f hf using fromHit h n q p sp tu xt xu ej
  have w (i) := (hf i).2
  have v (i) : Arrow C R d e U X i (f i) := by
    obtain ⟨l,_,z⟩ := fromHit h n p q sp tu.symm xu xt ek i
    rw [uniqueLabel h tu xt xu (w i) z]
    exact z
  have avoidT {r} (t : R e r T) (i) : f i ≠ r := by
    obtain ⟨l,ne,z⟩ := fromHit h n q p sp tu xt xu t i
    exact fun eq => ne ((uniqueLabel h tu.symm xu xt (v i) z).symm.trans eq)
  have avoidU {r} (t : R e r U) (i) : f i ≠ r := by
    obtain ⟨l,ne,z⟩ := fromHit h n p q sp tu.symm xu xt t i
    exact fun eq => ne ((uniqueLabel h tu xt xu (w i) z).symm.trans eq)
  have sep {r s} (t : R e r T) (u : R e s U) : r ≠ s := by
    rintro rfl
    exact MmsOrientation.intersect (h.rule e _) t u (fun _ _ z t => disjoint_left.mp tu z t)
  obtain ⟨j',jj,ej'⟩ := needTwo h n p q sp tu xt xu f w v bad j
  obtain ⟨k',kk,ek'⟩ := needTwo h n q p sp tu.symm xu xt f v w bad k
  obtain ⟨l,diff,_⟩ := reflect h n p q sp tu xt xu f w v 0
  let L : List I := [f l,f 0,j',j,k',k]
  have uniq : L.Nodup := by
    simp only [L,List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
      not_or,not_false_eq_true,and_true]
    exact ⟨⟨diff,avoidT ej' l,avoidT ej l,avoidU ek' l,avoidU ek l⟩,
      ⟨avoidT ej' 0,avoidT ej 0,avoidU ek' 0,avoidU ek 0⟩,⟨jj,sep ej' ek',sep ej' ek⟩,
      ⟨sep ej ek',sep ej ek⟩,kk⟩
  have card := card_le_univ L.toFinset
  rw [List.toFinset_card_of_nodup uniq,Fintype.card_fin] at card
  exact (by decide : ¬ 6 ≤ 5) card

theorem inside (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (bad : ¬ Leads W d e)
    (tu : Disjoint T U) : P W (T ∪ U) [d,d,d,d,e,e,e,e] := by
  by_contra no
  apply bad
  apply singleSpare (X := univ \ (T ∪ U)) h n p q _ tu
    (sdiff_disjoint.mono_right subset_union_left) (sdiff_disjoint.mono_right subset_union_right)
  intro S xs r
  apply no
  apply r.up
  intro t ht
  exact Classical.byContradiction (fun nt =>
    disjoint_left.mp xs (mem_sdiff.mpr ⟨mem_univ _,nt⟩) ht)


theorem two2221 (h : Counter W C R) (n : Roles a b c d e)
    (p : P W G [a,a,b,b,c,c,d]) : Leads W d e := by
  by_contra bad
  have perm : ([0,0,1,1,2,2,3] : List I).Perm [0,1,2,0,1,2,3] := by decide
  have r : P W G ([a,b,c] ++ ([a,b,c] ++ [d])) := p.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨T,M,_,tm,t,m⟩ := r.pieces
  obtain ⟨U,X,ux,off,u,x⟩ := m.pieces
  have v := inside h n t u bad (tm.mono_right (subset_union_left.trans ux))
  have z : Disjoint X (T ∪ U) := disjoint_union_right.mpr
    ⟨tm.symm.mono_left (subset_union_right.trans ux),off.symm⟩
  exact bad ((x.join v z).up (subset_univ _))


theorem extract (h : Counter W C R) (n : Roles a b c d e)
    (p : P W G ([a,b,c] ++ ([a,b,c] ++ [i,j])))
    (endpair : ∀ X, P W X [i,j] → Spare W d e X) : Leads W d e := by
  obtain ⟨T,M,_,tm,t,m⟩ := p.pieces
  obtain ⟨U,X,ux,off,u,x⟩ := m.pieces
  exact singleSpare h n t u (endpair X x) (tm.mono_right (subset_union_left.trans ux))
    (tm.symm.mono_left (subset_union_right.trans ux)) off.symm

theorem pair332 (h : Counter W C R) (n : Roles a b c d e)
    (p : P W G [a,a,a,b,b,b,c,c]) : Leads W d e := by
  have perm : ([0,0,0,1,1,1,2,2] : List I).Perm [0,1,2,0,1,2,0,1] := by decide
  exact extract (i := a) (j := b) h n (p.shuffle (perm.map ![a,b,c,d,e])) (fun _ => mixed h n)

theorem pair422 (h : Counter W C R) (n : Roles a b c d e)
    (p : P W G [a,a,a,a,b,b,c,c]) : Leads W d e := by
  have perm : ([0,0,0,0,1,1,2,2] : List I).Perm [0,1,2,0,1,2,0,0] := by decide
  apply extract (i := a) (j := a) h n (p.shuffle (perm.map ![a,b,c,d,e]))
  intro X x S xs p
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have r : Roles d e a b c :=
    ⟨de,ad.symm,bd.symm,cd.symm,ae.symm,be.symm,ce.symm,ab,ac,bc⟩
  exact no442 h r (p.join x xs.symm)

end
end MmsSpares

open MmsNext MmsGuard MmsCube MmsSpares

theorem mms_one_spare_five_four {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    {R : Fin 5 → Fin 5 → Finset α → Prop}
    (hd : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j))
    (ok : ∀ i j X, X ⊆ C i j → R i j X → W i X)
    (G : Finset α) (a b c d e : Fin 5)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (p : ∃ L ∈ ([[a,a,a,b,b,b,c,c],[a,a,a,a,b,b,c,c],[a,a,b,b,c,c,d]] : List (List (Fin 5))),
      mms_pack_slots W ∅ G (L.map fun x => (x,false))) :
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun x => (x,false)) ∨
    mms_pack_slots W ∅ Finset.univ ([d,d,d,d,d,e,e,e,e].map fun x => (x,false)) := by
  by_cases w : P W Finset.univ [0,1,2,3,4]
  · exact .inl w
  have h : Counter W C R := ⟨hd,hr,ok,w⟩
  have n : Roles a b c d e := ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
  obtain ⟨L,l,v⟩ := p
  simp only [List.mem_cons,List.not_mem_nil,or_false] at l
  rcases l with rfl|rfl|rfl
  · exact .inr (pair332 h n v)
  · exact .inr (pair422 h n v)
  exact .inr (two2221 h n v)
