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
import AFTD.Kb.GameTheoryEconomics.MmsTightFiveFourOne
import AFTD.Kb.GameTheoryEconomics.MmsOneSpareFiveFour
import AFTD.Kb.GameTheoryEconomics.MmsDisjointPairsFiveFour

/-!
# mms_spare_strict_or_five_five

Topic: fair_division   Node: 1acb88178835

Provenance: helper lemma. OP-4106, IN-2979. Step toward subadditive_half_mms_five. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. Further steps in the disjoint-pairs condition. See state/campaigns/subadditive_half_mms_five/extras.md and square.md, experiments 83441, 83459 and 83472.

On a finite set each of five rows has five internally disjoint classes, each equipped with a monotone self-dual rule. Wins are arbitrary except that any accepted subset of a class must win for its row. Suppose the five distinct rows are a,b,c,d,e and G supports mutually disjoint wins in counts 3,2,2 on a,b,c. Assume there is no packing giving four each to d,e and one to a. Then there is a rainbow, five wins each on d and e on the full set, or a proper subset of G with a packing giving five to one of d,e and four to the other.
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

def Ten (W : I → Finset α → Prop) (d e : I) := P W univ [d,d,d,d,d,e,e,e,e,e]
def Nine (W : I → Finset α → Prop) (d e : I) (G : Finset α) :=
  P W G [d,d,d,d,d,e,e,e,e] ∨ P W G [e,e,e,e,e,d,d,d,d]

omit [Fintype α] in
theorem flipNine (x : Nine W d e G) : Nine W e d G := Or.symm x

theorem flipTen (x : Ten W d e) : Ten W e d := by
  have perm : ([0,0,0,0,0,1,1,1,1,1] : List I).Perm [1,1,1,1,1,0,0,0,0,0] := by decide
  exact P.shuffle x (perm.map ![d,e,d,e,d])

def Full (C : I → I → Finset α) (R : I → I → Finset α → Prop)
    (d e : I) (T U : Finset α) := ∃ j, ∀ i, Arrow C R d e T U i j

omit [Fintype α] in
theorem flipSpare (s : Spare W d e X) : Spare W e d X := by
  intro S xs p
  have perm : ([1,1,1,1,0,0,0,0] : List I).Perm [0,0,0,0,1,1,1,1] := by decide
  exact s S xs (p.shuffle (perm.map ![d,e,d,e,d]))

theorem tenFrom (h : Counter W C R) (tu : Disjoint T U)
    (f g : I → I) (x : ∀ i, R d i (T ∪ (C e (f i) \ U)))
    (y : ∀ j, R e j (U ∪ (C d (g j) \ T))) (avoid : ∀ i, g (f i) ≠ i) :
    Ten W d e := by
  let D i := C d i ∩ (T ∪ (C e (f i) \ U))
  let E j := C e j ∩ (U ∪ (C d (g j) \ T))
  have dp : P W (univ.biUnion D) (List.replicate 5 d) :=
    reps.mpr ⟨D,fun i => h.loc (x i),fun i => subset_biUnion_of_mem _ (mem_univ i),
      fun _ _ ne => Disjoint.mono inter_subset_left inter_subset_left (h.hd d ne)⟩
  have ep : P W (univ.biUnion E) (List.replicate 5 e) :=
    reps.mpr ⟨E,fun j => h.loc (y j),fun j => subset_biUnion_of_mem _ (mem_univ j),
      fun _ _ ne => Disjoint.mono inter_subset_left inter_subset_left (h.hd e ne)⟩
  have off : Disjoint (univ.biUnion D) (univ.biUnion E) := by
    apply disjoint_left.mpr
    intro z hz hy
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hy
    obtain ⟨di,dx⟩ := mem_inter.mp hi
    obtain ⟨ej,ey⟩ := mem_inter.mp hj
    rcases mem_union.mp dx with r|r <;> rcases mem_union.mp ey with s|s
    · exact disjoint_left.mp tu r s
    · exact (mem_sdiff.mp s).2 r
    · exact (mem_sdiff.mp r).2 s
    · have eq : j = f i := Classical.byContradiction fun ne =>
        disjoint_left.mp (h.hd e ne) ej (mem_sdiff.mp r).1
      subst j
      exact disjoint_left.mp (h.hd d (avoid i)) (mem_sdiff.mp s).1 di
  exact (dp.join ep off).up (subset_univ _)

theorem defect (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (sp : Spare W d e X)
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U)
    (bad : ¬ Arrow C R d e T U i j) :
    ∃ k, k ≠ j ∧ Arrow C R d e T X i k :=
  push h n p sp tu.symm xu xt (reverseAll h n p q tu bad)

theorem opposed (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (sp : Spare W d e X)
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U)
    (bad : ¬ Full C R d e T U) (bad' : ¬ Full C R e d U T) :
    Ten W d e := by
  unfold Full at bad bad'
  push Not at bad bad'
  choose g hg using bad
  choose f hf using bad'
  apply tenFrom h tu.symm f g (fun i => initial h (turnRoles n) q _ _ (hf i))
    (fun j => initial h n p _ _ (hg j))
  intro i eq
  have r := hg (f i)
  rw [eq] at r
  obtain ⟨k,ne,w⟩ := defect h n p q sp tu xt xu r
  exact hf i (step h n q tu.symm xu.symm w ne.symm)


theorem feed (h : Counter W C R) (n : Roles a b c d e) (q : P W U [a,b,c])
    (off : Disjoint U S) (w : ∀ i, R d i S) : Nine W d e (U ∪ S) := by
  have eq : ∀ j, R e j (U ∪ (C d 0 ∩ S)) := fun j =>
    h.cover n q (h.loc (w 0)) (off.mono_right inter_subset_right) subset_union_left
      (fun _ hx _ => mem_union_right _ hx)
  have dp := allBut h 0 (fun i _ => w i)
  have sep : Disjoint (U ∪ (C d 0 ∩ S)) (S \ C d 0) :=
    disjoint_union_left.mpr ⟨off.mono_right sdiff_subset,
      disjoint_sdiff.mono_left inter_subset_left⟩
  exact .inr (((fifth h eq).join dp sep).up
    (union_subset (union_subset_union (Subset.refl _) inter_subset_right)
      (sdiff_subset.trans subset_union_right)))

theorem weakFull (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (sp : Spare W d e X)
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U)
    (col : Full C R d e U T) (sub : T ∪ U ∪ X ⊆ G) :
    ∃ H ⊂ G, Nine W d e H := by
  by_contra! mn
  obtain ⟨j,jw⟩ := col
  have chooseD (i) := push (i := i) h n p sp tu.symm xu xt (fun s _ => jw s)
  have need (z : α) (zx : z ∈ X) :
      ∃ i, z ∈ C d i ∧ ∀ k, Arrow C R d e T X i k → z ∈ C e k := by
    by_contra! free
    have allD (i) : R d i (T ∪ X.erase z) := by
      have get : ∃ k, Arrow C R d e T X i k ∧ (z ∉ C d i ∨ z ∉ C e k) := by
        by_cases zi : z ∈ C d i
        · obtain ⟨k,w,ne⟩ := free i zi
          exact ⟨k,w,.inr ne⟩
        obtain ⟨k,_,w⟩ := chooseD i
        exact ⟨k,w,.inl zi⟩
      obtain ⟨k,w,avoid⟩ := get
      apply (h.rule _ _).1 _ _ _ ((mms_self_dual_local (h.rule d i) _).mpr w)
      intro r hr
      obtain ⟨di,rp⟩ := mem_inter.mp hr
      rcases mem_union.mp rp with t|rx
      · exact mem_union_left _ t
      obtain ⟨xx,ek⟩ := mem_inter.mp rx
      exact mem_union_right _ (mem_erase.mpr ⟨fun eq => avoid.elim
        (fun a => a (eq ▸ di)) (fun b => b (eq ▸ ek)),xx⟩)
    refine mn _ ?_ (feed h n q
      (disjoint_union_right.mpr ⟨tu.symm,xu.symm.mono_right (erase_subset z X)⟩) allD)
    constructor
    · rw [← union_assoc,union_comm U T]
      exact (union_subset_union (Subset.refl _) (erase_subset _ _)).trans sub
    intro inc
    rcases mem_union.mp (inc (sub (mem_union_right _ zx))) with u|v
    · exact disjoint_left.mp xu zx u
    rcases mem_union.mp v with t|w
    · exact disjoint_left.mp xt zx t
    exact (mem_erase.mp w).1 rfl
  have nx : X.Nonempty := by
    by_contra emptyX
    have w (i) : R d i T := by
      obtain ⟨k,_,w⟩ := chooseD i
      simpa [Arrow,not_nonempty_iff_eq_empty.mp emptyX] using w
    have r := feed h n q tu.symm w
    have g : Square W d e univ := by
      rcases r with a|a
      · exact ofLeads (P.up a (subset_univ _))
      exact reverseSquare (ofLeads (P.up a (subset_univ _)))
    exact sp _ (by rw [not_nonempty_iff_eq_empty.mp emptyX]; simp) g
  obtain ⟨z,zx⟩ := nx
  obtain ⟨i,_,must⟩ := need z zx
  obtain ⟨k,_,w⟩ := chooseD i
  have ek : ¬ R e k T := by
    intro hit
    obtain ⟨s,ne,v⟩ := fromHit h n q p sp tu xt xu hit i
    exact disjoint_left.mp (h.hd e ne) (must s v) (must k w)
  obtain ⟨l,_,r⟩ := push (i := k) (j := i) h (turnRoles n) p (flipSpare sp) tu.symm xu xt
    (fun s ne => step h n q tu.symm xu.symm w ne)
  have cell : ∃ y, y ∈ X ∧ y ∈ C d l ∧ y ∈ C e k := by
    by_contra! no
    apply ek
    apply (h.rule _ _).1 _ _ _ ((mms_self_dual_local (h.rule e k) _).mpr r)
    intro y hy
    obtain ⟨ye,yy⟩ := mem_inter.mp hy
    exact (mem_union.mp yy).resolve_right fun g =>
      no y (mem_inter.mp g).1 (mem_inter.mp g).2 ye
  obtain ⟨y,yx,yl,yk⟩ := cell
  obtain ⟨s,ys,must'⟩ := need y yx
  have eq : s = l := Classical.byContradiction fun ne => disjoint_left.mp (h.hd d ne) ys yl
  subst s
  obtain ⟨m,ne,v⟩ := push (i := l) (j := k) h n p sp tu.symm xu xt
    (fun t ne => step h (turnRoles n) q tu.symm xu.symm r ne)
  exact disjoint_left.mp (h.hd e ne) (must' m v) yk


theorem squeeze (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (sp : Spare W d e X)
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U)
    (sub : T ∪ U ∪ X ⊆ G) : Ten W d e ∨ ∃ H ⊂ G, Nine W d e H := by
  by_cases f : Full C R d e U T
  · exact .inr (weakFull h n p q sp tu xt xu f sub)
  by_cases g : Full C R e d T U
  · rw [union_comm T U] at sub
    obtain ⟨H,hs,w⟩ := weakFull h (turnRoles n) q p (flipSpare sp) tu.symm xu xt g sub
    exact .inr ⟨H,hs,flipNine w⟩
  exact .inl (opposed h n q p sp tu.symm xu xt f g)

theorem squeeze322 (h : Counter W C R) (n : Roles a b c d e)
    (p : P W G [a,a,a,b,b,c,c]) (ban : ¬ P W univ [d,d,d,d,e,e,e,e,a]) :
    Ten W d e ∨ ∃ H ⊂ G, Nine W d e H := by
  have perm : ([0,0,0,1,1,2,2] : List I).Perm [0,1,2,0,1,2,0] := by decide
  have raw : P W G ([a,b,c] ++ ([a,b,c] ++ [a])) := p.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨T,M,sub,tm,t,m⟩ := raw.pieces
  obtain ⟨U,X,ux,off,u,x⟩ := m.pieces
  have tu := tm.mono_right (subset_union_left.trans ux)
  have xt := tm.symm.mono_left (subset_union_right.trans ux)
  have sp : Spare W d e X := fun S xs w => ban ((w.join x xs.symm).up (subset_univ _))
  apply squeeze h n t u sp tu xt off.symm
  rw [union_assoc]
  exact (union_subset_union (Subset.refl _) ux).trans sub

end
end MmsSpares

open MmsNext MmsGuard MmsCube MmsSpares

theorem mms_spare_strict_or_five_five {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    {R : Fin 5 → Fin 5 → Finset α → Prop}
    (hd : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j))
    (ok : ∀ i j X, X ⊆ C i j → R i j X → W i X)
    (G : Finset α) (a b c d e : Fin 5)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (p : mms_pack_slots W ∅ G ([a,a,a,b,b,c,c].map fun x => (x,false)))
    (ban : ¬ mms_pack_slots W ∅ Finset.univ ([d,d,d,d,e,e,e,e,a].map fun x => (x,false))) :
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun x => (x,false)) ∨
    mms_pack_slots W ∅ Finset.univ ([d,d,d,d,d,e,e,e,e,e].map fun x => (x,false)) ∨
    ∃ H ⊂ G, mms_pack_slots W ∅ H ([d,d,d,d,d,e,e,e,e].map fun x => (x,false)) ∨
      mms_pack_slots W ∅ H ([e,e,e,e,e,d,d,d,d].map fun x => (x,false)) := by
  by_cases w : P W Finset.univ [0,1,2,3,4]
  · exact .inl w
  have h : Counter W C R := ⟨hd,hr,ok,w⟩
  have n : Roles a b c d e := ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
  exact .inr (squeeze322 (G := G) h n p ban)
