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
import AFTD.Kb.GameTheoryEconomics.MmsThreeThreeTwoStrictExchange
import AFTD.Kb.GameTheoryEconomics.MmsMinimumFiveFourOne
import AFTD.Kb.GameTheoryEconomics.MmsSpareStrictOrFiveFive
import AFTD.Kb.GameTheoryEconomics.MmsDisjointPairsFourFourOne
import AFTD.Kb.GameTheoryEconomics.MmsFourTwoTwoStrictExchange
import AFTD.Kb.GameTheoryEconomics.MmsFiveOrThreeDoubles
import AFTD.Kb.GameTheoryEconomics.MmsDenseMinimumFiveFour

/-!
# mms_dense_grid_of_five_four

Topic: fair_division   Node: 5e9278109326

Provenance: helper lemma. OP-4106, IN-2979. Step toward subadditive_half_mms_five. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. See state/campaigns/subadditive_half_mms_five/density.md and full_grid.md, experiments 83569, 83623 and 83626. Builds on the structural pair argument and subadditive_half_mms_five_pair.

On a finite set each of five rows has five internally disjoint classes, each equipped with a monotone self-dual rule. A win is an accepted subset of one class. Suppose five wins of a and four of a different row b fit disjointly. Then there is a rainbow, a packing of counts 4,2,2 or 3,3,2 on some three distinct rows, or a region leaving at least thirty goods outside and meeting all twenty-five intersections of the classes of two distinct rows.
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
open MmsNarrow


def GridOn (C : I → I → Finset α) (a b : I) (S : Finset α) :=
  ∀ i j, ∃ z ∈ S, z ∈ C a i ∧ z ∈ C b j

def Wide (C : I → I → Finset α) (k : ℕ) :=
  ∃ a b, a ≠ b ∧ ∃ S, GridOn C a b S ∧ k ≤ (univ \ S).card

def Localized (W : I → Finset α → Prop) (C : I → I → Finset α)
    (R : I → I → Finset α → Prop) :=
  ∀ a S, W a S → ∃ i, S ⊆ C a i ∧ R a i S

omit [Fintype α] in
theorem countDisjoint {s : Finset I} {f : I → Finset α}
    (sep : Pairwise fun i j => Disjoint (f i) (f j))
    (M : Finset α) {k : ℕ} (size : ∀ i ∈ s, k ≤ (M ∩ f i).card) :
    s.card * k ≤ M.card := by
  let g := fun i => M ∩ f i
  have di : (s : Set I).PairwiseDisjoint g := fun i _ j _ ne =>
    Disjoint.mono inter_subset_right inter_subset_right (sep ne)
  calc
    s.card * k = ∑ _i ∈ s, k := by simp
    _ ≤ ∑ i ∈ s, (g i).card := sum_le_sum size
    _ = (s.biUnion g).card := (card_biUnion di).symm
    _ ≤ M.card := card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_left)

theorem countGrid (h : Counter W C R) (g : GridOn C a b S) : 25 ≤ S.card := by
  have each (i : I) : 5 ≤ (S ∩ C a i).card := by
    have step : ∀ j ∈ (univ : Finset I), 1 ≤ ((S ∩ C a i) ∩ C b j).card := by
      intro j _
      obtain ⟨z,s,x,y⟩ := g i j
      exact card_pos.mpr ⟨z,mem_inter.mpr ⟨mem_inter.mpr ⟨s,x⟩,y⟩⟩
    simpa [I] using countDisjoint (h.hd b) _ step
  simpa [I] using countDisjoint (s := univ) (k := 5) (h.hd a) S (fun i _ => each i)

theorem fiveClasses (h : Counter W C R) (loc : Localized W C R)
    (p : P W X [a,a,a,a,a]) :
    ∃ f : I → Finset α, (∀ i, W a (f i)) ∧ (∀ i, f i ⊆ X) ∧
      (∀ i, f i ⊆ C a i) ∧ Pairwise fun i j => Disjoint (f i) (f j) := by
  obtain ⟨f,w,s,fd⟩ := (reps (n := 5)).mp p
  choose L inC win using fun i => loc a _ (w i)
  have inj : Function.Injective L := by
    intro i j eq
    by_contra ne
    apply MmsOrientation.intersect (h.rule a (L i)) (win i) (show R a (L i) (f j) by
      rw [eq]; exact win j)
    exact fun _ _ hy hz => disjoint_left.mp (fd ne) hy hz
  let e := Equiv.ofBijective L (Finite.injective_iff_bijective.mp inj)
  refine ⟨fun i => f (e.symm i),fun i => w _,fun i => s _,?_,
    fun i j ne => fd (e.symm.injective.ne ne)⟩
  intro i
  have eq : L (e.symm i) = i := e.apply_symm_apply i
  have q := inC (e.symm i)
  rw [eq] at q
  exact q

theorem keepOne (h : Counter W C R) (no : ¬ EightTriple W)
    (n : Roles a b c d e) (mn : ∀ H ⊂ G, ¬ Nine W d e H)
    (p : P W X [a,a,a,a,b,b,b,b]) (z : W a S)
    (off : Disjoint X S) (sub : X ∪ S ⊆ G) (j : I) : ¬ Disjoint S (C b j) := by
  have perm : ([0,0,0,0,1,1,1,1] : List I).Perm [0,0,1,1,0,0,1,1] := by decide
  have r : P W X ([a,a,b,b] ++ [a,a,b,b]) := p.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨T,U,tu,sep,t,u⟩ := r.pieces
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have two := twoInFour h no ab ac bc u
  have n' : Roles b c a d e := ⟨bc,ab.symm,bd,be,ac.symm,cd,ce,ad,ae,de⟩
  have sw : ([0,0,1,1,2,2] : List I).Perm [1,1,2,2,0,0] := by decide
  have v : P W X [b,b,c,c,a,a] := ((t.join two sep).up tu).shuffle (sw.map ![a,b,c,d,e])
  exact (meetSpare h no n' mn v z off sub).1 j


theorem keepThree (h : Counter W C R) (no : ¬ EightTriple W)
    (n : Roles a b c d e) (mn : ∀ H ⊂ G, ¬ Nine W d e H)
    (x : P W X [a,a,a,b,b]) (y : P W Y [a,a,b,b]) (xy : Disjoint X Y) (sub : X ∪ Y ⊆ G)
    (j : I) : 3 ≤ (X ∩ C a j).card := by
  have bad : ¬ P W (univ \ X) (List.replicate 3 c) := by
    intro p
    have perm : ([2,2,2,0,0,0,1,1] : List I).Perm [0,0,0,2,2,2,1,1] := by decide
    obtain ⟨ab,ac,_,_,bc,_,_,_,_,_⟩ := n
    exact no ⟨a,c,b,ac,ab,bc.symm,.inr
      (((p.join x sdiff_disjoint).shuffle (perm.map ![a,b,c,d,e])).up (subset_univ _))⟩
  obtain ⟨L,len,win,_⟩ := hits (m := 3) h c X rfl bad
  have size (i) (hi : i ∈ L) : 1 ≤ ((X ∩ C a j) ∩ C c i).card := by
    have w := (dense32 h no n mn x y xy sub inter_subset_right inter_subset_left
      (h.loc (win i hi))).1 j
    obtain ⟨z,u,v⟩ := not_disjoint_iff.mp w
    exact card_pos.mpr ⟨z,mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp u).2,v⟩,(mem_inter.mp u).1⟩⟩
  simpa [len] using countDisjoint (h.hd c) _ size

theorem low54 (h : Counter W C R) (no : ¬ EightTriple W)
    (loc : Localized W C R) (n : Roles a b c d e)
    (mn : ∀ H ⊂ G, ¬ Nine W d e H) (p : P W G [a,a,a,a,a,b,b,b,b]) :
    ∃ S, GridOn C a b S ∧ 30 ≤ (univ \ S).card := by
  have raw : P W G ([a,a,a,a,a] ++ [b,b,b,b]) := p
  obtain ⟨A,B,sub,off,x,y⟩ := raw.pieces
  obtain ⟨f,w,s,z,fd⟩ := fiveClasses h loc x
  have allA : univ.biUnion f ⊆ A := biUnion_subset.mpr fun i _ => s i
  have ag := subset_union_left.trans sub
  have bg := subset_union_right.trans sub
  refine ⟨A,?_,?_⟩
  · intro i j
    let L := (univ : Finset I).erase i
    have four : P W (L.biUnion f) [a,a,a,a] :=
      (reps (n := 4)).mpr (subfamily w fd (by simp [L]))
    have la : L.biUnion f ⊆ A := biUnion_subset.mpr fun k _ => s k
    have li : Disjoint (L.biUnion f) (f i) :=
      (disjoint_biUnion_left _ _ _).mpr fun k hk => fd (mem_erase.mp hk).1
    have sep : Disjoint (L.biUnion f ∪ B) (f i) :=
      disjoint_union_left.mpr ⟨li,off.symm.mono_right (s i)⟩
    have inc := union_subset (union_subset (la.trans ag) bg) ((s i).trans ag)
    have meet := keepOne h no n mn (four.join y (off.mono_left la)) (w i) sep inc j
    obtain ⟨r,u,v⟩ := not_disjoint_iff.mp meet
    exact ⟨r,s i u,z i u,v⟩
  have halves : P W B ([b,b] ++ [b,b]) := y
  obtain ⟨T,U,tu,sep,t,u⟩ := halves.pieces
  have tb := subset_union_left.trans tu
  have ub := subset_union_right.trans tu
  have size {T U : Finset α} (tb : T ⊆ B) (ub : U ⊆ B)
      (t : P W T [b,b]) (u : P W U [b,b]) (sep : Disjoint T U)
      (j : I) : 3 ≤ (T ∩ C a j).card := by
    obtain ⟨J,nj,jJ⟩ := (show ∀ j : I, ∃ J : Finset I, J.card = 2 ∧ j ∈ J by
      intro j
      obtain ⟨k,ne⟩ := exists_ne j
      exact ⟨{k,j},by simp [ne],by simp⟩) j
    obtain ⟨R,r,dis,q,v⟩ := MmsRotate.splitTwo (m := 3) w fd J nj rfl
    have ja := subset_union_left.trans (r.trans allA)
    have ra := subset_union_right.trans (r.trans allA)
    have locR : Disjoint R (C a j) := by
      apply disjoint_left.mpr
      intro g gr gc
      obtain ⟨k,_,fk⟩ := mem_biUnion.mp ((subset_union_right.trans r) gr)
      have eq : k = j := Classical.byContradiction fun ne =>
        disjoint_left.mp (h.hd a ne) (z k fk) gc
      subst k
      exact disjoint_left.mp dis (mem_biUnion.mpr ⟨j,jJ,fk⟩) gr
    have sz := keepThree h no n mn (v.join t (off.mono ra tb)) (q.join u (off.mono ja ub))
      (disjoint_union_left.mpr
        ⟨disjoint_union_right.mpr ⟨dis.symm,off.mono ra ub⟩,
          disjoint_union_right.mpr ⟨off.symm.mono tb ja,sep⟩⟩)
      (union_subset (union_subset (ra.trans ag) (tb.trans bg))
        (union_subset (ja.trans ag) (ub.trans bg))) j
    apply sz.trans
    apply card_le_card
    intro g hg
    obtain ⟨g1,g2⟩ := mem_inter.mp hg
    exact mem_inter.mpr ⟨(mem_union.mp g1).resolve_left (fun gr =>
      disjoint_left.mp locR gr g2),g2⟩
  have left : 15 ≤ T.card := by
    simpa [I] using countDisjoint (s := univ) (k := 3) (h.hd a) T (fun j _ => size tb ub t u sep j)
  have right : 15 ≤ U.card := by
    simpa [I] using countDisjoint (s := univ) (k := 3) (h.hd a) U (fun j _ => size ub tb u t sep.symm j)
  have bound : 30 ≤ (T ∪ U).card := by rw [card_union_of_disjoint sep]; omega
  exact bound.trans (card_le_card (subset_sdiff.mpr ⟨subset_univ _,off.symm.mono_left tu⟩))

theorem fromNine (h : Counter W C R) (no : ¬ EightTriple W)
    (loc : Localized W C R) (init : Nine W a b G) (ab : a ≠ b) :
    Wide C 30 := by
  let test := fun S => ∃ i j, i ≠ j ∧ P W S [i,i,i,i,i,j,j,j,j]
  have t : test G := by
    rcases init with x|x
    · exact ⟨a,b,ab,x⟩
    exact ⟨b,a,ab.symm,x⟩
  obtain ⟨M,mg,lo⟩ := exists_min_image ((univ : Finset (Finset α)).filter test) Finset.card
    ⟨G,mem_filter.mpr ⟨mem_univ _,t⟩⟩
  obtain ⟨u,v,uv,p⟩ := (mem_filter.mp mg).2
  obtain ⟨c,d,e,n⟩ := selectThree u v uv
  obtain ⟨cd,ce,cu,cv,de,du,dv,eu,ev,_⟩ := n
  have n' : Roles u v c d e :=
    ⟨uv,cu.symm,du.symm,eu.symm,cv.symm,dv.symm,ev.symm,cd,ce,de⟩
  have mn : ∀ H ⊂ M, ¬ Nine W d e H := by
    intro H hs w
    have q : test H := by
      rcases w with x|x
      · exact ⟨d,e,de,x⟩
      exact ⟨e,d,de.symm,x⟩
    exact not_lt_of_ge (lo H (mem_filter.mpr ⟨mem_univ _,q⟩)) (card_lt_card hs)
  exact ⟨u,v,uv,low54 h no loc n' mn p⟩
end
end MmsSpares


open MmsNext MmsGuard MmsCube MmsSpares

theorem mms_dense_grid_of_five_four {α : Type} [DecidableEq α] [Fintype α]
    {C : Fin 5 → Fin 5 → Finset α} {R : Fin 5 → Fin 5 → Finset α → Prop}
    (hd : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j)) (a b : Fin 5) (ab : a ≠ b) :
    let W := fun i S => ∃ j, S ⊆ C i j ∧ R i j S
    mms_pack_slots W ∅ Finset.univ ([a,a,a,a,a,b,b,b,b].map fun t => (t,false)) →
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun t => (t,false)) ∨
    (∃ u v w : Fin 5, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      (mms_pack_slots W ∅ Finset.univ ([u,u,u,u,v,v,w,w].map fun t => (t,false)) ∨
       mms_pack_slots W ∅ Finset.univ ([u,u,u,v,v,v,w,w].map fun t => (t,false)))) ∨
    ∃ i j : Fin 5, i ≠ j ∧ ∃ S : Finset α,
      (∀ k l, ∃ z ∈ S, z ∈ C i k ∧ z ∈ C j l) ∧ 30 ≤ (Finset.univ \ S).card := by
  intro W p
  by_cases w : P W Finset.univ [0,1,2,3,4]
  · exact .inl w
  have h : Counter W C R := ⟨hd,hr,fun _ j _ s r => ⟨j,s,r⟩,w⟩
  by_cases eight : EightTriple W
  · exact .inr (.inl eight)
  exact .inr (.inr (fromNine (G := Finset.univ) h eight (fun _ _ x => x) (.inl p) ab))
