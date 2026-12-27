import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.MmsProtectedTwoTwoOne
import AFTD.Kb.GameTheoryEconomics.MmsTightThreeTwoOneOne
import AFTD.Kb.GameTheoryEconomics.MmsThreeTightQuota
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsPairOrientationNecessary

/-!
# mms_three_triples_exchange

Topic: fair_division   Node: 79a76fea52c5

Provenance: helper lemma. OP-4106, IN-2979. Step toward subadditive_half_mms_five. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. Strengthen the condition in subadditive_half_mms_pair_orientation for five agents. See state/campaigns/subadditive_half_mms_five/cube.md and experiment 83101.

On a finite set there are five rows with five internally disjoint classes each, each class equipped with a monotone self-dual rule. Wins may be arbitrary except that each subset of a class accepted by its rule must win for the row. Suppose in a pool G three distinct rows have three wins each, all nine disjoint. Then either all five rows can win disjointly on the full set, or in G there are mutually disjoint wins of counts 4,4,1,1 on four distinct rows with a fifth row distinct from them all.
-/

namespace MmsCube
open Finset MmsNext MmsGuard MmsDouble
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {W : I → Finset α → Prop}
    {C : I → I → Finset α} {R : I → I → Finset α → Prop}
    {a b c d e i j k : I} {T U V G S : Finset α}
structure Counter (W : I → Finset α → Prop) (C : I → I → Finset α)
    (R : I → I → Finset α → Prop) [Fintype α] : Prop where
  hd : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k)
  rule : ∀ i j, mms_self_dual (C i j) (R i j)
  ok : ∀ i j X, X ⊆ C i j → R i j X → W i X
  miss : ¬ P W univ [0,1,2,3,4]

def Arrow (C : I → I → Finset α) (R : I → I → Finset α → Prop)
    (d e : I) (T U : Finset α) (i j : I) := R d i (T ∪ (U ∩ C e j))

def Edge (C : I → I → Finset α) (R : I → I → Finset α → Prop)
    (d e : I) (T U : Finset α) :=
  (∀ i j, Arrow C R d e T U i j) ∧ (∀ i j, Arrow C R e d T U i j)

theorem turnRoles (n : Roles a b c d e) : Roles a b c e d := by
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  exact ⟨ab,ac,ae,ad,bc,be,bd,ce,cd,de.symm⟩

variable [Fintype α]

theorem Counter.loc (h : Counter W C R) (x : R d i S) : W d (C d i ∩ S) :=
  h.ok d i _ inter_subset_left ((mms_self_dual_local (h.rule d i) S).mpr x)

theorem Counter.cover (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (w : W d U) (off : Disjoint T U)
    (s : T ⊆ S) (z : ∀ x ∈ U, x ∈ C e j → x ∈ S) : R e j S := by
  apply ((h.rule e j).2 S).mpr
  intro bad
  have no : Disjoint (T ∪ U) (C e j \ S) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    exact hn ((mem_union.mp hx).elim (fun ht => s ht) (fun hu => z x hu hy))
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have q := (p.join (one w) off).join (one (h.ok _ _ _ sdiff_subset bad)) no
  exact h.miss ((q.shuffle (pairwiseOrder ab ac ad ae bc bd be cd ce de)).up (subset_univ _))

theorem initial (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (i j : I) (no : ¬ Arrow C R d e T U i j) :
    R e j (T ∪ (C d i \ U)) := by
  have r : R d i (C d i \ (T ∪ (U ∩ C e j))) :=
    Classical.byContradiction fun z => no (((h.rule d i).2 _).mpr z)
  apply h.cover n p (h.ok d i _ sdiff_subset r)
    (disjoint_sdiff.mono_left subset_union_left) subset_union_left
  intro x hx xe
  obtain ⟨xd,nx⟩ := mem_sdiff.mp hx
  exact mem_union_right _ (mem_sdiff.mpr ⟨xd,fun xu =>
    nx (mem_union_right _ (mem_inter.mpr ⟨xu,xe⟩))⟩)

theorem seed (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (tu : Disjoint T U) :
    Arrow C R d e T U 0 0 ∨ Arrow C R d e U T 1 0 := by
  by_contra! no
  apply MmsOrientation.intersect (h.rule e 0) (initial h n p _ _ no.1) (initial h n q _ _ no.2)
  intro z _ x y
  rcases mem_union.mp x with x|x <;> rcases mem_union.mp y with y|y
  · exact disjoint_left.mp tu x y
  · exact (mem_sdiff.mp y).2 x
  · exact (mem_sdiff.mp x).2 y
  · exact disjoint_left.mp (h.hd d (by decide : (0 : I) ≠ 1)) (mem_sdiff.mp x).1 (mem_sdiff.mp y).1

theorem step (h : Counter W C R) (n : Roles a b c d e)
    (p : P W V [a,b,c]) (vt : Disjoint V T) (vu : Disjoint V U)
    (x : Arrow C R d e T U i j) (kj : k ≠ j) : Arrow C R e d V T k i := by
  have off : Disjoint V (C d i ∩ (T ∪ (U ∩ C e j))) :=
    (disjoint_union_right.mpr ⟨vt,vu.mono_right inter_subset_left⟩).mono_right inter_subset_right
  apply h.cover n p (h.loc x) off subset_union_left
  intro z hz he
  obtain ⟨hd,hz⟩ := mem_inter.mp hz
  have ht := (mem_union.mp hz).resolve_right fun g =>
    disjoint_left.mp (h.hd e kj) he (mem_inter.mp g).2
  exact mem_union_right _ (mem_inter.mpr ⟨ht,hd⟩)

theorem spin (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (r : P W V [a,b,c])
    (tu : Disjoint T U) (tv : Disjoint T V) (uv : Disjoint U V)
    (x : Arrow C R d e T U i j) (l m : I) (mi : m ≠ i) : Arrow C R e d T U l m := by
  have spare : ∀ i j : I, ∃ k : I, k ≠ i ∧ k ≠ j := by decide
  obtain ⟨a',aj,al⟩ := spare j l
  have first := step h n r tv.symm uv.symm x aj
  have second := step h (turnRoles n) q uv tu.symm first mi
  exact step h n p tu tv second al.symm

theorem strong (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (r : P W V [a,b,c])
    (tu : Disjoint T U) (tv : Disjoint T V) (uv : Disjoint U V)
    (x : Arrow C R d e T U i j) : Edge C R d e T U := by
  have spare : ∀ i : I, ∃ k : I, k ≠ i := by decide
  obtain ⟨a',aj⟩ := spare i
  have both (l m : I) : Arrow C R d e T U l m := by
    obtain ⟨k,km⟩ := spare m
    have z := spin h n p q r tu tv uv x k a' aj
    exact spin h (turnRoles n) p q r tu tv uv z l m km.symm
  refine ⟨both,fun l m => ?_⟩
  obtain ⟨k,km⟩ := spare m
  exact spin h n p q r tu tv uv (both k 0) l m km.symm

theorem eitherWay (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (r : P W V [a,b,c])
    (tu : Disjoint T U) (tv : Disjoint T V) (uv : Disjoint U V) :
    Edge C R d e T U ∨ Edge C R d e U T := by
  rcases seed h n p q tu with z|z
  · exact .inl (strong h n p q r tu tv uv z)
  exact .inr (strong h n q p r tu.symm uv tv z)

theorem incoming (h : Counter W C R) (n : Roles a b c d e)
    (p : P W V [a,b,c]) (vt : Disjoint V T) (vu : Disjoint V U)
    (x : Edge C R d e T U) : Edge C R d e V T := by
  have spare : ∀ i : I, ∃ k : I, k ≠ i := by decide
  constructor
  · intro i j
    obtain ⟨k,ki⟩ := spare i
    exact step h (turnRoles n) p vt vu (x.2 j k) ki.symm
  intro i j
  obtain ⟨k,ki⟩ := spare i
  exact step h n p vt vu (x.1 j k) ki.symm

end
end MmsCube

namespace MmsCube
open Finset MmsNext MmsGuard MmsDouble
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {W : I → Finset α → Prop}
    {C : I → I → Finset α} {R : I → I → Finset α → Prop}
    {a b c d e i j k : I} {T U V G S : Finset α}

def Prize (W : I → Finset α → Prop) (G : Finset α) :=
  ∃ a b c d e, Roles a b c d e ∧ P W G [a,a,a,a,b,b,b,b,c,d]

def Ready (W : I → Finset α → Prop) (d e : I) (S : Finset α) :=
  ∃ a b c, Roles d e a b c ∧ P W S [a,b]

theorem unpack {β : Type} {k : ℕ} (W : β → Finset α → Prop)
    (f : Fin k → β) (p : mms_pack_slots W ∅ G (List.ofFn fun i => (f i,false))) :
    ∃ A : Fin k → Finset α, (∀ i, A i ⊆ G ∧ W (f i) (A i)) ∧
      Pairwise fun i j => Disjoint (A i) (A j) := by
  induction k generalizing G with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ k ih =>
    rw [List.ofFn_succ] at p
    obtain ⟨X,x,w,_,q⟩ := p
    obtain ⟨A,z,off⟩ := ih (fun i => f i.succ) q
    have sep (i) : Disjoint (A i) X := sdiff_disjoint.mono_left (z i).1
    refine ⟨Fin.cons X A,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨x,w⟩
      | succ i => exact ⟨(z i).1.trans sdiff_subset,(z i).2⟩
    intro i j ij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (ij rfl).elim
    · exact (sep _).symm
    · exact sep _
    · exact off (fun eq => ij (congrArg Fin.succ eq))

variable [Fintype α]

theorem four (h : Counter W C R) (i j : I) (arrow : ∀ k, Arrow C R d e T U k j) :
    P W ((T ∪ (U ∩ C e j)) \ C d i) [d,d,d,d] := by
  apply (reps (n := 4)).mpr
  apply pick (fun k => C d k ∩ (T ∪ (U ∩ C e j)))
    (show 4 ≤ (univ.erase i).card by simp [I])
    (fun _ _ z => Disjoint.mono inter_subset_left inter_subset_left (h.hd d z))
    (fun k _ => h.loc (arrow k))
  exact fun _ hk => subset_sdiff.mpr
    ⟨inter_subset_right,Disjoint.mono_left inter_subset_left (h.hd d (mem_erase.mp hk).1)⟩

theorem splice (h : Counter W C R) (tu : Disjoint T U)
    (x : Edge C R d e T U) (y : Edge C R d e U V) : P W (T ∪ U ∪ V) [d,d,d,d,e,e,e,e] := by
  have p := four h 0 0 (fun k => x.1 k 0)
  have q := four h 0 0 (fun k => y.2 k 0)
  have off : Disjoint ((T ∪ (U ∩ C e 0)) \ C d 0) ((U ∪ (V ∩ C d 0)) \ C e 0) := by
    apply disjoint_left.mpr
    intro z hz hy
    obtain ⟨uz,nd⟩ := mem_sdiff.mp hz
    obtain ⟨vz,ne⟩ := mem_sdiff.mp hy
    exact disjoint_left.mp tu
      ((mem_union.mp uz).resolve_right (fun g => ne (mem_inter.mp g).2))
      ((mem_union.mp vz).resolve_right (fun g => nd (mem_inter.mp g).2))
  exact (p.join q off).up (union_subset
    (sdiff_subset.trans ((union_subset_union (Subset.refl _) inter_subset_left).trans subset_union_left))
    (sdiff_subset.trans (union_subset (subset_union_right.trans subset_union_left)
      (inter_subset_left.trans subset_union_right))))

theorem cross (h : Counter W C R) (no : ¬ Prize W G)
    (tu : Disjoint T U) (x : Edge C R d e T U) (y : Edge C R d e U V)
    (inc : T ∪ U ∪ V ⊆ G) (ready : Ready W d e (G \ (T ∪ U ∪ V))) : False := by
  obtain ⟨a,b,c,n,p⟩ := ready
  exact no ⟨d,e,a,b,c,n,((splice h tu x y).join p disjoint_sdiff).up
    (union_subset inc sdiff_subset)⟩

theorem changeSide (h : Counter W C R) (no : ¬ Prize W G)
    (tu : Disjoint T U) (x : Edge C R d e T U)
    (y : Edge C R d e U V ∨ Edge C R d e V U)
    (inc : T ∪ U ∪ V ⊆ G) (ready : Ready W d e (G \ (T ∪ U ∪ V))) :
    Edge C R d e V U :=
  y.resolve_left fun w => cross h no tu x w inc ready

end
end MmsCube

namespace MmsCube
open Finset MmsNext MmsGuard MmsDouble
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {W : I → Finset α → Prop}
    {C : I → I → Finset α} {R : I → I → Finset α → Prop}
    {a b c d e i j k : I} {T U V G S : Finset α}

theorem clash (hD : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (rules : ∀ i j, mms_self_dual (C i j) (R i j))
    (tu : Disjoint T U) (tv : Disjoint T V) (uv : Disjoint U V)
    (x : Edge C R d e U T) (y : Edge C R d e V T) : False := by
  apply MmsOrientation.intersect (rules d 0) (x.1 0 0) (y.1 0 1)
  intro z _ g k
  rcases mem_union.mp g with g|g <;> rcases mem_union.mp k with k|k
  · exact disjoint_left.mp uv g k
  · exact disjoint_left.mp tu (mem_inter.mp k).1 g
  · exact disjoint_left.mp tv (mem_inter.mp g).1 k
  · exact disjoint_left.mp (hD e (by decide : (0 : I) ≠ 1)) (mem_inter.mp g).2 (mem_inter.mp k).2

abbrev J := Fin 6
def hand (f : J → Finset α) (i j k : J) := f i ∪ f j ∪ f k

variable [Fintype α]
theorem walk (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W S [a,b,c,a,b,c]) (off : Disjoint T S)
    (inc : T ∪ S ⊆ G) : Prize W G := by
  by_contra no
  obtain ⟨f,z,dd⟩ := unpack (G := S) W (![a,b,c,a,b,c] : J → I) q
  have sub (i j k : J) : hand f i j k ⊆ S :=
    union_subset (union_subset (z i).1 (z j).1) (z k).1
  have sep (i j k : J) := off.mono_right (sub i j k)
  have g (i j k : J) := (sub i j k).trans (subset_union_right.trans inc)
  have tg := subset_union_left.trans inc
  have origin (i j k : J) (ix : i = 0 ∨ i = 3) (jx : j = 1 ∨ j = 4)
      (kx : k = 2 ∨ k = 5) : P W (hand f i j k) [a,b,c] := by
    have diff : i ≠ j ∧ i ≠ k ∧ j ≠ k := by
      rcases ix with rfl|rfl <;> rcases jx with rfl|rfl <;> rcases kx with rfl|rfl <;> decide
    have wi : W a (f i) := by
      rcases ix with rfl|rfl
      · exact (z 0).2
      exact (z 3).2
    have wj : W b (f j) := by
      rcases jx with rfl|rfl
      · exact (z 1).2
      exact (z 4).2
    have wk : W c (f k) := by
      rcases kx with rfl|rfl
      · exact (z 2).2
      exact (z 5).2
    exact ((one wi).join (one wj) (dd diff.1)).join (one wk)
      (disjoint_union_left.mpr ⟨dd diff.2.1,dd diff.2.2⟩)
  have apart (i j k r s t : J)
      (d : i ≠ r ∧ i ≠ s ∧ i ≠ t ∧ j ≠ r ∧ j ≠ s ∧ j ≠ t ∧ k ≠ r ∧ k ≠ s ∧ k ≠ t) :
      Disjoint (hand f i j k) (hand f r s t) := by
    obtain ⟨ir,isx,it,jr,js,jt,kr,ks,kt⟩ := d
    unfold hand
    simp only [disjoint_union_left,disjoint_union_right]
    exact ⟨⟨⟨⟨dd ir,dd jr⟩,dd kr⟩,
        ⟨⟨dd isx,dd js⟩,dd ks⟩⟩,
      ⟨⟨dd it,dd jt⟩,dd kt⟩⟩
  have h0 := origin 0 1 2 (by decide) (by decide) (by decide)
  have h1 := origin 3 1 2 (by decide) (by decide) (by decide)
  have h2 := origin 3 4 2 (by decide) (by decide) (by decide)
  have h3 := origin 3 4 5 (by decide) (by decide) (by decide)
  have h4 := origin 0 4 5 (by decide) (by decide) (by decide)
  have h5 := origin 0 1 5 (by decide) (by decide) (by decide)
  have xy := apart 0 1 2 3 4 5 (by decide)
  have e0 := eitherWay h n p h0 h3 (sep ..) (sep ..) xy
  have e1 := eitherWay h n p h1 h4 (sep ..) (sep ..) (apart 3 1 2 0 4 5 (by decide))
  have e2 := eitherWay h n p h2 h5 (sep ..) (sep ..) (apart 3 4 2 0 1 5 (by decide))
  have e3 := eitherWay h n p h3 h0 (sep ..) (sep ..) xy.symm
  have spare (i j k r s t l m : J)
      (dl : l ≠ i ∧ l ≠ j ∧ l ≠ k ∧ l ≠ r ∧ l ≠ s ∧ l ≠ t)
      (dm : m ≠ i ∧ m ≠ j ∧ m ≠ k ∧ m ≠ r ∧ m ≠ s ∧ m ≠ t)
      (lm : l ≠ m) :
      P W (G \ (hand f i j k ∪ T ∪ hand f r s t))
        [![a,b,c,a,b,c] l,![a,b,c,a,b,c] m] := by
    have keep (u : J) (du : u ≠ i ∧ u ≠ j ∧ u ≠ k ∧ u ≠ r ∧ u ≠ s ∧ u ≠ t) :
        f u ⊆ G \ (hand f i j k ∪ T ∪ hand f r s t) := by
      refine subset_sdiff.mpr ⟨(z u).1.trans (subset_union_right.trans inc),?_⟩
      obtain ⟨ui,uj,uk,ur,us,ut⟩ := du
      unfold hand
      simp only [disjoint_union_right]
      exact ⟨⟨⟨⟨dd ui,dd uj⟩,dd uk⟩,off.symm.mono_left (z u).1⟩,⟨⟨dd ur,dd us⟩,dd ut⟩⟩
    exact ((one (z l).2).join (one (z m).2) (dd lm)).up (union_subset (keep l dl) (keep m dm))
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have na : Roles d e b c a :=
    ⟨de,bd.symm,cd.symm,ad.symm,be.symm,ce.symm,ae.symm,bc,ab.symm,ac.symm⟩
  have nb : Roles d e a c b :=
    ⟨de,ad.symm,cd.symm,bd.symm,ae.symm,ce.symm,be.symm,ac,ab,bc.symm⟩
  have nc : Roles d e a b c :=
    ⟨de,ad.symm,bd.symm,cd.symm,ae.symm,be.symm,ce.symm,ab,ac,bc⟩
  have u (i j k r s t : J) := union_subset (union_subset (g i j k) tg) (g r s t)
  have n : Roles a b c d e := ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
  rcases e0 with x|x
  · have x3 := incoming h n h3 (sep ..).symm xy.symm x
    have x2 := changeSide h no (sep ..).symm x3 e2 (u ..)
      ⟨a,b,c,nc,spare 3 4 5 3 4 2 0 1 (by decide) (by decide) (by decide)⟩
    have x1 := changeSide h no (sep ..).symm x2 e1 (u ..)
      ⟨a,c,b,nb,spare 3 4 2 3 1 2 0 5 (by decide) (by decide) (by decide)⟩
    exact cross h no (sep ..).symm x1 x (u ..)
      ⟨b,c,a,na,spare 3 1 2 0 1 2 4 5 (by decide) (by decide) (by decide)⟩
  have x1 := changeSide h no (sep ..).symm x e1 (u ..)
    ⟨b,c,a,na,spare 0 1 2 3 1 2 4 5 (by decide) (by decide) (by decide)⟩
  have x2 := changeSide h no (sep ..).symm x1 e2 (u ..)
    ⟨a,c,b,nb,spare 3 1 2 3 4 2 0 5 (by decide) (by decide) (by decide)⟩
  have x3 := changeSide h no (sep ..).symm x2 e3 (u ..)
    ⟨a,b,c,nc,spare 3 4 2 3 4 5 0 1 (by decide) (by decide) (by decide)⟩
  exact clash h.hd h.rule (sep ..) (sep ..) xy x x3

theorem exchange (h : Counter W C R) (n : Roles a b c d e)
    (p : P W G [a,a,a,b,b,b,c,c,c]) : Prize W G := by
  have perm : ([0,0,0,1,1,1,2,2,2] : List I).Perm [0,1,2,0,1,2,0,1,2] := by decide
  have s : P W G ([a,b,c] ++ [a,b,c,a,b,c]) := p.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨T,S,sub,off,x,y⟩ := s.pieces
  exact walk h n x y off sub

end
end MmsCube

open Finset MmsNext MmsGuard MmsCube

theorem mms_three_triples_exchange {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    {R : Fin 5 → Fin 5 → Finset α → Prop}
    (hd : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j))
    (ok : ∀ i j X, X ⊆ C i j → R i j X → W i X)
    (G : Finset α) (a b c : Fin 5) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (p : mms_pack_slots W ∅ G ([a,a,a,b,b,b,c,c,c].map fun x => (x,false))) :
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun x => (x,false)) ∨
    ∃ i j k l m : Fin 5, (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ i ≠ m ∧ j ≠ k ∧ j ≠ l ∧ j ≠ m ∧
      k ≠ l ∧ k ≠ m ∧ l ≠ m) ∧
      mms_pack_slots W ∅ G ([i,i,i,i,j,j,j,j,k,l].map fun x => (x,false)) := by
  apply or_iff_not_imp_left.mpr
  intro no
  have h : Counter W C R := ⟨hd,hr,ok,no⟩
  obtain ⟨d,ad,bd,cd⟩ := (show ∀ a b c : I, ∃ d, a ≠ d ∧ b ≠ d ∧ c ≠ d by decide) a b c
  obtain ⟨e,_,ae,be,ce,de⟩ := missing ab ac ad bc bd cd
  have n : Roles a b c d e := ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
  exact exchange h n p
