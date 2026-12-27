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

/-!
# mms_four_two_two_strict_exchange

Topic: fair_division   Node: 376f4fae1cba

Provenance: helper lemma. OP-4106, IN-2979. Step toward subadditive_half_mms_five. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. See state/campaigns/subadditive_half_mms_five/extras.md and seven.md, experiments 83503 and 83504.

On a finite set each of five rows has five internally disjoint classes, each equipped with a monotone self-dual rule. Wins are arbitrary except that any accepted subset of a class must win for its row. For distinct rows a,b,c,d,e suppose disjoint wins a,a,a,a,b,b,c,c fit in G. Then either there are disjoint wins for all five rows, some three distinct rows admit disjoint wins in counts 5,4,1, or a proper subset of G admits a packing of four wins on d, four on e and one on a.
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


def Stock (W : I → Finset α → Prop) (G : Finset α) :=
  ∃ a b c d e, Roles a b c d e ∧ P W G [a,a,a,a,b,b,b,b,c]

def Low (W : I → Finset α → Prop) := ∀ G, ¬ High W G

theorem pushTwoAA (low : Low W) (h : Counter W C R) (n : Roles a b c d e)
    (q : P W U [a,b,c]) (x : P W X [a,a])
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U)
    (wins : ∀ l, l ≠ i → Arrow C R d e T U l j) (r : I) :
    ∃ k, k ≠ j ∧ k ≠ r ∧ Arrow C R d e U X i k := by
  by_contra! no
  have dp := allBut (S := T ∪ (U ∩ C e j)) h i wins
  have ep : P W ((U ∪ (C d i \ X)) \ C e j) [e,e,e] := by
    apply (reps (n := 3)).mpr
    have size := (show ∀ j r : I, 3 ≤ ((univ.erase j).erase r).card by decide) j r
    apply pick (fun k => C e k ∩ (U ∪ (C d i \ X))) size
      (fun _ _ z => Disjoint.mono inter_subset_left inter_subset_left (h.hd e z))
    · intro k hk
      obtain ⟨kr,hk⟩ := mem_erase.mp hk
      exact h.loc (initial h n q i k (no k (mem_erase.mp hk).1 kr))
    exact fun _ hk => subset_sdiff.mpr ⟨inter_subset_right,
      Disjoint.mono_left inter_subset_left (h.hd e (mem_erase.mp (mem_erase.mp hk).2).1)⟩

  have off : Disjoint ((T ∪ (U ∩ C e j)) \ C d i) ((U ∪ (C d i \ X)) \ C e j) := by
    apply disjoint_left.mpr
    intro z hz hy
    obtain ⟨uz,nd⟩ := mem_sdiff.mp hz
    obtain ⟨vz,ne⟩ := mem_sdiff.mp hy
    exact disjoint_left.mp tu
      ((mem_union.mp uz).resolve_right (fun g => ne (mem_inter.mp g).2))
      ((mem_union.mp vz).resolve_right (fun g => nd (mem_sdiff.mp g).1))
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have n' : Roles d e a b c :=
    ⟨de,ad.symm,bd.symm,cd.symm,ae.symm,be.symm,ce.symm,ab,ac,bc⟩
  have sep : Disjoint X (((T ∪ (U ∩ C e j)) \ C d i) ∪ ((U ∪ (C d i \ X)) \ C e j)) :=
    disjoint_union_right.mpr
      ⟨(disjoint_union_right.mpr ⟨xt,xu.mono_right inter_subset_left⟩).mono_right sdiff_subset,
        (disjoint_union_right.mpr ⟨xu,disjoint_sdiff⟩).mono_right sdiff_subset⟩
  obtain ⟨H,_,w⟩ := down432 h n' ((dp.join ep off).join x sep.symm)
  exact low H w

theorem propagateAA (low : Low W) (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (x : P W X [a,a])
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U)
    (wins : ∀ l, l ≠ i → Arrow C R d e T U l j) (k : I) : Arrow C R e d T U k i := by
  obtain ⟨l,_,ne,w⟩ := pushTwoAA low h n q x tu xt xu wins k
  exact step h n p tu xt.symm w ne.symm

theorem allArrowsAA (low : Low W) (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (x : P W X [a,a])
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U)
    (wins : ∀ l, l ≠ i → Arrow C R d e T U l j) : Edge C R d e T U := by
  have e0 := propagateAA low h n p q x tu xt xu wins
  have full (k l) : Arrow C R d e T U k l :=
    propagateAA low h (turnRoles n) p q x tu xt xu (fun s _ => e0 s) k
  exact ⟨full,fun k _ => propagateAA low h n p q x tu xt xu (fun s _ => full s 0) k⟩

theorem orient422 (low : Low W) (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (x : P W X [a,a])
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U) :
    Edge C R d e T U ∨ Edge C R d e U T := by
  by_cases f : ∀ i, Arrow C R d e T U i 0
  · exact .inl (allArrowsAA (i := 0) low h n p q x tu xt xu (fun s _ => f s))
  obtain ⟨i,no⟩ := not_forall.mp f
  exact .inr (allArrowsAA low h n q p x tu.symm xu xt (reverseAll h n p q tu no))


theorem goodColumn (F : I → I → Prop) (s : I) (full : ∀ i, F s i)
    (many : ∀ j k l, ∃ i, i ≠ k ∧ i ≠ l ∧ F j i) :
    ∃ i j, ∀ k, k ≠ j → F k i := by
  classical
  have three (j : I) : 3 ≤ (univ.filter (F j)).card := by
    obtain ⟨k,_,_,a⟩ := many j s s
    obtain ⟨l,n,_,b⟩ := many j k k
    obtain ⟨i,r,t,c⟩ := many j k l
    have sub : ({i,l,k} : Finset I) ⊆ univ.filter (F j) := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases hz with rfl|rfl|rfl <;> assumption
    simpa [r,t,n] using card_le_card sub
  have four : ∃ i, 4 ≤ (univ.filter fun k => F k i).card := by
    by_contra! bound
    let f (j i : I) : ℕ := if F j i then 1 else 0
    have big : 17 ≤ ∑ j, ∑ i, f j i := by
      calc
        17 = ∑ j : I, (3 + if j = s then 2 else 0 : ℕ) := by
          simp [sum_add_distrib,I]
        _ ≤ _ := by
          apply sum_le_sum
          intro j _
          by_cases eq : j = s
          · subst j
            simp [f,full,I]
          simpa [f,eq] using three j
    rw [sum_comm] at big
    have small : ∑ i, ∑ j, f j i ≤ ∑ _i : I, (3 : ℕ) := by
      apply sum_le_sum
      intro i _
      have q : (univ.filter fun k => F k i).card ≤ 3 := Nat.le_of_lt_succ (bound i)
      simpa [f] using q
    have : 17 ≤ 15 := by simpa [I] using big.trans small
    omega
  obtain ⟨i,hi⟩ := four
  by_cases yes : ∀ k, F k i
  · exact ⟨i,s,fun k _ => yes k⟩
  obtain ⟨j,nj⟩ := not_forall.mp yes
  refine ⟨i,j,fun k ne => ?_⟩
  by_contra nk
  have sub : (univ.filter fun k => F k i) ⊆ (univ.erase j).erase k := by
    intro a ha
    have fa := (mem_filter.mp ha).2
    exact mem_erase.mpr ⟨fun eq => nk (eq ▸ fa),mem_erase.mpr ⟨fun eq => nj (eq ▸ fa),mem_univ a⟩⟩
  have size := (show ∀ a b : I, a ≠ b → ((univ.erase b).erase a).card < 4 by decide) k j ne
  exact not_lt_of_ge (hi.trans (card_le_card sub)) size

theorem oneHit (low : Low W) (h : Counter W C R) (n : Roles a b c d e)
    (q : P W U [a,b,c]) (y : P W Y [a]) (uy : Disjoint U Y) :
    ∃ j, R e j (U ∪ Y) := by
  by_contra! no
  have ep : P W (univ \ (U ∪ Y)) [e,e,e,e,e] := fifth h fun j =>
    (h.rule e j).1 _ _ (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))
      (not_not.mp (mt ((h.rule e j).2 _).mpr (no j)))
  have perm : ([0,1,2,0] : List I).Perm [0,0,1,2] := by decide
  have aabc : P W (U ∪ Y) [a,a,b,c] := (q.join y uy).shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have n' : Roles e a b c d := ⟨ae.symm,be.symm,ce.symm,de.symm,ab,ac,ad,bc,bd,cd⟩
  exact low _ (from5211 h n' (ep.join aabc sdiff_disjoint))

theorem rotatingRows (n : Roles a b c d e) : Roles d e a b c := by
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  exact ⟨de,ad.symm,bd.symm,cd.symm,ae.symm,be.symm,ce.symm,ab,ac,bc⟩


theorem targetCells (low : Low W) (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (x : P W X [a,a])
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U)
    (ar : Edge C R d e T U) (i j : I) : ∃ z ∈ U, z ∈ C d i ∧ z ∈ C e j := by
  by_contra! missing
  have pos : R d i T := by
    apply (h.rule _ _).1 _ _ _ ((mms_self_dual_local (h.rule d i) _).mpr (ar.1 i j))
    intro z hz
    obtain ⟨zi,zz⟩ := mem_inter.mp hz
    exact (mem_union.mp zz).resolve_right fun w =>
      missing z (mem_inter.mp w).1 zi (mem_inter.mp w).2
  have rev := allArrowsAA (i := 0) (j := i) low h (turnRoles n) q p x tu.symm xu xt
    (fun k _ => h.cover n q (h.loc pos) (tu.symm.mono_right inter_subset_right)
      subset_union_left (fun _ hz _ => mem_union_right _ (mem_inter.mpr (mem_inter.mp hz).symm)))
  have sq := splice h tu ar ⟨rev.2,rev.1⟩
  exact no442 h (rotatingRows n) (sq.join x
    (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨xt.symm,xu.symm⟩,xt.symm⟩))

variable {L M Z : Finset α}

theorem saveCell (h : Counter W C R) (_n : Roles a b c d e)
    (ar : Edge C R d e T U) (i j : I) (extra : ∀ k, k ≠ j → R e k (U ∪ M))
    (aZ : P W Z [a]) (tu : Disjoint T U) (off : Disjoint (T \ C d i) M)
    (zt : Disjoint Z T) (zu : Disjoint Z U) (zm : Disjoint Z M)
    (tg : T ⊆ G) (ug : U ⊆ G) (mg : M ⊆ G) (zg : Z ⊆ G)
    (cell : ∃ z ∈ U, z ∈ C d i ∧ z ∈ C e j) : ∃ H ⊂ G, P W H [d,d,d,d,e,e,e,e,a] := by
  let D := (T ∪ (U ∩ C e j)) \ C d i
  let E := (U ∪ M) \ C e j
  have dp : P W D [d,d,d,d] := four h i j (fun k => ar.1 k j)
  have ep : P W E [e,e,e,e] := allBut h j extra
  have de : Disjoint D E := by
    apply disjoint_left.mpr
    intro z dz ez
    obtain ⟨hd,nd⟩ := mem_sdiff.mp dz
    obtain ⟨he,ne⟩ := mem_sdiff.mp ez
    have zt := (mem_union.mp hd).resolve_right fun w => ne (mem_inter.mp w).2
    exact (mem_union.mp he).elim (disjoint_left.mp tu zt)
      (disjoint_left.mp off (mem_sdiff.mpr ⟨zt,nd⟩))
  have sep : Disjoint (D ∪ E) Z := disjoint_union_left.mpr
    ⟨(disjoint_union_left.mpr ⟨zt.symm,zu.symm.mono_left inter_subset_left⟩).mono_left sdiff_subset,
    (disjoint_union_left.mpr ⟨zu.symm,zm.symm⟩).mono_left sdiff_subset⟩
  refine ⟨D ∪ E ∪ Z,⟨union_subset (union_subset
    (sdiff_subset.trans (union_subset tg (inter_subset_left.trans ug)))
    (sdiff_subset.trans (union_subset ug mg))) zg,?_⟩,
    (dp.join ep de).join aZ sep⟩
  intro sub
  obtain ⟨z,uz,di,ej⟩ := cell
  have z0 := (mem_union.mp (sub (ug uz))).resolve_right (disjoint_left.mp zu.symm uz)
  exact (mem_union.mp z0).elim (fun w => (mem_sdiff.mp w).2 di) (fun w => (mem_sdiff.mp w).2 ej)


theorem pivot422 (low : Low W) (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (x : P W X [a,a])
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U)
    (ar : Edge C R d e T U) (tg : T ⊆ G) (ug : U ⊆ G) (xg : X ⊆ G) :
    ∃ H ⊂ G, P W H [d,d,d,d,e,e,e,e,a] := by
  have pp : P W T ([a] ++ [b,c]) := p
  have xx : P W X ([a] ++ [a]) := x
  obtain ⟨Z,L,zl,zL,z,l⟩ := pp.pieces
  obtain ⟨V,Y,vy,vY,v,y⟩ := xx.pieces
  have zt := subset_union_left.trans zl
  have lt := subset_union_right.trans zl
  have vx := subset_union_left.trans vy
  have yx := subset_union_right.trans vy
  have vl : Disjoint V L := xt.mono vx lt
  have vu : Disjoint (V ∪ L) U :=
    disjoint_union_left.mpr ⟨xu.mono_left vx,tu.mono_left lt⟩
  have zv : Disjoint Z (V ∪ L) :=
    disjoint_union_right.mpr ⟨xt.symm.mono zt vx,zL⟩
  have yv : Disjoint Y (V ∪ L) :=
    disjoint_union_right.mpr ⟨vY.symm,xt.mono yx lt⟩
  have vg : V ∪ L ⊆ G := union_subset (vx.trans xg) (lt.trans tg)
  have cells := targetCells low h n p q x tu xt xu ar
  have alt := orient422 low h n (v.join l vl) q (z.join y (xt.symm.mono zt yx)) vu
    (disjoint_union_left.mpr ⟨zv,yv⟩)
    (disjoint_union_left.mpr ⟨tu.mono_left zt,xu.mono_left yx⟩)
  rcases alt with good|rev
  · obtain ⟨s,hit⟩ := oneHit low h n q y (xu.symm.mono_right yx)
    let F := fun k i => R e k (U ∪ (Y ∪ (X ∩ C d i)))
    have full : ∀ i, F s i := fun i => (h.rule e s).1 _ _
      (union_subset_union (Subset.refl _) subset_union_left) hit
    have many (k j r : I) : ∃ i, i ≠ j ∧ i ≠ r ∧ F k i := by
      obtain ⟨i,m,w,hit'⟩ := pushTwoAA (i := k) (j := j) low h (turnRoles n) q x tu xt xu
        (fun a _ => ar.2 a j) r
      exact ⟨i,m,w,(h.rule e k).1 _ _ (union_subset_union (Subset.refl _) subset_union_right) hit'⟩
    obtain ⟨i,j,cov⟩ := goodColumn F s full many
    have sub : Y ∪ (X ∩ C d i) ⊆ X := union_subset yx inter_subset_left
    exact saveCell (M := Y ∪ (X ∩ C d i)) h n good i j cov z vu
      (disjoint_union_right.mpr ⟨yv.symm.mono_left sdiff_subset,
        sdiff_disjoint.mono_right inter_subset_right⟩)
      zv (tu.mono_left zt) (xt.symm.mono zt sub)
      vg ug (sub.trans xg) (zt.trans tg) (cells i j)
  exact saveCell (M := (V ∪ L) ∩ C d 0) h n ar 0 0 (fun k _ => rev.2 k 0) y tu
    (sdiff_disjoint.mono_right inter_subset_right)
    (xt.mono_left yx) (xu.mono_left yx) (yv.mono_right inter_subset_left)
    tg ug (inter_subset_left.trans vg) (yx.trans xg) (cells 0 0)

theorem down422 (low : Low W) (h : Counter W C R) (n : Roles a b c d e)
    (p : P W G [a,a,a,a,b,b,c,c]) : ∃ H ⊂ G, P W H [d,d,d,d,e,e,e,e,a] := by
  have perm : ([0,0,0,0,1,1,2,2] : List I).Perm [0,1,2,0,1,2,0,0] := by decide
  have raw : P W G ([a,b,c] ++ ([a,b,c] ++ [a,a])) := p.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨T,M,sub,tm,t,m⟩ := raw.pieces
  obtain ⟨U,X,ux,off,u,x⟩ := m.pieces
  have tu := tm.mono_right (subset_union_left.trans ux)
  have xt := tm.symm.mono_left (subset_union_right.trans ux)
  have tg := subset_union_left.trans sub
  have ug := (subset_union_left.trans ux).trans (subset_union_right.trans sub)
  have xg := (subset_union_right.trans ux).trans (subset_union_right.trans sub)
  rcases orient422 low h n t u x tu xt off.symm with ar|ar
  · exact pivot422 low h n t u x tu xt off.symm ar tg ug xg
  exact pivot422 low h n u t x tu.symm off.symm xt ar ug tg xg
end
end MmsSpares

open MmsNext MmsGuard MmsCube MmsSpares

theorem mms_four_two_two_strict_exchange {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    {R : Fin 5 → Fin 5 → Finset α → Prop}
    (hd : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j))
    (ok : ∀ i j X, X ⊆ C i j → R i j X → W i X)
    (G : Finset α) (a b c d e : Fin 5)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (p : mms_pack_slots W ∅ G ([a,a,a,a,b,b,c,c].map fun x => (x,false))) :
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun x => (x,false)) ∨
    (∃ i j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      mms_pack_slots W ∅ Finset.univ ([i,i,i,i,i,j,j,j,j,k].map fun x => (x,false))) ∨
    ∃ H ⊂ G, mms_pack_slots W ∅ H ([d,d,d,d,e,e,e,e,a].map fun x => (x,false)) := by
  by_cases w : P W Finset.univ [0,1,2,3,4]
  · exact .inl w
  have h : Counter W C R := ⟨hd,hr,ok,w⟩
  have n : Roles a b c d e := ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
  right
  apply or_iff_not_imp_left.mpr
  intro bad
  have low : Low W := by
    rintro S ⟨i,j,k,l,m,⟨ij,ik,_,_,jk,_,_,_,_,_⟩,q⟩
    exact bad ⟨i,j,k,ij,ik,jk,q.up (Finset.subset_univ _)⟩
  exact down422 (G := G) low h n p
