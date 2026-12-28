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
import AFTD.Kb.GameTheoryEconomics.MmsOppositeThreeOneHit

/-!
# mms_four_two_one_one_fresh_label

Topic: fair_division   Node: bf3341b4a924

Provenance: helper lemma. OP-4106, IN-3060. A necessary condition in the outside-win case of mms_four_two_one_one_to_eight_triple. Compare arXiv:2502.05141 and arXiv:2612.31277 §4.

On a finite ground set five rows have five disjoint classes each with monotone self-dual rules. Every accepted subset of a class wins for its row. Disjoint S,G,H support respectively two d wins and two separate d,c pairs. Disjoint wins A,B in classes i,j of rows a,b lie off S,G,H. A win U within class p of the fifth row e also lies off S,G,H. Let X consist of S and the portion of the union of H,A,B inside any two of the four other e classes. Either there is a rainbow, some three rows have disjoint wins in counts 422 or 332, or i is the unique additional a label accepting X with U compared to X alone.
-/

set_option maxHeartbeats 1200000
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

theorem forcedOn (h : Counter W C R) (no : ¬ EightTriple W) (n : Roles e d c a b)
    (x : P W X [e,e,d,d]) (t : P W T [e,d,c]) (xt : Disjoint X T)
    (y : P W Y [e,e]) (yt : Disjoint Y T) (yx : Disjoint Y X)
    (u : W e U) (ux : Disjoint U X) (ut : Disjoint U T)
    (cover : U ∩ Y ⊆ C a i ∪ C b j) :
    ¬ R a i X ∧ R a i (U ∪ X) ∧ ∀ k, R a k (U ∪ X) → k = i ∨ R a k X := by
  have roles := n
  obtain ⟨ed,ec,ea,eb,dc,da,db,ca,cb,ab⟩ := roles
  have no4 : ¬ P W (univ \ X) (List.replicate 4 a) :=
    fun r => no ⟨a,e,d,ea.symm,da.symm,ed,.inl ((r.join x sdiff_disjoint).up (subset_univ _))⟩
  have no3 : ¬ P W (univ \ (U ∪ X)) (List.replicate 3 a) := by
    intro r
    have three : P W (U ∪ X) [e,e,e,d,d] := (one u).join x ux
    exact no ⟨a,e,d,ea.symm,da.symm,ed,.inr ((r.join three sdiff_disjoint).up (subset_univ _))⟩
  obtain ⟨K,ks,hit,_⟩ := hits (m := 3) h a (U ∪ X) rfl no3
  have force (L : Finset I) (sz : L.card = 2) (win : ∀ k ∈ L, R a k X) :
      i ∉ L ∧ R a i (U ∪ X) ∧ ∀ k, R a k (U ∪ X) → k = i ∨ k ∈ L := by
    let Z := L.biUnion (C a) ∩ X
    have zx : Z ⊆ X := inter_subset_right
    have two : P W Z (List.replicate 2 a) := by
      apply reps.mpr
      apply pick (fun k => C a k ∩ X) sz.ge
        (fun _ _ q => Disjoint.mono inter_subset_left inter_subset_left (h.hd a q))
        (fun k q => h.loc (win k q))
      exact fun _ q => inter_subset_inter (subset_biUnion_of_mem _ q) (Subset.refl _)
    have no4' : ¬ P W (univ \ (Z ∪ Y)) (List.replicate 4 b) := by
      intro r
      have keep : P W (Z ∪ Y) [a,a,e,e] := two.join y (yx.symm.mono_left zx)
      exact no ⟨b,a,e,ab.symm,eb.symm,ea.symm,.inl ((r.join keep sdiff_disjoint).up (subset_univ _))⟩
    obtain ⟨J,jz,active,_⟩ := hits (m := 2) h b (Z ∪ Y) rfl no4'
    obtain ⟨l,hl,nl⟩ := exists_mem_notMem_of_card_lt_card
      (show ({j} : Finset I).card < J.card by simp [jz])
    have lj : l ≠ j := fun e => nl (mem_singleton.mpr e)
    have only (k : I) (wk : R a k (U ∪ X)) : k = i ∨ k ∈ L := by
      by_cases kl : k ∈ L
      · exact .inr kl
      left
      by_contra ki
      have off : Disjoint T (C a k ∩ (U ∪ X)) :=
        (disjoint_union_right.mpr ⟨ut.symm,xt.symm⟩).mono_right inter_subset_right
      have act : R b l (T ∪ (C a k ∩ (U ∪ X))) :=
        h.cover n t (h.loc wk) off subset_union_left (fun _ hm _ => mem_union_right _ hm)
      apply MmsOrientation.intersect (h.rule b l) (active l hl) act
      intro z zb zs zw
      have st : Disjoint (Z ∪ Y) T := disjoint_union_left.mpr ⟨xt.mono_left zx,yt⟩
      obtain ⟨za,zu⟩ := mem_inter.mp ((mem_union.mp zw).resolve_left (disjoint_left.mp st zs))
      rcases mem_union.mp zs with zz|zy
      · have zz' : z ∈ L.biUnion (C a) ∩ X := zz
        obtain ⟨m,hm,zm⟩ := mem_biUnion.mp (mem_inter.mp zz').1
        exact disjoint_left.mp (h.hd a (show k ≠ m from fun he => kl (he.symm ▸ hm))) za zm
      · have zU := (mem_union.mp zu).resolve_right (disjoint_left.mp yx zy)
        rcases mem_union.mp (cover (mem_inter.mpr ⟨zU,zy⟩)) with zi|zj
        · exact disjoint_left.mp (h.hd a ki) za zi
        · exact disjoint_left.mp (h.hd b lj) zb zj
    obtain ⟨k,hk,kl⟩ := exists_mem_notMem_of_card_lt_card (show L.card < K.card by omega)
    have eq : k = i := (only k (hit k hk)).resolve_right kl
    subst k
    exact ⟨kl,hit i hk,only⟩
  obtain ⟨L,sz,win,_⟩ := hits (m := 2) h a X rfl no4
  obtain ⟨il,wi,only⟩ := force L sz win
  refine ⟨?_,wi,fun k wk => (only k wk).imp_right (win k)⟩
  intro old
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < L.card by omega)
  have im : i ≠ m := fun e => il (e.symm ▸ hm)
  have size : ({i,m} : Finset I).card = 2 := by simp [im]
  have both : ∀ k ∈ ({i,m} : Finset I), R a k X := by
    intro k hk
    rcases mem_insert.mp hk with eq|hh
    · exact eq.symm ▸ old
    · exact (mem_singleton.mp hh).symm ▸ win m hm
  exact (force {i,m} size both).1 (mem_insert_self _ _)

variable {D H : Finset α}

lemma fromMixed (h : Counter W C R) (no : ¬ EightTriple W) (n : Roles e d c a b)
    (s : P W S [d,d]) (g : P W G [d,c]) (sg : Disjoint S G)
    (z : P W D [d,c,a,b]) (ds : Disjoint D S) (dg : Disjoint D G)
    (sub : D ⊆ H ∪ (C a i ∪ C b j)) (p : I) (u : W e U) (uc : U ⊆ C e p)
    (uh : Disjoint U H) (us : Disjoint U S) (ug : Disjoint U G)
    (f : Fin 4 → I) (inj : Function.Injective f) (oth : ∀ k, f k ≠ p) :
    let X := (C e (f 0) ∩ D) ∪ (C e (f 1) ∩ D) ∪ S
    ¬ R a i X ∧ R a i (U ∪ X) ∧ ∀ k, R a k (U ∪ X) → k = i ∨ R a k X := by
  have rot : Roles d c a b e := by
    obtain ⟨ed,ec,ea,eb,dc,da,db,ca,cb,ab⟩ := n
    exact ⟨dc,da,db,ed.symm,ca,cb,ec.symm,ab,ea.symm,eb.symm⟩
  have all (l : I) : R e l D := by
    obtain ⟨V,Q,vq,sep,v,q⟩ := (show P W D ([d,c,a] ++ [b]) from z).pieces
    obtain ⟨B,bq,w,_,_⟩ := (show mms_pack_slots W ∅ Q [(b,false)] from q)
    exact h.cover rot v w (sep.mono_right bq) (subset_union_left.trans vq)
      (fun _ hb _ => vq (mem_union_right _ (bq hb)))
  let F (l : I) := C e l ∩ D
  have fw (l : I) : P W (F l) [e] := one (h.loc (all l))
  have fd (l : I) : F l ⊆ D := inter_subset_right
  have diff {l k : I} (lk : l ≠ k) : Disjoint (F l) (F k) :=
    (h.hd e lk).mono inter_subset_left inter_subset_left
  have apart {l k : Fin 4} (lk : l ≠ k) : Disjoint (F (f l)) (F (f k)) :=
    diff (fun eq => lk (inj eq))
  have free (l : Fin 4) : Disjoint U (F (f l)) :=
    (h.hd e (oth l).symm).mono uc inter_subset_left
  let X := F (f 0) ∪ F (f 1) ∪ S
  let T := F (f 2) ∪ G
  let Y := F (f 3) ∪ F p
  have xd : F (f 0) ∪ F (f 1) ⊆ D := union_subset (fd _) (fd _)
  have yd : Y ⊆ D := union_subset (fd _) (fd _)
  have x : P W X [e,e,d,d] :=
    ((fw (f 0)).join (fw (f 1)) (apart (by decide))).join s (ds.mono_left xd)
  have t : P W T [e,d,c] := (fw (f 2)).join g (dg.mono_left (fd _))
  have y : P W Y [e,e] := (fw (f 3)).join (fw p) (diff (oth 3))
  have xt : Disjoint X T := by
    refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨?_,dg.mono_left xd⟩,
      disjoint_union_right.mpr ⟨ds.symm.mono_right (fd _),sg⟩⟩
    exact disjoint_union_left.mpr ⟨apart (by decide),apart (by decide)⟩
  have yf (l : Fin 4) (hl : l ≠ 3) : Disjoint Y (F (f l)) :=
    disjoint_union_left.mpr ⟨apart hl.symm,diff (oth l).symm⟩
  have yt : Disjoint Y T :=
    disjoint_union_right.mpr ⟨yf 2 (by decide),dg.mono_left yd⟩
  have yx : Disjoint Y X := disjoint_union_right.mpr
    ⟨disjoint_union_right.mpr ⟨yf 0 (by decide),yf 1 (by decide)⟩,ds.mono_left yd⟩
  have ux : Disjoint U X := disjoint_union_right.mpr
    ⟨disjoint_union_right.mpr ⟨free 0,free 1⟩,us⟩
  have ut : Disjoint U T := disjoint_union_right.mpr ⟨free 2,ug⟩
  have cov : U ∩ Y ⊆ C a i ∪ C b j := by
    intro w hw
    obtain ⟨wu,wy⟩ := mem_inter.mp hw
    exact (mem_union.mp (sub (yd wy))).resolve_left (disjoint_left.mp uh wu)
  exact forcedOn h no n x t xt y yt yx u ux ut cov
end
end MmsSpares

open MmsSpares MmsNext MmsGuard MmsCube Finset in
theorem mms_four_two_one_one_fresh_label {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    {R : Fin 5 → Fin 5 → Finset α → Prop}
    (hd : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j))
    (ok : ∀ i j X, X ⊆ C i j → R i j X → W i X)
    (d c e a b i j p : Fin 5)
    (ed : e ≠ d) (ec : e ≠ c) (ea : e ≠ a) (eb : e ≠ b)
    (dc : d ≠ c) (da : d ≠ a) (db : d ≠ b) (ca : c ≠ a) (cb : c ≠ b) (ab : a ≠ b)
    (S G H A B U : Finset α)
    (s : mms_pack_slots W ∅ S ([d,d].map fun t => (t,false)))
    (g : mms_pack_slots W ∅ G ([d,c].map fun t => (t,false)))
    (m : mms_pack_slots W ∅ H ([d,c].map fun t => (t,false)))
    (sg : Disjoint S G) (hg : Disjoint H G) (hs : Disjoint H S)
    (asub : A ⊆ C a i) (wa : W a A) (bsub : B ⊆ C b j) (wb : W b B)
    (sep : Disjoint A B) (off : Disjoint (A ∪ B) (H ∪ (S ∪ G)))
    (usub : U ⊆ C e p) (wu : W e U) (away : Disjoint U (H ∪ (S ∪ G)))
    (f : Fin 4 → Fin 5) (inj : Function.Injective f) (oth : ∀ k, f k ≠ p) :
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun t => (t,false)) ∨
    (∃ x y z : Fin 5, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      (mms_pack_slots W ∅ Finset.univ ([x,x,x,x,y,y,z,z].map fun t => (t,false)) ∨
       mms_pack_slots W ∅ Finset.univ ([x,x,x,y,y,y,z,z].map fun t => (t,false)))) ∨
    let D := H ∪ (A ∪ B)
    let X := (C e (f 0) ∩ D) ∪ (C e (f 1) ∩ D) ∪ S
    ¬ R a i X ∧ R a i (U ∪ X) ∧ ∀ k, R a k (U ∪ X) → k = i ∨ R a k X := by
  by_cases r : P W univ [0,1,2,3,4]
  · exact .inl r
  by_cases t : EightTriple W
  · exact .inr (.inl t)
  right
  right
  have h : Counter W C R := ⟨hd,hr,ok,r⟩
  have n : Roles e d c a b := ⟨ed,ec,ea,eb,dc,da,db,ca,cb,ab⟩
  have z : P W (H ∪ (A ∪ B)) [d,c,a,b] :=
    P.join (show P W H [d,c] from m) ((one wa).join (one wb) sep)
      (off.symm.mono_left subset_union_left)
  exact fromMixed h t n s g sg z
    (disjoint_union_left.mpr ⟨hs,off.mono_right (subset_union_left.trans subset_union_right)⟩)
    (disjoint_union_left.mpr ⟨hg,off.mono_right (subset_union_right.trans subset_union_right)⟩)
    (union_subset_union (Subset.refl H) (union_subset_union asub bsub)) p wu usub
    (away.mono_right subset_union_left) (away.mono_right (subset_union_left.trans subset_union_right))
    (away.mono_right (subset_union_right.trans subset_union_right)) f inj oth
