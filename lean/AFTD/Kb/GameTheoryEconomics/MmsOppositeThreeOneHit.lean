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
# mms_opposite_three_one_hit

Topic: fair_division   Node: 054abb838b51

Provenance: helper lemma. OP-4106, IN-3060. Restriction on the 441 exchange via the 531 construction in the investigation of mms_four_two_one_one_to_eight_triple. Compare arXiv:2502.05141 and arXiv:2612.31277 §4.

On a finite ground set each of five rows has five disjoint classes with monotone self-dual rules. Every accepted subset of a class wins for its row. Two disjoint regions carry three wins of d and one of c, and three of c and one of d, respectively, with another accepted subset of a class of e off both. Either all five rows can win disjointly, some three can win disjointly with counts 422 or 332, or some class of e accepts at least one of the two regions.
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

theorem pairBlock (h : Counter W C R) (no : ¬ EightTriple W) (n : Roles e d c a b)
    (x : P W X [e,e,d,d]) (t : P W T [e,d,c]) (xt : Disjoint X T)
    (y : P W Y [e,e]) (yt : Disjoint Y T) (yx : Disjoint Y X) :
    ∃ L J : Finset I, L.card = 2 ∧ J.card = 2 ∧
      ∀ U : Finset α, W e U → Disjoint U X → Disjoint U T →
      ∃ i ∉ L, ∀ j ∈ J, (U ∩ Y ∩ C a i ∩ C b j).Nonempty := by
  have roles := n
  obtain ⟨ed,ec,ea,eb,dc,da,db,ca,cb,ab⟩ := roles
  have no4 : ¬ P W (univ \ X) (List.replicate 4 a) :=
    fun r => no ⟨a,e,d,ea.symm,da.symm,ed,.inl ((r.join x sdiff_disjoint).up (subset_univ _))⟩
  obtain ⟨L,sz,_,two⟩ := hits (m := 2) h a X rfl no4
  let Z := L.biUnion (C a) ∩ X
  have zx : Z ⊆ X := inter_subset_right
  have no4' : ¬ P W (univ \ (Z ∪ Y)) (List.replicate 4 b) := by
    intro r
    have keep : P W (Z ∪ Y) [a,a,e,e] := two.join y (yx.symm.mono_left zx)
    exact no ⟨b,a,e,ab.symm,eb.symm,ea.symm,.inl ((r.join keep sdiff_disjoint).up (subset_univ _))⟩
  obtain ⟨J,jz,active,_⟩ := hits (m := 2) h b (Z ∪ Y) rfl no4'
  refine ⟨L,J,sz,jz,?_⟩
  intro U u ux ut
  have no3 : ¬ P W (univ \ (U ∪ X)) (List.replicate 3 a) := by
    intro r
    have three : P W (U ∪ X) [e,e,e,d,d] := (one u).join x ux
    exact no ⟨a,e,d,ea.symm,da.symm,ed,.inr ((r.join three sdiff_disjoint).up (subset_univ _))⟩
  obtain ⟨K,ks,hit,_⟩ := hits (m := 3) h a (U ∪ X) rfl no3
  obtain ⟨i,ki,il⟩ := exists_mem_notMem_of_card_lt_card (show L.card < K.card by omega)
  refine ⟨i,il,?_⟩
  intro j hj
  have off : Disjoint T (C a i ∩ (U ∪ X)) :=
    (disjoint_union_right.mpr ⟨ut.symm,xt.symm⟩).mono_right inter_subset_right
  have act : R b j (T ∪ (C a i ∩ (U ∪ X))) :=
    h.cover n t (h.loc (hit i ki)) off subset_union_left
      (fun _ hm _ => mem_union_right _ hm)
  by_contra miss
  apply MmsOrientation.intersect (h.rule b j) (active j hj) act
  intro z zb zs zw
  have st : Disjoint (Z ∪ Y) T := disjoint_union_left.mpr ⟨xt.mono_left zx,yt⟩
  obtain ⟨za,zu⟩ := mem_inter.mp ((mem_union.mp zw).resolve_left (disjoint_left.mp st zs))
  rcases mem_union.mp zs with zz|zy
  · have zz' : z ∈ L.biUnion (C a) ∩ X := zz
    obtain ⟨l,hl,zl⟩ := mem_biUnion.mp (mem_inter.mp zz').1
    exact disjoint_left.mp (h.hd a (show i ≠ l from fun he => il (he.symm ▸ hl))) za zl
  · have zU := (mem_union.mp zu).resolve_right (disjoint_left.mp yx zy)
    exact miss ⟨z,mem_inter.mpr ⟨mem_inter.mpr ⟨mem_inter.mpr ⟨zU,zy⟩,za⟩,zb⟩⟩

theorem tailSlices (h : Counter W C R) (no : ¬ EightTriple W) (n : Roles e d c a b)
    (z : P W S [d,d,d,c]) (silent : ∀ i, ¬ R e i S)
    (p : I) (win : W e V) (side : V ⊆ C e p) (off : Disjoint V S) :
    ∃ J : Finset I, J.card = 2 ∧ ∀ j ∈ J, R e p (S ∪ (V ∩ C b j)) := by
  have raw : P W S ([d,d] ++ [d,c]) := z
  obtain ⟨M,N,mn,sep,m,g⟩ := raw.pieces
  have ms : M ⊆ S := subset_union_left.trans mn
  have ns : N ⊆ S := subset_union_right.trans mn
  let F := univ \ (S ∪ C e p)
  have fs : Disjoint F S := sdiff_disjoint.mono_right subset_union_left
  have fp : Disjoint F (C e p) := sdiff_disjoint.mono_right subset_union_right
  have cr : ((univ : Finset I).erase p).card = 4 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have four : P W F ([e,e] ++ [e,e]) := by
    apply (reps (n := 4)).mpr
    apply pick (fun i => C e i \ S) cr.ge
      (fun _ _ ne => Disjoint.mono sdiff_subset sdiff_subset (h.hd e ne))
    · intro i _
      apply h.ok _ _ _ sdiff_subset
      exact of_not_not (fun w => silent i (((h.rule e i).2 S).mpr w))
    intro i hi
    exact subset_sdiff.mpr ⟨subset_univ _,disjoint_union_right.mpr
      ⟨sdiff_disjoint,(h.hd e (mem_erase.mp hi).1).mono_left sdiff_subset⟩⟩
  obtain ⟨Q,H,qh,oh,q,u⟩ := four.pieces
  have uu : P W H ([e] ++ [e]) := u
  obtain ⟨A,B,ab,oab,v,y⟩ := uu.pieces
  have qf : Q ⊆ F := subset_union_left.trans qh
  have af : A ⊆ F := subset_union_left.trans (ab.trans (subset_union_right.trans qh))
  have bf : B ⊆ F := subset_union_right.trans (ab.trans (subset_union_right.trans qh))
  have x := q.join m (Disjoint.mono qf ms fs)
  have tr := v.join g (Disjoint.mono af ns fs)
  have yy := y.join (one win) (Disjoint.mono bf side fp)
  have xt : Disjoint (Q ∪ M) (A ∪ N) := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨oh.mono_right (subset_union_left.trans ab),Disjoint.mono qf ns fs⟩,
      disjoint_union_right.mpr ⟨Disjoint.mono ms af fs.symm,sep⟩⟩
  have awayX {U : Finset α} (sub : U ⊆ C e p) (us : Disjoint U S) :
      Disjoint U (Q ∪ M) := disjoint_union_right.mpr
        ⟨Disjoint.mono sub qf fp.symm,us.mono_right ms⟩
  have awayT {U : Finset α} (sub : U ⊆ C e p) (us : Disjoint U S) :
      Disjoint U (A ∪ N) := disjoint_union_right.mpr
        ⟨Disjoint.mono sub af fp.symm,us.mono_right ns⟩
  have yt : Disjoint (B ∪ V) (A ∪ N) := disjoint_union_left.mpr ⟨disjoint_union_right.mpr
    ⟨oab.symm,Disjoint.mono bf ns fs⟩,awayT side off⟩
  have yx : Disjoint (B ∪ V) (Q ∪ M) := disjoint_union_left.mpr ⟨disjoint_union_right.mpr
    ⟨oh.symm.mono_left (subset_union_right.trans ab),Disjoint.mono bf ms fs⟩,awayX side off⟩
  obtain ⟨L,J,_,len,w⟩ := pairBlock h no n x tr xt yy yt yx
  refine ⟨J,len,?_⟩
  intro j hj
  apply ((h.rule e p).2 _).mpr
  intro bad
  let U := C e p \ (S ∪ (V ∩ C b j))
  have u' : W e U := h.ok _ _ _ sdiff_subset bad
  have sub : U ⊆ C e p := sdiff_subset
  have us : Disjoint U S := sdiff_disjoint.mono_right subset_union_left
  obtain ⟨_,_,allJ⟩ := w U u' (awayX sub us) (awayT sub us)
  obtain ⟨v,hv⟩ := allJ j hj
  obtain ⟨h1,vb⟩ := mem_inter.mp hv
  obtain ⟨h2,_⟩ := mem_inter.mp h1
  obtain ⟨vu,vy⟩ := mem_inter.mp h2
  have vv := (mem_union.mp vy).resolve_left (fun vs =>
    disjoint_left.mp fp (bf vs) (sub vu))
  exact (mem_sdiff.mp vu).2 (mem_union_right _ (mem_inter.mpr ⟨vv,vb⟩))
end
end MmsSpares

open MmsSpares MmsNext MmsGuard MmsCube Finset in
theorem mms_opposite_three_one_hit {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    {R : Fin 5 → Fin 5 → Finset α → Prop}
    (hd : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j))
    (ok : ∀ i j X, X ⊆ C i j → R i j X → W i X)
    (d c e a b p : Fin 5)
    (ed : e ≠ d) (ec : e ≠ c) (ea : e ≠ a) (eb : e ≠ b)
    (dc : d ≠ c) (da : d ≠ a) (db : d ≠ b) (ca : c ≠ a) (cb : c ≠ b) (ab : a ≠ b)
    (X Y V : Finset α) (xy : Disjoint X Y) (vx : Disjoint V X) (vy : Disjoint V Y)
    (x : mms_pack_slots W ∅ X ([d,d,d,c].map fun i => (i,false)))
    (y : mms_pack_slots W ∅ Y ([c,c,c,d].map fun i => (i,false)))
    (side : V ⊆ C e p) (win : R e p V) :
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun i => (i,false)) ∨
    (∃ i j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (mms_pack_slots W ∅ Finset.univ ([i,i,i,i,j,j,k,k].map fun t => (t,false)) ∨
       mms_pack_slots W ∅ Finset.univ ([i,i,i,j,j,j,k,k].map fun t => (t,false)))) ∨
    ∃ i, R e i X ∨ R e i Y := by
  by_cases r : P W univ [0,1,2,3,4]
  · exact .inl r
  by_cases t : EightTriple W
  · exact .inr (.inl t)
  right
  right
  by_contra! silent
  have h : Counter W C R := ⟨hd,hr,ok,r⟩
  have w := ok _ _ _ side win
  have n : Roles e d c a b := ⟨ed,ec,ea,eb,dc,da,db,ca,cb,ab⟩
  have n' : Roles e c d a b := ⟨ec,ed,ea,eb,dc.symm,ca,cb,da,db,ab⟩
  obtain ⟨J,jz,u⟩ := tailSlices h t n x (fun i => (silent i).1) p w side vx
  obtain ⟨K,kz,v⟩ := tailSlices h t n' y (fun i => (silent i).2) p w side vy
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < J.card by omega)
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (K.erase j).card by
    rw [card_erase_eq_ite]; split <;> omega)
  obtain ⟨kj,km⟩ := mem_erase.mp hk
  have dis : Disjoint (X ∪ (V ∩ C b j)) (Y ∪ (V ∩ C b k)) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨xy,vx.symm.mono_right inter_subset_left⟩,
      disjoint_union_right.mpr ⟨vy.mono_left inter_subset_left,
        Disjoint.mono inter_subset_right inter_subset_right (hd b kj.symm)⟩⟩
  exact MmsOrientation.intersect (hr e p) (u j hj) (v k km)
    (fun _ _ g l => disjoint_left.mp dis g l)
