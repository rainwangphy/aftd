import AFTD.Prelude
import AFTD.Kb.Tcs.UlamLongGapExtensions
import AFTD.Kb.Tcs.UlamFiveConflict
import AFTD.Kb.Tcs.UlamTriplePlan
import AFTD.Kb.Tcs.UlamFiveBlocks
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_thick_encoding

Topic: combinatorics   Node: d7249454e1d5

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Use the five-list result ulam_five_blocks on a triple and the colored gap matching of ulam_peel_matching on the full support. See state/campaigns/ulam_anticode_conjecture/thick-4048.md

Let F be a family with pairwise common subsequences of length |C| on n labels partitioned into C and X. Take R of size three inside C and a plan for two orders p,w on R. Suppose G is contained in F, its orders on R equal that of p, and every marked gap of C in each member of G has at least 3|C|L letters of X for positive L. There exists a set T of valid five-list rows on the indexed letters of X such that n^(|C|−3) times |T| is at least L|G|. Every required merge of a row in T is represented by at least L^(|C|−3) words outside F agreeing with w on C.
-/

set_option maxHeartbeats 1800000
open UDeepSlots UBound Finset UFourGaps
open scoped Classical
set_option maxHeartbeats 1600000

namespace UDeepSlots
variable {n d : ℕ} {R X : Pool n} {p w : Word n}

noncomputable def full (F : Fam n) (P : Plan p w R) (D : Labels n d X)
    (C : Pool n) (L : ℕ) : Finset (Shape d) :=
  let B := cylinder w (univ \ C) \ F
  (B.image (UDeepSlots.code P D)).filter fun s =>
    L ^ (C.card-R.card) ≤ (B.filter fun b => UDeepSlots.code P D b = s).card

lemma full_size (F : Fam n) (P : Plan p w R) (D : Labels n d X) (C : Pool n) (L : ℕ) :
    L ^ (C.card-R.card) * (full F P D C L).card ≤ (cylinder w (univ \ C) \ F).card := by
  let B := cylinder w (univ \ C) \ F
  let key := UDeepSlots.code P D
  let J := full F P D C L
  have js : J ⊆ B.image key := filter_subset _ _
  have maps : Set.MapsTo key ↑B ↑(B.image key) := fun b hb => mem_image_of_mem _ hb
  calc
    _ = ∑ _s ∈ J, L ^ (C.card-R.card) := by rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
    _ ≤ ∑ s ∈ J, (B.filter fun b => key b = s).card :=
      sum_le_sum fun _ hs => (mem_filter.mp hs).2
    _ ≤ ∑ s ∈ B.image key, (B.filter fun b => key b = s).card :=
      sum_le_sum_of_subset_of_nonneg js (fun _ _ _ => Nat.zero_le _)
    _ = _ := (card_eq_sum_card_fiberwise maps).symm

end UDeepSlots

lemma ulam_thick_forcing {n d L : ℕ} {R X C : Pool n} {a p w : Word n}
    {P : Plan p w R} {D : Labels n d X} {v : Fin n} {u : Row d}
    (rr : R.card = 3) (sub : R ⊆ C) (dis : Disjoint C X) (cov : C ∪ X = univ)
    (F : Fam n) (ha : Anti F (n-C.card)) (af : a ∈ F) (co : Same a p R)
    (zero : rk a R v = 0) (fit : Fits P D a v u) (lp : 0 < L)
    (thick : ∀ i ≤ R.card + 1, C.card*L ≤ (X.filter fun x => piece a R v x = i).card) :
    Forced (full F P D C L) u := by
  intro e m ord sep
  have rx := dis.mono_left sub
  obtain ⟨b,bw,place,sort,eq⟩ := ulam_wide_output P D rr rx (merged e u) m sep
  have back (i j) (h : u.1 i = u.1 j) (lt : pos a (D.x i) < pos a (D.x j)) :
      pos b (D.x j) < pos b (D.x i) := by
    have key : merged e u j = merged e u i := congrArg (merge e) h.symm
    exact (sort j i key).mpr ((ord j i h.symm).mpr ((fit.2.2 j i h.symm).mpr lt))
  have bad := ulam_five_conflict rr rx co bw zero fit e place back
  have len := thick_merged P D rr e fit _ thick place
  have ext := ulam_long_gap_extensions (L:=L) w b C R X sub dis cov bw len
  let B := cylinder w (univ \ C) \ F
  let S := B.filter fun y => UDeepSlots.code P D y = UDeepSlots.code P D b
  have many : L ^ (C.card - R.card) ≤ S.card := by
    refine ext.trans (card_le_card ?_)
    intro y hy
    obtain ⟨_,yw,yb⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_cylinder.mpr (by simpa using yw),?_⟩,
      code_same P D yb⟩
    intro yf
    have lim := dist_of_lcs (ha a af y yf)
    have same : UBound.dist y b (R ∪ X) ≤ 0 := by
      simpa using UBound.dist_le (U:=∅) (show Same y b ((R ∪ X) \ ∅) by simpa using yb)
    have tri := dist_triangle a y b (R ∪ X)
    have mono := dist_mono a y (subset_univ (R ∪ X))
    have nsz := card_union_of_disjoint dis
    rw [cov,card_univ,Fintype.card_fin] at nsz
    rw [card_union_of_disjoint rx] at bad
    omega
  rw [← eq]
  obtain ⟨y,hy⟩ := card_pos.mp (lt_of_lt_of_le (pow_pos lp _) many)
  exact mem_filter.mpr ⟨mem_image.mpr ⟨y,(mem_filter.mp hy).1,(mem_filter.mp hy).2⟩,many⟩

open UDeepSlots Finset UBound UFourGaps
open scoped Classical
set_option maxHeartbeats 1600000

namespace UDeepSlots

lemma labels {n : ℕ} (X : Pool n) : Nonempty (Labels n X.card X) := by
  let e := X.equivFin.symm
  refine ⟨⟨fun i => (e i).val, fun i j h => e.injective (Subtype.ext h),fun i => (e i).property,?_⟩⟩
  intro y hy
  exact ⟨X.equivFin ⟨y,hy⟩,congrArg Subtype.val (X.equivFin.symm_apply_apply ⟨y,hy⟩)⟩

end UDeepSlots

theorem ulam_thick_encoding {n d L : ℕ} {R X C : Pool n} {p w : Word n}
    (P : Plan p w R) (D : Labels n d X)
    (rr : R.card = 3) (sub : R ⊆ C) (dis : Disjoint C X) (cov : C ∪ X = univ)
    (F : Fam n) (ha : Anti F (n-C.card)) (G : Fam n) (gf : G ⊆ F)
    (co : ∀ a ∈ G, Same a p R) (lp : 0 < L)
    (thick : ∀ a ∈ G, ∀ i ≤ C.card, 3*(C.card*L) ≤ (gap a C X i).card) :
    ∃ T : Finset (Row d), L * G.card ≤ n^(C.card-R.card) * T.card ∧
      ∀ u ∈ T, Valid u ∧ Forced (full F P D C L) u := by
  classical
  have rx := dis.mono_left sub
  have cuts (a : ↥G) := ulam_thick_cuts a.val R X rx
    (thick_sub a.val C R X sub dis (thick a.val a.property))
  choose V vx nv vc using cuts
  let I := (univ : Finset ↥G).sigma V
  have size : L * G.card ≤ I.card := by
    have t : 1 ≤ C.card := by have := card_le_card sub; omega
    have le (a : ↥G) : L ≤ (V a).card :=
      (Nat.le_mul_of_pos_left L t).trans (nv a)
    unfold I
    rw [card_sigma]
    simpa [Nat.mul_comm] using
      (sum_le_sum (s := (univ : Finset ↥G)) (fun a _ => le a))
  let a (z : ↥I) := z.val.1.val
  let v (z : ↥I) := z.val.2
  have ag (z : ↥I) : a z ∈ G := z.val.1.property
  have mem (z : ↥I) : v z ∈ V z.val.1 := (mem_sigma.mp z.property).2
  have x (z : ↥I) : v z ∈ X := vx _ (mem z)
  have zero (z : ↥I) : rk (a z) R (v z) = 0 := (vc _ _ (mem z)).1
  choose u hu using fun z : ↥I => fits_exists P D (a z) (v z)
  let T := univ.image u
  refine ⟨T,?_,?_⟩
  · let key (z : ↥I) := (fun b : ↥(C \ R) => (a z).symm b.val, u z)
    have bound : (univ : Finset ↥I).card ≤
        ((univ : Finset (↥(C \ R) → Fin n)) ×ˢ T).card := by
      refine card_le_card_of_injOn key (fun z _ => mem_product.mpr
        ⟨mem_univ _,mem_image_of_mem _ (mem_univ _)⟩) ?_
      intro z _ y _ e
      have eu : u z = u y := congrArg Prod.snd e
      have fit : Fits P D (a y) (v y) (u z) := eu.symm ▸ hu y
      have same := (co _ (ag z)).trans (co _ (ag y)).symm
      obtain ⟨eq,ev⟩ := ulam_cut_recovery rr rx same (x z) (x y) (zero z) (zero y) (hu z) fit
      have ea : a z = a y := by
        apply UBound.fill _ _ (C \ R)
        · refine eq.mono ?_
          intro i hi
          rcases mem_union.mp (show i ∈ C ∪ X by rw [cov]; exact mem_univ _) with ic|ix
          · by_cases ir : i ∈ R
            · exact mem_union_left _ ir
            exact ((mem_sdiff.mp hi).2 (mem_sdiff.mpr ⟨ic,ir⟩)).elim
          exact mem_union_right _ ix
        intro i hi
        exact congrArg Fin.val (congrFun (congrArg Prod.fst e) (⟨i,hi⟩ : ↥(C \ R)))
      exact Subtype.ext (Sigma.ext (Subtype.ext ea) (heq_of_eq ev))
    rw [card_univ,Fintype.card_coe,card_product,card_univ,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_coe,card_sdiff_of_subset sub] at bound
    exact size.trans bound
  · intro r hr
    obtain ⟨z,_,rfl⟩ := mem_image.mp hr
    exact ⟨(hu z).1,ulam_thick_forcing rr sub dis cov F ha (gf (ag z)) (co _ (ag z))
      (zero z) (hu z) lp (vc _ _ (mem z)).2⟩
