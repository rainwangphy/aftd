import AFTD.Prelude
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSharpFanUpperBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFanProjectionInequality
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTriangleLoss
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFanMarkerSynchronization
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.Tcs.SplitSidesProjectionLossAndSquares
import AFTD.Kb.Tcs.TwoWeaklyCompatibleProjectedFanMarkers
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTwoBlockUpperBound

/-!
# two_weakly_compatible_fan_projection_credit

Topic: combinatorics   Node: 814882aa112c

Provenance: helper lemma. OP-3554. Extends the projected triangle count using the fan method of AFTD OP-2807 and the split obstruction in arXiv:2612.01710 section 2. See the two-point projection in campaign IN-3552.

Let S be a 2-weakly compatible split system on n labels containing A plus each tag as sides. A has m ≥ 4 elements, the set P of three tags is disjoint from A, and k ≥ 3 residual labels form the rest. Keep any pair K in A. Represent a split by its side with at most one tag. A row is such a side with at least three labels on both sides. A thick row uses at least two points of A and, if tagged, misses at least one point of A. The other rows are thin. For a residual i let r_i be the number of pairs differing only in i among thick rows after forgetting all other residuals, duplicates merged. In each pair take the member without i and restrict it to K and the tags. Count once each resulting set containing one tag and one point of K for which adding i gives no trace of a thin row after the same deletions keeping i, K and the tags. Denote this count by c_i. Suppose also that all peripheral splits are represented. Then r_i ≤ 2(m−2) + c_i at each residual i, without assuming the cardinality bound on any smaller ground set.
-/

set_option maxHeartbeats 2400000
namespace SplitCredit
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitSharp SplitPuncture SplitAccount SplitThree
variable {n : ℕ} {S : Finset (Finset (Fin n))} {i j p q r a b c x y : Fin n}
  {A P K D U V W B C X : Finset (Fin n)}

def Point (A : Finset (Fin n)) (F : Finset (Finset (Fin n))) (x : Fin n) :=
  (∀ y ∈ A, x ≠ y → Sep F x y) ∧ ∃ B ∈ F, B.Nonempty ∧ x ∉ B

def Earlier (F : Finset (Finset (Fin n))) (x y : Fin n) :=
  ∃ B ∈ F, x ∈ B ∧ y ∉ B

structure Marked (A K : Finset (Fin n)) (F : Finset (Finset (Fin n))) (R : Finset (Fin n)) : Prop where
  sub : R ⊆ A \ K
  order : ChainOn A F
  sep : ∀ x ∈ R, ∀ y ∈ K, Sep F x y
  spare : ∀ x ∈ R, (∀ y ∈ K, Earlier F x y) →
    ∃ z ∈ A \ K, z ∉ R ∧ ∀ y ∈ K, Earlier F z y

def first (F : Finset (Finset (Fin n))) (K : Finset (Fin n)) :=
  F.filter (fun B => B.card = 1 ∧ B ⊆ K)

def mid (F : Finset (Finset (Fin n))) (K : Finset (Fin n)) :=
  F.filter (fun B => (B ∩ K).card = 1)

def tax (F : Finset (Finset (Fin n))) (K : Finset (Fin n)) : ℕ :=
  if (mid F K).Nonempty ∧ first F K = ∅ then 1 else 0

noncomputable def Cards (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) (i p : Fin n) :=
  (lastFace S A P i).filter fun W => W ∩ P = {p}

open scoped Classical in
noncomputable def family (S : Finset (Finset (Fin n))) (A P K : Finset (Fin n)) (i p : Fin n) :=
  insert A (((Cards S A P i p).image (fun W => W ∩ A)) ∪
    (K.powerset.filter fun B => B.card = 1 ∧ Hit S A P i p B))
end SplitCredit
namespace SplitCredit
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitSharp SplitPuncture SplitAccount SplitThree
variable {n : ℕ} {A K : Finset (Fin n)}

/-- Prefer a fresh label of K, then a fresh label different from w.
If w is selected, it is the only fresh label at its step. -/
lemma avoid {F : Finset (Finset (Fin n))} (ch : ChainOn A F)
    (ka : K ⊆ A) (sz : K.card = 2) (all : A ∈ F)
    (ne : ∀ B ∈ F, B.Nonempty) (sm : ∀ B ∈ F, B.card = 1 → B ⊆ K) (w : Fin n) :
    ∃ R, Marked A K F R ∧ F.card ≤ R.card + (first F K).card + 1 + tax F K ∧
      (w ∈ R → Point A F w) := by
  classical
  have live : A.Nonempty := card_pos.mp (by have := card_le_card ka; omega)
  letI : Nonempty (Fin n) := ⟨live.choose⟩
  let freshAt (B : Finset (Fin n)) (x : Fin n) :=
    x ∈ B ∧ ∀ D ∈ F, D ⊂ B → x ∉ D
  have pick (B) (hB : B ∈ F) :
      ∃ x, freshAt B x ∧ (∀ y ∈ K, freshAt B y → x ∈ K) ∧
        (x ∉ K → x = w → ∀ y, freshAt B y → y = w) := by
    by_cases h : ∃ y ∈ K, freshAt B y
    · obtain ⟨y,hy,new⟩ := h
      exact ⟨y,new,fun _ _ _ => hy,fun miss => (miss hy).elim⟩
    by_cases alt : ∃ y, freshAt B y ∧ y ≠ w
    · obtain ⟨z,hz,zw⟩ := alt
      exact ⟨z,hz,fun y hy new => (h ⟨y,hy,new⟩).elim,
        fun _ eq => (zw eq).elim⟩
    obtain ⟨x,hx⟩ := SplitThree.fresh ch (ne B hB).ne_empty
    refine ⟨x,hx,fun y hy new => (h ⟨y,hy,new⟩).elim,?_⟩
    intro _ _ y hy
    by_contra yw
    exact alt ⟨y,hy,yw⟩
  choose! f hf prefer forced using pick
  have lower {B D : Finset (Fin n)} (hB : B ∈ F) (hD : D ∈ F)
      (hit : f B ∈ D) : B ⊆ D := by
    rcases ch.2 B hB D hD with l|l
    · exact l
    by_contra miss
    exact (hf B hB).2 D hD ⟨l,miss⟩ hit
  have inj : Set.InjOn f (F : Set (Finset (Fin n))) := by
    intro B hB D hD eq
    exact Subset.antisymm
      (lower hB hD (by rw [eq]; exact (hf D hD).1))
      (lower hD hB (by rw [← eq]; exact (hf B hB).1))
  let I := F.image f
  let R := I \ K
  have sub : R ⊆ A \ K := by
    intro x hx
    obtain ⟨xi,xk⟩ := mem_sdiff.mp hx
    obtain ⟨B,hB,rfl⟩ := mem_image.mp xi
    exact mem_sdiff.mpr ⟨ch.1 B hB (hf B hB).1,xk⟩
  have sep : ∀ x ∈ R, ∀ y ∈ K, Sep F x y := by
    intro x hx y hy
    obtain ⟨xi,xk⟩ := mem_sdiff.mp hx
    obtain ⟨B,hB,rfl⟩ := mem_image.mp xi
    by_cases yb : y ∈ B
    · by_contra bad
      refine xk (prefer B hB y hy ⟨yb,?_⟩)
      intro D hD lt yd
      exact bad ⟨D,hD,Or.inr ⟨yd,(hf B hB).2 D hD lt⟩⟩
    exact ⟨B,hB,Or.inl ⟨(hf B hB).1,yb⟩⟩
  have point : w ∈ R → Point A F w := by
    intro wr
    obtain ⟨wi,wk⟩ := mem_sdiff.mp wr
    obtain ⟨B,hB,e⟩ := mem_image.mp wi
    have wb : w ∈ B := by rw [← e]; exact (hf B hB).1
    have uniqueAt := forced B hB (by rwa [e]) e
    have earlierStep (y : Fin n) (yb : y ∈ B) (wy : w ≠ y) :
        ∃ D ∈ F, y ∈ D ∧ w ∉ D := by
      by_contra bad
      apply wy
      symm
      refine uniqueAt y ⟨yb,?_⟩
      intro D hD lt yd
      have wd : w ∉ D := by rw [← e]; exact (hf B hB).2 D hD lt
      exact bad ⟨D,hD,yd,wd⟩
    constructor
    · intro y _ wy
      by_cases yb : y ∈ B
      · obtain ⟨D,hD,yd,wd⟩ := earlierStep y yb wy
        exact ⟨D,hD,Or.inr ⟨yd,wd⟩⟩
      exact ⟨B,hB,Or.inl ⟨wb,yb⟩⟩
    have lt : ({w} : Finset (Fin n)) ⊂ B := by
      refine ⟨singleton_subset_iff.mpr wb,?_⟩
      intro s
      have eq := Subset.antisymm s (singleton_subset_iff.mpr wb)
      exact wk (sm B hB (by rw [eq,card_singleton]) wb)
    obtain ⟨y,yb,diff⟩ := exists_of_ssubset lt
    obtain ⟨D,hD,_,wd⟩ := earlierStep y yb (fun eq => diff (mem_singleton.mpr eq.symm))
    exact ⟨D,hD,ne D hD,wd⟩
  refine ⟨R,⟨sub,ch,sep,?_⟩,?_,point⟩
  · intro x _ earlier
    obtain ⟨C,hC,minC⟩ := exists_min_image F Finset.card ⟨A,all⟩
    have least (D) (hD : D ∈ F) : C ⊆ D := by
      rcases ch.2 C hC D hD with l|l
      · exact l
      exact (eq_of_subset_of_card_le l (minC D hD)).symm.subset
    have miss (y) (hy : y ∈ K) : y ∉ C := by
      obtain ⟨D,hD,_,yd⟩ := earlier y hy
      exact fun yc => yd (least D hD yc)
    have fc := (hf C hC).1
    have lt : ({f C} : Finset (Fin n)) ⊂ C := by
      refine ⟨singleton_subset_iff.mpr fc,?_⟩
      intro s
      have eq := Subset.antisymm s (singleton_subset_iff.mpr fc)
      exact miss (f C) (sm C hC (by rw [eq,card_singleton]) fc) fc
    obtain ⟨z,hz,diff⟩ := exists_of_ssubset lt
    refine ⟨z,mem_sdiff.mpr ⟨ch.1 C hC hz,fun h => miss z h hz⟩,?_,
      fun y hy => ⟨C,hC,hz,miss y hy⟩⟩
    intro zr
    obtain ⟨B,hB,e⟩ := mem_image.mp (mem_sdiff.mp zr).1
    have eq := Subset.antisymm (lower hB hC (by rwa [e])) (least B hB)
    exact diff (mem_singleton.mpr (e.symm.trans (congrArg f eq)))
  · have count : R.card + (I ∩ K).card = F.card := by
      rw [show R = I \ K from rfl,card_sdiff_add_card_inter]
      exact card_image_of_injOn inj
    have bound : (I ∩ K).card ≤ 2 := (card_le_card inter_subset_right).trans sz.le
    by_cases hm : (mid F K).Nonempty
    · by_cases h : first F K = ∅
      · have ht : tax F K = 1 := by simp [tax,hm,h]
        omega
      have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
      omega
    have full {B : Finset (Fin n)} (hB : B ∈ F) (bk : f B ∈ K) : K ⊆ B := by
      intro y hy
      by_contra yb
      have lt : B ∩ K ⊂ K :=
        ⟨inter_subset_right,fun s => yb (mem_inter.mp (s hy)).1⟩
      have pos := card_pos.mpr (show (B ∩ K).Nonempty from
        ⟨f B,mem_inter.mpr ⟨(hf B hB).1,bk⟩⟩)
      have small := card_lt_card lt
      exact hm ⟨B,mem_filter.mpr ⟨hB,by omega⟩⟩
    have one : (I ∩ K).card ≤ 1 := by
      by_contra! big
      obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp big
      obtain ⟨xi,xk⟩ := mem_inter.mp hx
      obtain ⟨yi,yk⟩ := mem_inter.mp hy
      obtain ⟨B,hB,rfl⟩ := mem_image.mp xi
      obtain ⟨D,hD,rfl⟩ := mem_image.mp yi
      have eq := Subset.antisymm (lower hB hD (full hD yk xk))
        (lower hD hB (full hB xk yk))
      exact xy (congrArg f eq)
    omega

end SplitCredit
namespace SplitCredit
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitSharp SplitPuncture SplitAccount SplitThree
variable {n : ℕ} {S : Finset (Finset (Fin n))} {i j p q r a b c x y : Fin n}
  {A P K D U V W B C X : Finset (Fin n)}

lemma count {F G H : Finset (Finset (Fin n))} {R T L : Finset (Fin n)}
    (m : Marked A K F R) (n' : Marked A K G T) (o : Marked A K H L)
    (uniq : ∀ u ∈ A \ K, ∀ v ∈ A \ K,
      (∀ y ∈ K, Sep F u y ∧ Sep G u y ∧ Sep H u y) →
      (∀ y ∈ K, Sep F v y ∧ Sep G v y ∧ Sep H v y) → u = v)
    (early : ∀ u ∈ A \ K, (∀ y ∈ K, Sep F u y ∧ Sep G u y ∧ Sep H u y) →
      ∀ y ∈ K, Earlier F u y) :
    R.card + T.card + L.card ≤ 2*(A \ K).card := by
  have triple (u : Fin n) (hu : u ∈ (R ∩ T) ∩ L) :
      u ∈ A \ K ∧ ∀ y ∈ K, Sep F u y ∧ Sep G u y ∧ Sep H u y := by
    simp only [mem_inter] at hu
    obtain ⟨⟨hr,ht⟩,hl⟩ := hu
    exact ⟨m.sub hr,fun y hy => ⟨m.sep u hr y hy,n'.sep u ht y hy,o.sep u hl y hy⟩⟩
  have small : ((R ∩ T) ∩ L).card ≤ 1 := by
    by_contra! h
    obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp h
    exact ne (uniq u (triple u hu).1 v (triple v hv).1 (triple u hu).2 (triple v hv).2)
  by_contra! big
  have left : R ∪ T ⊆ A \ K := union_subset m.sub n'.sub
  have right : (R ∩ T) ∪ L ⊆ A \ K :=
    union_subset (fun _ h => m.sub (mem_inter.mp h).1) o.sub
  have u := card_le_card left
  have v := card_le_card right
  have rt := card_union_add_card_inter R T
  have rl := card_union_add_card_inter (R ∩ T) L
  have full₁ : R ∪ T = A \ K := eq_of_subset_of_card_le left (by omega)
  have full₂ : (R ∩ T) ∪ L = A \ K := eq_of_subset_of_card_le right (by omega)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((R ∩ T) ∩ L).card by omega)
  obtain ⟨xa,xs⟩ := triple x hx
  have xr := (mem_inter.mp (mem_inter.mp hx).1).1
  obtain ⟨z,za,zr,ze⟩ := m.spare x xr (early x xa xs)
  have zt : z ∈ T :=
    (mem_union.mp (show z ∈ R ∪ T by rw [full₁]; exact za)).resolve_left zr
  have zl : z ∈ L :=
    (mem_union.mp (show z ∈ (R ∩ T) ∪ L by rw [full₂]; exact za)).resolve_left
      (fun h => zr (mem_inter.mp h).1)
  apply zr
  have eq : x = z := by
    apply uniq x xa z za xs
    intro y hy
    obtain ⟨B,hB,zb,yb⟩ := ze y hy
    exact ⟨⟨B,hB,Or.inl ⟨zb,yb⟩⟩,n'.sep z zt y hy,o.sep z zl y hy⟩
  exact eq ▸ xr

end SplitCredit
namespace SplitCredit
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitSharp SplitPuncture SplitAccount SplitThree
variable {n : ℕ} {S : Finset (Finset (Fin n))} {i j p q r a b c x y : Fin n}
  {A P K D U V W B C X : Finset (Fin n)}

def Ahead (F G H : Finset (Finset (Fin n))) (x y : Fin n) :=
  Earlier F x y ∧ Earlier G x y ∧ Earlier H x y

lemma credit_conflict {F G H : Finset (Finset (Fin n))}
    (f : SplitAccount.Data S A P K) (hi : i ∈ (A ∪ P)ᶜ)
    (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (lf : ∀ B ∈ F, Lift S A P i p B)
    (lg : ∀ B ∈ G, Lift S A P i q B)
    (lh : ∀ B ∈ H, Lift S A P i r B)
    (hx : x ∈ A) (hy : y ∈ A)
    (a : Earlier F x y) (b : Earlier G x y) (c : Earlier H y x) : False := by
  obtain ⟨B,hB,xb,yb⟩ := a
  obtain ⟨C,hC,xc,yc⟩ := b
  obtain ⟨D,hD,yd,xd⟩ := c
  obtain ⟨U,u,iu⟩ := (lf B hB).1
  obtain ⟨V,v,iv⟩ := (lg C hC).1
  obtain ⟨W,w,iw⟩ := (lh D hD).1
  have ra := disjoint_left.mp f.fan.2.1.symm hr
  have noP : p ∉ insert r A := by simp [pr,disjoint_left.mp f.fan.2.1.symm hp]
  have noQ : q ∉ insert r A := by simp [qr,disjoint_left.mp f.fan.2.1.symm hq]
  have noI : i ∉ insert r A := by
    intro m
    rcases mem_insert.mp m with e|s
    · exact mem_compl.mp hi (mem_union_right _ (e.symm ▸ hr))
    · exact mem_compl.mp hi (mem_union_left _ s)
  have out {t : Fin n} {Z : Finset (Fin n)} (m : t ∈ Z) : t ∉ Zᶜ :=
    fun h => mem_compl.mp h m
  exact four (p := r) (q := y) (a := x) (b := q) (c := p) (d := i)
    f.ok (ne_of_mem_of_not_mem hy ra).symm
    (f.fan.2.2 r hr) u.1.flip v.1.flip w.1
    (mem_insert_self _ _) (mem_compl.mpr fun h => pr ((u.tag hr).mp h).symm)
    (mem_compl.mpr fun h => qr ((v.tag hr).mp h).symm) ((w.tag hr).mpr rfl)
    (mem_insert_of_mem hy) (mem_compl.mpr fun h => yb ((u.part hy).mp h))
    (mem_compl.mpr fun h => yc ((v.part hy).mp h)) ((w.part hy).mpr yd)
    (mem_insert_of_mem hx) (out ((u.part hx).mpr xb)) (out ((v.part hx).mpr xc))
    (fun h => xd ((w.part hx).mp h))
    noQ (mem_compl.mpr fun h => pq ((u.tag hq).mp h).symm)
    (out ((v.tag hq).mpr rfl)) (fun h => qr ((w.tag hq).mp h))
    noP (out ((u.tag hp).mpr rfl)) (mem_compl.mpr fun h => pq ((v.tag hp).mp h))
    (fun h => pr ((w.tag hp).mp h))
    noI (out iu) (out iv) iw

lemma credit_block {F G H : Finset (Finset (Fin n))} {z : Fin n}
    (f : SplitAccount.Data S A P K) (hi : i ∈ (A ∪ P)ᶜ)
    (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (cf : ChainOn A F) (cg : ChainOn A G) (ch : ChainOn A H)
    (lf : ∀ B ∈ F, Lift S A P i p B)
    (lg : ∀ B ∈ G, Lift S A P i q B)
    (lh : ∀ B ∈ H, Lift S A P i r B)
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (xy : x ≠ y)
    (a : Ahead F G H x z) (b : Ahead F G H y z) : False := by
  obtain ⟨B,hB,xb,yb,zb⟩ := SplitTriangle.together cf a.1 b.1
  obtain ⟨C,hC,xc,yc,zc⟩ := SplitTriangle.together cg a.2.1 b.2.1
  obtain ⟨D,hD,xd,yd,zd⟩ := SplitTriangle.together ch a.2.2 b.2.2
  obtain ⟨U,u,iu⟩ := (lf B hB).2
  obtain ⟨V,v,iv⟩ := (lg C hC).2
  obtain ⟨W,w,iw⟩ := (lh D hD).1
  have noP : p ∉ insert r A := by simp [pr,disjoint_left.mp f.fan.2.1.symm hp]
  have noQ : q ∉ insert r A := by simp [qr,disjoint_left.mp f.fan.2.1.symm hq]
  have noI : i ∉ insert r A := by
    intro m
    rcases mem_insert.mp m with e|s
    · exact mem_compl.mp hi (mem_union_right _ (e.symm ▸ hr))
    · exact mem_compl.mp hi (mem_union_left _ s)
  exact four (p := x) (q := y) (a := z) (b := p) (c := q) (d := i)
    f.ok xy (f.fan.2.2 r hr) u.1 v.1 w.1
    (mem_insert_of_mem hx) ((u.part hx).mpr xb) ((v.part hx).mpr xc) ((w.part hx).mpr xd)
    (mem_insert_of_mem hy) ((u.part hy).mpr yb) ((v.part hy).mpr yc) ((w.part hy).mpr yd)
    (mem_insert_of_mem hz) (fun h => zb ((u.part hz).mp h))
    (fun h => zc ((v.part hz).mp h)) (fun h => zd ((w.part hz).mp h))
    noP ((u.tag hp).mpr rfl) (fun h => pq ((v.tag hp).mp h)) (fun h => pr ((w.tag hp).mp h))
    noQ (fun h => pq ((u.tag hq).mp h).symm) ((v.tag hq).mpr rfl) (fun h => qr ((w.tag hq).mp h))
    noI iu iv iw

lemma credit_choice {F : Finset (Finset (Fin n))} (s : Sep F x y) :
    Earlier F x y ∨ Earlier F y x := by
  obtain ⟨U,hU,h|h⟩ := s
  · exact Or.inl ⟨U,hU,h⟩
  · exact Or.inr ⟨U,hU,h⟩

lemma order {F G H : Finset (Finset (Fin n))}
    (f : SplitAccount.Data S A P K) (hi : i ∈ (A ∪ P)ᶜ)
    (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (cf : ChainOn A F) (cg : ChainOn A G) (ch : ChainOn A H)
    (lf : ∀ B ∈ F, Lift S A P i p B)
    (lg : ∀ B ∈ G, Lift S A P i q B)
    (lh : ∀ B ∈ H, Lift S A P i r B) :
    (∀ u ∈ A \ K, ∀ v ∈ A \ K,
      (∀ y ∈ K, Sep F u y ∧ Sep G u y ∧ Sep H u y) →
      (∀ y ∈ K, Sep F v y ∧ Sep G v y ∧ Sep H v y) → u = v) ∧
    (∀ u ∈ A \ K, (∀ y ∈ K, Sep F u y ∧ Sep G u y ∧ Sep H u y) →
      ∀ y ∈ K, Ahead F G H u y) := by
  have unanimous (u y : Fin n) (hu : u ∈ A) (hy : y ∈ A)
      (s : Sep F u y ∧ Sep G u y ∧ Sep H u y) :
      Ahead F G H u y ∨ Ahead F G H y u := by
    rcases credit_choice s.1 with a|a <;> rcases credit_choice s.2.1 with b|b <;>
      rcases credit_choice s.2.2 with c|c
    · exact Or.inl ⟨a,b,c⟩
    · exact (credit_conflict f hi hp hq hr pq pr qr lf lg lh hu hy a b c).elim
    · exact (credit_conflict f hi hr hp hq pr.symm qr.symm pq lh lf lg hu hy c a b).elim
    · exact (credit_conflict f hi hq hr hp qr pq.symm pr.symm lg lh lf hy hu b c a).elim
    · exact (credit_conflict f hi hq hr hp qr pq.symm pr.symm lg lh lf hu hy b c a).elim
    · exact (credit_conflict f hi hr hp hq pr.symm qr.symm pq lh lf lg hy hu c a b).elim
    · exact (credit_conflict f hi hp hq hr pq pr qr lf lg lh hy hu a b c).elim
    · exact Or.inr ⟨a,b,c⟩
  have prior (u) (hu : u ∈ A \ K)
      (s : ∀ y ∈ K, Sep F u y ∧ Sep G u y ∧ Sep H u y) (y) (hy : y ∈ K) :
      Ahead F G H u y := by
    obtain ⟨ua,uk⟩ := mem_sdiff.mp hu
    rcases unanimous u y ua (f.ka hy) (s y hy) with t|t
    · exact t
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (K.erase y).card by
      rw [card_erase_of_mem hy,f.sz]; decide)
    obtain ⟨zy,zk⟩ := mem_erase.mp hz
    rcases unanimous u z ua (f.ka zk) (s z zk) with w|w
    · have yz : Ahead F G H y z :=
        ⟨SplitTriangle.before.trans cf t.1 w.1,
          SplitTriangle.before.trans cg t.2.1 w.2.1,
          SplitTriangle.before.trans ch t.2.2 w.2.2⟩
      exact (credit_block f hi hp hq hr pq pr qr cf cg ch lf lg lh
        (f.ka hy) ua (f.ka zk) (ne_of_mem_of_not_mem hy uk) yz w).elim
    exact (credit_block f hi hp hq hr pq pr qr cf cg ch lf lg lh
      (f.ka hy) (f.ka zk) ua zy.symm t w).elim
  refine ⟨?_,prior⟩
  intro u hu v hv s t
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < K.card by rw [f.sz]; decide)
  by_contra uv
  exact credit_block f hi hp hq hr pq pr qr cf cg ch lf lg lh
    (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1 (f.ka hy) uv
    (prior u hu s y hy) (prior v hv t y hy)

end SplitCredit
namespace SplitCredit
open scoped Classical
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitSharp SplitPuncture SplitAccount SplitThree
variable {n : ℕ} {S : Finset (Finset (Fin n))} {i j p q r a b c x y : Fin n}
  {A P K D U V W B C X : Finset (Fin n)}

lemma lifts (f : Data S A P K) (hi : i ∈ (A ∪ P)ᶜ) (id' : i ∉ D)
    (sub : D ⊆ (A ∪ P)ᶜ) (hw : W ∈ face (proj (thick S A P) D) i) :
    ∃ t ∈ P, W ∩ P = {t} ∧ Lift S A P i t (W ∩ A) ∧
      2 ≤ (W ∩ A).card ∧ (W ∩ A).card < A.card := by
  obtain ⟨b,ib,u⟩ := mem_face.mp hw
  obtain ⟨U,hu,eu⟩ := mem_image.mp u
  obtain ⟨V,hv,ev⟩ := mem_image.mp b
  change U \ D = insert i W at eu
  change V \ D = W at ev
  obtain ⟨⟨su,pt,_⟩,lo,up⟩ := mem_thick.mp hu
  have iu := (Spread.lift_mem eu id').mpr (mem_insert_self i W)
  have iv := mt (Spread.lift_mem ev id').mp ib
  have ne := f.fan.blocks f.ok su ⟨i,iu,fun h => mem_compl.mp hi (mem_union_left _ h),
      fun h => mem_compl.mp hi (mem_union_right _ h)⟩ lo
  have one : (U ∩ P).card = 1 := le_antisymm pt (card_pos.mpr ne)
  obtain ⟨t,ht⟩ := card_eq_one.mp one
  have hp : t ∈ P := (mem_inter.mp (show t ∈ U ∩ P by rw [ht]; simp)).2
  have ua := (SplitSharp.trace sub eu).1.trans (ins hi W).1
  have wp := ((SplitSharp.trace sub eu).2.trans (ins hi W).2).symm.trans ht
  rw [← ua]
  exact ⟨t,hp,wp,⟨⟨U,⟨su,ht,rfl⟩,iu⟩,
    V,⟨(mem_thick.mp hv).1.1,(SplitSharp.trace sub ev).2.trans wp,(SplitSharp.trace sub ev).1.trans ua.symm⟩,iv⟩,
    lo,up ne⟩


lemma parts (f : Data S A P K) (hi : i ∈ (A ∪ P)ᶜ) (w : W ∈ Cards S A P i p) :
    Lift S A P i p (W ∩ A) ∧ 2 ≤ (W ∩ A).card ∧ (W ∩ A).card < A.card := by
  obtain ⟨h,e⟩ := mem_filter.mp w
  obtain ⟨t,_,a,k⟩ := lifts f hi (notMem_erase _ _) (erase_subset i _) h
  exact singleton_inj.mp (a.symm.trans e) ▸ k

lemma sub (w : W ∈ lastFace S A P i) : W ⊆ A ∪ P := by
  obtain ⟨h,mi,_⟩ := mem_face.mp w
  obtain ⟨V,_,e⟩ := mem_image.mp h
  intro z hz
  by_contra n
  have r : z ∈ V \ (A ∪ P)ᶜ.erase i := by rwa [e]
  exact (mem_sdiff.mp r).2 (mem_erase.mpr ⟨ne_of_mem_of_not_mem hz mi,mem_compl.mpr n⟩)

lemma family_card (f : Data S A P K) (hi : i ∈ (A ∪ P)ᶜ) (p : Fin n) :
    (family S A P K i p).card =
      (Cards S A P i p).card + (first (family S A P K i p) K).card + 1 := by
  classical
  let L := (Cards S A P i p).image (fun W => W ∩ A)
  let H := K.powerset.filter fun B => B.card = 1 ∧ Hit S A P i p B
  have inj : L.card = (Cards S A P i p).card := by
    apply card_image_of_injOn
    intro V hv W hw e
    obtain ⟨v,t⟩ := mem_filter.mp hv
    obtain ⟨w,u⟩ := mem_filter.mp hw
    change V ∩ A = W ∩ A at e
    rw [← inter_eq_left.mpr (sub v), ← inter_eq_left.mpr (sub w),
      inter_union_distrib_left, inter_union_distrib_left,e,t,u]
  have size (B) (h : B ∈ L) : 2 ≤ B.card ∧ B.card < A.card := by
    obtain ⟨W,w,rfl⟩ := mem_image.mp h
    exact (parts f hi w).2
  have ha := f.ha
  have out : A ∉ L ∪ H := by
    intro h
    rcases mem_union.mp h with h|h
    · exact (lt_irrefl _) (size _ h).2
    have := (mem_filter.mp h).2.1; omega
  have dis : Disjoint L H := by
    refine disjoint_left.mpr ?_
    intro B b e
    have := (size _ b).1
    have := (mem_filter.mp e).2.1
    omega
  have eq : first (family S A P K i p) K = H := by
    ext B
    rw [first,mem_filter]
    change (B ∈ insert A (L ∪ H) ∧ _) ↔ B ∈ H
    constructor
    · rintro ⟨h,b,_⟩
      rcases mem_insert.mp h with rfl|h
      · omega
      exact (mem_union.mp h).resolve_left fun m => by have := (size _ m).1; omega
    intro h
    exact ⟨mem_insert_of_mem (mem_union_right _ h),(mem_filter.mp h).2.1,
      mem_powerset.mp (mem_filter.mp h).1⟩
  rw [eq]
  change (insert A (L ∪ H)).card = _
  rw [card_insert_of_notMem out,card_union_of_disjoint dis,inj]

lemma shifted (f : Data S A P K) (hp : p ∈ P) (h : B ⊆ A)
    (s : Side S (insert p B)) : Fib S A P p B (insert p B) := by
  have pa := disjoint_left.mp f.fan.2.1.symm hp
  refine ⟨s,?_,?_⟩
  · ext z
    have zz : z ∈ B → z ∉ P := fun k => disjoint_left.mp f.fan.2.1 (h k)
    simp only [mem_inter,mem_insert,mem_singleton]
    grind
  ext z
  have zz : z ∈ B → z ∈ A := fun k => h k
  simp only [mem_inter,mem_insert]
  grind

lemma family_lift (f : Data S A P K) (hi : i ∈ (A ∪ P)ᶜ)
    (per : ∀ V : Finset (Fin n), V.card ≤ 2 → Side S V) (hp : p ∈ P)
    (B) (hb : B ∈ family S A P K i p) : Lift S A P i p B := by
  have ia : i ∉ A := fun h => mem_compl.mp hi (mem_union_left _ h)
  have ip : i ∉ P := fun h => mem_compl.mp hi (mem_union_right _ h)
  have ni := ne_of_mem_of_not_mem hp ip
  have nx : i ∉ insert p A := by simp [ia,ni.symm]
  rcases mem_insert.mp hb with e|e
  · subst B
    have upper : Fib S A P p A (P.erase p)ᶜ := by
      refine ⟨(per _ (by rw [card_erase_of_mem hp,f.fan.1])).flip,?_,?_⟩
      · ext z; simp only [mem_inter,mem_compl,mem_erase,mem_singleton]; grind
      exact inter_eq_right.mpr fun _ m =>
        mem_compl.mpr fun l => disjoint_left.mp f.fan.2.1 m (mem_erase.mp l).2
    exact ⟨⟨_,upper,mem_compl.mpr fun h => ip (mem_erase.mp h).2⟩,
      _,shifted f hp (Subset.refl A) (f.fan.2.2 _ hp),nx⟩
  rcases mem_union.mp e with h|h
  · obtain ⟨W,w,rfl⟩ := mem_image.mp h
    exact (parts f hi w).1
  obtain ⟨t,one,l⟩ := mem_filter.mp h
  have le := (mem_powerset.mp t).trans f.ka
  exact ⟨l,_,shifted f hp le (per _ (by have := card_insert_le p B; omega)),
    fun r => nx ((insert_subset_insert p le) r)⟩

lemma family_marked (f : Data S A P K) (hi : i ∈ (A ∪ P)ᶜ)
    (per : ∀ V : Finset (Fin n), V.card ≤ 2 → Side S V) (hp : p ∈ P) (x : Fin n) :
    ∃ R, Marked A K (family S A P K i p) R ∧
      (Cards S A P i p).card ≤ R.card + tax (family S A P K i p) K ∧
      (x ∈ R → Point A (family S A P K i p) x) := by
  have h := family_lift f hi per hp
  have chain : ChainOn A (family S A P K i p) := by
    refine ⟨fun _ m => (h _ m).1.choose_spec.1.sub,?_⟩
    intro B b C c
    obtain ⟨U,u,y⟩ := (h _ b).1
    obtain ⟨V,v,z⟩ := (h _ c).1
    exact u.nestA v f.fan f.ok hi y z
  have lens (B) (hb : B ∈ family S A P K i p) : 2 ≤ B.card ∨ (B.card = 1 ∧ B ⊆ K) := by
    rcases mem_insert.mp hb with e|e
    · rw [e]; exact .inl (le_trans (by decide) f.ha)
    rcases mem_union.mp e with q|q
    · obtain ⟨W,w,rfl⟩ := mem_image.mp q
      exact .inl (parts f hi w).2.1
    exact .inr ⟨(mem_filter.mp q).2.1,mem_powerset.mp (mem_filter.mp q).1⟩
  obtain ⟨R,m,le,pick⟩ := SplitCredit.avoid chain f.ka f.sz (mem_insert_self _ _)
    (fun B b => card_pos.mp (by have := lens B b; omega))
    (fun B b k => ((lens B b).resolve_left (by omega)).2) x
  rw [family_card f hi] at le
  exact ⟨R,m,by omega,pick⟩

end SplitCredit
namespace SplitCredit
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitSharp SplitPuncture SplitAccount SplitThree
variable {n : ℕ} {S T : Finset (Finset (Fin n))} {i j p q r a b c x y : Fin n}
  {A P K D U V W B C X : Finset (Fin n)}

lemma traces (f : Data S A P K) (W : Finset (Fin n)) :
    (W \ (A \ K)) ∩ P = W ∩ P ∧ (W \ (A \ K)) ∩ K = (W ∩ A) ∩ K := by
  constructor
  · ext z
    have m : z ∈ P → z ∉ A := fun l => disjoint_left.mp f.fan.2.1.symm l
    simp only [mem_inter,mem_sdiff]
    tauto
  ext z
  have m : z ∈ K → z ∈ A := fun l => f.ka l
  simp only [mem_inter,mem_sdiff]
  tauto

lemma no_base (f : Data S A P K) (hi : i ∈ (A ∪ P)ᶜ)
    (e : first (family S A P K i p) K = ∅) (tag : B ∩ P = {p}) (single : (B ∩ K).card = 1) :
    insert i B ∉ proj (base S A P K) ((A ∪ P)ᶜ.erase i) := by
  classical
  intro h
  obtain ⟨V,hv,t⟩ := mem_image.mp h
  change V \ (A ∪ P)ᶜ.erase i = insert i B at t
  have iv := (Spread.lift_mem t (notMem_erase _ _)).mpr (mem_insert_self i B)
  rcases mem_union.mp hv with u|u
  · obtain ⟨W,hw,rfl⟩ := mem_image.mp u
    obtain ⟨row,small⟩ := mem_thin.mp hw
    have wp : W ∩ P = {p} :=
      (traces f W).1.symm.trans ((SplitSharp.trace (erase_subset _ _) t).2.trans
        ((SplitSharp.ins hi B).2.trans tag))
    have size : ((W ∩ A) ∩ K).card = 1 := by
      rw [← (traces f W).2]
      have eq := ((SplitSharp.trace (erase_subset i (A ∪ P)ᶜ) t).1.trans (SplitSharp.ins hi B).1)
      have s := congrArg (fun X => X ∩ K) eq
      simp only [inter_assoc,inter_eq_right.mpr f.ka] at s
      rwa [s]
    have le : (W ∩ A).card < A.card := by
      by_contra! bound
      have l := eq_of_subset_of_card_le (show W ∩ A ⊆ A from inter_subset_right) bound
      rw [l,inter_eq_right.mpr f.ka,f.sz] at size
      omega
    have upper : ¬ 2 ≤ (W ∩ A).card := fun lo => small ⟨lo,fun _ => le⟩
    have sk : (W ∩ A) ∩ K ⊆ W ∩ A := inter_subset_left
    have whole : W ∩ A ⊆ K := by
      have l := eq_of_subset_of_card_le sk (by omega)
      exact inter_eq_left.mp l
    have one : (W ∩ A).card = 1 := by rwa [inter_eq_left.mpr whole] at size
    have hit : Hit S A P i p (W ∩ A) := ⟨W,⟨row.1,wp,rfl⟩,(mem_sdiff.mp iv).1⟩
    have w : W ∩ A ∈ first (family S A P K i p) K :=
      mem_filter.mpr ⟨mem_insert_of_mem (mem_union_right _
        (mem_filter.mpr ⟨mem_powerset.mpr whole,one,hit⟩)),one,whole⟩
    rw [e] at w
    exact notMem_empty _ w
  obtain ⟨⟨a,b⟩,m,rfl⟩ := mem_image.mp u
  obtain ⟨ap,bk⟩ := mem_product.mp m
  apply mem_compl.mp hi
  rcases mem_insert.mp iv with w|w
  · exact mem_union_right _ (w.symm ▸ ap)
  exact mem_union_left _ (f.ka ((mem_singleton.mp w).symm ▸ bk))

lemma at_tag (f : Data S A P K) (hi : i ∈ (A ∪ P)ᶜ) (p : Fin n) :
    tax (family S A P K i p) K ≤ ((credit S A P K i).filter fun W => W ∩ P = {p}).card := by
  classical
  unfold tax
  split
  · rename_i h
    obtain ⟨⟨B,hb⟩,e⟩ := h
    obtain ⟨b,z⟩ := mem_filter.mp hb
    rcases mem_insert.mp b with t|t
    · rw [t,inter_eq_right.mpr f.ka,f.sz] at z
      omega
    rcases mem_union.mp t with u|u
    · obtain ⟨W,w,rfl⟩ := mem_image.mp u
      obtain ⟨v,pw⟩ := mem_filter.mp w
      have tag := (traces f W).1.trans pw
      have single := (congrArg Finset.card (traces f W).2).trans z
      exact card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem _ v,
        by rw [tag,card_singleton],single,no_base f hi e tag single⟩,tag⟩⟩
    have m : B ∈ first (family S A P K i p) K := mem_filter.mpr
      ⟨mem_insert_of_mem (mem_union_right _ u),(mem_filter.mp u).2.1,mem_powerset.mp (mem_filter.mp u).1⟩
    rw [e] at m
    exact (notMem_empty _ m).elim
  omega

lemma three {R : Finset (Finset (Fin n))}
    (h : ∀ W ∈ R, ∃ t ∈ P, W ∩ P = {t}) (e : P = {p,q,r})
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    R.card = (R.filter fun W => W ∩ P = {p}).card +
      (R.filter fun W => W ∩ P = {q}).card + (R.filter fun W => W ∩ P = {r}).card := by
  let L (t : Fin n) := R.filter fun W => W ∩ P = {t}
  have d {x y} (ne : x ≠ y) : Disjoint (L x) (L y) := by
    refine disjoint_left.mpr ?_
    intro W u v
    exact ne (singleton_inj.mp ((mem_filter.mp u).2.symm.trans (mem_filter.mp v).2))
  have cover : L p ∪ L q ∪ L r = R := by
    apply Subset.antisymm (union_subset (union_subset (filter_subset _ _)
      (filter_subset _ _)) (filter_subset _ _))
    intro W w
    obtain ⟨t,ht,tag⟩ := h W w
    have c : W ∈ L t := mem_filter.mpr ⟨w,tag⟩
    rw [e] at ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl <;> simp only [mem_union] <;> tauto
  exact (congrArg Finset.card cover.symm).trans (by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d pr,d qr⟩),card_union_of_disjoint (d pq)])
end SplitCredit

open SplitAccount

theorem two_weakly_compatible_fan_projection_credit {n : ℕ} {S : Finset (Finset (Fin n))}
    {A P K : Finset (Fin n)} {i : Fin n} (f : SplitAccount.Data S A P K)
    (hi : i ∈ (A ∪ P)ᶜ) (per : ∀ V : Finset (Fin n), V.card ≤ 2 → OP2807.Bridge.Side S V) :
    (SplitAccount.lastFace S A P i).card ≤ 2*(A.card-2) + (SplitAccount.credit S A P K i).card := by
  classical
  open Finset SplitCredit in
    obtain ⟨p,q,r,pq,pr,qr,e⟩ := card_eq_three.mp f.fan.1
    have hp : p ∈ P := by rw [e]; simp
    have hq : q ∈ P := by rw [e]; simp
    have hr : r ∈ P := by rw [e]; simp
    obtain ⟨R,a,u,_⟩ := family_marked f hi per hp i
    obtain ⟨T,b,v,_⟩ := family_marked f hi per hq i
    obtain ⟨L,c,w,_⟩ := family_marked f hi per hr i
    obtain ⟨uniq,early⟩ := order f hi hp hq hr pq pr qr a.order b.order c.order
      (family_lift f hi per hp) (family_lift f hi per hq) (family_lift f hi per hr)
    have m := SplitCredit.count a b c uniq (fun u hu s y hy => (early u hu s y hy).1)
    rw [card_sdiff_of_subset f.ka,f.sz] at m
    have l := three (R := lastFace S A P i) (fun W h => by
      obtain ⟨t,ht,tag,_⟩ := lifts f hi (notMem_erase _ _) (erase_subset i _) h
      exact ⟨t,ht,tag⟩) e pq pr qr
    have z := three (R := credit S A P K i) (fun W h => by
      obtain ⟨t,ht⟩ := card_eq_one.mp (mem_filter.mp h).2.1
      exact ⟨t,(mem_inter.mp (show t ∈ W ∩ P by rw [ht]; simp)).2,ht⟩) e pq pr qr
    have h₁ := at_tag f hi p
    have h₂ := at_tag f hi q
    have h₃ := at_tag f hi r
    unfold Cards at u v w
    omega
