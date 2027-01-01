import AFTD.Prelude
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFiveFanLoss
import AFTD.Kb.Tcs.TwoWeaklyCompatibleAlignedTriangleLoss
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTriangleLoss
import AFTD.Kb.Tcs.SplitSidesProjectionLossAndSquares
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# two_weakly_compatible_two_block_upper_bound

Topic: combinatorics   Node: c0cc764e9913

Provenance: original. Related work: OP-3554. The fan method of AFTD OP-2807 and the aligned triangle endpoint count. The obstruction and projection operation are from arXiv:2612.01710 §2 and Appendix A.

Let X,Y,H partition Fin n, with X and Y each having at least three elements, H four and y in Y. Suppose S is 2-weakly compatible, omits y in every member, represents every split with a side of size at most two, and represents X and Y each augmented by any two distinct members of H, where representation allows complementation. If the conjectured upper bound on split systems holds on each order from 8 through n−1, then S has size at most (3n²−11n+16)/2.
-/

set_option maxHeartbeats 2400000
namespace SplitTwoBlock
open Finset OP2807.Bridge SplitPuncture
variable {n : ℕ} {S R : Finset (Finset (Fin n))} {X Y H B C D U V W : Finset (Fin n)}
  {a b c d i j t x y : Fin n}

def proj (S : Finset (Finset (Fin n))) (D : Finset (Fin n)) := S.image (fun V => V \ D)
def mixed (S : Finset (Finset (Fin n))) (Y : Finset (Fin n)) :=
  S.filter fun V => (V ∩ Y).Nonempty
def outer (S : Finset (Finset (Fin n))) (Y : Finset (Fin n)) :=
  S.filter fun V => Disjoint V Y

structure Frame (S : Finset (Finset (Fin n))) (X Y H : Finset (Fin n)) (y : Fin n) : Prop where
  ok : split_sides_two_weakly_compatible S
  root : ∀ V ∈ S, y ∉ V
  per : ∀ V : Finset (Fin n), V.card ≤ 2 → Side S V
  xy : Disjoint X Y
  xh : Disjoint X H
  yh : Disjoint Y H
  cover : X ∪ Y ∪ H = univ
  tags : H.card = 4
  xbig : 3 ≤ X.card
  ybig : 3 ≤ Y.card
  ref : y ∈ Y
  sx : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → Side S (insert a (insert b X))
  sy : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → Side S (insert a (insert b Y))

lemma Frame.take (f : Frame S X Y H y) (h : Side S V) (hy : y ∉ V) : V ∈ S := by
  rcases h with h|h
  · exact h
  exact (f.root _ h (mem_compl.mpr hy)).elim

lemma Frame.all (f : Frame S X Y H y) (z : Fin n) : z ∈ X ∨ z ∈ Y ∨ z ∈ H := by
  simpa only [mem_union,or_assoc] using (show z ∈ X ∪ Y ∪ H by rw [f.cover]; simp)

end SplitTwoBlock
namespace SplitTwoBlock
open Finset OP2807.Bridge SplitPuncture
variable {n : ℕ} {S R : Finset (Finset (Fin n))} {X Y H B C D U V W : Finset (Fin n)}
  {a b c d i j t x y : Fin n}

namespace SquareRule

lemma tagFan (tags : H.card = 4) (xh : Disjoint X H) (ht : t ∈ H)
    (rows : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → Side S (insert a (insert b X))) :
    Fan S (insert t X) (H.erase t) := by
  refine ⟨by rw [card_erase_of_mem ht,tags],disjoint_left.mpr ?_,?_⟩
  · intro z hz h
    obtain ⟨zt,zh⟩ := mem_erase.mp h
    rcases mem_insert.mp hz with e|zx
    · exact zt e
    · exact disjoint_left.mp xh zx zh
  · intro z hz
    obtain ⟨zt,zh⟩ := mem_erase.mp hz
    exact rows z zh t ht zt

lemma away (xy : Disjoint X Y) (xh : Disjoint X H) (hi : i ∈ X) (ht : t ∈ H) :
    i ∉ insert t Y := by
  rintro h
  rcases mem_insert.mp h with e|e
  · exact disjoint_left.mp xh hi (e.symm ▸ ht)
  · exact disjoint_left.mp xy hi e

lemma empty_tags (ok : split_sides_two_weakly_compatible S)
    (tags : H.card = 4) (xy : Disjoint X Y) (xh : Disjoint X H) (yh : Disjoint Y H)
    (rows : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → Side S (insert a (insert b Y)))
    (u : Side S U) (nh : Disjoint U H)
    (meet : (U ∩ X).Nonempty) (big : 2 ≤ (U ∩ Y).card) : False := by
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < H.card by rw [tags]; decide)
  obtain ⟨i,hi⟩ := meet
  obtain ⟨iu,ix⟩ := mem_inter.mp hi
  have step := tagFan tags yh ht rows
  have more : U ∩ Y ⊆ U ∩ insert t Y := by
    intro z hz
    obtain ⟨zu,zy⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨zu,mem_insert_of_mem zy⟩
  obtain ⟨z,hz⟩ := step.blocks ok u
    ⟨i,iu,away xy xh ix ht,fun e => disjoint_left.mp xh ix (mem_erase.mp e).2⟩
    (big.trans (card_le_card more))
  obtain ⟨zu,ze⟩ := mem_inter.mp hz
  exact disjoint_left.mp nh zu (mem_erase.mp ze).2

lemma read_trace (eq : V \ X = U \ X) : ∀ z ∉ X, z ∈ U ↔ z ∈ V := by
  intro z hz
  have e : z ∈ U \ X ↔ z ∈ V \ X := by rw [eq]
  simpa only [mem_sdiff,hz,not_false_eq_true,and_true] using e

lemma flip_trace (h : ∀ z ∉ X, z ∈ U ↔ z ∈ V) : ∀ z ∉ X, z ∈ Uᶜ ↔ z ∈ Vᶜ := by
  intro z hz
  simp only [mem_compl,h z hz]

/-- With a tag present, the two opposite corners contradict nesting.
Without a tag, the corner containing both directions contradicts blocking. -/
lemma oriented (f : Frame S X Y H y) (hi : i ∈ X) (hj : j ∈ X) (ij : i ≠ j)
    (u : Side S U) (v : Side S V) (w : Side S W)
    (same : ∀ z ∉ X, z ∈ U ↔ z ∈ V) (both : ∀ z ∉ X, z ∈ U ↔ z ∈ W)
    (meet : (U ∩ Y).Nonempty) (small : (U ∩ H).card ≤ 2)
    (iu : i ∈ U) (ju : j ∉ U) (iv : i ∉ V) (jv : j ∈ V)
    (iw : i ∈ W) (jw : j ∈ W) : False := by
  obtain ⟨m,hm⟩ := meet
  obtain ⟨mu,my⟩ := mem_inter.mp hm
  have mx : m ∉ X := disjoint_left.mp f.xy.symm my
  by_cases sel : (U ∩ H).Nonempty
  · obtain ⟨t,ht⟩ := sel
    obtain ⟨tu,th⟩ := mem_inter.mp ht
    have tx : t ∉ X := disjoint_left.mp f.xh.symm th
    have tm := ne_of_mem_of_not_mem th (disjoint_left.mp f.yh my)
    have step := tagFan f.tags f.yh th f.sy
    have tags : U ∩ H.erase t = V ∩ H.erase t := by
      ext z
      by_cases e : z ∈ H.erase t
      · have zx := disjoint_left.mp f.xh.symm (mem_erase.mp e).2
        simp only [mem_inter,e,and_true,same z zx]
      · simp only [mem_inter,e,and_false]
    have miss : 1 < (H.erase t \ U).card := by
      have e : H.erase t \ U = H \ U := by
        ext z
        simp only [mem_erase,mem_sdiff]
        exact ⟨fun a => ⟨a.1.2,a.2⟩,fun a => ⟨⟨(ne_of_mem_of_not_mem tu a.2).symm,a.1⟩,a.2⟩⟩
      have a := card_sdiff_add_card_inter H U
      rw [inter_comm H U,f.tags] at a
      rw [e]
      omega
    rcases step.chain f.ok u v tags miss
      (mem_inter.mpr ⟨tu,mem_insert_self _ _⟩) ((same t tx).mp tu)
      (mem_inter.mpr ⟨mu,mem_insert_of_mem my⟩) ((same m mx).mp mu) tm with left|right
    · exact iv (mem_inter.mp (left (mem_inter.mpr
        ⟨iu,mem_compl.mpr (away f.xy f.xh hi th)⟩))).1
    · exact ju (mem_inter.mp (right (mem_inter.mpr
        ⟨jv,mem_compl.mpr (away f.xy f.xh hj th)⟩))).1
  · have none : Disjoint W H := by
      refine disjoint_left.mpr ?_
      intro z zw zh
      exact sel ⟨z,mem_inter.mpr ⟨(both z (disjoint_left.mp f.xh.symm zh)).mpr zw,zh⟩⟩
    exact empty_tags f.ok f.tags f.xy.symm f.yh f.xh f.sx w none
      ⟨m,mem_inter.mpr ⟨(both m mx).mp mu,my⟩⟩
      (one_lt_card.mpr ⟨i,mem_inter.mpr ⟨iw,hi⟩,j,mem_inter.mpr ⟨jw,hj⟩,ij⟩)

end SquareRule

lemma Frame.block (f : Frame S X Y H y) (u : Side S U) (nh : Disjoint U H)
    (meet : (U ∩ X).Nonempty) (big : 2 ≤ (U ∩ Y).card) : False :=
  SquareRule.empty_tags f.ok f.tags f.xy f.xh f.yh f.sy u nh meet big

lemma Frame.noSquare (f : Frame S X Y H y) (hi : i ∈ X) (hj : j ∈ X) (ij : i ≠ j)
    (hU : U ∈ mixed S Y) (hV : V ∈ mixed S Y) (hW : W ∈ mixed S Y)
    {Z : Finset (Fin n)} (hZ : Z ∈ mixed S Y)
    (ev : V \ X = U \ X) (ew : W \ X = U \ X) (ez : Z \ X = U \ X)
    (iu : i ∈ U) (ju : j ∉ U) (iv : i ∉ V) (jv : j ∈ V)
    (iw : i ∈ W) (jw : j ∈ W) (iz : i ∉ Z) (jz : j ∉ Z) : False := by
  obtain ⟨us,meet⟩ := mem_filter.mp hU
  have u : Side S U := Or.inl us
  have v : Side S V := Or.inl (mem_filter.mp hV).1
  by_cases small : (U ∩ H).card ≤ 2
  · exact SquareRule.oriented f hi hj ij u v (Or.inl (mem_filter.mp hW).1)
      (SquareRule.read_trace ev) (SquareRule.read_trace ew) meet small iu ju iv jv iw jw
  have flip : (Uᶜ ∩ H).card ≤ 2 := by
    have a := card_sdiff_add_card_inter H U
    rw [sdiff_eq_inter_compl,inter_comm H Uᶜ,inter_comm H U,f.tags] at a
    omega
  have hit : (Uᶜ ∩ Y).Nonempty :=
    ⟨y,mem_inter.mpr ⟨mem_compl.mpr (f.root U us),f.ref⟩⟩
  have z : Side S Z := Or.inl (mem_filter.mp hZ).1
  exact SquareRule.oriented f hj hi ij.symm u.flip v.flip z.flip
    (SquareRule.flip_trace (SquareRule.read_trace ev))
    (SquareRule.flip_trace (SquareRule.read_trace ez)) hit flip
    (mem_compl.mpr ju) (fun e => mem_compl.mp e iu)
    (fun e => mem_compl.mp e jv) (mem_compl.mpr iv)
    (mem_compl.mpr jz) (mem_compl.mpr iz)

end SplitTwoBlock
namespace SplitTwoBlock
open Finset OP2807.Bridge SplitPuncture SplitFive
variable {m n : ℕ} {S : Finset (Finset (Fin n))} {X Y H D U : Finset (Fin n)}
  {a b c i y : Fin n}

lemma shrink_proj_mem (g : Fin m ↪ Fin n) (out : ∀ j, g j ∉ D)
    (h : U ∈ proj S D) : shrink g U ∈ S.image (shrink g) := by
  obtain ⟨V,hV,rfl⟩ := mem_image.mp h
  refine mem_image.mpr ⟨V,hV,?_⟩
  ext j
  simp only [mem_shrink,mem_sdiff,out j,not_false_eq_true,and_true]

/-- Relabelling the surviving points preserves all collisions in a projection. -/
lemma shrink_proj_face (g : Fin m ↪ Fin n) (out : ∀ j, g j ∉ D)
    (cov : ∀ j, j ∉ D → ∃ k, g k = j)
    (S : Finset (Finset (Fin n))) (p : Fin m) :
    (face (proj S D) (g p)).card ≤ (face (S.image (shrink g)) p).card := by
  have sub : face (proj S D) (g p) ⊆
      (face (S.image (shrink g)) p).image (fun B => B.map g) := by
    intro V h
    obtain ⟨lo,miss,up⟩ := mem_face.mp h
    have ins : shrink g (insert (g p) V) = insert p (shrink g V) := by
      ext j
      simp only [mem_shrink,mem_insert,g.injective.eq_iff]
    refine mem_image.mpr ⟨shrink g V,mem_face.mpr ⟨shrink_proj_mem g out lo,
      fun e => miss ((mem_shrink g V p).mp e),ins ▸ shrink_proj_mem g out up⟩,?_⟩
    ext j
    constructor
    · intro hj
      obtain ⟨k,hk,rfl⟩ := mem_map.mp hj
      exact (mem_shrink g V k).mp hk
    · intro hj
      have nj : j ∉ D := by
        obtain ⟨W,_,rfl⟩ := mem_image.mp lo
        exact (mem_sdiff.mp hj).2
      obtain ⟨k,e⟩ := cov j nj
      exact mem_map.mpr ⟨k,(mem_shrink g V k).mpr (by rwa [e]),e⟩
  exact (card_le_card sub).trans card_image_le

/-- The triangle bound uses just the labels left after projecting away D. -/
lemma proj_triangle_loss (ok : split_sides_two_weakly_compatible S)
    (root : ∀ V ∈ S, y ∉ V) (iy : i ≠ y) (live : y ∉ D) (nd : [i,a,b,c].Nodup)
    (ab : {i,a,b} ∈ proj S D) (ac : {i,a,c} ∈ proj S D) (bc : {i,b,c} ∈ proj S D) :
    (face (proj S D) i).card ≤ 3*Dᶜ.card - 6 := by
  classical
  let e := Dᶜ.equivFin.symm
  let g : Fin Dᶜ.card ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  have out (j) : g j ∉ D := mem_compl.mp (e j).property
  have cov (j) (hj : j ∉ D) : ∃ k, g k = j := by
    obtain ⟨k,ek⟩ := e.surjective ⟨j,mem_compl.mpr hj⟩
    exact ⟨k,congrArg Subtype.val ek⟩
  have free {V : Finset (Fin n)} (h : V ∈ proj S D) (j) (hj : j ∈ V) : j ∉ D := by
    obtain ⟨W,_,rfl⟩ := mem_image.mp h
    exact (mem_sdiff.mp hj).2
  obtain ⟨P,rfl⟩ := cov i (free ab i (by simp))
  obtain ⟨A,rfl⟩ := cov a (free ab a (by simp))
  obtain ⟨B,rfl⟩ := cov b (free ab b (by simp))
  obtain ⟨C,rfl⟩ := cov c (free ac c (by simp))
  obtain ⟨R,rfl⟩ := cov y live
  have normal : ∀ V ∈ S.image (shrink g), R ∉ V := by
    intro V hV
    obtain ⟨W,hW,rfl⟩ := mem_image.mp hV
    exact fun h => root W hW ((mem_shrink g W R).mp h)
  have tri (u v : Fin Dᶜ.card) (h : {g P,g u,g v} ∈ proj S D) :
      Side (S.image (shrink g)) {P,u,v} := by
    have eq : shrink g {g P,g u,g v} = {P,u,v} := by
      ext j
      simp only [mem_shrink,mem_insert,mem_singleton,g.injective.eq_iff]
    rw [← eq]
    exact .inl (shrink_proj_mem g out h)
  have nod : [P,A,B,C].Nodup := by simpa [g.injective.eq_iff] using nd
  exact (shrink_proj_face g out cov S P).trans
    (two_weakly_compatible_triangle_loss _ P A B C R (shrink_compat g ok)
      (fun eq => iy (congrArg g eq)) normal nod (tri A B ab) (tri A C ac) (tri B C bc))

lemma Frame.proj_triple (f : Frame S X Y H y) (hi : i ∈ X)
    (ha : a ∈ H) (hb : b ∈ H) (ab : a ≠ b) :
    {i,a,b} ∈ proj S (X.erase i) := by
  have yx := disjoint_left.mp f.xy.symm f.ref
  have yh := disjoint_left.mp f.yh f.ref
  have ya := (ne_of_mem_of_not_mem ha yh).symm
  have yb := (ne_of_mem_of_not_mem hb yh).symm
  have ax := disjoint_left.mp f.xh.symm ha
  have bx := disjoint_left.mp f.xh.symm hb
  have row := f.take (f.sx a ha b hb ab) (by simp [ya,yb,yx])
  refine mem_image.mpr ⟨_,row,?_⟩
  ext j
  simp only [mem_sdiff,mem_erase,mem_insert,mem_singleton]
  grind only

lemma Frame.cap (f : Frame S X Y H y) (hi : i ∈ X) :
    (face (proj S (X.erase i)) i).card ≤ 3*Y.card+9 := by
  obtain ⟨a,b,c,d,ab,ac,_,bc,_,_,eq⟩ := card_eq_four.mp f.tags
  have ha : a ∈ H := by simp [eq]
  have hb : b ∈ H := by simp [eq]
  have hc : c ∈ H := by simp [eq]
  have ih := disjoint_left.mp f.xh hi
  have yx := disjoint_left.mp f.xy.symm f.ref
  have iy := ne_of_mem_of_not_mem hi yx
  have nd : [i,a,b,c].Nodup := by
    simp [ab,ac,bc,(ne_of_mem_of_not_mem ha ih).symm,
      (ne_of_mem_of_not_mem hb ih).symm,(ne_of_mem_of_not_mem hc ih).symm]
  have le := proj_triangle_loss f.ok f.root iy
    (show y ∉ X.erase i from fun h => yx (mem_erase.mp h).2) nd
    (f.proj_triple hi ha hb ab) (f.proj_triple hi ha hc ac) (f.proj_triple hi hb hc bc)
  have num : X.card + Y.card + H.card = n := by
    rw [← card_union_of_disjoint f.xy,
      ← card_union_of_disjoint (disjoint_union_left.mpr ⟨f.xh,f.yh⟩),
      f.cover,card_univ,Fintype.card_fin]
  rw [card_compl,Fintype.card_fin,card_erase_of_mem hi] at le
  have four := f.tags
  have big := f.xbig
  omega

end SplitTwoBlock
namespace SplitTwoBlock
open Finset OP2807.Bridge SplitPuncture
variable {n : ℕ} {S R : Finset (Finset (Fin n))} {X Y H B C D U V W : Finset (Fin n)}
  {i j x y : Fin n}

namespace Spread

lemma more (U : Finset (Fin n)) (sub : D ⊆ X) : (U \ D) \ X = U \ X := by
  ext z
  simp only [mem_sdiff]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun hz => h.2 (sub hz)⟩,h.2⟩⟩

lemma trace_eq (sub : D ⊆ X) (e : U \ D = B) : U \ X = B \ X := by
  rw [← e,more U sub]

lemma lift_mem (e : U \ D = B) (hi : i ∉ D) : i ∈ U ↔ i ∈ B := by
  rw [← e]
  simp only [mem_sdiff,and_iff_left hi]

lemma project_mem (sub : D ⊆ X) (hb : B ∈ proj R D) : B \ X ∈ proj R X := by
  obtain ⟨U,hu,rfl⟩ := mem_image.mp hb
  exact mem_image.mpr ⟨U,hu,(more U sub).symm⟩

lemma project_face (sub : D ⊆ X) (hi : i ∉ D) (hb : B ∈ face (proj R D) i) :
    B \ (X.erase i) ∈ face (proj R (X.erase i)) i := by
  have le : D ⊆ X.erase i := fun z hz =>
    mem_erase.mpr ⟨ne_of_mem_of_not_mem hz hi,sub hz⟩
  obtain ⟨b,ib,u⟩ := mem_face.mp hb
  have upper := project_mem le u
  rw [insert_sdiff_of_notMem _ (notMem_erase i X)] at upper
  exact mem_face.mpr ⟨project_mem le b,fun h => ib (mem_sdiff.mp h).1,upper⟩

lemma step (R : Finset (Finset (Fin n))) (D : Finset (Fin n)) (i : Fin n) :
    del (proj R D) i = proj R (insert i D) := by
  unfold del proj
  rw [image_image]
  simp only [Function.comp_def,sdiff_insert]

/-- If two bases agree off X, a label separating them would give all four
choices at that label and i among lifts with the same trace off X. -/
lemma collapse (f : Frame S X Y H y) (ix : i ∈ X) (sub : D ⊆ X) (id' : i ∉ D)
    (hb : B ∈ face (proj (mixed S Y) D) i) (hc : C ∈ face (proj (mixed S Y) D) i)
    (eq : B \ X = C \ X) : C ⊆ B := by
  intro j jc
  by_contra jb
  have jx : j ∈ X := by
    by_contra out
    have h : j ∈ B \ X := by rw [eq]; exact mem_sdiff.mpr ⟨jc,out⟩
    exact jb (mem_sdiff.mp h).1
  obtain ⟨b,ib,b'⟩ := mem_face.mp hb
  obtain ⟨c,ic,c'⟩ := mem_face.mp hc
  have ji : j ≠ i := ne_of_mem_of_not_mem jc ic
  obtain ⟨U,hu,eu⟩ := mem_image.mp b'
  obtain ⟨V,hv,ev⟩ := mem_image.mp c
  obtain ⟨W,hw,ew⟩ := mem_image.mp c'
  obtain ⟨Z,hz,ez⟩ := mem_image.mp b
  change U \ D = insert i B at eu
  change V \ D = C at ev
  change W \ D = insert i C at ew
  change Z \ D = B at ez
  have jd : j ∉ D := (mem_sdiff.mp (show j ∈ V \ D by rw [ev]; exact jc)).2
  have tu : U \ X = B \ X := by rw [trace_eq sub eu,insert_sdiff_of_mem _ ix]
  have tw : W \ X = C \ X := by rw [trace_eq sub ew,insert_sdiff_of_mem _ ix]
  refine f.noSquare ix jx ji.symm hu hv hw hz
    ((trace_eq sub ev).trans (eq.symm.trans tu.symm))
    (tw.trans (eq.symm.trans tu.symm)) ((trace_eq sub ez).trans tu.symm)
    ((lift_mem eu id').mpr (mem_insert_self _ _)) ?_
    (fun h => ic ((lift_mem ev id').mp h)) ((lift_mem ev jd).mpr jc)
    ((lift_mem ew id').mpr (mem_insert_self _ _))
    ((lift_mem ew jd).mpr (mem_insert_of_mem jc))
    (fun h => ib ((lift_mem ez id').mp h)) (fun h => jb ((lift_mem ez jd).mp h))
  intro h
  exact jb ((mem_insert.mp ((lift_mem eu jd).mp h)).resolve_left ji)

lemma face_le (f : Frame S X Y H y) (ix : i ∈ X) (sub : D ⊆ X) (id' : i ∉ D) :
    (face (proj (mixed S Y) D) i).card ≤
      (face (proj (mixed S Y) (X.erase i)) i).card := by
  apply card_le_card_of_injOn (fun B : Finset (Fin n) => B \ X.erase i)
  · intro B hb
    exact project_face sub id' hb
  · intro B hb C hc e
    change B \ X.erase i = C \ X.erase i at e
    have eq : B \ X = C \ X := by
      rw [← more B (erase_subset i X),← more C (erase_subset i X),e]
    exact Subset.antisymm (collapse f ix sub id' hc hb eq.symm)
      (collapse f ix sub id' hb hc eq)

lemma sum_le (f : Frame S X Y H y)
    (bounds : ∀ i ∈ X, (face (proj (mixed S Y) (X.erase i)) i).card + 2 ≤ 3*Y.card)
    (D : Finset (Fin n)) (sub : D ⊆ X) :
    (mixed S Y).card + 2*D.card ≤ (proj (mixed S Y) D).card + D.card*(3*Y.card) := by
  induction D using Finset.induction_on with
  | empty => simp [proj]
  | @insert i D hi ih =>
    have ix := sub (mem_insert_self i D)
    have dx : D ⊆ X := fun z hz => sub (mem_insert_of_mem hz)
    have last := ih dx
    have le := face_le f ix dx hi
    have limit := bounds i ix
    have part := SplitPuncture.partition (proj (mixed S Y) D) i
    rw [step] at part
    rw [card_insert_of_notMem hi,Nat.add_mul,one_mul]
    omega

end Spread

lemma Frame.spread (f : Frame S X Y H y) (hx : x ∈ X)
    (bounds : ∀ i ∈ X, (face (proj (mixed S Y) (X.erase i)) i).card + 2 ≤ 3*Y.card) :
    (mixed S Y).card + 2*(X.card-1) ≤
      (proj (mixed S Y) (X.erase x)).card + (X.card-1)*(3*Y.card) := by
  simpa only [card_erase_of_mem hx] using Spread.sum_le f bounds (X.erase x) (erase_subset x X)

end SplitTwoBlock
namespace SplitTwoBlock
open Finset OP2807.Bridge SplitPuncture
variable {n : ℕ} {S R : Finset (Finset (Fin n))} {X Y H B C D U V W : Finset (Fin n)}
  {a b c d i j t x y : Fin n}

def pairs (H : Finset (Fin n)) :=
  insert (∅ : Finset (Fin n)) (powersetCard 1 H ∪ powersetCard 2 H)

lemma mem_pairs : B ∈ pairs H ↔ B ⊆ H ∧ B.card ≤ 2 := by
  simp only [pairs,mem_insert,mem_union,mem_powersetCard]
  constructor
  · rintro (e|⟨s,h⟩|⟨s,h⟩)
    · simp [e]
    · exact ⟨s,by omega⟩
    · exact ⟨s,h.le⟩
  · rintro ⟨s,h⟩
    by_cases z : B.card = 0
    · exact .inl (card_eq_zero.mp z)
    rcases show B.card = 1 ∨ B.card = 2 by omega with e|e
    · exact .inr (.inl ⟨s,e⟩)
    · exact .inr (.inr ⟨s,e⟩)

lemma pairs_size (sz : H.card = 4) : (pairs H).card = 11 := by
  have d : Disjoint (powersetCard 1 H) (powersetCard 2 H) := by
    refine disjoint_left.mpr ?_
    intro B h₁ h₂
    have := (mem_powersetCard.mp h₁).2
    have := (mem_powersetCard.mp h₂).2
    omega
  unfold pairs
  rw [card_insert_of_notMem (by simp [mem_powersetCard]),card_union_of_disjoint d,
    card_powersetCard,card_powersetCard,sz]
  decide

lemma Frame.pairFace (f : Frame S X Y H y) (hi : i ∈ X) (hB : B ∈ pairs H) :
    B ∈ face (proj S (X.erase i)) i := by
  obtain ⟨sub,sz⟩ := mem_pairs.mp hB
  have top : Disjoint B X := f.xh.symm.mono_left sub
  have ib := disjoint_left.mp top.symm hi
  have ny : y ∉ X := disjoint_left.mp f.xy.symm f.ref
  have yb : y ∉ B := fun k => disjoint_left.mp f.yh f.ref (sub k)
  have iy := ne_of_mem_of_not_mem hi ny
  have miss : Disjoint B (X.erase i) := top.mono_right (erase_subset _ _)
  refine mem_face.mpr ⟨mem_image.mpr ⟨B,f.take (f.per B sz) yb,sdiff_eq_self_of_disjoint miss⟩,
    ib,?_⟩
  by_cases two : B.card = 2
  · obtain ⟨a,b,ab,h⟩ := card_eq_two.mp two
    have ha := sub (show a ∈ B by simp [h])
    have hb := sub (show b ∈ B by simp [h])
    have ya := ne_of_mem_of_not_mem ha (disjoint_left.mp f.yh f.ref)
    have yb' := ne_of_mem_of_not_mem hb (disjoint_left.mp f.yh f.ref)
    refine mem_image.mpr ⟨_,f.take (f.sx a ha b hb ab) (by simp [ny,ya.symm,yb'.symm]),?_⟩
    ext z
    have ex : z ∈ B → z ∉ X := fun hz => disjoint_left.mp top hz
    rw [h] at ex ⊢
    simp only [mem_sdiff,mem_insert,mem_erase,mem_singleton] at ex ⊢
    grind
  have sy : (insert i B).card ≤ 2 := by have := card_insert_le i B; omega
  refine mem_image.mpr ⟨_,f.take (f.per _ sy) (by simp [yb,iy.symm]),?_⟩
  exact sdiff_eq_self_of_disjoint (disjoint_insert_left.mpr ⟨notMem_erase _ _,miss⟩)

lemma proj_subset (h : R ⊆ S) : proj R D ⊆ proj S D := Finset.image_mono (fun V => V \ D) h

lemma mixed_proj (d : Disjoint D Y) : proj (mixed S Y) D ⊆ mixed (proj S D) Y := by
  intro V hv
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hv
  obtain ⟨bs,z,hz⟩ := mem_filter.mp hb
  obtain ⟨bz,yz⟩ := mem_inter.mp hz
  exact mem_filter.mpr ⟨mem_image_of_mem _ bs,z,
    mem_inter.mpr ⟨mem_sdiff.mpr ⟨bz,disjoint_left.mp d.symm yz⟩,yz⟩⟩

lemma partition_count (S : Finset (Finset (Fin n))) (Y : Finset (Fin n)) :
    (mixed S Y).card + (outer S Y).card = S.card := by
  have h : outer S Y = S.filter fun V => ¬(V ∩ Y).Nonempty := by
    ext V; simp only [outer,mem_filter,disjoint_iff_inter_eq_empty,not_nonempty_iff_eq_empty]
  rw [h]
  exact card_filter_add_card_filter_not (s := S) (fun V => (V ∩ Y).Nonempty)

lemma Frame.budget (f : Frame S X Y H y) (hi : i ∈ X) :
    (face (proj (mixed S Y) (X.erase i)) i).card + 2 ≤ 3*Y.card := by
  let A := face (proj (mixed S Y) (X.erase i)) i
  have sm := f.cap hi
  have sub : A ∪ pairs H ⊆ face (proj S (X.erase i)) i := by
    refine union_subset ?_ (fun _ hb => f.pairFace hi hb)
    intro B hb
    obtain ⟨b,ib,w⟩ := mem_face.mp hb
    have m : proj (mixed S Y) (X.erase i) ⊆ proj S (X.erase i) := proj_subset (filter_subset _ _)
    exact mem_face.mpr ⟨m b,ib,m w⟩
  have d : Disjoint A (pairs H) := by
    refine disjoint_left.mpr ?_
    intro B hb hp
    obtain ⟨z,hz⟩ := (mem_filter.mp
      (mixed_proj (f.xy.mono_left (erase_subset i X)) (mem_face.mp hb).1)).2
    obtain ⟨zb,zy⟩ := mem_inter.mp hz
    exact disjoint_left.mp f.yh zy ((mem_pairs.mp hp).1 zb)
  have k := (card_le_card sub).trans sm
  rw [card_union_of_disjoint d,pairs_size f.tags] at k
  change A.card + 2 ≤ _
  omega

def core (H : Finset (Fin n)) (x : Fin n) :=
  pairs H ∪ (pairs H).image (insert x)

lemma Frame.core_size (f : Frame S X Y H y) (hx : x ∈ X) :
    (core H x).card = 22 := by
  have nx (B) (hB : B ∈ pairs H) : x ∉ B :=
    fun h => disjoint_left.mp f.xh hx ((mem_pairs.mp hB).1 h)
  have d : Disjoint (pairs H) ((pairs H).image (insert x)) := by
    refine disjoint_left.mpr ?_
    intro A ha h
    obtain ⟨B,_,rfl⟩ := mem_image.mp h
    exact nx _ ha (mem_insert_self _ _)
  have inj : Set.InjOn (insert x) (↑(pairs H) : Set (Finset (Fin n))) := by
    intro A ha B hb e
    have e' := congrArg (fun U : Finset (Fin n) => U.erase x) e
    simpa only [erase_insert (nx A ha),erase_insert (nx B hb)] using e'
  rw [core,card_union_of_disjoint d,card_image_of_injOn inj,pairs_size f.tags]

lemma Frame.core_outer (f : Frame S X Y H y) (hx : x ∈ X) :
    core H x ⊆ outer (proj S (X.erase x)) Y := by
  have d (B) (hB : B ∈ pairs H) : Disjoint B Y :=
    f.yh.symm.mono_left (mem_pairs.mp hB).1
  intro A h
  rcases mem_union.mp h with h|h
  · exact mem_filter.mpr ⟨(mem_face.mp (f.pairFace hx h)).1,d A h⟩
  obtain ⟨B,hB,rfl⟩ := mem_image.mp h
  exact mem_filter.mpr ⟨(mem_face.mp (f.pairFace hx hB)).2.2,
    disjoint_insert_left.mpr ⟨disjoint_left.mp f.xy hx,d B hB⟩⟩

lemma core_small (h : B ∈ core H x) (hx : x ∉ H) : (B ∩ H).card ≤ 2 := by
  rcases mem_union.mp h with h|h
  · exact (card_le_card inter_subset_left).trans (mem_pairs.mp h).2
  obtain ⟨U,hu,rfl⟩ := mem_image.mp h
  have sub : insert x U ∩ H ⊆ U := by
    intro z hz; simp only [mem_insert,mem_inter] at hz; grind
  exact (card_le_card sub).trans (mem_pairs.mp hu).2

end SplitTwoBlock
namespace SplitTwoBlock
open Finset OP2807.Bridge SplitPuncture
variable {n : ℕ} {S R : Finset (Finset (Fin n))} {X Y H B C D U V W : Finset (Fin n)}
  {a b c d i j t x y : Fin n}

def gap (X H : Finset (Fin n)) :=
  insert (∅ : Finset (Fin n)) (powersetCard 1 (X ∪ H))

lemma mem_gap : B ∈ gap X H ↔ B ⊆ X ∪ H ∧ B.card ≤ 1 := by
  simp only [gap,mem_insert,mem_powersetCard]
  constructor
  · rintro (e|⟨s,h⟩)
    · simp [e]
    · exact ⟨s,h.le⟩
  · rintro ⟨s,h⟩
    by_cases z : B.card = 0
    · exact .inl (card_eq_zero.mp z)
    exact .inr ⟨s,by omega⟩

def lost (X H : Finset (Fin n)) := (gap X H).image (fun B => (X ∪ H) \ B)

lemma Frame.lost_card (f : Frame S X Y H y) : (lost X H).card = X.card + 5 := by
  have inj : Set.InjOn (fun B => (X ∪ H) \ B) (↑(gap X H) : Set (Finset (Fin n))) := by
    intro B hB C hC e
    have t := congrArg (fun Z => (X ∪ H) \ Z) e
    simp only [Finset.sdiff_sdiff_eq_self (mem_gap.mp hB).1,
      Finset.sdiff_sdiff_eq_self (mem_gap.mp hC).1] at t
    exact t
  rw [lost,card_image_of_injOn inj,gap,card_insert_of_notMem (by simp [mem_powersetCard]),
    card_powersetCard,Nat.choose_one_right,card_union_of_disjoint f.xh,f.tags]

lemma Frame.reserve (f : Frame S X Y H y) : lost X H ⊆ proj S (Y.erase y) := by
  intro V hv
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hv
  have size := (mem_gap.mp hB).2
  have sm : (insert y B).card ≤ 2 := by have := card_insert_le y B; omega
  have g := f.take (f.per _ sm).flip (by simp)
  refine mem_image.mpr ⟨_,g,?_⟩
  ext z
  have c := f.all z
  have a : z ∈ X → z ∉ Y := fun k => disjoint_left.mp f.xy k
  have b : z ∈ H → z ∉ Y := fun k => disjoint_left.mp f.yh.symm k
  have := f.ref
  simp only [mem_sdiff,mem_compl,mem_insert,mem_erase,mem_union]
  grind only

lemma sdiff_free (d : Disjoint U Y) : U \ (Y.erase y) = U :=
  sdiff_eq_self_of_disjoint (d.mono_right (erase_subset _ _))

lemma Frame.outside (f : Frame S X Y H y) :
    outer S Y ∪ lost X H ⊆ proj S (Y.erase y) := by
  refine union_subset ?_ f.reserve
  intro V hv
  obtain ⟨h,d⟩ := mem_filter.mp hv
  exact mem_image.mpr ⟨_,h,sdiff_free d⟩

lemma Frame.overlap (f : Frame S X Y H y) (hh : U ∈ outer S Y ∩ lost X H) :
    X ⊆ U ∧ 3 ≤ (U ∩ H).card := by
  obtain ⟨h,g⟩ := mem_inter.mp hh
  obtain ⟨B,hB,rfl⟩ := mem_image.mp g
  obtain ⟨sub,sz⟩ := mem_gap.mp hB
  constructor
  · intro i hi
    refine mem_sdiff.mpr ⟨mem_union_left _ hi,?_⟩
    intro ib
    have e : B = {i} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr ib)
      (by simpa using sz)).symm
    have w : Side S ((X ∪ H) \ B) := Or.inl (mem_filter.mp h).1
    apply f.block w.flip
    · refine disjoint_left.mpr ?_
      intro z hz zh
      have zb : z ∉ B := by
        rw [e,mem_singleton]
        exact (ne_of_mem_of_not_mem hi (disjoint_left.mp f.xh.symm zh)).symm
      exact mem_compl.mp hz (mem_sdiff.mpr ⟨mem_union_right _ zh,zb⟩)
    · exact ⟨i,mem_inter.mpr ⟨mem_compl.mpr (fun nh => (mem_sdiff.mp nh).2 ib),hi⟩⟩
    · have top : Y ⊆ ((X ∪ H) \ B)ᶜ ∩ Y := by
        intro t ht
        refine mem_inter.mpr ⟨mem_compl.mpr ?_,ht⟩
        intro k
        rcases mem_union.mp (mem_sdiff.mp k).1 with hx|hh
        · exact disjoint_left.mp f.xy hx ht
        · exact disjoint_left.mp f.yh ht hh
      exact le_trans (by have := f.ybig; omega : 2 ≤ Y.card) (card_le_card top)
  · have sm : (H ∩ B).card ≤ 1 := (card_le_card inter_subset_right).trans sz
    have := card_sdiff_add_card_inter H B
    have u : H \ B ⊆ ((X ∪ H) \ B) ∩ H := by
      intro z hz
      obtain ⟨zh,zb⟩ := mem_sdiff.mp hz
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_union_right _ zh,zb⟩,zh⟩
    have := card_le_card u
    have := f.tags
    omega


lemma Frame.offset (f : Frame S X Y H y) (hx : x ∈ X) :
    (outer S Y ∩ lost X H).card + 22 ≤ (outer (proj S (X.erase x)) Y).card := by
  let W := outer S Y ∩ lost X H
  let step := fun U : Finset (Fin n) => U \ (X.erase x)
  have inj : Set.InjOn step (W : Set (Finset (Fin n))) := by
    intro U hu V hv e
    have xu := (f.overlap hu).1
    have xv := (f.overlap hv).1
    ext z
    by_cases h : z ∈ X
    · exact iff_of_true (xu h) (xv h)
    have g : z ∈ step U ↔ z ∈ step V := by rw [e]
    simpa [step,h] using g
  have d : Disjoint (W.image step) (core H x) := by
    refine disjoint_left.mpr ?_
    intro B hB hc
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hB
    have u := (f.overlap hu).2
    have z := core_small hc (disjoint_left.mp f.xh hx)
    have eq : step U ∩ H = U ∩ H := by
      ext t
      have a : t ∈ H → t ∉ X := fun ht => disjoint_left.mp f.xh.symm ht
      simp only [step,mem_sdiff,mem_erase,mem_inter]
      tauto
    rw [eq] at z
    omega
  have sub : W.image step ∪ core H x ⊆ outer (proj S (X.erase x)) Y := by
    refine union_subset ?_ (f.core_outer hx)
    intro B hB
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hB
    obtain ⟨s,e⟩ := mem_filter.mp (mem_inter.mp hu).1
    exact mem_filter.mpr ⟨mem_image_of_mem _ s,e.mono_left sdiff_subset⟩
  have le := card_le_card sub
  rw [card_union_of_disjoint d,card_image_of_injOn inj,f.core_size hx] at le
  exact le

lemma Frame.margin (f : Frame S X Y H y) (hx : x ∈ X) :
    (outer S Y).card + (proj (mixed S Y) (X.erase x)).card + X.card + 27 ≤
    (proj S (Y.erase y)).card + (proj S (X.erase x)).card := by
  have a := f.offset hx
  have b := card_le_card f.outside
  have c := card_union_add_card_inter (outer S Y) (lost X H)
  rw [f.lost_card] at c
  have d := card_le_card (mixed_proj (S := S) (f.xy.mono_left (erase_subset x X)))
  have e := partition_count (proj S (X.erase x)) Y
  omega

lemma Frame.bound (f : Frame S X Y H y) (hx : x ∈ X) :
    S.card + 28 ≤ (proj S (Y.erase y)).card + (proj S (X.erase x)).card +
      3 * (X.card-1) * (Y.card-1) := by
  have a := f.margin hx
  have b := f.spread hx (fun _ hi => f.budget hi)
  have c := partition_count S Y
  have d := f.xbig
  have e := f.ybig
  have eq : (X.card-1)*(3*Y.card) =
      3*(X.card-1)*(Y.card-1) + 3*(X.card-1) := by
    calc
      _ = 3*(X.card-1)*(Y.card-1+1) := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ Y.card)]
        ring
      _ = _ := by ring
  omega

end SplitTwoBlock
namespace SplitTwoBlock
open Finset OP2807.Bridge
variable {n : ℕ}

def Tight (S : Finset (Finset (Fin n))) (X Y : Finset (Fin n)) (y : Fin n) : Prop :=
  ∀ x ∈ X, (proj S (Y.erase y)).card + (proj S (X.erase x)).card +
    3*(X.card-1)*(Y.card-1) ≤ S.card + 28

def Initial (X : Finset (Fin n)) (L : Fin n → ℤ) (U : Finset (Fin n)) : Prop :=
  U ⊆ X ∧ ∀ i ∈ U, ∀ j ∈ X, L j < L i → j ∈ U

def Parallel (X : Finset (Fin n)) (L M : Fin n → ℤ) : Prop :=
  ∀ i ∈ X, ∀ j ∈ X, L i < L j ↔ M i < M j

def Grid (S : Finset (Finset (Fin n))) (X Y : Finset (Fin n)) (a b : Fin n)
    (L N : Fin n → ℤ) : Prop :=
  ∀ U, Initial X L U → ∀ V, Initial Y N V → Side S (insert a (insert b (U ∪ V)))

def Line (S : Finset (Finset (Fin n))) (X Y : Finset (Fin n)) (a b : Fin n)
    (L : Fin n → ℤ) : Prop :=
  ∀ U, Initial X L U → Side S (insert a (insert b U)) ∧ Side S (insert a (insert b (U ∪ Y)))

def Same (S R : Finset (Finset (Fin n))) : Prop := ∀ U, Side S U ↔ Side R U

def ReturnFrames (S : Finset (Finset (Fin n))) (X Y H : Finset (Fin n)) : Prop :=
  ∀ x ∈ X, ∃ R, Frame R Y X H x ∧ Tight R Y X x ∧ Same S R

end SplitTwoBlock
namespace SplitTwoBlock
open Finset OP2807.Bridge SplitPuncture
variable {n : ℕ} {S R : Finset (Finset (Fin n))} {X Y H B C D U V W : Finset (Fin n)}
  {a b c d i j t x y : Fin n}

lemma Frame.leftover (f : Frame S X Y H y) (e : Tight S X Y y) (hx : x ∈ X) :
    (proj (mixed S Y) (X.erase x)).card + (X.card-1)*(3*Y.card) ≤
      (mixed S Y).card + 2*(X.card-1) ∧
    (proj S (Y.erase y)).card ≤ (outer S Y ∪ lost X H).card := by
  have a := f.offset hx
  have b := card_le_card f.outside
  have c := card_union_add_card_inter (outer S Y) (lost X H)
  rw [f.lost_card] at c
  have d := card_le_card (mixed_proj (S := S) (f.xy.mono_left (erase_subset x X)))
  have g := partition_count (proj S (X.erase x)) Y
  have h := f.spread hx (fun _ hi => f.budget hi)
  have p := partition_count S Y
  have q := e x hx
  have u := f.xbig
  have v := f.ybig
  have z : (X.card-1)*(3*Y.card) =
      3*(X.card-1)*(Y.card-1) + 3*(X.card-1) := by
    calc
      _ = 3*(X.card-1)*(Y.card-1+1) := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ Y.card)]
        ring
      _ = _ := by ring
  constructor <;> omega

lemma Spread.first_le (f : Frame S X Y H y) (hi : i ∈ X)
    (D : Finset (Fin n)) (sub : D ⊆ X) (miss : i ∉ D) :
    (proj (mixed S Y) {i}).card + 2*D.card ≤
      (proj (mixed S Y) (insert i D)).card + D.card*(3*Y.card) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert j D hj ih =>
    have jx := sub (mem_insert_self j D)
    have dx : D ⊆ X := fun z hz => sub (mem_insert_of_mem hz)
    have ne : i ≠ j := fun h => miss (mem_insert.mpr (.inl h))
    have last := ih dx (fun h => miss (mem_insert_of_mem h))
    have le := Spread.face_le f jx (insert_subset hi dx) (by simp [ne.symm,hj])
    have limit := f.budget jx
    have part := SplitPuncture.partition (proj (mixed S Y) (insert i D)) j
    rw [Spread.step,insert_comm j i] at part
    rw [card_insert_of_notMem hj,Nat.add_mul,one_mul]
    omega

lemma Frame.actual (f : Frame S X Y H y) (e : Tight S X Y y) (hi : i ∈ X) :
    3*Y.card ≤ (face (mixed S Y) i).card + 2 := by
  have big := f.xbig
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (X.erase i).card by
    rw [card_erase_of_mem hi]
    omega)
  obtain ⟨ne,hx⟩ := mem_erase.mp hx
  have ie := mem_erase.mpr ⟨ne.symm,hi⟩
  have rest := Spread.first_le f hi ((X.erase x).erase i)
    ((erase_subset _ _).trans (erase_subset _ _)) (notMem_erase _ _)
  have all := (f.leftover e hx).1
  have part := SplitPuncture.partition (proj (mixed S Y) ∅) i
  rw [Spread.step] at part
  have emp : proj (mixed S Y) ∅ = mixed S Y := by simp [proj]
  rw [emp, Finset.insert_empty] at part
  have count : ((X.erase x).erase i).card + 1 = X.card - 1 := by
    rw [card_erase_of_mem ie,card_erase_of_mem hx]
    omega
  rw [insert_erase ie] at rest
  rw [← count,Nat.add_mul,one_mul] at all
  omega

lemma Frame.mixed_image (f : Frame S X Y H y) (hi : i ∈ X) :
    (face (mixed S Y) i).image (fun U => U \ (X.erase i)) ⊆
      face (proj (mixed S Y) (X.erase i)) i ∧
    Set.InjOn (fun U : Finset (Fin n) => U \ (X.erase i))
      (↑(face (mixed S Y) i) : Set (Finset (Fin n))) := by
  have emp : proj (mixed S Y) ∅ = mixed S Y := by simp [proj]
  constructor
  · intro B hb
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hb
    rw [← emp] at hU
    exact Spread.project_face (empty_subset _) (notMem_empty i) hU
  · intro B hb C hc z
    change B \ X.erase i = C \ X.erase i at z
    have eq : B \ X = C \ X := by
      rw [← Spread.more B (erase_subset i X),← Spread.more C (erase_subset i X),z]
    change B ∈ face (mixed S Y) i at hb
    change C ∈ face (mixed S Y) i at hc
    rw [← emp] at hb hc
    exact Subset.antisymm
      (Spread.collapse f hi (empty_subset _) (notMem_empty i) hc hb eq.symm)
      (Spread.collapse f hi (empty_subset _) (notMem_empty i) hb hc eq)

lemma Frame.mixed_count (f : Frame S X Y H y) (hi : i ∈ X) :
    (face (mixed S Y) i).card ≤ (face (proj (mixed S Y) (X.erase i)) i).card := by
  obtain ⟨sub,inj⟩ := f.mixed_image hi
  have a := card_le_card sub
  rw [card_image_of_injOn inj] at a
  exact a

lemma Frame.lift (f : Frame S X Y H y) (e : Tight S X Y y) (hi : i ∈ X)
    (hb : B ∈ face (proj (mixed S Y) (X.erase i)) i) :
    ∃ U ∈ face (mixed S Y) i, U \ (X.erase i) = B := by
  obtain ⟨sub,inj⟩ := f.mixed_image hi
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injOn inj]
    have a := f.actual e hi
    have b := f.budget hi
    omega)
  rw [← eq] at hb
  exact mem_image.mp hb

lemma Frame.sharp (f : Frame S X Y H y) (e : Tight S X Y y) (hi : i ∈ X) :
    3*Y.card + 9 ≤ (face (proj S (X.erase i)) i).card := by
  let A := face (proj (mixed S Y) (X.erase i)) i
  have sub : A ∪ pairs H ⊆ face (proj S (X.erase i)) i := by
    refine union_subset ?_ (fun _ hb => f.pairFace hi hb)
    intro B hb
    obtain ⟨b,ib,w⟩ := mem_face.mp hb
    have m : proj (mixed S Y) (X.erase i) ⊆ proj S (X.erase i) := proj_subset (filter_subset _ _)
    exact mem_face.mpr ⟨m b,ib,m w⟩
  have d : Disjoint A (pairs H) := by
    refine disjoint_left.mpr ?_
    intro B hb hp
    obtain ⟨z,hz⟩ := (mem_filter.mp
      (mixed_proj (f.xy.mono_left (erase_subset i X)) (mem_face.mp hb).1)).2
    obtain ⟨zb,zy⟩ := mem_inter.mp hz
    exact disjoint_left.mp f.yh zy ((mem_pairs.mp hp).1 zb)
  have k := card_le_card sub
  rw [card_union_of_disjoint d,pairs_size f.tags] at k
  have a := f.actual e hi
  have b : (face (mixed S Y) i).card ≤ A.card := f.mixed_count hi
  omega

lemma Frame.ends (f : Frame S X Y H y) (e : Tight S X Y y)
    (hb : B ∈ proj S (Y.erase y)) (two : (B ∩ H).card = 2) : B ∈ S := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card by have := f.xbig; omega)
  rw [← eq_of_subset_of_card_le f.outside (f.leftover e hx).2] at hb
  rcases mem_union.mp hb with h|h
  · exact (mem_filter.mp h).1
  obtain ⟨C,hC,rfl⟩ := mem_image.mp h
  have sm : (H ∩ C).card ≤ 1 := (card_le_card inter_subset_right).trans (mem_gap.mp hC).2
  have a := card_sdiff_add_card_inter H C
  have u : H \ C ⊆ ((X ∪ H) \ C) ∩ H := by
    intro z hz
    obtain ⟨zh,zb⟩ := mem_sdiff.mp hz
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_union_right _ zh,zb⟩,zh⟩
  have b := card_le_card u
  have c := f.tags
  omega

lemma Frame.transfer (f : Frame S X Y H y) (hi : i ∈ X) :
    (face S i).card ≤ (face (proj S (Y.erase y)) i).card + 3*(Y.card-1) := by
  have iy := disjoint_left.mp f.xy hi
  have sub : face S i ⊆ face (mixed S Y) i ∪ face (outer S Y) i := by
    intro U hU
    obtain ⟨h,miss,up⟩ := mem_face.mp hU
    by_cases d : Disjoint U Y
    · exact mem_union_right _ (mem_face.mpr ⟨mem_filter.mpr ⟨h,d⟩,miss,
        mem_filter.mpr ⟨up,disjoint_insert_left.mpr ⟨iy,d⟩⟩⟩)
    have z : (U ∩ Y).Nonempty := nonempty_iff_ne_empty.mpr
      (fun q => d (disjoint_iff_inter_eq_empty.mpr q))
    have z' : (insert i U ∩ Y).Nonempty := by
      obtain ⟨j,hj⟩ := z
      obtain ⟨ju,jy⟩ := mem_inter.mp hj
      exact ⟨j,mem_inter.mpr ⟨mem_insert_of_mem ju,jy⟩⟩
    exact mem_union_left _ (mem_face.mpr ⟨mem_filter.mpr ⟨h,z⟩,miss,
      mem_filter.mpr ⟨up,z'⟩⟩)
  let L := (X ∪ H).erase i
  have ix : i ∈ X ∪ H := mem_union_left _ hi
  have lo : L ∈ lost X H := by
    have sm : ({i} : Finset (Fin n)) ∈ gap X H :=
      mem_gap.mpr ⟨singleton_subset_iff.mpr ix,by simp⟩
    refine mem_image.mpr ⟨_,sm,?_⟩
    ext z
    simp only [L,mem_sdiff,mem_singleton,mem_erase,and_comm]
  have up : X ∪ H ∈ lost X H := by
    refine mem_image.mpr ⟨∅,mem_gap.mpr ⟨empty_subset _,by simp⟩,?_⟩
    simp
  have extra : L ∉ face (outer S Y) i := by
    intro h
    have t := (f.overlap (mem_inter.mpr ⟨(mem_face.mp h).1,lo⟩)).1
    exact notMem_erase _ _ (t hi)
  have saving : insert L (face (outer S Y) i) ⊆ face (proj S (Y.erase y)) i := by
    intro U hU
    rcases mem_insert.mp hU with rfl|h
    · exact mem_face.mpr ⟨f.reserve lo,notMem_erase _ _,
        by rw [show insert i L = X ∪ H from insert_erase ix]; exact f.reserve up⟩
    obtain ⟨b,miss,v⟩ := mem_face.mp h
    exact mem_face.mpr ⟨f.outside (mem_union_left _ b),miss,f.outside (mem_union_left _ v)⟩
  have z := (card_le_card sub).trans (card_union_le _ _)
  have z' := card_le_card saving
  rw [card_insert_of_notMem extra] at z'
  have a := f.mixed_count hi
  have b := f.budget hi
  have c := f.ybig
  omega

end SplitTwoBlock
namespace SplitTwoBlock
open Finset OP2807.Bridge SplitThree
variable {n : ℕ} {S R F : Finset (Finset (Fin n))} {X Y H U V : Finset (Fin n)}
  {i j x y a b : Fin n} {L M : Fin n → ℤ}

lemma prefix_nested (il : Set.InjOn L (X : Set (Fin n))) (u : Initial X L U)
    (v : Initial X L V) : U ⊆ V ∨ V ⊆ U := by
  by_contra! bad
  obtain ⟨i,iu,iv⟩ := not_subset.mp bad.1
  obtain ⟨j,jv,ju⟩ := not_subset.mp bad.2
  rcases lt_trichotomy (L i) (L j) with e|e|e
  · exact iv (v.2 j jv i (u.1 iu) e)
  · exact iv ((il (u.1 iu) (v.1 jv) e).symm ▸ jv)
  · exact ju (u.2 i iu j (v.1 jv) e)

lemma exists_rank (hf : ChainOn X F) (sz : X.card+1 ≤ F.card)
    (k : ℕ) (hk : k ≤ X.card) : ∃ U ∈ F, U.card = k := by
  have inj : Set.InjOn Finset.card (F : Set (Finset (Fin n))) := by
    intro U u V v e
    rcases hf.2 U u V v with h|h
    · exact eq_of_subset_of_card_le h e.ge
    · exact (eq_of_subset_of_card_le h e.le).symm
  have eq : F.image Finset.card = range (X.card+1) := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨U,u,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.lt_succ_of_le (card_le_card (hf.1 U u)))
    · rw [card_range,card_image_of_injOn inj]
      exact sz
  exact mem_image.mp (eq.symm ▸ mem_range.mpr (Nat.lt_succ_of_le hk) :
    k ∈ F.image Finset.card)

lemma chain_axis (hf : ChainOn X F) (sz : X.card + 1 ≤ F.card) :
    ∃ L : Fin n → ℤ, Set.InjOn L (X : Set (Fin n)) ∧
      ∀ U, Initial X L U → U ∈ F := by
  let W := fun i : Fin n => F.filter fun T => i ∉ T
  let L := fun i : Fin n => ((W i).card : ℤ)
  have lt {U : Finset (Fin n)} {i j : Fin n} (hu : U ∈ F) (hi : i ∈ U) (hj : j ∉ U) :
      L i < L j := by
    have small : W i ⊂ W j := by
      refine ⟨?_,fun sub => (mem_filter.mp (sub (mem_filter.mpr ⟨hu,hj⟩))).2 hi⟩
      intro V hv
      obtain ⟨v,iv⟩ := mem_filter.mp hv
      refine mem_filter.mpr ⟨v,?_⟩
      intro jv
      rcases hf.2 U hu V v with e|e
      · exact iv (e hi)
      · exact hj (e jv)
    exact Int.ofNat_lt.mpr (card_lt_card small)
  obtain ⟨P,px,s,sep⟩ := representatives hf
  have eq := eq_of_subset_of_card_le px (by omega)
  rw [eq] at sep
  have il : Set.InjOn L (X : Set (Fin n)) := by
    intro i hi j hj e
    by_contra ne
    obtain ⟨V,v,⟨iv,jv⟩|⟨jv,iv⟩⟩ := sep i hi j hj ne
    · exact ne_of_lt (lt v iv jv) e
    · exact ne_of_lt (lt v jv iv) e.symm
  refine ⟨L,il,?_⟩
  intro U u
  obtain ⟨V,v,h⟩ := exists_rank hf sz U.card (card_le_card u.1)
  have iv : Initial X L V := by
    refine ⟨hf.1 V v,?_⟩
    intro i hi j _ ji
    by_contra nj
    exact not_lt_of_ge (lt v hi nj).le ji
  rcases prefix_nested il u iv with s|s
  · rwa [eq_of_subset_of_card_le s h.le]
  · rwa [← eq_of_subset_of_card_le s h.ge]

lemma chain_full_edges (hf : ChainOn X F) (zero : ∅ ∈ F)
    (step : ∀ i ∈ X, ∃ U ∈ F, i ∉ U ∧ insert i U ∈ F) : X.card+1 ≤ F.card := by
  classical
  choose! g low miss high using step
  let f := fun i => insert i (g i)
  have dif {i j : Fin n} (hi : i ∈ X) (hj : j ∈ X) (e : f i = f j)
      (ne : i ≠ j) : i ∈ g j :=
    (mem_insert.mp (show i ∈ f j by rw [← e]; exact mem_insert_self _ _)).resolve_left ne
  have inj : Set.InjOn f (X : Set (Fin n)) := by
    intro i hi j hj e
    by_contra ne
    rcases hf.2 _ (low i hi) _ (low j hj) with s|s
    · exact miss j hj (s (dif hj hi e.symm (Ne.symm ne)))
    · exact miss i hi (s (dif hi hj e ne))
  have sub : insert (∅ : Finset (Fin n)) (X.image f) ⊆ F :=
    insert_subset_iff.mpr ⟨zero,image_subset_iff.mpr high⟩
  have no : (∅ : Finset (Fin n)) ∉ X.image f := by simp [f]
  have u := card_le_card sub
  rwa [card_insert_of_notMem no,card_image_of_injOn inj] at u

lemma full_sub (hf : ChainOn X F) (hg : ChainOn X S) (size : X.card+1 ≤ F.card)
    (comp : ∀ U ∈ S, ∀ V ∈ F, U ⊆ V ∨ V ⊆ U) : S ⊆ F := by
  intro U h
  obtain ⟨V,v,e⟩ := exists_rank hf size U.card (card_le_card (hg.1 U h))
  rcases comp U h V v with g|g
  · rwa [eq_of_subset_of_card_le g e.le]
  · rwa [← eq_of_subset_of_card_le g e.ge]

end SplitTwoBlock
namespace SplitTwoBlock
open Finset OP2807.Bridge SplitPuncture SplitThree
variable {n : ℕ} {S R : Finset (Finset (Fin n))} {X Y H U V W B C : Finset (Fin n)}
  {i j x y a b : Fin n} {L M : Fin n → ℤ}

def fiber (S : Finset (Finset (Fin n))) (Y : Finset (Fin n)) (a b : Fin n) (U : Finset (Fin n)) :=
  Y.powerset.filter fun V => insert a (insert b (U ∪ V)) ∈ S ∨ (insert a (insert b (U ∪ V)))ᶜ ∈ S

lemma mem_fiber : V ∈ fiber S Y a b U ↔ V ⊆ Y ∧ Side S (insert a (insert b (U ∪ V))) := by
  simp only [fiber,mem_filter,mem_powerset,Side]

lemma tags_two (ah : a ∈ H) (bh : b ∈ H) (ne : a ≠ b)
    (dis : Disjoint U H) : ((insert a (insert b U)) ∩ H).card = 2 := by
  have z : insert a (insert b U) ∩ H = {a,b} := by
    ext i
    have t : i ∈ U → i ∉ H := fun h => disjoint_left.mp dis h
    simp only [mem_insert,mem_inter,mem_singleton]
    grind only
  rw [z]
  simp [ne]

/-- The sharp count leaves room for a balanced trace only at an endpoint. -/
lemma Frame.to_empty (f : Frame S X Y H y) (e : Tight S X Y y)
    (row : Side S W) (two : (W ∩ H).card = 2) (no : y ∉ W) :
    Side S (W \ Y) := by
  have eq : W \ Y.erase y = W \ Y := by
    ext j
    simp only [mem_sdiff,mem_erase]
    grind
  apply Or.inl
  apply f.ends e (mem_image.mpr ⟨W,f.take row no,eq⟩)
  have h : (W \ Y) ∩ H = W ∩ H := by
    ext j
    have t : j ∈ H → j ∉ Y := fun hh => disjoint_left.mp f.yh.symm hh
    simp only [mem_inter,mem_sdiff]
    tauto
  rw [h,two]

lemma Frame.to_all (f : Frame S X Y H y) (e : Tight S X Y y)
    (row : Side S W) (two : (W ∩ H).card = 2) (yes : y ∈ W) :
    Side S (W ∪ Y) := by
  have a := card_sdiff_add_card_inter H W
  rw [sdiff_eq_inter_compl,inter_comm H Wᶜ,inter_comm H W,two,f.tags] at a
  have h := (f.to_empty e row.flip (by omega) (fun k => mem_compl.mp k yes)).flip
  rwa [show (Wᶜ \ Y)ᶜ = W ∪ Y by ext j; simp only [mem_compl,mem_sdiff,mem_union]; tauto] at h

lemma Frame.fiber_comp (f : Frame S X Y H y) (ah : a ∈ H) (bh : b ∈ H) (ne : a ≠ b)
    (us : U ⊆ X) (ws : W ⊆ X) (hit : (U ∩ W).Nonempty)
    (v : V ∈ fiber S Y a b U) (c : C ∈ fiber S Y a b W) : V ⊆ C ∨ C ⊆ V := by
  obtain ⟨i,h⟩ := hit
  obtain ⟨iu,iw⟩ := mem_inter.mp h
  obtain ⟨vy,hv⟩ := mem_fiber.mp v
  obtain ⟨cy,hc⟩ := mem_fiber.mp c
  let A := insert a (insert b (U ∪ V))
  let B := insert a (insert b (W ∪ C))
  have tag : ∀ Z ⊆ X, ∀ T ⊆ Y, insert a (insert b (Z ∪ T)) ∩ H.erase a = {b} := by
    intro Z hz T ht
    ext j
    have jz : j ∈ Z → j ∉ H := fun h => disjoint_left.mp f.xh (hz h)
    have jt : j ∈ T → j ∉ H := fun h => disjoint_left.mp f.yh (ht h)
    simp only [mem_insert,mem_inter,mem_erase,mem_union,mem_singleton]
    grind only
  have ta : A ∩ H.erase a = {b} := tag U us V vy
  have tb : B ∩ H.erase a = {b} := tag W ws C cy
  have miss : 1 < (H.erase a \ A).card := by
    have t := card_sdiff_add_card_inter (H.erase a) A
    rw [inter_comm,ta,card_singleton,card_erase_of_mem ah,f.tags] at t
    omega
  have fan := SquareRule.tagFan f.tags f.xh ah f.sx
  have ai := ne_of_mem_of_not_mem ah (disjoint_left.mp f.xh (us iu))
  have res := fan.chain f.ok hv hc (ta.trans tb.symm) miss
    (mem_inter.mpr ⟨mem_insert_self _ _,mem_insert_self _ _⟩) (mem_insert_self _ _)
    (mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ iu)),mem_insert_of_mem (us iu)⟩)
    (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ iw))) ai
  have read (Z) (s : Z ⊆ X) (T : Finset (Fin n)) (j) (jy : j ∈ Y) :
      j ∈ insert a (insert b (Z ∪ T)) ∩ (insert a X)ᶜ ↔ j ∈ T := by
    have jx := disjoint_left.mp f.xy.symm jy
    have jh := disjoint_left.mp f.yh jy
    simp [show j ≠ a from (ne_of_mem_of_not_mem ah jh).symm,
      show j ≠ b from (ne_of_mem_of_not_mem bh jh).symm,jx,show j ∉ Z from fun g => jx (s g)]
  rcases res with l|l
  · exact Or.inl (fun j hj => (read W ws C j (vy hj)).mp (l ((read U us V j (vy hj)).mpr hj)))
  · exact Or.inr (fun j hj => (read U us V j (cy hj)).mp (l ((read W ws C j (cy hj)).mpr hj)))

lemma Frame.fiber_chain (f : Frame S X Y H y) (ah : a ∈ H) (bh : b ∈ H) (ne : a ≠ b)
    (us : U ⊆ X) (pos : U.Nonempty) : ChainOn Y (fiber S Y a b U) := by
  refine ⟨fun _ h => (mem_fiber.mp h).1,?_⟩
  exact fun _ v _ w => f.fiber_comp ah bh ne us us (by simpa using pos) v w

lemma Frame.fiber_step (f : Frame S X Y H y) (r : ReturnFrames S X Y H)
    (ah : a ∈ H) (bh : b ∈ H) (u : U ⊆ X) (pos : U.Nonempty) (proper : U ≠ X)
    (ends : Side S (insert a (insert b U)) ∧ Side S (insert a (insert b (U ∪ Y))))
    (j : Fin n) (jy : j ∈ Y) :
    ∃ V ∈ fiber S Y a b U, j ∉ V ∧ insert j V ∈ fiber S Y a b U := by
  obtain ⟨x,hx,xu⟩ := not_subset.mp (show ¬ X ⊆ U from fun h => proper (Subset.antisymm u h))
  obtain ⟨R,g,e,same⟩ := r x hx
  have xh := disjoint_left.mp f.xh hx
  have xy := disjoint_left.mp f.xy hx
  have xa := (ne_of_mem_of_not_mem ah xh).symm
  have xb := (ne_of_mem_of_not_mem bh xh).symm
  let D := Y.erase j
  let T := insert a (insert b U)
  have ty : Disjoint T Y := disjoint_insert_left.mpr ⟨disjoint_left.mp f.yh.symm ah,
    disjoint_insert_left.mpr ⟨disjoint_left.mp f.yh.symm bh,f.xy.mono_left u⟩⟩
  have tx : x ∉ T := by simp [T,xa,xb,xu]
  have mx : (T ∩ X).Nonempty := by
    obtain ⟨i,hi⟩ := pos
    exact ⟨i,mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hi),u hi⟩⟩
  have top : Side R (T ∪ Y) := by
    rw [← same]
    simpa only [T,insert_union] using ends.2
  have bottom : T ∈ mixed R X := mem_filter.mpr ⟨g.take ((same _).mp ends.1) tx,mx⟩
  have upper : T ∪ Y ∈ mixed R X := by
    refine mem_filter.mpr ⟨g.take top (by simp [tx,xy]),?_⟩
    obtain ⟨i,hi⟩ := mx
    exact ⟨i,mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hi).1,(mem_inter.mp hi).2⟩⟩
  have ht : T ∈ face (proj (mixed R X) D) j := by
    refine mem_face.mpr ⟨mem_image.mpr ⟨_,bottom,sdiff_free ty⟩,
      disjoint_left.mp ty.symm jy,mem_image.mpr ⟨_,upper,?_⟩⟩
    ext i
    have it : i ∈ T → i ∉ Y := fun h => disjoint_left.mp ty h
    simp only [mem_sdiff,mem_union,mem_insert,D,mem_erase]
    grind only
  obtain ⟨B,bm,eq⟩ := g.lift e jy ht
  obtain ⟨lo,jb,up⟩ := mem_face.mp bm
  have be : B = T ∪ (B ∩ Y) := by
    rw [← eq]
    ext i
    simp only [mem_union,mem_inter,mem_sdiff,mem_erase]
    grind
  refine ⟨B ∩ Y,mem_fiber.mpr ⟨inter_subset_right,?_⟩,
    fun k => jb (mem_inter.mp k).1,mem_fiber.mpr ⟨insert_subset jy inter_subset_right,?_⟩⟩
  · have s := (same B).mpr (Or.inl (mem_filter.mp lo).1)
    rw [be] at s
    simpa only [T,insert_union] using s
  · have s := (same (insert j B)).mpr (Or.inl (mem_filter.mp up).1)
    rw [be] at s
    rw [show insert a (insert b (U ∪ insert j (B ∩ Y))) = insert j (T ∪ (B ∩ Y)) by
      ext i; simp only [mem_insert,mem_union,T]; tauto]
    exact s

lemma Frame.both_edges (f : Frame S X Y H y) (r : ReturnFrames S X Y H)
    (ah : a ∈ H) (bh : b ∈ H) (ne : a ≠ b) (u : U ⊆ X) (pos : U.Nonempty)
    (proper : U ≠ X) (v : V ∈ fiber S Y a b U) :
    Side S (insert a (insert b V)) ∧ Side S (insert a (insert b (X ∪ V))) := by
  obtain ⟨vy,hv⟩ := mem_fiber.mp v
  have d : Disjoint (U ∪ V) H := disjoint_union_left.mpr ⟨f.xh.mono_left u,f.yh.mono_left vy⟩
  have two := tags_two ah bh ne d
  have sub : Disjoint V X := f.xy.symm.mono_left vy
  have ax := disjoint_left.mp f.xh.symm ah
  have bx := disjoint_left.mp f.xh.symm bh
  constructor
  · obtain ⟨x,hx,xu⟩ := not_subset.mp (show ¬ X ⊆ U from fun h => proper (Subset.antisymm u h))
    obtain ⟨R,g,e,same⟩ := r x hx
    have no : x ∉ insert a (insert b (U ∪ V)) := by
      simp [ne_of_mem_of_not_mem hx ax,ne_of_mem_of_not_mem hx bx,xu,disjoint_left.mp sub.symm hx]
    have t := g.to_empty e ((same _).mp hv) two no
    rw [show insert a (insert b (U ∪ V)) \ X = insert a (insert b V) by
      ext j
      have h : j ∈ U → j ∈ X := fun k => u k
      have w : j ∈ V → j ∉ X := fun k => disjoint_left.mp sub k
      simp only [mem_sdiff,mem_insert,mem_union]
      grind only] at t
    exact (same _).mpr t
  · obtain ⟨x,xu⟩ := pos
    obtain ⟨R,g,e,same⟩ := r x (u xu)
    have t := g.to_all e ((same _).mp hv) two (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ xu)))
    rw [show insert a (insert b (U ∪ V)) ∪ X = insert a (insert b (X ∪ V)) by
      ext j
      have h : j ∈ U → j ∈ X := fun k => u k
      simp only [mem_insert,mem_union]
      tauto] at t
    exact (same _).mpr t

end SplitTwoBlock
namespace SplitTwoBlock
open Finset OP2807.Bridge SplitPuncture
variable {n : ℕ} {S R : Finset (Finset (Fin n))} {X Y H B C D U V W : Finset (Fin n)}
  {a b c d i j t x y : Fin n}

def Inner (X : Finset (Fin n)) (U : Finset (Fin n)) :=
  U ⊆ X ∧ U.Nonempty ∧ U ≠ X

def Cross (S : Finset (Finset (Fin n))) (X Y : Finset (Fin n)) (a b : Fin n) :=
  ∃ U V, Inner X U ∧ Inner Y V ∧ V ∈ fiber S Y a b U

lemma Frame.small (f : Frame S X Y H y) (u : Side S U)
    (ix : i ∈ X) (iu : i ∈ U) (meet : (U ∩ Y).Nonempty) (few : (U ∩ H).card < 2) :
    U ∩ H = ∅ ∧ (U ∩ Y).card = 1 := by
  have no : Disjoint U H := by
    refine disjoint_left.mpr ?_
    intro t tu th
    obtain ⟨j,k⟩ := meet
    obtain ⟨ju,jy⟩ := mem_inter.mp k
    have tj := ne_of_mem_of_not_mem th (disjoint_left.mp f.yh jy)
    have big : 1 < (U ∩ insert t Y).card := one_lt_card.mpr
      ⟨t,mem_inter.mpr ⟨tu,mem_insert_self _ _⟩,j,mem_inter.mpr
        ⟨ju,mem_insert_of_mem jy⟩,tj⟩
    obtain ⟨z,hz⟩ := (SquareRule.tagFan f.tags f.yh th f.sy).blocks f.ok u
      ⟨i,iu,SquareRule.away f.xy f.xh ix th,fun e => disjoint_left.mp f.xh ix (mem_erase.mp e).2⟩ big
    obtain ⟨zu,ze⟩ := mem_inter.mp hz
    obtain ⟨zt,zh⟩ := mem_erase.mp ze
    exact (not_lt_of_ge (show 2 ≤ (U ∩ H).card from one_lt_card.mpr
      ⟨z,mem_inter.mpr ⟨zu,zh⟩,t,mem_inter.mpr ⟨tu,th⟩,zt⟩)) few
  have l := card_pos.mpr meet
  have d := lt_of_not_ge (f.block u no ⟨i,mem_inter.mpr ⟨iu,ix⟩⟩)
  exact ⟨disjoint_iff_inter_eq_empty.mp no,by omega⟩

def stamp (i a : Fin n) (B : Finset (Fin n)) :=
  if a ∈ B then insert i B else Bᶜ

lemma Frame.stamps (f : Frame S X Y H y) (hi : i ∈ X) (ha : a ∈ H)
    (hb : B ∈ face (mixed S Y) i) :
    let U := stamp i a B
    Side S U ∧ Side S (U.erase i) ∧ i ∈ U ∧ a ∈ U ∧ Inner Y (U ∩ Y) := by
  obtain ⟨lo,miss,up⟩ := mem_face.mp hb
  obtain ⟨l,non⟩ := mem_filter.mp lo
  have v : Side S B := .inl l
  have w : Side S (insert i B) := .inl (mem_filter.mp up).1
  have q := f.root _ l
  dsimp only [stamp]
  split
  · rw [erase_insert miss]
    refine ⟨w,v,mem_insert_self _ _,mem_insert_of_mem (by assumption),inter_subset_right,?_,?_⟩
    · obtain ⟨z,hz⟩ := non
      exact ⟨z,mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hz).1,(mem_inter.mp hz).2⟩⟩
    · intro eq
      have g : y ∈ insert i B ∩ Y := by rw [eq]; exact f.ref
      exact f.root _ (mem_filter.mp up).1 (mem_inter.mp g).1
  · rw [show Bᶜ.erase i = (insert i B)ᶜ by ext z; simp]
    refine ⟨v.flip,w.flip,mem_compl.mpr miss,mem_compl.mpr (by assumption),inter_subset_right,
      ⟨y,mem_inter.mpr ⟨mem_compl.mpr q,f.ref⟩⟩,?_⟩
    obtain ⟨z,hz⟩ := non
    intro eq
    obtain ⟨zb,zy⟩ := mem_inter.mp hz
    exact mem_compl.mp (mem_inter.mp (show z ∈ Bᶜ ∩ Y by rw [eq]; exact zy)).1 zb

lemma Frame.stamp_inj (f : Frame S X Y H y) (hi : i ∈ X)
    (hb : B ∈ face (mixed S Y) i) (hc : C ∈ face (mixed S Y) i)
    (tag : stamp i a B ∩ H = stamp i a C ∩ H)
    (part : stamp i a B ∩ Y = stamp i a C ∩ Y) : B = C := by
  have eq (z : Fin n) (out : z ∉ X) : z ∈ stamp i a B ↔ z ∈ stamp i a C := by
    rcases f.all z with h|h|h
    · contradiction
    · simpa only [mem_inter,h,and_true] using (show z ∈ stamp i a B ∩ Y ↔ z ∈ stamp i a C ∩ Y by rw [part])
    · simpa only [mem_inter,h,and_true] using (show z ∈ stamp i a B ∩ H ↔ z ∈ stamp i a C ∩ H by rw [tag])
  have yx := disjoint_left.mp f.xy.symm f.ref
  have ey := ne_of_mem_of_not_mem hi yx
  have yb := f.root _ (mem_filter.mp (mem_face.mp hb).1).1
  have yc := f.root _ (mem_filter.mp (mem_face.mp hc).1).1
  have ori := eq y yx
  have trace : B \ X = C \ X := by
    ext z
    by_cases h : z ∈ X
    · simp [h]
    have ne := (ne_of_mem_of_not_mem hi h).symm
    have e := eq z h
    by_cases b : a ∈ B <;> by_cases c : a ∈ C <;>
      simp [stamp,b,c,ne,h,yb,yc,ey.symm] at ori e ⊢ <;> tauto
  have emp : proj (mixed S Y) ∅ = mixed S Y := by simp [proj]
  rw [← emp] at hb hc
  exact Subset.antisymm (Spread.collapse f hi (empty_subset _) (notMem_empty i) hc hb trace.symm)
    (Spread.collapse f hi (empty_subset _) (notMem_empty i) hb hc trace)

lemma Frame.shape (f : Frame S X Y H y) (hi : i ∈ X) (ha : a ∈ H)
    (hb : B ∈ face (mixed S Y) i) :
    let U := stamp i a B
    (U ∩ H).card = 2 ∨ U ∩ H = H ∧ (Y \ (U ∩ Y)).card = 1 := by
  obtain ⟨u,v,iu,au,q⟩ := f.stamps hi ha hb
  let U := stamp i a B
  change (U ∩ H).card = 2 ∨ U ∩ H = H ∧ (Y \ (U ∩ Y)).card = 1
  rcases lt_trichotomy (U ∩ H).card 2 with h|h|h
  · have no := (f.small u hi iu q.2.1 h).1
    have ah : a ∈ stamp i a B ∩ H := mem_inter.mpr ⟨au,ha⟩
    rw [no] at ah
    exact (notMem_empty a ah).elim
  · exact .inl h
  have part (D : Finset (Fin n)) (dis : Disjoint X D) :
      (U.erase i)ᶜ ∩ D = D \ (U ∩ D) := by
    ext z
    have miss := disjoint_left.mp dis hi
    simp only [mem_sdiff,mem_compl,mem_erase,mem_inter]
    grind only
  have ph := part H f.xh
  have py := part Y f.xy
  have co := card_sdiff_add_card_eq_card (inter_subset_right : U ∩ H ⊆ H)
  have num := f.tags
  have ne : (Y \ (U ∩ Y)).Nonempty := sdiff_nonempty.mpr (fun e => q.2.2 (Subset.antisymm q.1 e))
  obtain ⟨small,sz⟩ := f.small (U := (U.erase i)ᶜ) v.flip hi (mem_compl.mpr (notMem_erase _ _))
    (by rw [py]; exact ne) (by rw [ph]; omega)
  rw [ph] at small
  rw [py] at sz
  exact .inr ⟨Subset.antisymm inter_subset_right (sdiff_eq_empty_iff_subset.mp small),sz⟩

lemma Frame.read_fiber (f : Frame S X Y H y) (row : Side S U)
    (tag : U ∩ H = {a,b}) : U ∩ Y ∈ fiber S Y a b (U ∩ X) := by
  refine mem_fiber.mpr ⟨inter_subset_right,?_⟩
  convert row using 1
  ext z
  have t : z ∈ U ∩ H ↔ z ∈ ({a,b} : Finset (Fin n)) := by rw [tag]
  have w := f.all z
  simp only [mem_insert,mem_singleton,mem_inter,mem_union] at t ⊢
  tauto

lemma Frame.cross_of_stamp (f : Frame S X Y H y) (hi : i ∈ X) (ha : a ∈ H)
    (hb : B ∈ face (mixed S Y) i) (tag : stamp i a B ∩ H = {a,b}) :
    Cross S X Y a b := by
  obtain ⟨u,v,iu,au,q⟩ := f.stamps hi ha hb
  let U := stamp i a B
  by_cases proper : U ∩ X = X
  · have ev : U.erase i ∩ H = {a,b} := by
      rw [← tag]
      ext j
      have miss := disjoint_left.mp f.xh hi
      simp only [mem_inter,mem_erase,U]
      grind only
    have ey : U.erase i ∩ Y = U ∩ Y := by
      ext j
      have miss := disjoint_left.mp f.xy hi
      simp only [mem_inter,mem_erase]
      grind only
    refine ⟨U.erase i ∩ X,U.erase i ∩ Y,⟨inter_subset_right,?_,?_⟩,
      by rw [ey]; exact q, f.read_fiber v ev⟩
    · have x := f.xbig
      obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (X.erase i).card by rw [card_erase_of_mem hi]; omega)
      obtain ⟨ne,jx⟩ := mem_erase.mp hj
      have ju := (mem_inter.mp (show j ∈ U ∩ X by rw [proper]; exact jx)).1
      exact ⟨j,mem_inter.mpr ⟨mem_erase.mpr ⟨ne,ju⟩,jx⟩⟩
    · intro h
      have z : i ∈ U.erase i ∩ X := by rw [h]; exact hi
      exact notMem_erase _ _ (mem_inter.mp z).1
  exact ⟨_,_,⟨inter_subset_right,⟨i,mem_inter.mpr ⟨iu,hi⟩⟩,proper⟩,q,f.read_fiber u tag⟩

lemma Frame.end_count (f : Frame S X Y H y) (hi : i ∈ X) (ha : a ∈ H) :
    ((face (mixed S Y) i).filter fun B => (stamp i a B ∩ H).card ≠ 2).card ≤ Y.card := by
  let F := (face (mixed S Y) i).filter fun B => (stamp i a B ∩ H).card ≠ 2
  let g := fun B => Y \ (stamp i a B ∩ Y)
  have key (B) (h : B ∈ F) : stamp i a B ∩ H = H ∧ (g B).card = 1 :=
    (f.shape hi ha (mem_filter.mp h).1).resolve_left (mem_filter.mp h).2
  have sub : F.image g ⊆ Y.powersetCard 1 := by
    apply image_subset_iff.mpr
    exact fun B h => mem_powersetCard.mpr ⟨sdiff_subset,(key B h).2⟩
  have inj : Set.InjOn g (F : Set (Finset (Fin n))) := by
    intro B hb C hc eq
    refine f.stamp_inj (a := a) hi (mem_filter.mp hb).1 (mem_filter.mp hc).1
      ((key _ hb).1.trans (key _ hc).1.symm) ?_
    ext z
    have e : z ∈ g B ↔ z ∈ g C := by rw [eq]
    simp only [g,mem_sdiff,mem_inter] at e ⊢
    tauto
  have le := card_le_card sub
  rw [card_image_of_injOn inj,card_powersetCard,Nat.choose_one_right] at le
  exact le

lemma Frame.another (f : Frame S X Y H y) (e : Tight S X Y y)
    (hi : i ∈ X) (ha : a ∈ H) (hb : b ∈ H) (ab : a ≠ b) :
    ∃ c ∈ H, a ≠ c ∧ b ≠ c ∧ Cross S X Y a c := by
  by_contra! bad
  let F := face (mixed S Y) i
  let pred := fun B => (stamp i a B ∩ H).card = 2
  let G := F.filter pred
  have all (B) (h : B ∈ G) : stamp i a B ∩ H = {a,b} := by
    obtain ⟨w,z⟩ := mem_filter.mp h
    have aU := (f.stamps hi ha w).2.2.2.1
    obtain ⟨p,q,ne,eq⟩ := card_eq_two.mp z
    have am : a ∈ ({p,q} : Finset (Fin n)) := by rw [← eq]; exact mem_inter.mpr ⟨aU,ha⟩
    have sol : ∃ c, a ≠ c ∧ stamp i a B ∩ H = {a,c} := by
      rcases mem_insert.mp am with rfl|h
      · exact ⟨q,ne,eq⟩
      obtain rfl := mem_singleton.mp h
      exact ⟨p,ne.symm,eq.trans (pair_comm _ _)⟩
    obtain ⟨c,ac,t⟩ := sol
    have ch := (mem_inter.mp (show c ∈ stamp i a B ∩ H by rw [t]; simp)).2
    by_cases k : b = c
    · rwa [k]
    exact (bad c ch ac k (f.cross_of_stamp hi ha w t)).elim
  let g := fun B => (stamp i a B ∩ Y).card
  have sub : G.image g ⊆ Ico 1 Y.card := by
    apply image_subset_iff.mpr
    intro B h
    have q := (f.stamps hi ha (mem_filter.mp h).1).2.2.2.2
    exact mem_Ico.mpr ⟨card_pos.mpr q.2.1,card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨q.1,q.2.2⟩)⟩
  have inj : Set.InjOn g (G : Set (Finset (Fin n))) := by
    intro B u C v eq
    have hb' := (mem_filter.mp u).1
    have hc' := (mem_filter.mp v).1
    obtain ⟨h1,_,i1,_⟩ := f.stamps hi ha hb'
    obtain ⟨h2,_,i2,_⟩ := f.stamps hi ha hc'
    refine f.stamp_inj hi hb' hc' ((all _ u).trans (all _ v).symm) ?_
    rcases f.fiber_comp ha hb ab inter_subset_right inter_subset_right
      ⟨i,mem_inter.mpr ⟨mem_inter.mpr ⟨i1,hi⟩,mem_inter.mpr ⟨i2,hi⟩⟩⟩
      (f.read_fiber h1 (all _ u)) (f.read_fiber h2 (all _ v)) with s|s
    · exact eq_of_subset_of_card_le s (le_of_eq eq.symm)
    exact (eq_of_subset_of_card_le s (le_of_eq eq)).symm
  have le := card_le_card sub
  rw [card_image_of_injOn inj,Nat.card_Ico] at le
  have num := card_filter_add_card_filter_not (s := F) pred
  have m := f.end_count hi ha
  have big := f.actual e hi
  have l := f.ybig
  change (F.filter pred).card ≤ Y.card-1 at le
  change (F.filter fun x => ¬ pred x).card ≤ Y.card at m
  change 3*Y.card ≤ F.card + 2 at big
  omega

end SplitTwoBlock
namespace SplitTwoBlock
open Finset OP2807.Bridge SplitPuncture SplitThree
variable {n : ℕ} {S R : Finset (Finset (Fin n))} {X Y H B C U V W : Finset (Fin n)}
  {a b c d i x y : Fin n}

lemma exchange (s : Same S R) (u : U ⊆ X) (v : V ∈ fiber S Y a b U) :
    U ∈ fiber R X a b V := by
  refine mem_fiber.mpr ⟨u,(s _).mp ?_⟩
  rw [union_comm]
  exact (mem_fiber.mp v).2

lemma Frame.large_fiber (f : Frame S X Y H y) (r : ReturnFrames S X Y H)
    (g : Frame R Y X H x) (t : ReturnFrames R Y X H) (s : Same S R)
    (ah : a ∈ H) (bh : b ∈ H) (ne : a ≠ b)
    (u : Inner X U) (v : Inner Y V) (q : V ∈ fiber S Y a b U) :
    Y.card+1 ≤ (fiber S Y a b U).card := by
  obtain ⟨lo,up⟩ := g.both_edges t ah bh ne v.1 v.2.1 v.2.2 (exchange s u.1 q)
  have ends : Side S (insert a (insert b U)) ∧ Side S (insert a (insert b (U ∪ Y))) :=
    ⟨(s _).mpr lo,(s _).mpr (by rw [union_comm]; exact up)⟩
  apply chain_full_edges (f.fiber_chain ah bh ne u.1 u.2.1) _
    (f.fiber_step r ah bh u.1 u.2.1 u.2.2 ends)
  exact mem_fiber.mpr ⟨empty_subset _,by rw [union_empty]; exact ends.1⟩

lemma Frame.grid_of_cross (f : Frame S X Y H y) (r : ReturnFrames S X Y H)
    (g : Frame R Y X H x) (t : ReturnFrames R Y X H) (s : Same S R)
    (ah : a ∈ H) (bh : b ∈ H) (ne : a ≠ b) (cross : Cross S X Y a b) :
    ∃ L N : Fin n → ℤ, Set.InjOn L (X : Set (Fin n)) ∧ Set.InjOn N (Y : Set (Fin n)) ∧
      Grid S X Y a b L N := by
  obtain ⟨U,V,u,v,q⟩ := cross
  have j := f.fiber_chain ah bh ne u.1 u.2.1
  have k := g.fiber_chain ah bh ne v.1 v.2.1
  have sy : Same R S := fun D => (s D).symm
  obtain ⟨L,il,rows⟩ := chain_axis k
    (g.large_fiber t f r sy ah bh ne v u (exchange s u.1 q))
  obtain ⟨N,in',cols⟩ := chain_axis j (f.large_fiber r g t s ah bh ne u v q)
  refine ⟨L,N,il,in',?_⟩
  intro B hb C hc
  obtain ⟨lo,up⟩ := f.both_edges r ah bh ne u.1 u.2.1 u.2.2 (cols C hc)
  rcases B.eq_empty_or_nonempty with h|np
  · rw [h,empty_union]; exact lo
  by_cases e : B = X
  · rw [e]; exact up
  have big := f.large_fiber r g t s ah bh ne (show Inner X B from ⟨hb.1,np,e⟩)
    v (exchange sy v.1 (rows B hb))
  have hit : (X ∩ B).Nonempty := by
    obtain ⟨i,hi⟩ := np
    exact ⟨i,mem_inter.mpr ⟨hb.1 hi,hi⟩⟩
  have xne : X.Nonempty := card_pos.mp (by have := f.xbig; omega)
  have sub := full_sub (f.fiber_chain ah bh ne hb.1 np)
    (f.fiber_chain ah bh ne Subset.rfl xne) big (fun _ m _ n =>
      f.fiber_comp ah bh ne Subset.rfl hb.1 hit m n)
  exact (mem_fiber.mp (sub (mem_fiber.mpr ⟨hc.1,up⟩))).2

lemma Frame.grids (f : Frame S X Y H y) (e : Tight S X Y y) (r : ReturnFrames S X Y H)
    (g : Frame R Y X H x) (t : ReturnFrames R Y X H) (s : Same S R) :
    ∃ a b c d : Fin n, ∃ L M N P : Fin n → ℤ, H = {a,b,c,d} ∧ [a,b,c,d].Nodup ∧
    Set.InjOn L (X : Set (Fin n)) ∧ Set.InjOn M (X : Set (Fin n)) ∧
    Set.InjOn N (Y : Set (Fin n)) ∧ Set.InjOn P (Y : Set (Fin n)) ∧
    Grid S X Y a b L N ∧ Grid S X Y a c M P := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < X.card by have := f.xbig; omega)
  obtain ⟨a,p,q,w,ap,_,_,_,_,_,eq⟩ := card_eq_four.mp f.tags
  have ah : a ∈ H := by simp [eq]
  have ph : p ∈ H := by simp [eq]
  obtain ⟨b,bh,ab,_,grid⟩ := f.another e hi ah ph ap
  obtain ⟨c,ch,ac,bc,grid'⟩ := f.another e hi ah bh ab
  obtain ⟨L,N,l,u,left⟩ := f.grid_of_cross r g t s ah bh ab grid
  obtain ⟨M,P,m,v,right⟩ := f.grid_of_cross r g t s ah ch ac grid'
  have sub : ({a,b,c} : Finset (Fin n)) ⊆ H := by
    intro z hz
    simp at hz
    rcases hz with rfl|rfl|rfl <;> assumption
  have sz : ({a,b,c} : Finset (Fin n)).card = 3 := by simp [ab,ac,bc]
  obtain ⟨d,dh,miss⟩ := exists_of_ssubset (show ({a,b,c} : Finset (Fin n)) ⊂ H from
    Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun e => by rw [e,f.tags] at sz; omega⟩)
  simp at miss
  have nd : [a,b,c,d].Nodup := by simp; grind
  refine ⟨a,b,c,d,L,M,N,P,?_,nd,l,m,u,v,left,right⟩
  symm
  apply eq_of_subset_of_card_le
  · intro z hz
    simp at hz
    rcases hz with rfl|rfl|rfl|rfl <;> assumption
  rw [f.tags]
  simp [ab,ac,bc,Ne.symm miss.1,Ne.symm miss.2.1,Ne.symm miss.2.2]

end SplitTwoBlock
namespace SplitTwoBlock
open Finset OP2807.Bridge

-- Uses the common definitions Initial, Parallel and Grid.
namespace Align
variable {n : ℕ} {S : Finset (Finset (Fin n))} {X Y H U : Finset (Fin n)}
  {a b c d i j k t x y : Fin n} {L M N P : Fin n → ℤ}

lemma other (h : Initial X (-L) U) : Initial X L (X \ U) := by
  refine ⟨sdiff_subset,?_⟩
  intro i hi j hj lt
  obtain ⟨ix,nu⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨hj,fun ju => nu (h.2 j ju i ix
    (by simpa only [Pi.neg_apply,neg_lt_neg_iff] using lt))⟩

lemma flip (xy : Disjoint X Y) (xh : Disjoint X {a,b,c,d}) (yh : Disjoint Y {a,b,c,d})
    (nd : [a,b,c,d].Nodup) (cover : X ∪ Y ∪ {a,b,c,d} = univ)
    (g : Grid S X Y a b L N) : Grid S X Y c d (-L) (-N) := by
  intro U hu V hv
  have w := (g _ (other hu) _ (other hv)).flip
  convert w using 1
  ext z
  have hit : z ∈ X ∪ Y ∪ ({a,b,c,d} : Finset (Fin n)) := by rw [cover]; simp
  have ex : z ∈ X → z ∉ ({a,b,c,d} : Finset (Fin n)) := fun hz => disjoint_left.mp xh hz
  have ey : z ∈ Y → z ∉ ({a,b,c,d} : Finset (Fin n)) := fun hz => disjoint_left.mp yh hz
  have sep : z ∈ X → z ∉ Y := fun hz => disjoint_left.mp xy hz
  have ux : z ∈ U → z ∈ X := @hu.1 z
  have vy : z ∈ V → z ∈ Y := @hv.1 z
  simp at nd
  simp only [mem_compl,mem_insert,mem_singleton,mem_sdiff,mem_union] at hit ex ey ⊢
  grind only

lemma cut (X : Finset (Fin n)) (L : Fin n → ℤ) (r : ℤ) :
    Initial X L (X.filter (fun z => L z ≤ r)) := by
  refine ⟨filter_subset _ _,?_⟩
  intro i hi j hj lt
  exact mem_filter.mpr ⟨hj,lt.le.trans (mem_filter.mp hi).2⟩

def Arm (S : Finset (Finset (Fin n))) (t i j k x y : Fin n) : Prop :=
  ∃ A B, Side S A ∧ Side S B ∧ t ∈ A ∧ t ∈ B ∧ i ∈ A ∧ i ∈ B ∧
    j ∈ A ∧ j ∉ B ∧ k ∉ A ∧ k ∉ B ∧ x ∉ A ∧ x ∈ B ∧ y ∉ A ∧ y ∉ B

lemma arm (xy : Disjoint X Y) (xh : Disjoint X H) (yh : Disjoint Y H)
    (ha : a ∈ H) (hb : b ∈ H) (ht : t = a ∨ t = b)
    (g : Grid S X Y a b L N)
    (ix : i ∈ X) (jx : j ∈ X) (kx : k ∈ X) (xy' : x ∈ Y) (yy : y ∈ Y)
    (ij : L i < L j) (jk : L j < L k) (lt : N x < N y) :
    Arm S t i j k x y := by
  have e : Initial Y N ∅ := ⟨empty_subset _,by simp⟩
  refine ⟨_,_,g _ (cut _ _ (L j)) _ e,g _ (cut _ _ (L i)) _ (cut _ _ (N x)),?_⟩
  have ex (z) (hz : z ∈ X) : z ≠ a ∧ z ≠ b ∧ z ∉ Y :=
    ⟨ne_of_mem_of_not_mem ha (disjoint_left.mp xh hz) |>.symm,
     ne_of_mem_of_not_mem hb (disjoint_left.mp xh hz) |>.symm,disjoint_left.mp xy hz⟩
  have ey (z) (hz : z ∈ Y) : z ≠ a ∧ z ≠ b ∧ z ∉ X :=
    ⟨ne_of_mem_of_not_mem ha (disjoint_left.mp yh hz) |>.symm,
     ne_of_mem_of_not_mem hb (disjoint_left.mp yh hz) |>.symm,disjoint_left.mp xy.symm hz⟩
  have ei := ex _ ix
  have ej := ex _ jx
  have ek := ex _ kx
  have ef := ey _ xy'
  have eg := ey _ yy
  simp only [mem_insert,mem_union,mem_filter,notMem_empty]
  grind only

lemma incompatible (ok : split_sides_two_weakly_compatible S) (ti : t ≠ i)
    (f : Arm S t i j k x y) (g : Arm S t i k j y x) : False := by
  obtain ⟨A,B,fa,fb,ta,tb,ia,ib,ja,jb,ka,kb,xa,xb,ya,yb⟩ := f
  obtain ⟨C,D,gc,gd,tc,td,ic,id',kc,kd,jc,jd,yc,yd,xc,xd⟩ := g
  exact four (p := t) (q := i) (a := j) (b := x) (c := k) (d := y)
    ok ti fa fb gc gd ta tb tc td ia ib ic id'
    ja jb jc jd xa xb xc xd ka kb kc kd ya yb yc yd

/-- Matching all forward comparisons already detects both signs. -/
lemma inversion (l : Set.InjOn L (X : Set (Fin n))) (m : Set.InjOn M (X : Set (Fin n)))
    (h : ¬ Parallel X L M) : ∃ i ∈ X, ∃ j ∈ X, L i < L j ∧ M j < M i := by
  by_contra! hn
  apply h
  intro i hi j hj
  constructor
  · intro lt
    exact lt_of_le_of_ne (hn i hi j hj lt)
      (fun eq => lt.ne (congrArg L (m hi hj eq)))
  · intro lt
    exact lt_of_le_of_ne (le_of_not_gt (fun gt => not_le_of_gt lt (hn j hj i hi gt)))
      (fun eq => lt.ne (congrArg M (l hi hj eq)))

lemma neginj (m : Set.InjOn M (X : Set (Fin n))) : Set.InjOn (-M) (X : Set (Fin n)) := by
  intro i hi j hj e
  exact m hi hj (by simpa only [Pi.neg_apply,neg_inj] using e)

/-- An inversion on an interval extends to the global endpoints if each
three-element restriction is monotone, possibly with different signs. -/
lemma extend (l : Set.InjOn L (X : Set (Fin n)))
    (slope : ∀ i ∈ X, ∀ j ∈ X, ∀ k ∈ X, L i < L j → L j < L k →
      (M i < M j ∧ M j < M k) ∨ (M k < M j ∧ M j < M i))
    (ix : i ∈ X) (jx : j ∈ X) (ij : L i < L j) (rev : M j < M i)
    (xx : x ∈ X) (yy : y ∈ X) (xi : L x ≤ L i) (jy : L j ≤ L y) : M y < M x := by
  have r : M j < M x := by
    rcases xi.eq_or_lt with eq|lt
    · rw [l xx ix eq]
      exact rev
    rcases slope x xx i ix j jx lt ij with r|r
    · exact (not_lt_of_ge rev.le r.2).elim
    exact rev.trans r.2
  rcases jy.eq_or_lt with eq|lt
  · rw [← l jx yy eq]
    exact r
  rcases slope x xx j jx y yy (xi.trans_lt ij) lt with s|s
  · exact (not_lt_of_ge r.le s.1).elim
  exact s.1.trans r

lemma monotone_orders (l : Set.InjOn L (X : Set (Fin n))) (m : Set.InjOn M (X : Set (Fin n)))
    (slope : ∀ i ∈ X, ∀ j ∈ X, ∀ k ∈ X, L i < L j → L j < L k →
      (M i < M j ∧ M j < M k) ∨ (M k < M j ∧ M j < M i)) :
    Parallel X L M ∨ Parallel X L (-M) := by
  by_contra! bad
  obtain ⟨i,ix,j,jx,ij,ji⟩ := inversion l m bad.1
  obtain ⟨r,rx,s,sx,rs,sr⟩ := inversion l (neginj m) bad.2
  obtain ⟨x,xx,least⟩ := exists_min_image X L ⟨i,ix⟩
  obtain ⟨y,yy,greatest⟩ := exists_max_image X L ⟨i,ix⟩
  have inv := extend l slope ix jx ij ji xx yy (least _ ix) (greatest _ jx)
  have opp : ∀ i ∈ X, ∀ j ∈ X, ∀ k ∈ X, L i < L j → L j < L k →
      ((-M) i < (-M) j ∧ (-M) j < (-M) k) ∨ ((-M) k < (-M) j ∧ (-M) j < (-M) i) := by
    intro a ha b hb c hc ab bc
    simpa only [Pi.neg_apply,neg_lt_neg_iff,and_comm,or_comm] using slope a ha b hb c hc ab bc
  have fwd := extend l opp rx sx rs sr xx yy (least _ rx) (greatest _ sx)
  simp only [Pi.neg_apply,neg_lt_neg_iff] at fwd
  exact not_lt_of_ge inv.le fwd

end Align
open Align

lemma align {n : ℕ} {S : Finset (Finset (Fin n))} {X Y : Finset (Fin n)}
    {a b c d : Fin n} {L M N P : Fin n → ℤ}
    (ok : split_sides_two_weakly_compatible S) (xy : Disjoint X Y)
    (xh : Disjoint X {a,b,c,d}) (yh : Disjoint Y {a,b,c,d})
    (nd : [a,b,c,d].Nodup) (cover : X ∪ Y ∪ {a,b,c,d} = univ)
    (l : Set.InjOn L (X : Set (Fin n))) (m : Set.InjOn M (X : Set (Fin n)))
    (u : Set.InjOn N (Y : Set (Fin n))) (v : Set.InjOn P (Y : Set (Fin n)))
    (ab : Grid S X Y a b L N) (ac : Grid S X Y a c M P) :
    (Parallel X L M ∨ Parallel X L (-M)) ∨ (Parallel Y N P ∨ Parallel Y N (-P)) := by
  by_cases good : Parallel Y N P ∨ Parallel Y N (-P)
  · exact .inr good
  obtain ⟨x,hx,y,hy,nxy,pyx⟩ := inversion u v (fun h => good (.inl h))
  obtain ⟨r,hr,s,hs,nrs,prs⟩ := inversion u (neginj v) (fun h => good (.inr h))
  simp only [Pi.neg_apply,neg_lt_neg_iff] at prs
  have cd := Align.flip xy xh yh nd cover ab
  have sw : ({a,c,b,d} : Finset (Fin n)) = {a,b,c,d} := by rw [insert_comm c b]
  have bd : Grid S X Y b d (-M) (-P) :=
    Align.flip xy (by rw [sw]; exact xh) (by rw [sw]; exact yh)
      (by simp at nd ⊢; grind) (by rw [sw]; exact cover) ac
  have ha : a ∈ ({a,b,c,d} : Finset (Fin n)) := by simp
  have hb : b ∈ ({a,b,c,d} : Finset (Fin n)) := by simp
  have hc : c ∈ ({a,b,c,d} : Finset (Fin n)) := by simp
  have hd : d ∈ ({a,b,c,d} : Finset (Fin n)) := by simp
  left
  apply monotone_orders l m
  intro i hi j hj k hk ij jk
  have imj : M i ≠ M j := fun e => ij.ne (congrArg L (m hi hj e))
  have jmk : M j ≠ M k := fun e => jk.ne (congrArg L (m hj hk e))
  have imk : M i ≠ M k := fun e => (ij.trans jk).ne (congrArg L (m hi hk e))
  rcases lt_or_gt_of_ne imj with mij|mji <;> rcases lt_or_gt_of_ne jmk with mjk|mkj
  · exact .inl ⟨mij,mjk⟩
  · rcases lt_or_gt_of_ne imk with mik|mki
    · exact (incompatible ok (ne_of_mem_of_not_mem ha (disjoint_left.mp xh hi))
        (arm xy xh yh ha hb (.inl rfl) ab hi hj hk hx hy ij jk nxy)
        (arm xy xh yh ha hc (.inl rfl) ac hi hk hj hy hx mik mkj pyx)).elim
    · exact (incompatible ok (ne_of_mem_of_not_mem hc (disjoint_left.mp xh hk))
        (arm xy xh yh hc hd (.inl rfl) cd hk hj hi hs hr
          (by simpa using jk) (by simpa using ij) (by simpa using nrs))
        (arm xy xh yh ha hc (.inr rfl) ac hk hi hj hr hs mki mij prs)).elim
  · rcases lt_or_gt_of_ne imk with mik|mki
    · exact (incompatible ok (ne_of_mem_of_not_mem hd (disjoint_left.mp xh hk))
        (arm xy xh yh hc hd (.inr rfl) cd hk hj hi hy hx
          (by simpa using jk) (by simpa using ij) (by simpa using nxy))
        (arm xy xh yh hb hd (.inr rfl) bd hk hi hj hx hy
          (by simpa using mik) (by simpa using mji) (by simpa using pyx))).elim
    · exact (incompatible ok (ne_of_mem_of_not_mem hb (disjoint_left.mp xh hi))
        (arm xy xh yh ha hb (.inr rfl) ab hi hj hk hr hs ij jk nrs)
        (arm xy xh yh hb hd (.inl rfl) bd hi hk hj hs hr
          (by simpa using mki) (by simpa using mjk) (by simpa using prs))).elim
  · exact .inr ⟨mkj,mji⟩

end SplitTwoBlock
namespace SplitTwoBlock
open Finset OP2807.Bridge SplitPuncture SplitFive
variable {n : ℕ} {S : Finset (Finset (Fin n))} {X Y H : Finset (Fin n)}
  {a b c d y : Fin n} {L : Fin n → ℤ}

set_option maxHeartbeats 2400000 in
/-- Order the survivors of the Y projection by the common axis, putting
the four tags and the reference label before the ordered outsiders. -/
lemma Frame.aligned (f : Frame S X Y H y) (tags : H = {a,b,c,d})
    (_nd : [a,b,c,d].Nodup) (l : Set.InjOn L (X : Set (Fin n)))
    (line : ∀ t ∈ ({b,c} : Finset (Fin n)), ∀ U, Initial X L U →
      Side S (insert a (insert t U)) ∧ Side S (insert a (insert t (U ∪ Y)))) :
    ∃ i ∈ X, (face (proj S (Y.erase y)) i).card ≤ 3*(X.card+5)-7 := by
  classical
  let m := X.card + 5
  have hm : 8 ≤ m := by have := f.xbig; unfold m; omega
  let A : Fin m := ⟨0,by omega⟩
  let B : Fin m := ⟨1,by omega⟩
  let C : Fin m := ⟨2,by omega⟩
  let D : Fin m := ⟨3,by omega⟩
  let R : Fin m := ⟨4,by omega⟩
  let P : Fin m := ⟨5,by omega⟩
  have sz : (X.image L).card = X.card := card_image_of_injOn l
  let ord := (X.image L).orderEmbOfFin sz
  have rep (i : Fin X.card) : ∃ z ∈ X, L z = ord i :=
    mem_image.mp ((X.image L).orderEmbOfFin_mem sz i)
  choose u ux ul using rep
  let q (i : Fin m) : Fin n :=
    if h : 5 ≤ i.val then u ⟨i.val-5,by have := i.isLt; unfold m at this; omega⟩
    else if i.val = 0 then a else if i.val = 1 then b
    else if i.val = 2 then c else if i.val = 3 then d else y
  have qa : q A = a := rfl
  have qb : q B = b := rfl
  have qc : q C = c := rfl
  have qd : q D = d := rfl
  have qr : q R = y := rfl
  have tail (z) (hz : z ∈ X) : ∃ i : Fin m, 5 ≤ i.val ∧ q i = z := by
    have h : L z ∈ Set.range ord := by
      rw [show Set.range ord = ↑(X.image L) from (X.image L).range_orderEmbOfFin sz]
      exact mem_image_of_mem _ hz
    obtain ⟨j,hj⟩ := h
    let i : Fin m := ⟨j.val+5,by unfold m; omega⟩
    have hi : 5 ≤ i.val := by dsimp [i]; omega
    refine ⟨i,hi,?_⟩
    have e : q i = u j := by
      unfold q
      rw [dif_pos hi]
      apply congrArg u
      apply Fin.ext
      simp [i]
    rw [e]
    exact l (ux j) hz ((ul j).trans hj)
  have cov (z) (hz : z ∉ Y.erase y) : ∃ i, q i = z := by
    rcases f.all z with h|h|h
    · obtain ⟨i,_,e⟩ := tail z h
      exact ⟨i,e⟩
    · have zy : z = y := by
        by_contra ne
        exact hz (mem_erase.mpr ⟨ne,h⟩)
      exact ⟨R,qr.trans zy.symm⟩
    rw [tags] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨A,qa⟩
    · exact ⟨B,qb⟩
    · exact ⟨C,qc⟩
    · exact ⟨D,qd⟩
  have dim : X.card + Y.card + H.card = n := by
    rw [← card_union_of_disjoint f.xy,
      ← card_union_of_disjoint (disjoint_union_left.mpr ⟨f.xh,f.yh⟩),
      f.cover,card_univ,Fintype.card_fin]
  have low : (Y.erase y)ᶜ ⊆ univ.image q := by
    intro z hz
    obtain ⟨i,e⟩ := cov z (mem_compl.mp hz)
    exact mem_image.mpr ⟨i,mem_univ _,e⟩
  have cnt : (Y.erase y)ᶜ.card = (univ : Finset (Fin m)).card := by
    rw [card_compl,card_erase_of_mem f.ref,card_univ,Fintype.card_fin,Fintype.card_fin]
    have := f.tags
    have := f.ybig
    unfold m
    omega
  have full : (Y.erase y)ᶜ = univ.image q :=
    eq_of_subset_of_card_le low (card_image_le.trans cnt.ge)
  have inj : Function.Injective q := by
    rw [full] at cnt
    have onU : Set.InjOn q (↑(univ : Finset (Fin m)) : Set (Fin m)) :=
      card_image_iff.mp cnt
    exact fun i j e => onU (mem_univ i) (mem_univ j) e
  let g : Fin m ↪ Fin n := ⟨q,inj⟩
  have out (i) : g i ∉ Y.erase y := by
    apply mem_compl.mp
    rw [full]
    exact mem_image_of_mem q (mem_univ i)
  have high (i : Fin m) (hi : 5 ≤ i.val) : g i ∈ X := by
    change q i ∈ X
    unfold q
    rw [dif_pos hi]
    exact ux _
  have mono (i j : Fin m) (hi : 5 ≤ i.val) (ij : i.val < j.val) :
      L (g i) < L (g j) := by
    have hj : 5 ≤ j.val := hi.trans ij.le
    change L (q i) < L (q j)
    unfold q
    rw [dif_pos hi,dif_pos hj,ul,ul]
    apply ord.strictMono
    change i.val-5 < j.val-5
    omega
  have gy : g R = y := qr
  have ys (i : Fin m) : g i ∈ Y ↔ i = R := by
    constructor
    · intro h
      apply g.injective
      rw [gy]
      by_contra ne
      exact out i (mem_erase.mpr ⟨ne,h⟩)
    · rintro rfl
      rw [gy]
      exact f.ref
  let T := S.image (shrink g)
  have side (V) (hv : Side S V) : Side T (shrink g V) := by
    rcases hv with h|h
    · exact Or.inl (mem_image_of_mem (shrink g) h)
    have e : (shrink g V)ᶜ = shrink g Vᶜ := by ext i; simp only [mem_compl,mem_shrink]
    exact Or.inr (e.symm ▸ mem_image_of_mem (shrink g) h)
  have root : ∀ U ∈ T, R ∉ U := by
    intro U hU
    obtain ⟨V,hV,rfl⟩ := mem_image.mp hU
    rw [mem_shrink,gy]
    exact f.root _ hV
  have tag {i : Fin m} (hi : i ∈ ({A,B,C,D} : Finset (Fin m))) : g i ∈ H := by
    rw [tags]
    simp only [mem_insert,mem_singleton] at hi
    change q i ∈ _
    rcases hi with rfl|rfl|rfl|rfl <;> simp [qa,qb,qc,qd]
  have tri : ∀ t ∈ ({A,B,C,D} : Finset (Fin m)), ∀ v ∈ ({A,B,C,D} : Finset (Fin m)),
      t ≠ v → Side T {R,t,v} := by
    intro t ht v hv ne
    have h := side _ (f.sy _ (tag ht) _ (tag hv) (g.injective.ne ne))
    have e : shrink g (insert (g t) (insert (g v) Y)) = {R,t,v} := by
      ext i
      simp only [mem_shrink,mem_insert,mem_singleton,g.injective.eq_iff,ys]
      tauto
    rwa [e] at h
  have left : ∀ t ∈ ({B,C} : Finset (Fin m)), ∀ j, 4 ≤ j → j < m →
      Side T (insert A (insert t (SplitAlign.pre m j))) ∧
      Side T (insert R (insert A (insert t (SplitAlign.pre m j)))) := by
    intro t ht j _ _
    let I := SplitAlign.pre m j
    let U := I.image g
    have init : Initial X L U := by
      constructor
      · intro z hz
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
        exact high i (mem_filter.mp hi).2.1
      intro z hz w hw lt
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      obtain ⟨k,hk,ek⟩ := tail w hw
      change g k = w at ek
      rw [← ek] at lt
      obtain ⟨i5,ij⟩ := (mem_filter.mp hi).2
      have ki : k.val ≤ i.val := le_of_not_gt (fun h => lt.asymm (mono i k i5 h))
      exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hk,ki.trans ij⟩,ek⟩
    have tq : g t ∈ ({b,c} : Finset (Fin n)) := by
      change q t ∈ _
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl <;> simp [qb,qc]
    obtain ⟨lo,up⟩ := line (g t) tq U init
    have ga : g A = a := qa
    rw [← ga] at lo up
    have pre (i : Fin m) : g i ∈ U ↔ i ∈ I := by simp [U,g.injective.eq_iff]
    have e : shrink g (insert (g A) (insert (g t) U)) = insert A (insert t I) := by
      ext i
      simp only [mem_shrink,mem_insert,g.injective.eq_iff,pre]
    have e' : shrink g (insert (g A) (insert (g t) (U ∪ Y))) =
        insert R (insert A (insert t I)) := by
      ext i
      simp only [mem_shrink,mem_insert,mem_union,g.injective.eq_iff,pre,ys]
      tauto
    exact ⟨e ▸ side _ lo,e' ▸ side _ up⟩
  have right : ∀ t ∈ ({B,C} : Finset (Fin m)), ∀ j, 5 ≤ j → j ≤ m →
      Side T (insert D (insert t (SplitAlign.post m j))) ∧
      Side T (insert R (insert D (insert t (SplitAlign.post m j)))) := by
    intro t ht j hj jm
    obtain ⟨v,hv,opp⟩ : ∃ v ∈ ({B,C} : Finset (Fin m)),
        (t = B ∧ v = C) ∨ (t = C ∧ v = B) := by
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl
      · exact ⟨C,by simp,.inl ⟨rfl,rfl⟩⟩
      · exact ⟨B,by simp,.inr ⟨rfl,rfl⟩⟩
    obtain ⟨lo,up⟩ := left v hv (j-1) (by omega) (by omega)
    have e : (insert R (insert A (insert v (SplitAlign.pre m (j-1)))))ᶜ =
        insert D (insert t (SplitAlign.post m j)) := by
      ext i
      have cut : i.val ≤ j-1 ↔ i.val < j := by omega
      rcases opp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp only [mem_compl,mem_insert,SplitAlign.pre,SplitAlign.post,mem_filter,
          mem_univ,true_and,Fin.ext_iff,A,B,C,D,R,cut] <;> omega
    have e' : (insert A (insert v (SplitAlign.pre m (j-1))))ᶜ =
        insert R (insert D (insert t (SplitAlign.post m j))) := by
      ext i
      have cut : i.val ≤ j-1 ↔ i.val < j := by omega
      rcases opp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp only [mem_compl,mem_insert,SplitAlign.pre,SplitAlign.post,mem_filter,
          mem_univ,true_and,Fin.ext_iff,A,B,C,D,R,cut] <;> omega
    exact ⟨e ▸ up.flip,e' ▸ lo.flip⟩
  exact ⟨g P,high P (le_refl 5),(shrink_proj_face g out cov S P).trans
    (two_weakly_compatible_aligned_triangle_loss hm T A B C D R P
      rfl rfl rfl rfl rfl rfl (shrink_compat g f.ok) root tri left right)⟩

end SplitTwoBlock
namespace SplitTwoBlock
open Finset OP2807.Bridge SplitPuncture SplitFive
variable {n : ℕ} {S R : Finset (Finset (Fin n))} {X Y H D U : Finset (Fin n)}
  {x y i : Fin n}

def Smaller (n : ℕ) : Prop :=
  ∀ (m : ℕ) (hm : 8 ≤ m), m < n → ∀ T : Finset (Finset (Fin m)),
    (∀ B ∈ T, (⟨0, by omega⟩ : Fin m) ∉ B) →
    split_sides_two_weakly_compatible T → T.card ≤ (3*m^2-11*m+16)/2

lemma Frame.dims (f : Frame S X Y H y) : X.card + Y.card + 4 = n := by
  rw [← f.tags,← card_union_of_disjoint f.xy,
    ← card_union_of_disjoint (disjoint_union_left.mpr ⟨f.xh,f.yh⟩),
    f.cover,card_univ,Fintype.card_fin]

/-- Start the relabelling of the surviving points with the reference point. -/
lemma Frame.restrict_bound (f : Frame S X Y H y) (ih : Smaller n)
    (live : y ∉ D) (big : 8 ≤ Dᶜ.card) (small : Dᶜ.card < n) :
    (proj S D).card ≤ (3*Dᶜ.card^2-11*Dᶜ.card+16)/2 := by
  classical
  let z : Fin Dᶜ.card := ⟨0,by omega⟩
  let p := Dᶜ.equivFin ⟨y,mem_compl.mpr live⟩
  let e := (Equiv.swap z p).trans Dᶜ.equivFin.symm
  let g : Fin Dᶜ.card ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  have gz : g z = y := by
    change (e z).val = y
    simp [e,p]
  have out (j) : g j ∉ D := mem_compl.mp (e j).property
  have cov (j) (hj : j ∉ D) : ∃ k, g k = j := by
    obtain ⟨k,ek⟩ := e.surjective ⟨j,mem_compl.mpr hj⟩
    exact ⟨k,congrArg Subtype.val ek⟩
  have root : ∀ U ∈ S.image (shrink g), z ∉ U := by
    intro U hU
    obtain ⟨V,hV,rfl⟩ := mem_image.mp hU
    rw [mem_shrink,gz]
    exact f.root _ hV
  have sub : proj S D ⊆ (S.image (shrink g)).image (fun V => V.map g) := by
    intro U hU
    obtain ⟨V,hV,rfl⟩ := mem_image.mp hU
    refine mem_image.mpr ⟨shrink g V,mem_image_of_mem _ hV,?_⟩
    ext j
    constructor
    · intro h
      obtain ⟨k,hk,rfl⟩ := mem_map.mp h
      exact mem_sdiff.mpr ⟨(mem_shrink g V k).mp hk,out k⟩
    · intro h
      obtain ⟨jv,jd⟩ := mem_sdiff.mp h
      obtain ⟨k,ek⟩ := cov j jd
      exact mem_map.mpr ⟨k,(mem_shrink g V k).mpr (by rwa [ek]),ek⟩
  exact ((card_le_card sub).trans card_image_le).trans
    (ih _ big small _ root (shrink_compat g f.ok))

lemma quad_lower {m : ℕ} (hm : 8 ≤ m) : 11*m ≤ 3*m^2 := by
  nlinarith only [hm,Nat.mul_le_mul_left m hm]

lemma upper_twice {m a : ℕ} (hm : 8 ≤ m) (le : a ≤ (3*m^2-11*m+16)/2) :
    2*a + 11*m ≤ 3*m^2+16 := by
  have h := quad_lower hm
  omega

lemma sq_pair (m : ℕ) : ∃ k : ℕ, m^2 = 2*k + m := by
  induction m with
  | zero => exact ⟨0,by decide⟩
  | succ m ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k+m,by nlinarith⟩

lemma Frame.tight_of_large (f : Frame S X Y H y) (ih : Smaller n)
    (big : (3*n^2-11*n+16)/2 < S.card) : Tight S X Y y := by
  intro x hx
  have a := f.xbig
  have b := f.ybig
  have size := f.dims
  have dx : (Y.erase y)ᶜ.card = X.card + 5 := by
    rw [card_compl,Fintype.card_fin,card_erase_of_mem f.ref]
    omega
  have dy : (X.erase x)ᶜ.card = Y.card + 5 := by
    rw [card_compl,Fintype.card_fin,card_erase_of_mem hx]
    omega
  have u := upper_twice (m := (Y.erase y)ᶜ.card) (by omega)
    (f.restrict_bound ih (notMem_erase y Y) (by omega) (by omega))
  have z : y ∉ X.erase x := fun h => disjoint_left.mp f.xy (mem_erase.mp h).2 f.ref
  have v := upper_twice (m := (X.erase x)ᶜ.card) (by omega)
    (f.restrict_bound ih z (by omega) (by omega))
  rw [dx] at u
  rw [dy] at v
  have eq : 3*(X.card+5)^2 + 3*(Y.card+5)^2 + 32 +
      2*(3*(X.card-1)*(Y.card-1)) + 11*n =
      3*n^2 + 74 + 11*(X.card+5) + 11*(Y.card+5) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le a
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le b
    have q := congrArg (fun z : ℕ => 3*z^2) size
    change 3*(X.card+Y.card+4)^2 = 3*n^2 at q
    have w : 11*(X.card + Y.card + 4) = 11*n := congrArg (fun z => 11*z) size
    rw [← q,← w,hk,hl,show 3+k-1 = 2+k by omega,show 3+l-1 = 2+l by omega]
    ring
  obtain ⟨k,hk⟩ := sq_pair n
  have hn := quad_lower (m := n) (by omega)
  omega

lemma Frame.close (f : Frame S X Y H y) (ih : Smaller n) (hi : i ∈ X)
    (loss : (face S i).card ≤ 3*n-7) : S.card ≤ (3*n^2-11*n+16)/2 := by
  have a := f.xbig
  have b := f.ybig
  have size := f.dims
  have dim : ({i} : Finset (Fin n))ᶜ.card + 1 = n := by
    rw [card_compl,Fintype.card_fin,card_singleton]
    omega
  have ny : y ∉ ({i} : Finset (Fin n)) :=
    fun h => disjoint_left.mp f.xy hi ((mem_singleton.mp h) ▸ f.ref)
  have u := upper_twice (m := ({i} : Finset (Fin n))ᶜ.card) (by omega)
    (f.restrict_bound ih ny (by omega) (by omega))
  have eq : n^2 = ({i} : Finset (Fin n))ᶜ.card^2 +
      2*({i} : Finset (Fin n))ᶜ.card + 1 := by
    calc
      _ = (({i} : Finset (Fin n))ᶜ.card + 1)^2 := congrArg (fun z => z^2) dim.symm
      _ = _ := by ring
  have part := SplitPuncture.partition (proj S ∅) i
  rw [Spread.step,Finset.insert_empty,show proj S ∅ = S by simp [proj]] at part
  have hn := quad_lower (m := n) (by omega)
  omega

def norm (x : Fin n) (U : Finset (Fin n)) := if x ∈ U then Uᶜ else U

lemma same_norm (S : Finset (Finset (Fin n))) (x : Fin n) : Same S (S.image (norm x)) := by
  have go (B : Finset (Fin n)) (h : B ∈ S) : Side (S.image (norm x)) B := by
    have m := mem_image_of_mem (norm x) h
    by_cases k : x ∈ B
    · exact .inr (by simpa only [norm,if_pos k] using m)
    exact .inl (by simpa only [norm,if_neg k] using m)
  have back (B : Finset (Fin n)) (h : B ∈ S.image (norm x)) : Side S B := by
    obtain ⟨C,hC,rfl⟩ := mem_image.mp h
    by_cases k : x ∈ C
    · rw [norm,if_pos k]
      exact (show Side S C from Or.inl hC).flip
    rw [norm,if_neg k]
    exact Or.inl hC
  intro U
  constructor
  · rintro (h|h)
    · exact go _ h
    simpa only [compl_compl] using (go _ h).flip
  · rintro (h|h)
    · exact back _ h
    simpa only [compl_compl] using (back _ h).flip

lemma Frame.same_le (f : Frame S X Y H y) (s : Same S R) : S.card ≤ R.card := by
  have sub : S ⊆ R.image (norm y) := by
    intro U hU
    have ny := f.root _ hU
    rcases (s U).mp (Or.inl hU) with h|h
    · exact mem_image.mpr ⟨U,h,by rw [norm,if_neg ny]⟩
    exact mem_image.mpr ⟨Uᶜ,h,by rw [norm,if_pos (mem_compl.mpr ny),compl_compl]⟩
  exact (card_le_card sub).trans card_image_le

lemma Frame.swap (f : Frame S X Y H y) (hx : x ∈ X) :
    Frame (S.image (norm x)) Y X H x := by
  have q := same_norm S x
  refine ⟨?_,?_,fun U h => (q U).mp (f.per U h),f.xy.symm,f.yh,f.xh,?_,
    f.tags,f.ybig,f.xbig,hx,fun a ha b hb ne => (q _).mp (f.sy a ha b hb ne),
    fun a ha b hb ne => (q _).mp (f.sx a ha b hb ne)⟩
  · rintro ⟨p,r,A,pr,pa,ra,sz,w⟩
    apply f.ok
    refine ⟨p,r,A,pr,pa,ra,sz,?_⟩
    intro a ha
    obtain ⟨V,hV,eq,t⟩ := w a ha
    rcases (q V).mpr (Or.inl hV) with h|h
    · exact ⟨V,h,eq,t⟩
    refine ⟨Vᶜ,h,by simpa only [mem_compl,not_iff_not] using eq,?_⟩
    intro b hb
    simpa only [mem_compl,not_iff_not] using t b hb
  · intro U hU
    obtain ⟨V,hV,rfl⟩ := mem_image.mp hU
    by_cases h : x ∈ V <;> simp [norm,h]
  · rw [union_comm Y X,f.cover]

lemma Frame.return_of_large (f : Frame S X Y H y) (ih : Smaller n)
    (big : (3*n^2-11*n+16)/2 < S.card) : ReturnFrames S X Y H := by
  intro x hx
  have s := same_norm S x
  have r := f.swap hx
  exact ⟨_,r,r.tight_of_large ih (big.trans_le (f.same_le s)),s⟩

end SplitTwoBlock


namespace SplitTwoBlock
open Finset OP2807.Bridge SplitPuncture

variable {n : ℕ} {S R : Finset (Finset (Fin n))} {X Y H : Finset (Fin n)}
  {a b c d y : Fin n} {L M N P : Fin n → ℤ}

namespace Closing

lemma turn (same : Same S R) (g : Grid S X Y a b L N) :
    Grid R Y X a b N L := by
  intro V hv U hu
  apply (same _).mp
  rw [union_comm V U]
  exact g U hu V hv

lemma edge (g : Grid S X Y a b L N) : Line S X Y a b L := by
  intro U hu
  have e : Initial Y N ∅ := ⟨empty_subset _,by simp⟩
  have f : Initial Y N Y := ⟨Subset.rfl,fun _ _ _ hy _ => hy⟩
  exact ⟨by simpa only [union_empty] using g U hu ∅ e,g U hu Y f⟩

lemma same_order (f : Frame S X Y H y) (tags : H = {a,b,c,d})
    (nd : [a,b,c,d].Nodup) (l : Set.InjOn L (X : Set (Fin n)))
    (ab : Grid S X Y a b L N) (ac : Grid S X Y a c M P) (p : Parallel X L M) :
    ∃ i ∈ X, (face S i).card ≤ 3*n-7 := by
  have line : ∀ t ∈ ({b,c} : Finset (Fin n)), ∀ U, Initial X L U →
      Side S (insert a (insert t U)) ∧ Side S (insert a (insert t (U ∪ Y))) := by
    intro t ht U hu
    rcases mem_insert.mp ht with rfl|h
    · exact edge ab U hu
    have tc := mem_singleton.mp h
    rw [tc]
    refine edge ac U ⟨hu.1,?_⟩
    intro i hi j hj lt
    exact hu.2 i hi j hj ((p j hj i (hu.1 hi)).mpr lt)
  obtain ⟨i,hi,h⟩ := f.aligned tags nd l line
  have num : X.card + Y.card + H.card = n := by
    rw [← card_union_of_disjoint f.xy,
      ← card_union_of_disjoint (disjoint_union_left.mpr ⟨f.xh,f.yh⟩),
      f.cover,card_univ,Fintype.card_fin]
  refine ⟨i,hi,?_⟩
  have a := f.transfer hi
  have b := f.ybig
  have c := f.tags
  omega

lemma parallel (f : Frame S X Y H y) (tags : H = {a,b,c,d})
    (nd : [a,b,c,d].Nodup) (l : Set.InjOn L (X : Set (Fin n)))
    (ab : Grid S X Y a b L N) (ac : Grid S X Y a c M P)
    (p : Parallel X L M ∨ Parallel X L (-M)) :
    ∃ i ∈ X, (face S i).card ≤ 3*n-7 := by
  rcases p with pos|neg
  · exact same_order f tags nd l ab ac pos
  have sw : ({a,c,b,d} : Finset (Fin n)) = H := by rw [insert_comm c b,← tags]
  have bd : Grid S X Y b d (-M) (-P) :=
    Align.flip f.xy (by rw [sw]; exact f.xh) (by rw [sw]; exact f.yh)
      (by simp at nd ⊢; grind) (by rw [sw]; exact f.cover) ac
  have ba : Grid S X Y b a L N := by
    intro U hu V hv
    rw [insert_comm b a]
    exact ab U hu V hv
  have tag' : H = {b,a,d,c} := by rw [tags,insert_comm a b,pair_comm c d]
  have nd' : [b,a,d,c].Nodup := by simp at nd ⊢; grind
  exact same_order f tag' nd' l ba bd neg

end Closing

lemma Frame.cheap (f : Frame S X Y H y)
    (ih : Smaller n) (big : (3*n^2-11*n+16)/2 < S.card) (e : Tight S X Y y) (r : ReturnFrames S X Y H) :
    (∃ i ∈ X, (face S i).card ≤ 3*n-7) ∨
    (∃ x ∈ X, ∃ R, Same S R ∧ Frame R Y X H x ∧ ∃ j ∈ Y, (face R j).card ≤ 3*n-7) := by
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < X.card by have := f.xbig; omega)
  have rev := f.swap hw
  have same' := same_norm S w
  have tr := rev.return_of_large ih (big.trans_le (f.same_le same'))
  obtain ⟨a,b,c,d,L,M,N,P,tags,nd,l,m,u,v,ab,ac⟩ := f.grids e r rev tr same'
  have xh : Disjoint X {a,b,c,d} := by rw [← tags]; exact f.xh
  have yh : Disjoint Y {a,b,c,d} := by rw [← tags]; exact f.yh
  have cover : X ∪ Y ∪ {a,b,c,d} = univ := by rw [← tags]; exact f.cover
  rcases align f.ok f.xy xh yh nd cover l m u v ab ac with px|py
  · exact .inl (Closing.parallel f tags nd l ab ac px)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card by have := f.xbig; omega)
  obtain ⟨R,g,_,same⟩ := r x hx
  exact .inr ⟨x,hx,R,same,g,Closing.parallel g tags nd u
    (Closing.turn same ab) (Closing.turn same ac) py⟩

end SplitTwoBlock

theorem two_weakly_compatible_two_block_upper_bound {n : ℕ}
    {S : Finset (Finset (Fin n))} {X Y H : Finset (Fin n)} {y : Fin n}
    (f : SplitTwoBlock.Frame S X Y H y)
    (ih : ∀ (m : ℕ) (hm : 8 ≤ m), m < n → ∀ T : Finset (Finset (Fin m)),
      (∀ B ∈ T, (⟨0, by omega⟩ : Fin m) ∉ B) →
      split_sides_two_weakly_compatible T → T.card ≤ (3*m^2-11*m+16)/2) :
    S.card ≤ (3*n^2-11*n+16)/2 := by
  by_contra! big
  rcases f.cheap ih big (f.tight_of_large ih big) (f.return_of_large ih big) with h|h
  · obtain ⟨i,hi,loss⟩ := h
    exact big.not_ge (f.close ih hi loss)
  obtain ⟨x,hx,R,s,r,j,hj,loss⟩ := h
  exact big.not_ge ((f.same_le s).trans (r.close ih hj loss))
