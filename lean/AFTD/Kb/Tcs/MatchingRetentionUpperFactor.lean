import AFTD.Prelude
import AFTD.Kb.Tcs.MatchingRetentionOneMixed
import AFTD.Kb.Tcs.MatchingRetentionOfPowerStep
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionStableRanks
import AFTD.Kb.Tcs.HypergraphMatchingNumber

/-!
# matching_retention_upper_factor

Topic: combinatorics   Node: 9d91f5e1e703

Provenance: helper lemma. IN-3424, OP-4566, arXiv:1801.05471 Conjecture 3. Raw step by upper section factorization in every rank, including mixed tops off the chosen vertex. See upper-factor.md.

On U together with a site v take k disjoint winning blocks in U and a further disjoint winning block consisting of v and a subset P of U. Suppose the edges are nonempty and no k+2 can be packed. Whenever a mask containing v packs k+1 edges, assume that its part in each of the k+1 blocks wins. No such condition is imposed on masks omitting v. Then deleting v cannot increase the total of the power gaps at parameter k+1.
-/

set_option maxHeartbeats 1600000
namespace Retain.Upper
open Finset Power Reserve Retain.Pure
open scoped Classical
variable {V : Type} [DecidableEq V] {k : ℕ}

structure Layout (V : Type) [DecidableEq V] (k : ℕ) where
  H : Finset (Finset V)
  U : Finset V
  v : V
  P : Finset V
  B : Fin k → Finset V
  fresh : v ∉ U
  ne : ∀ e ∈ H, e.Nonempty
  cap : ¬ Pack H (insert v U) (k+1+1)
  inside : ∀ i, B i ⊆ U
  sep : Pairwise fun i j => Disjoint (B i) (B j)
  off : ∀ i, Disjoint (B i) P
  pureWin : ∀ i, Pack H (B i) 1
  pivotWin : Pack H (insert v P) 1
  pin : P ⊆ U
  factor : ∀ Y ⊆ U, Pack H (insert v Y) (k+1) →
    Pack H (insert v (Y ∩ P)) 1 ∧ haveAll H B univ Y

namespace Layout
variable (d : Layout V k)
def anchor (X : Finset V) := Pack d.H (insert d.v (X ∩ d.P)) 1
def covered (X : Finset V) :=
  ∀ i, Pack d.H (X ∩ d.B i) 1 ∨ Pack d.H (d.B i \ X) 1
abbrev high (X : Finset V) := ¬ exceptional d.H (insert d.v d.U) (k+1) (insert d.v X)
abbrev gained (X : Finset V) := ¬ exceptional d.H (insert d.v d.U) (k+1) X ∧
  exceptional d.H d.U (k+1) X
def need (X : Finset V) := d.covered X ∧ d.anchor (d.U \ X) ∧ ¬ d.anchor X
def pay (X : Finset V) := (d.high X ∨ d.gained X) ∧ ¬ d.anchor X
noncomputable def idx (X : Finset V) :=
  univ.filter fun i => ¬ Pack d.H (d.B i \ X) 1
def area (I : Finset (Fin k)) := I.biUnion d.B
noncomputable def key (X : Finset V) := (d.idx X, X \ d.area (d.idx X))

lemma sub_area (I : Finset (Fin k)) : d.area I ⊆ d.U :=
  biUnion_subset.mpr fun i _ => d.inside i
lemma in_area {i : Fin k} {I : Finset (Fin k)} (h : i ∈ I) : d.B i ⊆ d.area I :=
  fun _ t => mem_biUnion.mpr ⟨i,h,t⟩
lemma far_area {i : Fin k} {I : Finset (Fin k)} (h : i ∉ I) :
    Disjoint (d.B i) (d.area I) := by
  rw [disjoint_left]
  intro t ht q
  obtain ⟨a,u,v⟩ := mem_biUnion.mp q
  exact disjoint_left.mp (d.sep (show i ≠ a from fun e => h (e ▸ u))) ht v
lemma off_area (I : Finset (Fin k)) : Disjoint (d.area I) d.P := by
  rw [disjoint_left]
  intro t q h
  obtain ⟨a,_,v⟩ := mem_biUnion.mp q
  exact disjoint_left.mp (d.off a) v h

lemma packed {I : Finset (Fin k)} {X : Finset V} (g : haveAll d.H d.B I X) :
    Pack d.H (X \ d.P) I.card := by
  refine pack_all (B := d.B) d.ne d.sep ?_
  intro i t
  apply grow (g i t)
  intro z s
  obtain ⟨h,u⟩ := mem_inter.mp s
  exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨h,disjoint_left.mp (d.off i) u⟩,u⟩

lemma topped {I : Finset (Fin k)} {X : Finset V} (x : X ⊆ d.U)
    (a : d.anchor X) (g : haveAll d.H d.B I X) :
    Pack d.H (insert d.v X) (I.card+1) := by
  have e : Disjoint (X \ d.P) (insert d.v (X ∩ d.P)) := by
    apply disjoint_left.mpr
    intro z h u
    rcases mem_insert.mp u with rfl|t
    · exact d.fresh (x (mem_sdiff.mp h).1)
    · exact (mem_sdiff.mp h).2 (mem_inter.mp t).2
  exact grow (join_pack d.ne (d.packed g) a e)
    (union_subset (sdiff_subset.trans (subset_insert _ _)) (insert_subset_insert _ inter_subset_left))

lemma full {X : Finset V} (x : X ⊆ d.U) (a : d.anchor X)
    (g : haveAll d.H d.B univ X) : Pack d.H (insert d.v X) (k+1) := by
  simpa only [card_univ,Fintype.card_fin] using d.topped x a g


lemma complementary {X Y : Finset V} {a b : ℕ}
    (x : X ⊆ insert d.v d.U) (y : Y ⊆ insert d.v d.U) (z : Disjoint X Y)
    (s : Pack d.H X a) (t : Pack d.H Y b) (c : a+b=k+1) :
    ¬ exceptional d.H (insert d.v d.U) (k+1) X ∧ level d.H X = a := by
  constructor
  · rintro ⟨L,l,w,h⟩
    have q := mem_powerset.mp l
    have g := join_pack d.ne (show Pack d.H L a from s.trans w) t (Disjoint.mono_left q z)
    rw [c] at g
    apply h
    apply grow g
    intro i hi
    rcases mem_union.mp hi with u|u
    · exact mem_sdiff.mpr ⟨x (q u),fun r => (mem_sdiff.mp r).2 u⟩
    · exact mem_sdiff.mpr ⟨y u,fun r => disjoint_left.mp z (mem_sdiff.mp r).1 u⟩
  · refine le_antisymm ?_ s
    by_contra! e
    have h := grow (join_pack d.ne (show Pack d.H X (level d.H X) from le_rfl) t z)
      (union_subset x y)
    exact d.cap (le_trans (by omega : k+1+1 ≤ level d.H X + b) h)

lemma ex (i : Fin k) (X : Finset V) (a : Pack d.H (X ∩ d.B i) 1) :
    ¬ Pack d.H (d.B i \ X) 1 := by
  intro b
  let Z := d.B i \ X
  have g : haveAll d.H d.B univ (d.U \ Z) := by
    intro j _
    by_cases eq : j = i
    · subst j
      apply grow a
      intro z u
      obtain ⟨s,c⟩ := mem_inter.mp u
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨d.inside i c,fun q => (mem_sdiff.mp q).2 s⟩,c⟩
    · apply grow (d.pureWin j)
      intro z u
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨d.inside j u,
        fun q => disjoint_left.mp (d.sep eq) u (mem_sdiff.mp q).1⟩,u⟩
  have s : Z ⊆ d.U := sdiff_subset.trans (d.inside i)
  have m : d.anchor (d.U \ Z) :=
    grow d.pivotWin (insert_subset_insert _ (subset_inter
      (subset_sdiff.mpr ⟨d.pin,Disjoint.mono_right sdiff_subset (d.off i).symm⟩)
      (Subset.refl _)))
  have y := d.full sdiff_subset m g
  have q : Disjoint (insert d.v (d.U \ Z)) Z := by
    apply disjoint_left.mpr
    intro z t u
    rcases mem_insert.mp t with rfl | h
    · exact d.fresh (s u)
    · exact (mem_sdiff.mp h).2 u
  exact d.cap (grow (join_pack d.ne y b q)
    (union_subset (insert_subset_insert _ sdiff_subset) (s.trans (subset_insert _ _))))

lemma split {X : Finset V} (c : d.covered X) :
    haveAll d.H d.B (d.idx X) X ∧
    haveAll d.H d.B (d.idx X)ᶜ (d.U \ X) := by
  constructor
  · intro i h
    exact (c i).resolve_right (mem_filter.mp h).2
  · intro i h
    apply grow (show Pack d.H (d.B i \ X) 1 from by
      by_contra n; exact mem_compl.mp h (mem_filter.mpr ⟨mem_univ i,n⟩))
    exact fun _ t => mem_inter.mpr ⟨mem_sdiff.mpr
      ⟨d.inside i (mem_sdiff.mp t).1,(mem_sdiff.mp t).2⟩,(mem_sdiff.mp t).1⟩

lemma plus (I : Finset (Fin k)) : I.card + (Iᶜ).card = k := by
  have h : I.card ≤ k := by simpa using card_le_univ I
  rw [card_compl,Fintype.card_fin]
  omega

lemma clean {X : Finset V} (x : X ⊆ d.U) (c : d.covered X) (a : d.anchor X) :
    d.high X := by
  obtain ⟨l,r⟩ := d.split c
  have z : Disjoint (insert d.v X) (d.U \ X) := by
    apply disjoint_left.mpr
    intro y h t
    rcases mem_insert.mp h with rfl | h
    · exact d.fresh (mem_sdiff.mp t).1
    · exact (mem_sdiff.mp t).2 h
  exact (d.complementary (insert_subset_insert _ x) (sdiff_subset.trans (subset_insert _ _))
    z (d.topped x a l) (pack_all d.ne d.sep r) (by have := plus (d.idx X); omega)).1


lemma both {X : Finset V} (x : X ⊆ d.U) (c : d.covered X) (a : d.anchor X)
    (b : d.anchor (d.U \ X)) : d.gained X := by
  obtain ⟨l,r⟩ := d.split c
  have z : Disjoint X (insert d.v (d.U \ X)) := by
    apply disjoint_left.mpr
    intro y h t
    rcases mem_insert.mp t with rfl|t
    · exact d.fresh (x h)
    · exact (mem_sdiff.mp t).2 h
  obtain ⟨q,e⟩ := d.complementary (x.trans (subset_insert _ _))
    (insert_subset_insert _ sdiff_subset) z (pack_all d.ne d.sep l)
    (d.topped sdiff_subset b r) (by have := plus (d.idx X); omega)
  refine ⟨q,X \ d.P,mem_powerset.mpr sdiff_subset,e.symm ▸ d.packed l,?_⟩
  intro h
  have y : Disjoint (d.U \ (X \ (X \ d.P))) (insert d.v (X ∩ d.P)) := by
    apply disjoint_left.mpr
    intro w s t
    rcases mem_insert.mp t with rfl|t
    · exact d.fresh (mem_sdiff.mp s).1
    · exact (mem_sdiff.mp s).2 (mem_sdiff.mpr ⟨(mem_inter.mp t).1,
        fun r => (mem_sdiff.mp r).2 (mem_inter.mp t).2⟩)
  exact d.cap (grow (join_pack d.ne h a y) (union_subset
    (sdiff_subset.trans (subset_insert _ _)) (insert_subset_insert _ (inter_subset_left.trans x))))



lemma credit {X : Finset V} {j : ℕ} (x : X ⊆ d.U)
    (w : Pack d.H (insert d.v X) j)
    (safe : ∀ L ⊆ X, Pack d.H (insert d.v L) j →
      Pack d.H (insert d.v (d.U \ (X \ L))) (k+1)) :
    d.high X ∨ d.gained X := by
  by_cases q : d.high X
  · exact Or.inl q
  unfold high at q
  obtain ⟨Z,z,t,f⟩ := not_not.mp q
  have zi := mem_powerset.mp z
  have vz : d.v ∉ Z := by
    intro h
    have sub : Z.erase d.v ⊆ X := by
      intro a s
      exact (mem_insert.mp (mem_of_subset zi (mem_of_mem_erase s))).resolve_left (mem_erase.mp s).1
    have g : Pack d.H (insert d.v (Z.erase d.v)) j := by
      rw [insert_erase h]
      exact w.trans t
    apply f
    have vx : d.v ∉ X := fun m => d.fresh (x m)
    have e : insert d.v X \ Z = X \ (Z.erase d.v) := by
      conv_lhs => rhs; rw [← insert_erase h]
      rw [insert_sdiff_insert,sdiff_insert_of_notMem vx]
    rw [e,insert_sdiff_of_notMem _ (fun m => vx (mem_sdiff.mp m).1)]
    exact safe _ sub g
  have zx := (subset_insert_iff_of_notMem vz).mp zi
  have inc : level d.H X ≤ level d.H (insert d.v X) :=
    grow (show Pack d.H X (level d.H X) from le_rfl) (subset_insert _ _)
  have g : Pack d.H X j := grow (show Pack d.H Z j from w.trans t) zx
  right
  constructor
  · rintro ⟨L,l,u,b⟩
    apply b
    rw [insert_sdiff_of_notMem _ (fun m => d.fresh (x (mem_sdiff.mp m).1))]
    exact safe L (mem_powerset.mp l) (grow (show Pack d.H L j from g.trans u) (subset_insert _ _))
  · refine ⟨Z,mem_powerset.mpr zx,inc.trans t,?_⟩
    rwa [insert_sdiff_of_notMem _ vz,insert_sdiff_insert,sdiff_insert_of_notMem d.fresh] at f


lemma recover {I : Finset (Fin k)} {X : Finset V} (x : X ⊆ d.U)
    (na : ¬ d.anchor X) (r : ∀ i ∉ I, Pack d.H (d.B i \ X) 1)
    (t : Pack d.H (insert d.v X) I.card) : d.idx X = I := by
  ext i
  simp only [idx,mem_filter,mem_univ,true_and]
  constructor
  · exact fun h => Classical.byContradiction fun a => h (r i a)
  intro a b
  have g : haveAll d.H d.B (insert i Iᶜ) (d.U \ X) := by
    intro j h
    have q : Pack d.H (d.B j \ X) 1 := by
      rcases mem_insert.mp h with e|s
      · rwa [e]
      · exact r j (mem_compl.mp s)
    exact grow q fun _ u => mem_inter.mpr ⟨mem_sdiff.mpr
      ⟨d.inside j (mem_sdiff.mp u).1,(mem_sdiff.mp u).2⟩,(mem_sdiff.mp u).1⟩
  have z : Disjoint (insert d.v X) (d.U \ X) := by
    apply disjoint_left.mpr
    intro y h u
    rcases mem_insert.mp h with rfl|h
    · exact d.fresh (mem_sdiff.mp u).1
    · exact (mem_sdiff.mp u).2 h
  let Y := (d.U \ X) \ d.P
  have q : Pack d.H (insert d.v (X ∪ Y)) (I.card + (insert i Iᶜ).card) :=
    grow (join_pack d.ne t (d.packed g) (Disjoint.mono_right sdiff_subset z))
      (union_subset (insert_subset_insert _ subset_union_left)
        (subset_union_right.trans (subset_insert _ _)))
  rw [card_insert_of_notMem (show i ∉ Iᶜ from fun v => mem_compl.mp v a),
    ← Nat.add_assoc,plus] at q
  apply na
  apply grow (d.factor _ (union_subset x (sdiff_subset.trans sdiff_subset)) q).1
  apply insert_subset_insert
  intro a h
  obtain ⟨r,s⟩ := mem_inter.mp h
  exact mem_inter.mpr ⟨(mem_union.mp r).resolve_right (fun m => (mem_sdiff.mp m).2 s),s⟩

lemma cnt_reimer (S : Finset V) (A F : Finset V → Prop)
    [DecidablePred A] [DecidablePred F]
    (ma : ∀ ⦃X Y⦄, X ⊆ Y → A X → A Y)
    (mf : ∀ ⦃X Y⦄, X ⊆ Y → F X → F Y)
    (le : ∀ X, A X → F X) :
    cnt S A ≤ cnt S (fun X => F X ∧
      ∀ L ⊆ X, F L → A (S \ (X \ L))) := by
  let D := fun X => ¬ A (S \ X)
  let E := fun X => ∃ L ∈ X.powerset, F L ∧ D (X \ L)
  have b : cnt S E ≤ cnt S (fun X => F X ∧ ¬ A X) := by
    have c := Retain.cube S F D mf (by
      intro X Y h f g
      exact f (ma (sdiff_subset_sdiff_right _ h) g))
    refine c.trans (cnt_le ?_)
    intro X x h
    refine ⟨h.1,fun a => h.2 ?_⟩
    rwa [Finset.sdiff_sdiff_eq_self x]
  have a : cnt S (fun X => F X ∧ A X) = cnt S A :=
    le_antisymm (cnt_le fun _ _ h => h.2) (cnt_le fun _ _ h => ⟨le _ h,h⟩)
  have c := cnt_split S F A
  have e := cnt_split S F E
  have f : cnt S (fun X => F X ∧ E X) ≤ cnt S E := cnt_le fun _ _ h => h.2
  refine le_trans (b := cnt S (fun X => F X ∧ ¬ E X)) (by omega) (cnt_le ?_)
  intro X _ h
  refine ⟨h.1,?_⟩
  intro L l hL
  by_contra y
  exact h.2 ⟨L,mem_powerset.mpr l,hL,y⟩


lemma deliver {Z Y : Finset V} {I : Finset (Fin k)}
    (z : Z ⊆ d.U) (dis : Disjoint Z (d.area I)) (y : Y ⊆ d.area I)
    (a : ¬ d.anchor Z) (b : d.anchor (d.U \ Z))
    (c : ∀ i ∉ I, Pack d.H (d.B i \ Z) 1)
    (f : Pack d.H (insert d.v (Z ∪ Y)) I.card)
    (safe : ∀ L ⊆ Y, Pack d.H (insert d.v (Z ∪ L)) I.card →
      haveAll d.H d.B I (d.area I \ (Y \ L))) :
    d.pay (Z ∪ Y) ∧ d.key (Z ∪ Y) = (I,Z) := by
  have g : Z ∪ Y ⊆ d.U := union_subset z (y.trans (d.sub_area I))
  have m : Disjoint Y d.P := Disjoint.mono_left y (d.off_area I)
  have n : ¬ d.anchor (Z ∪ Y) := by
    intro w
    apply a
    apply grow w
    apply insert_subset_insert
    intro t h
    obtain ⟨q,r⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨(mem_union.mp q).resolve_right (fun j => disjoint_left.mp m j r),r⟩
  have h : ∀ i ∉ I, Pack d.H (d.B i \ (Z ∪ Y)) 1 := by
    intro i u
    apply grow (c i u)
    intro t l
    obtain ⟨q,r⟩ := mem_sdiff.mp l
    exact mem_sdiff.mpr ⟨q,fun j => disjoint_left.mp (d.far_area u) q
      (y ((mem_union.mp j).resolve_left r))⟩
  refine ⟨⟨d.credit g f ?_,n⟩,?_⟩
  · intro L l t
    have p : L ∩ Y ⊆ Y := inter_subset_right
    have q : L ⊆ Z ∪ (L ∩ Y) := by
      intro j s
      exact mem_union.mpr ((mem_union.mp (l s)).imp_right fun r => mem_inter.mpr ⟨s,r⟩)
    have w := safe _ p (grow t (insert_subset_insert _ q))
    apply d.full sdiff_subset
    · apply grow b
      apply insert_subset_insert
      intro j s
      obtain ⟨u,e⟩ := mem_inter.mp s
      refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp u).1,?_⟩,e⟩
      intro v
      exact disjoint_left.mp m
        ((mem_union.mp (mem_sdiff.mp v).1).resolve_left (mem_sdiff.mp u).2) e
    · intro i _
      by_cases hi : i ∈ I
      · apply grow (w i hi)
        intro j s
        obtain ⟨u,e⟩ := mem_inter.mp s
        obtain ⟨u,e'⟩ := mem_sdiff.mp u
        refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨d.inside i e,?_⟩,e⟩
        intro v
        obtain ⟨v,r⟩ := mem_sdiff.mp v
        exact e' (mem_sdiff.mpr ⟨(mem_union.mp v).resolve_left
          (fun q => disjoint_left.mp dis q u),fun q => r (mem_inter.mp q).1⟩)
      · apply grow (h i hi)
        intro j s
        obtain ⟨u,e⟩ := mem_sdiff.mp s
        exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨d.inside i u,fun v => e (mem_sdiff.mp v).1⟩,u⟩
  · unfold key
    rw [d.recover g n h f]
    have eq : (Z ∪ Y) \ d.area I = Z := by
      ext t
      constructor
      · intro r
        obtain ⟨q,u⟩ := mem_sdiff.mp r
        exact (mem_union.mp q).resolve_right (fun s => u (y s))
      · intro r
        exact mem_sdiff.mpr ⟨mem_union_left _ r,disjoint_left.mp dis r⟩
    rw [eq]


lemma fiber (I : Finset (Fin k)) (Z : Finset V) :
    cnt d.U (fun X => d.need X ∧ d.key X = (I,Z)) ≤
    cnt d.U (fun X => d.pay X ∧ d.key X = (I,Z)) := by
  by_cases e : ∃ X ⊆ d.U, d.need X ∧ d.key X = (I,Z)
  case neg =>
    have h : cnt d.U (fun X => d.need X ∧ d.key X = (I,Z)) = 0 := by
      apply card_eq_zero.mpr
      exact eq_empty_of_forall_notMem fun X a =>
        e ⟨X,mem_powerset.mp (mem_filter.mp a).1,(mem_filter.mp a).2⟩
    rw [h]
    exact Nat.zero_le _
  obtain ⟨X,x,⟨_,b,a⟩,m⟩ := e
  have j : d.idx X = I := congrArg Prod.fst m
  have s : X \ d.area I = Z := by rw [← j]; exact congrArg Prod.snd m
  have zx : Z ⊆ X := s ▸ sdiff_subset
  have dis : Disjoint Z (d.area I) := by rw [← s]; exact disjoint_sdiff_self_left
  have ah : ¬ d.anchor Z := fun t =>
    a (grow t (insert_subset_insert _ (subset_inter (inter_subset_left.trans zx) inter_subset_right)))
  have bh : d.anchor (d.U \ Z) :=
    grow b (insert_subset_insert _ (subset_inter
      (inter_subset_left.trans (sdiff_subset_sdiff_right _ zx)) inter_subset_right))
  have c : ∀ i ∉ I, Pack d.H (d.B i \ Z) 1 := by
    intro i n
    apply grow (Y := d.B i \ Z) (X := d.B i \ X) _ (sdiff_subset_sdiff_right _ zx)
    by_contra q
    apply n
    rw [← j]
    exact mem_filter.mpr ⟨mem_univ _,q⟩
  let A := fun Y => haveAll d.H d.B I Y
  let F := fun Y => Pack d.H (insert d.v (Z ∪ Y)) I.card
  have ar : cnt (d.area I) A ≤ cnt (d.area I)
      (fun Y => F Y ∧ ∀ L ⊆ Y, F L → A (d.area I \ (Y \ L))) :=
    cnt_reimer (d.area I) A F
      (fun _ _ h r i w => grow (r i w) (subset_inter
        (inter_subset_left.trans h) inter_subset_right))
      (fun _ _ h r => grow r (insert_subset_insert _ (union_subset subset_union_left
          (h.trans subset_union_right))))
      (fun _ r => grow (pack_all d.ne d.sep r) (subset_union_right.trans (subset_insert _ _)))
  refine le_trans ?_ (le_trans ar ?_)
  · apply card_le_card_of_injOn (fun Y => Y ∩ d.area I)
    · intro Y h
      obtain ⟨_,⟨w,_⟩,q⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,?_⟩
      intro i t
      have g : d.idx Y = I := congrArg Prod.fst q
      have u := (d.split w).1 i (g.symm ▸ t)
      apply grow u
      exact fun _ m => mem_inter.mpr ⟨mem_inter.mpr
        ⟨(mem_inter.mp m).1,d.in_area t (mem_inter.mp m).2⟩,(mem_inter.mp m).2⟩
    · intro Y y L l eq
      have restore : ∀ T, d.key T = (I,Z) → Z ∪ (T ∩ d.area I) = T := by
        intro T t
        have u : d.idx T = I := congrArg Prod.fst t
        have q : T \ d.area I = Z := by rw [← u]; exact congrArg Prod.snd t
        rw [← q]
        ext v
        by_cases hv : v ∈ d.area I <;> simp [hv]
      rw [← restore Y (mem_filter.mp y).2.2,← restore L (mem_filter.mp l).2.2]
      exact congrArg (fun t => Z ∪ t) eq
  · apply card_le_card_of_injOn (fun Y => Z ∪ Y)
    · intro Y h
      obtain ⟨y,f,g⟩ := mem_filter.mp h
      have u := mem_powerset.mp y
      exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset (zx.trans x)
        (u.trans (d.sub_area I))),d.deliver (zx.trans x) dis u ah bh c f g⟩
    · intro Y y L l eq
      have restore : ∀ T ⊆ d.area I, (Z ∪ T) ∩ d.area I = T := by
        intro T t
        ext v
        constructor
        · intro q
          obtain ⟨r,u⟩ := mem_inter.mp q
          exact (mem_union.mp r).resolve_left fun i => disjoint_left.mp dis i u
        · exact fun h => mem_inter.mpr ⟨mem_union_right _ h,t h⟩
      have e : Z ∪ Y = Z ∪ L := eq
      have q := congrArg (fun T => T ∩ d.area I) e
      simpa only [restore Y (mem_powerset.mp (mem_filter.mp y).1),
        restore L (mem_powerset.mp (mem_filter.mp l).1)] using q


lemma credits : cnt d.U d.need ≤ cnt d.U d.pay := by
  let s := d.U.powerset.filter d.need
  let t := d.U.powerset.filter d.pay
  let K := s.image d.key
  have a : ∑ i ∈ K, (s.filter fun X => d.key X = i).card ≤
      ∑ i ∈ K, (t.filter fun X => d.key X = i).card := by
    apply sum_le_sum
    rintro ⟨I,Z⟩ _
    simpa only [cnt,s,t,filter_filter] using d.fiber I Z
  rw [sum_card_fiberwise_eq_card_filter,sum_card_fiberwise_eq_card_filter] at a
  have e : s.filter (fun X => d.key X ∈ K) = s :=
    filter_eq_self.mpr fun X x => mem_image_of_mem d.key x
  rw [e] at a
  exact a.trans (card_filter_le _ _)

noncomputable def options (I : Finset (Fin k)) :=
  d.U.powerset.filter fun X => d.anchor X ∧
    ∀ i, Pack d.H (X ∩ d.B i) 1 ∨ (i ∈ I ∧ Pack d.H (d.B i \ X) 1)

lemma options_card (I : Finset (Fin k)) :
    (d.options I).card = 2^I.card * cnt d.U (fun X => Pack d.H (insert d.v X) (k+1)) := by
  induction I using Finset.induction_on with
  | empty =>
    rw [card_empty,pow_zero,one_mul]
    refine congrArg Finset.card ?_
    ext X
    simp only [options,mem_filter,notMem_empty,false_and,or_false]
    refine and_congr_right fun x => ?_
    have y := mem_powerset.mp x
    exact ⟨fun h => d.full y h.1 (fun i _ => h.2 i),fun h =>
      ⟨(d.factor X y h).1,fun i => (d.factor X y h).2 i (mem_univ i)⟩⟩
  | @insert i I hi ih =>
    let D := d.options (insert i I)
    let P := fun X => Pack d.H (X ∩ d.B i) 1
    have closed : ∀ X ∈ D, Retain.Pure.flip (d.B i) X ∈ D := by
      intro X hx
      obtain ⟨x,a,h⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset
        (sdiff_subset.trans (mem_powerset.mp x)) (sdiff_subset.trans (d.inside i))),?_,?_⟩
      · unfold anchor
        rw [flip_off (d.off i)]
        exact a
      intro j
      by_cases e : i = j
      · subst j
        rw [flip_on,show d.B i \ Retain.Pure.flip (d.B i) X = X ∩ d.B i by
          ext v
          by_cases hv : v ∈ d.B i <;> simp [Retain.Pure.flip,hv]]
        rcases h i with w|w
        · exact Or.inr ⟨mem_insert_self _ _,w⟩
        · exact Or.inl w.2
      · rw [flip_off (d.sep e),flip_sdiff (d.sep e)]
        exact h j
    have a := flip_count D closed P (by intro X x; unfold P; rw [flip_on]; exact d.ex i X x)
    have b : D.filter P = d.options I := by
      ext X
      simp only [D,options,mem_filter,P]
      constructor
      · rintro ⟨⟨x,t,h⟩,w⟩
        refine ⟨x,t,fun j => ?_⟩
        by_cases e : j = i
        · subst j; exact Or.inl w
        · exact (h j).imp_right fun u => ⟨(mem_insert.mp u.1).resolve_left e,u.2⟩
      · rintro ⟨x,t,h⟩
        exact ⟨⟨x,t,fun j => (h j).imp_right fun u => ⟨mem_insert_of_mem u.1,u.2⟩⟩,
          (h i).resolve_right (fun v => hi v.1)⟩
    have c : (D.filter fun X => ¬ P X ∧ ¬ P (Retain.Pure.flip (d.B i) X)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro X x
      obtain ⟨u,e,f⟩ := mem_filter.mp x
      apply f
      unfold P
      rw [flip_on]
      exact (((mem_filter.mp u).2.2 i).resolve_left e).2
    rw [b,c,card_empty,add_zero,ih] at a
    rw [card_insert_of_notMem hi,pow_succ',mul_assoc]
    exact a.symm


lemma positive :
    cnt d.U (fun X => d.covered X ∧ d.anchor X) =
      2^k * cnt d.U (fun X => Pack d.H (insert d.v X) (k+1)) := by
  have h := d.options_card univ
  rw [card_univ,Fintype.card_fin] at h
  rw [← h]
  apply congrArg Finset.card
  ext X
  simp only [options,mem_filter,mem_univ,true_and]
  unfold covered
  tauto

lemma reflect {X : Finset V} (_x : X ⊆ d.U) :
    d.covered (d.U \ X) ↔ d.covered X := by
  unfold covered
  apply forall_congr'
  intro i
  have t : (d.U \ X) ∩ d.B i = d.B i \ X := by
    ext j
    by_cases h : j ∈ d.B i
    · simp [h,d.inside i h]
    · simp [h]
  have u : d.B i \ (d.U \ X) = X ∩ d.B i := by
    ext j
    by_cases h : j ∈ d.B i
    · simp [h,d.inside i h]
    · simp [h]
  rw [t,u,or_comm]

lemma negative :
    cnt d.U (fun X => d.covered X ∧ d.anchor (d.U \ X)) =
      2^k * cnt d.U (fun X => Pack d.H (insert d.v X) (k+1)) := by
  rw [← d.positive]
  unfold cnt
  refine card_bij' (fun X _ => d.U \ X) (fun X _ => d.U \ X) ?_ ?_ ?_ ?_
  · intro X h
    obtain ⟨x,c,a⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,(d.reflect (mem_powerset.mp x)).mpr c,a⟩
  · intro X h
    obtain ⟨x,c,a⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,(d.reflect (mem_powerset.mp x)).mpr c,?_⟩
    rwa [Finset.sdiff_sdiff_eq_self (mem_powerset.mp x)]
  · exact fun X h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp h).1)
  · exact fun X h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp h).1)

lemma step : sumV d.H d.U (k+1) ≤ sumV d.H (insert d.v d.U) (k+1) := by
  have a := (erase_iff d.ne d.cap (mem_insert_self d.v d.U))
  rw [erase_insert d.fresh] at a
  apply a.mpr
  change 2^(k+1) * cnt d.U (fun X => Pack d.H (insert d.v X) (k+1)) ≤
    cnt d.U d.high + cnt d.U d.gained
  have g : cnt d.U (fun X => d.covered X ∧ d.anchor X) ≤
      cnt d.U (fun X => d.high X ∧ d.anchor X) :=
    cnt_le fun _ x h => ⟨d.clean x h.1 h.2,h.2⟩
  have h : cnt d.U (fun X => (d.covered X ∧ d.anchor (d.U \ X)) ∧ d.anchor X) ≤
      cnt d.U (fun X => d.gained X ∧ d.anchor X) :=
    cnt_le fun _ x h => ⟨d.both x h.1.1 h.2 h.1.2,h.2⟩
  have b := cnt_split d.U (fun X => d.covered X ∧ d.anchor (d.U \ X)) d.anchor
  rw [d.negative] at b
  rw [d.positive] at g
  have q : cnt d.U (fun X => (d.covered X ∧ d.anchor (d.U \ X)) ∧ ¬d.anchor X) ≤
      cnt d.U d.pay :=
    (cnt_le (Q := d.need) fun _ _ r => ⟨r.1.1,r.1.2,r.2⟩).trans d.credits
  have l := cnt_split d.U d.pay d.high
  have m : cnt d.U (fun X => d.pay X ∧ d.high X) ≤
      cnt d.U (fun X => d.high X ∧ ¬d.anchor X) := cnt_le fun _ _ r => ⟨r.2,r.1.2⟩
  have n : cnt d.U (fun X => d.pay X ∧ ¬d.high X) ≤
      cnt d.U (fun X => d.gained X ∧ ¬d.anchor X) :=
    cnt_le fun _ _ r => ⟨r.1.1.resolve_left r.2,r.1.2⟩
  have i := cnt_split d.U d.high d.anchor
  have j := cnt_split d.U d.gained d.anchor
  rw [pow_succ',mul_assoc]
  omega
end Layout
end Retain.Upper

open Retain Retain.Pure Retain.Power Finset in
/-- On U together with a site v take k disjoint winning blocks in U and a further disjoint winning block consisting of v and a subset P of U. Suppose the edges are nonempty and no k+2 can be packed. Whenever a mask containing v packs k+1 edges, assume that its part in each of the k+1 blocks wins. No such condition is imposed on masks omitting v. Then deleting v cannot increase the total of the power gaps at parameter k+1. -/
theorem matching_retention_upper_factor {V : Type} [DecidableEq V] {k : ℕ}
    (H : Finset (Finset V)) (U : Finset V) (v : V) (P : Finset V) (B : Fin k → Finset V)
    (fresh : v ∉ U) (ne : ∀ e ∈ H, e.Nonempty) (cap : ¬ Pack H (insert v U) (k+1+1))
    (inside : ∀ i, B i ⊆ U) (sep : Pairwise fun i j => Disjoint (B i) (B j))
    (off : ∀ i, Disjoint (B i) P) (wins : ∀ i, Pack H (B i) 1)
    (pivotWin : Pack H (insert v P) 1) (pin : P ⊆ U)
    (factor : ∀ Y ⊆ U, Pack H (insert v Y) (k+1) →
      Pack H (insert v (Y ∩ P)) 1 ∧ haveAll H B univ Y) :
    sumV H U (k+1) ≤ sumV H (insert v U) (k+1) := by
  exact Retain.Upper.Layout.step
    ⟨H,U,v,P,B,fresh,ne,cap,inside,sep,off,wins,pivotWin,pin,factor⟩
