import AFTD.Prelude
import AFTD.Kb.Tcs.MatchingRetentionSingleGap
import AFTD.Kb.Tcs.MatchingRetentionGapRestriction
import AFTD.Kb.Tcs.MatchingRetentionOneMixed
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionLabelCount
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# matching_retention_twin_obstruction

Topic: combinatorics   Node: 3bf3ff7276a2

Provenance: helper lemma. IN-3377, OP-4566. Testing the proposed partition budget toward arXiv:1801.05471 Conjecture 3. Experiments 91350 and 91363.

Take two copies of a 21-point self-dual game. Assume the minimal, deleted and extended wins satisfy the core and section hypotheses, including the point counts. For the saturated rank-two family obtained by allowing gifts from the opposite copy and the extra reflected pairs, every winning partition violates the proposed block budget.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000


namespace Retain.Twins
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]

structure Core (V : Type) [Fintype V] [DecidableEq V] where
  G : Finset V → Prop
  M : Finset V → Prop
  D : Finset V → Prop
  F : Finset V → Prop
  n : Fintype.card V = 21
  grows : Monotone G
  dual : ∀ X, G Xᶜ ↔ ¬ G X
  m_iff : ∀ X, M X ↔ G X ∧ ∀ Y, Y ⊂ X → ¬ G Y
  m_size : ∀ {X}, M X → X.card = 6
  g_size : ∀ {X}, G X → 6 ≤ X.card
  md : ∀ {X}, M X → D X
  df : ∀ {X}, D X → F X
  fg : ∀ {X}, F X → G X
  f_size : ∀ {X}, F X → X.card ≤ 8
  no_spare : ∀ X, F X ↔ G X ∧ ∀ Y, Y ⊂ X → G Y → D Y
  spare : ∀ {X}, D X → ∃ Y, X ⊂ Y ∧ F Y

namespace Core
variable (C : Core V)

def pure (X : Finset V) := C.G X ∧ ¬ C.D X

def O (X Y : Finset V) :=
  (C.G X ∧ (Y.Nonempty ∨ ¬ C.D X)) ∨ (C.G Y ∧ (X.Nonempty ∨ ¬ C.D Y))

def extra (X Y : Finset V) :=
  (C.M Xᶜ ∧ C.F Yᶜ) ∨ (C.F Xᶜ ∧ C.M Yᶜ)

def H (X Y : Finset V) := C.O X Y ∨ C.extra X Y

def packed (X Y : Finset V) :=
  ∃ A ⊆ X, ∃ B ⊆ Y, C.H A B ∧ C.H (X \ A) (Y \ B)

variable {X Y A B U W : Finset V}

lemma M_to_F (h : C.M X) : C.F X := C.df (C.md h)

lemma M_eq (h : C.M X) (a : A ⊆ X) (g : C.G A) : A = X := by
  by_contra ne
  exact ((C.m_iff X).mp h).2 A (Finset.ssubset_iff_subset_ne.mpr ⟨a,ne⟩) g

lemma F_down (h : C.F X) (a : A ⊆ X) (g : C.G A) : C.F A := by
  by_cases e : A = X
  · exact e.symm ▸ h
  exact C.df (((C.no_spare X).mp h).2 A (Finset.ssubset_iff_subset_ne.mpr ⟨a,e⟩) g)

lemma pure_grow (a : A ⊆ X) (h : C.pure A) : C.pure X := by
  refine ⟨C.grows a h.1, fun d => h.2 ?_⟩
  by_cases e : A = X
  · exact e.symm ▸ d
  exact ((C.no_spare X).mp (C.df d)).2 A (Finset.ssubset_iff_subset_ne.mpr ⟨a,e⟩) h.1

lemma extra_size (h : C.extra X Y) : 13 ≤ X.card ∧ 13 ≤ Y.card := by
  have bound (Z : Finset V) (hz : C.F Zᶜ) : 13 ≤ Z.card := by
    have s := C.f_size hz
    rw [Finset.card_compl, C.n] at s
    omega
  rcases h with ⟨l,r⟩ | ⟨l,r⟩
  · exact ⟨bound X (C.M_to_F l), bound Y r⟩
  · exact ⟨bound X l, bound Y (C.M_to_F r)⟩

lemma G_overlap (l : C.G A) (r : C.G U) (d : Disjoint A U) : False := by
  have g : C.G Uᶜ := C.grows (Finset.subset_compl_iff_disjoint_right.mpr d) l
  exact (C.dual U).mp g r

lemma O_swap (X Y : Finset V) : C.O X Y ↔ C.O Y X := by
  unfold O
  exact or_comm

lemma extra_swap (X Y : Finset V) : C.extra X Y ↔ C.extra Y X := by
  unfold extra
  constructor <;> rintro (h | h)
  · exact Or.inr ⟨h.2,h.1⟩
  · exact Or.inl ⟨h.2,h.1⟩
  · exact Or.inr ⟨h.2,h.1⟩
  · exact Or.inl ⟨h.2,h.1⟩

lemma H_swap (X Y : Finset V) : C.H X Y ↔ C.H Y X :=
  or_congr (C.O_swap X Y) (C.extra_swap X Y)

lemma H_empty : ¬ C.H ∅ ∅ := by
  have z : ¬ C.G ∅ := by
    intro h
    have a := C.g_size h
    simp at a
  rintro (h | h)
  · exact Or.elim h (fun a => z a.1) (fun a => z a.1)
  · have a := (C.extra_size h).1
    simp at a

lemma O_grow {X Y X' Y' : Finset V} (a : X ⊆ X') (b : Y ⊆ Y')
    (h : C.O X Y) : C.O X' Y' := by
  rcases h with ⟨g,s | d⟩ | ⟨g,s | d⟩
  · exact Or.inl ⟨C.grows a g, Or.inl (s.mono b)⟩
  · exact Or.inl ⟨C.grows a g, Or.inr (C.pure_grow a ⟨g,d⟩).2⟩
  · exact Or.inr ⟨C.grows b g, Or.inl (s.mono a)⟩
  · exact Or.inr ⟨C.grows b g, Or.inr (C.pure_grow b ⟨g,d⟩).2⟩

lemma H_grow {X Y X' Y' : Finset V} (a : X ⊆ X') (b : Y ⊆ Y')
    (h : C.H X Y) : C.H X' Y' := by
  rcases h with o | e
  · exact Or.inl (C.O_grow a b o)
  obtain ⟨sx,sy⟩ := C.extra_size e
  by_cases x : C.G X'
  · have s := card_le_card b
    exact Or.inl (Or.inl ⟨x,Or.inl (card_pos.mp (by omega))⟩)
  by_cases y : C.G Y'
  · have s := card_le_card a
    exact Or.inl (Or.inr ⟨y,Or.inl (card_pos.mp (by omega))⟩)
  have ix := Finset.compl_subset_compl.mpr a
  have iy := Finset.compl_subset_compl.mpr b
  have gx := (C.dual X').mpr x
  have gy := (C.dual Y').mpr y
  right
  rcases e with ⟨m,f⟩ | ⟨f,m⟩
  · exact Or.inl ⟨(C.M_eq m ix gx).symm ▸ m, C.F_down f iy gy⟩
  · exact Or.inr ⟨C.F_down f ix gx, (C.M_eq m iy gy).symm ▸ m⟩

lemma packed_swap (X Y : Finset V) : C.packed X Y ↔ C.packed Y X := by
  constructor <;> rintro ⟨A,a,B,b,h,k⟩ <;>
    exact ⟨B,b,A,a,(C.H_swap _ _).mp h,(C.H_swap _ _).mp k⟩

/-- An ordinary win on a minimal side must take that whole side and a donor.
The other witness then needs a proper pure subwinner on the opposite side. -/
lemma MF_conflict (m : C.M X) (f : C.F Y)
    (a : A ⊆ X) (b : B ⊆ Y) (u : U ⊆ X) (w : W ⊆ Y)
    (l : C.G A ∧ (B.Nonempty ∨ ¬ C.D A))
    (r : C.G W ∧ (U.Nonempty ∨ ¬ C.D W))
    (dx : Disjoint A U) (dy : Disjoint B W) : False := by
  have eq := C.M_eq m a l.1
  subst A
  obtain ⟨i,hi⟩ := l.2.resolve_right (not_not.mpr (C.md m))
  have proper : W ⊂ Y := ⟨w, fun e => Finset.disjoint_left.mp dy hi (e (b hi))⟩
  have dw := ((C.no_spare Y).mp f).2 W proper r.1
  obtain ⟨j,hj⟩ := r.2.resolve_right (not_not.mpr dw)
  exact Finset.disjoint_left.mp dx (u hj) hj

lemma O_of_small (f : C.F X) (a : A ⊆ X) (h : C.H A B) : C.O A B := by
  rcases h with o | e
  · exact o
  have l := (C.extra_size e).1
  have r := (card_le_card a).trans (C.f_size f)
  omega

lemma MF_no_pair (m : C.M X) (f : C.F Y)
    (a : A ⊆ X) (b : B ⊆ Y) (u : U ⊆ X) (w : W ⊆ Y)
    (l : C.H A B) (r : C.H U W)
    (dx : Disjoint A U) (dy : Disjoint B W) : False := by
  have o := C.O_of_small (C.M_to_F m) a l
  have p := C.O_of_small (C.M_to_F m) u r
  rcases o with o | o <;> rcases p with p | p
  · exact C.G_overlap o.1 p.1 dx
  · exact C.MF_conflict m f a b u w o p dx dy
  · exact C.MF_conflict m f u w a b p o dx.symm dy.symm
  · exact C.G_overlap o.1 p.1 dy

lemma extra_no_pair (e : C.extra X Y) (l : C.H A B) (r : C.H U W)
    (ax : Disjoint A X) (dby : Disjoint B Y)
    (ux : Disjoint U X) (wy : Disjoint W Y)
    (dx : Disjoint A U) (dy : Disjoint B W) : False := by
  have a := Finset.subset_compl_iff_disjoint_right.mpr ax
  have b := Finset.subset_compl_iff_disjoint_right.mpr dby
  have u := Finset.subset_compl_iff_disjoint_right.mpr ux
  have w := Finset.subset_compl_iff_disjoint_right.mpr wy
  rcases e with ⟨m,f⟩ | ⟨f,m⟩
  · exact C.MF_no_pair m f a b u w l r dx dy
  · exact C.MF_no_pair m f b a w u ((C.H_swap _ _).mp l) ((C.H_swap _ _).mp r) dy dx

lemma no_three (h : C.H X Y) (l : C.H A B) (r : C.H U W)
    (ax : Disjoint A X) (dby : Disjoint B Y)
    (ux : Disjoint U X) (wy : Disjoint W Y)
    (dx : Disjoint A U) (dy : Disjoint B W) : False := by
  have o := Or.resolve_right h (fun e => C.extra_no_pair e l r ax dby ux wy dx dy)
  have p := Or.resolve_right l (fun e => C.extra_no_pair e h r ax.symm dby.symm dx.symm dy.symm
    ux.symm wy.symm)
  have q := Or.resolve_right r (fun e => C.extra_no_pair e h l ux.symm wy.symm dx dy
    ax.symm dby.symm)
  rcases o with o|o
  · have gb := (Or.resolve_left p (fun g => C.G_overlap g.1 o.1 ax)).1
    have gw := (Or.resolve_left q (fun g => C.G_overlap g.1 o.1 ux)).1
    exact C.G_overlap gb gw dy
  · have ga := (Or.resolve_right p (fun g => C.G_overlap g.1 o.1 dby)).1
    have gu := (Or.resolve_right q (fun g => C.G_overlap g.1 o.1 wy)).1
    exact C.G_overlap ga gu dx

lemma packed_not_H (h : C.packed X Y) : ¬ C.H Xᶜ Yᶜ := by
  obtain ⟨A,a,B,b,l,r⟩ := h
  intro k
  have sep {R S : Finset V} (sub : R ⊆ S) : Disjoint R Sᶜ :=
    Finset.subset_compl_iff_disjoint_right.mp (by simpa only [compl_compl] using sub)
  exact C.no_three k l r (sep a) (sep b) (sep sdiff_subset) (sep sdiff_subset)
    disjoint_sdiff_self_right disjoint_sdiff_self_right

lemma minimal_inside (g : C.G X) : ∃ A ⊆ X, C.M A := by
  have ne : (X.powerset.filter C.G).Nonempty :=
    ⟨X, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),g⟩⟩
  obtain ⟨A,ha,small⟩ := Finset.exists_min_image _ Finset.card ne
  obtain ⟨ax,ga⟩ := mem_filter.mp ha
  have a := mem_powerset.mp ax
  refine ⟨A,a,(C.m_iff A).mpr ⟨ga,?_⟩⟩
  intro B ba gb
  have h := small B (mem_filter.mpr ⟨mem_powerset.mpr (ba.1.trans a),gb⟩)
  exact (card_lt_card ba).not_ge h

/-- For a losing first side, the missing win on the reflection forces the other
side to be full and the first side to be the complement of a deletion. -/
lemma packed_of_losing (x : ¬ C.G X) (h : ¬ C.H Xᶜ Yᶜ) : C.packed X Y := by
  have g := (C.dual X).mpr x
  have d : C.D Xᶜ := by
    by_contra nd
    exact h (Or.inl (Or.inl ⟨g,Or.inr nd⟩))
  have full : Y = univ := by
    apply (Finset.compl_eq_empty_iff Y).mp
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact h (Or.inl (Or.inl ⟨g,Or.inl ⟨i,hi⟩⟩))
  subst Y
  obtain ⟨A,ha,fa⟩ := C.spare d
  obtain ⟨B,_,mb⟩ := C.minimal_inside g
  have aa : Aᶜ ⊂ X := by
    simpa only [compl_compl] using (Finset.compl_ssubset_compl.mpr ha)
  refine ⟨Aᶜ,aa.1,Bᶜ,subset_univ _,Or.inr (Or.inr ?_),Or.inl (Or.inr ?_)⟩
  · simpa only [compl_compl] using And.intro fa mb
  · have eq : univ \ Bᶜ = B := by
      rw [← Finset.compl_eq_univ_sdiff, compl_compl]
    rw [eq]
    exact ⟨((C.m_iff B).mp mb).1,Or.inl (sdiff_nonempty.mpr aa.2)⟩

lemma packed_of_minimal (m : C.M X) (y : C.G Y)
    (h : ¬ C.H Xᶜ Yᶜ) : C.packed X Y := by
  have nf : ¬ C.F Y := by
    intro f
    apply h
    right
    left
    simpa only [compl_compl] using And.intro m f
  obtain ⟨B,b,g,nd⟩ : ∃ B : Finset V, B ⊂ Y ∧ C.G B ∧ ¬ C.D B := by
    by_contra bad
    apply nf
    refine (C.no_spare Y).mpr ⟨y, fun B b g => ?_⟩
    by_contra nd
    exact bad ⟨B,b,g,nd⟩
  refine ⟨X,Subset.refl _,Y \ B,sdiff_subset,Or.inl (Or.inl ?_),Or.inl (Or.inr ?_)⟩
  · exact ⟨((C.m_iff X).mp m).1,Or.inl (sdiff_nonempty.mpr b.2)⟩
  · rw [Finset.sdiff_sdiff_eq_self b.1]
    exact ⟨g,Or.inr nd⟩

lemma smaller_G (g : C.G X) (m : ¬ C.M X) : ∃ A : Finset V, A ⊂ X ∧ C.G A := by
  by_contra bad
  apply m
  exact (C.m_iff X).mpr ⟨g,fun A a ga => bad ⟨A,a,ga⟩⟩

lemma packed_iff (X Y : Finset V) : C.packed X Y ↔ ¬ C.H Xᶜ Yᶜ := by
  refine ⟨C.packed_not_H, fun h => ?_⟩
  have rev : ¬ C.H Yᶜ Xᶜ := fun k => h ((C.H_swap _ _).mpr k)
  by_cases x : C.G X
  · by_cases y : C.G Y
    · by_cases m : C.M X
      · exact C.packed_of_minimal m y h
      by_cases l : C.M Y
      · exact (C.packed_swap _ _).mpr (C.packed_of_minimal l x rev)
      obtain ⟨A,a,ga⟩ := C.smaller_G x m
      obtain ⟨B,b,gb⟩ := C.smaller_G y l
      refine ⟨A,a.1,Y \ B,sdiff_subset,Or.inl (Or.inl ?_),Or.inl (Or.inr ?_)⟩
      · exact ⟨ga,Or.inl (sdiff_nonempty.mpr b.2)⟩
      · rw [Finset.sdiff_sdiff_eq_self b.1]
        exact ⟨gb,Or.inl (sdiff_nonempty.mpr a.2)⟩
    · exact (C.packed_swap _ _).mpr (C.packed_of_losing y rev)
  · exact C.packed_of_losing x h

end Core
end Retain.Twins

namespace Retain.Twins
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def bit (p : Prop) : ℤ := if p then 1 else 0
noncomputable def num (P : Finset V → Prop) := ∑ X, bit (P X)
noncomputable def area (R : Finset V → Finset V → Prop) := ∑ X, num (R X)

lemma num_eq (P : Finset V → Prop) [DecidablePred P] :
    num P = ((univ.filter P).card : ℤ) := by
  unfold num bit
  rw [card_filter,Nat.cast_sum]
  refine sum_congr rfl fun X _ => ?_
  by_cases h : P X <;> simp [h]

lemma pair_eq (P : Finset (V ⊕ V) → Prop) [DecidablePred P] :
    (((univ : Finset (V ⊕ V)).powerset.filter P).card : ℤ) =
      area (fun X Y : Finset V => P (X.disjSum Y)) := by
  have he : (univ : Finset (V ⊕ V)).powerset = univ := by ext; simp
  rw [he,← num_eq]
  unfold num
  let e : (Finset V × Finset V) ≃ Finset (V ⊕ V) := Finset.sumEquiv.toEquiv.symm
  rw [← Equiv.sum_comp e (fun X => bit (P X)),Fintype.sum_prod_type]
  rfl

lemma rectangle (A B : Finset V → Prop) :
    area (fun X Y => A X ∧ B Y) = num A * num B := by
  unfold area num
  rw [Finset.sum_mul]
  refine sum_congr rfl fun X _ => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun Y _ => by by_cases ha : A X <;> simp [bit,ha]

lemma mass (A : Finset V → Prop) : num (fun X => A Xᶜ) = num A := by
  exact Equiv.sum_comp (show Finset V ≃ Finset V from ⟨fun X => Xᶜ, fun X => Xᶜ,
    fun X => compl_compl X, fun X => compl_compl X⟩) (fun X => bit (A X))

lemma full : num (fun _ : Finset V => True) = 2 ^ Fintype.card V := by
  simp [num,bit,Fintype.card_finset]

lemma area_swap (P : Finset V → Finset V → Prop) :
    area P = area (fun X Y => P Y X) := by unfold area num; rw [sum_comm]

namespace Core
variable (C : Core V)

noncomputable def family : Finset (Finset (V ⊕ V)) :=
  univ.filter fun X => C.H X.toLeft X.toRight

lemma family_ne : ∀ e ∈ C.family, e.Nonempty := by
  intro e h
  by_contra he
  have z := (mem_filter.mp h).2
  have a := not_nonempty_iff_eq_empty.mp he
  subst e
  have hl : (∅ : Finset (V ⊕ V)).toLeft = ∅ := by ext; simp
  have hr : (∅ : Finset (V ⊕ V)).toRight = ∅ := by ext; simp
  exact C.H_empty (by simpa only [hl,hr] using z)

lemma one (X : Finset (V ⊕ V)) : Pack C.family X 1 ↔ C.H X.toLeft X.toRight := by
  constructor
  · intro h
    obtain ⟨a,ha,sa,_⟩ := pick h
    exact C.H_grow (toLeft_subset_toLeft sa) (toRight_subset_toRight sa) (mem_filter.mp ha).2
  · intro h
    have e : X ∈ C.family := mem_filter.mpr ⟨mem_univ _,h⟩
    exact extend e (C.family_ne _ e) (Subset.refl _) pack_zero

lemma two (X : Finset (V ⊕ V)) : Pack C.family X 2 ↔ C.packed X.toLeft X.toRight := by
  constructor
  · intro h
    obtain ⟨a,ha,sa,t⟩ := pick h
    refine ⟨a.toLeft,toLeft_subset_toLeft sa,a.toRight,toRight_subset_toRight sa,
      (mem_filter.mp ha).2,?_⟩
    simpa only [toLeft_sdiff,toRight_sdiff] using (C.one _).mp t
  · rintro ⟨a,ha,b,hb,u,v⟩
    have e : a.disjSum b ∈ C.family := mem_filter.mpr ⟨mem_univ _,by simpa using u⟩
    apply extend e (C.family_ne _ e) (disjSum_subset.mpr ⟨ha,hb⟩)
    exact (C.one _).mpr (by simpa [toLeft_sdiff,toRight_sdiff] using v)

lemma compl_left (X : Finset (V ⊕ V)) : (Xᶜ).toLeft = X.toLeftᶜ := by ext; simp
lemma compl_right (X : Finset (V ⊕ V)) : (Xᶜ).toRight = X.toRightᶜ := by ext; simp

lemma two_iff (X : Finset (V ⊕ V)) :
    Pack C.family X 2 ↔ ¬ Pack C.family Xᶜ 1 := by
  rw [C.two,C.packed_iff,C.one,compl_left,compl_right]

lemma rank : ¬ Pack C.family univ 3 := by
  intro h
  obtain ⟨a,ha,sa,t⟩ := pick h
  have one : Pack C.family a 1 := (C.one _).mpr (mem_filter.mp ha).2
  exact (C.two_iff _).mp t (by simpa only [← compl_eq_univ_sdiff,compl_compl] using one)

lemma strong : ∀ X ⊆ (univ : Finset (V ⊕ V)),
    ¬ Pack C.family X 1 → Pack C.family (univ \ X) 2 := by
  intro X _ h
  exact (C.two_iff _).mpr (by simpa only [← compl_eq_univ_sdiff,compl_compl] using h)

lemma half : num C.G = 1048576 := by
  have h : num C.G + num (fun X => C.G Xᶜ) = num (fun _ : Finset V => True) := by
    unfold num
    rw [← sum_add_distrib]
    exact sum_congr rfl fun X _ => by
      by_cases hx : C.G X <;> simp [C.dual,hx,bit]
  rw [mass,full,C.n] at h
  norm_num at h
  omega

def inside (S T X Y : Finset V) := C.H (X ∩ S) (Y ∩ T)

def both (S T X Y : Finset V) :=
  ∃ A ⊆ X, ∃ B ⊆ Y, C.inside S T A B ∧ C.H (X \ A) (Y \ B)

noncomputable def cost (S T : Finset V) : ℤ :=
  area (fun X Y => C.inside S T X Y ∧ C.H Xᶜ Yᶜ) - area (C.both S T)

lemma cost_swap (S T : Finset V) : C.cost S T = C.cost T S := by
  unfold cost
  congr 1
  · rw [area_swap]
    congr 1
    funext X Y
    unfold inside
    rw [C.H_swap (Y ∩ S),C.H_swap Yᶜ]
  · rw [area_swap]
    congr 1
    funext X Y
    apply propext
    constructor
    · rintro ⟨A,a,B,b,u,v⟩
      exact ⟨B,b,A,a,(C.H_swap _ _).mp u,(C.H_swap _ _).mp v⟩
    · rintro ⟨A,a,B,b,u,v⟩
      exact ⟨B,b,A,a,(C.H_swap _ _).mp u,(C.H_swap _ _).mp v⟩

lemma split_iff (Z : Finset (V ⊕ V)) (X Y : Finset V) :
    Gaps.split (Gaps.joint (fun L => Pack C.family (L ∩ Z) 1) (fun L => Pack C.family L 1))
      (X.disjSum Y) ↔ C.both Z.toLeft Z.toRight X Y := by
  constructor
  · rintro ⟨U,hU,p,q⟩
    have h := subset_disjSum.mp (mem_powerset.mp hU)
    refine ⟨U.toLeft,h.1,U.toRight,h.2,?_,?_⟩
    · simpa only [inside,toLeft_inter,toRight_inter] using (C.one _).mp p
    · simpa only [toLeft_sdiff,toRight_sdiff,toLeft_disjSum,toRight_disjSum] using (C.one _).mp q
  · rintro ⟨A,a,B,b,p,q⟩
    refine ⟨A.disjSum B,mem_powerset.mpr (disjSum_mono a b),?_,?_⟩
    · dsimp only
      rw [C.one,toLeft_inter,toRight_inter,toLeft_disjSum,toRight_disjSum]
      exact p
    · dsimp only
      rw [C.one,toLeft_sdiff,toRight_sdiff]
      simpa only [toLeft_disjSum,toRight_disjSum] using q

lemma gap_eq (Z : Finset (V ⊕ V)) :
    Gaps.gap univ (Gaps.joint (fun L => Pack C.family (L ∩ Z) 1)
      (fun L => Pack C.family L 1)) = C.cost Z.toLeft Z.toRight := by
  unfold Gaps.gap Gaps.reflected Gaps.packed cost
  rw [pair_eq,pair_eq]
  congr 1
  · congr 1
    funext X Y
    apply propext
    unfold Gaps.joint inside
    dsimp only
    rw [C.one,C.one,toLeft_inter,toRight_inter,toLeft_sdiff,toRight_sdiff]
    simp [← compl_eq_univ_sdiff, show (univ : Finset (V ⊕ V)).toLeft = univ by ext; simp,
      show (univ : Finset (V ⊕ V)).toRight = univ by ext; simp]
  · congr 1
    funext X Y
    exact propext (C.split_iff Z X Y)

end Core
end Retain.Twins
namespace Retain.Twins
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]

lemma expand_num (R : Finset V → Finset V → Prop)
    (h : ∀ ⦃A B C D⦄, A ⊆ C → B ⊆ D → R A B → R C D) :
    num (fun X => ∃ U ⊆ X, R U (X \ U)) ≤ num (fun X => R X Xᶜ) := by
  have a := Cuts.expand univ R h
  rw [num_eq,num_eq]
  have he : (univ : Finset V).powerset = univ := by ext; simp
  simpa only [mem_powerset,he,compl_eq_univ_sdiff, Int.ofNat_le] using a

noncomputable def excess (P Q : Finset V → Prop) : ℤ :=
  num (fun X => P X ∧ Q Xᶜ) - num (fun X => ∃ U ⊆ X, P U ∧ Q (X \ U))

lemma excess_nonneg {P Q : Finset V → Prop} (hp : Monotone P) (hq : Monotone Q) :
    0 ≤ excess P Q := by
  exact sub_nonneg.mpr (expand_num (fun X Y => P X ∧ Q Y)
    (fun _ _ _ _ a b h => ⟨hp a h.1,hq b h.2⟩))

namespace Core
variable (C : Core V)

lemma opposite (S T : Finset V) :
    (∑ X, excess (C.inside S T X) (C.H Xᶜ)) ≤ C.cost S T := by
  let R := fun (Y A D : Finset V) => ∃ B ⊆ Y, C.inside S T A B ∧ C.H D (Y \ B)
  have h (Y : Finset V) : num (fun X => C.both S T X Y) ≤ num (fun X => R Y X Xᶜ) := by
    refine expand_num (R Y) ?_
    rintro A B D E a b ⟨L,s,p,u⟩
    exact ⟨L,s,C.H_grow (inter_subset_inter a (Subset.refl _)) (Subset.refl _) p,
      C.H_grow b (Subset.refl _) u⟩
  have z := sum_le_sum (s := univ) fun Y _ => h Y
  change area (fun Y X => C.both S T X Y) ≤ area (fun Y X => R Y X Xᶜ) at z
  rw [area_swap,area_swap (fun Y X => R Y X Xᶜ)] at z
  unfold cost excess
  rw [sum_sub_distrib]
  exact sub_le_sub_left z _

end Core

end Retain.Twins

namespace Retain.Twins.Core
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (C : Core V)

def Q (U V' A B : Finset V) :=
  C.G (B ∩ V') ∧ ((A ∩ U).Nonempty ∨ ¬ C.D (B ∩ V'))

def simple (U V' X Y : Finset V) :=
  ∃ A ⊆ X, ∃ B ⊆ Y, C.Q U V' A B ∧ C.O (X \ A) (Y \ B)

end Retain.Twins.Core
namespace Retain.Twins
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]

lemma num_le {P Q : Finset V → Prop} (h : ∀ X, P X → Q X) : num P ≤ num Q := by
  refine sum_le_sum fun X _ => ?_
  by_cases t : P X
  · simp [bit,t,h X t]
  simp only [bit,t,if_false]
  split <;> omega

lemma num_two {P Q R : Finset V → Prop}
    (h : ∀ X, P X → R X) (k : ∀ X, Q X → R X) (l : ∀ X, P X → Q X → False) :
    num P + num Q ≤ num R := by
  unfold num
  rw [← sum_add_distrib]
  refine sum_le_sum fun X _ => ?_
  by_cases p : P X
  · simp [bit,p,h X p,show ¬ Q X from l X p]
  by_cases q : Q X
  · simp [bit,p,q,k X q]
  simp only [bit,p,q,if_false,zero_add]
  split <;> omega

namespace Core
variable (C : Core V)

def rem (U X : Finset V) := ∃ A ⊆ X, (A ∩ U).Nonempty ∧ C.G (X \ A)

def frozen (U X : Finset V) := C.D X ∧ ¬ C.rem U X
def tip (Y : Finset V) := C.F Y ∧ ¬ C.D Y
def onTip (T Y : Finset V) := C.tip Y ∧ Y ⊆ Tᶜ
def onD (T Y : Finset V) := C.D (Y ∩ Tᶜ)

def reflectQ (U V' X Y : Finset V) := C.Q U V' X Y ∧ C.H Xᶜ Yᶜ

noncomputable def strip (U V' Y : Finset V) :=
  num (fun X => C.reflectQ U V' X Y) - num (fun X => C.simple U V' X Y)

lemma simple_left {U V' X Y : Finset V} (h : C.simple U V' X Y) :
    C.G X ∧ C.G (Y ∩ V') ∧
      ∃ A ⊆ X, ∃ B ⊆ Y, C.Q U V' A B ∧ C.G (X \ A) ∧
        ((Y \ B).Nonempty ∨ ¬ C.D (X \ A)) := by
  obtain ⟨A,a,B,b,h,o⟩ := h
  have m : C.G (Y ∩ V') := C.grows (inter_subset_inter b (Subset.refl _)) h.1
  rcases o with z|z
  · exact ⟨C.grows sdiff_subset z.1,m,A,a,B,b,h,z⟩
  · exact (C.G_overlap (C.grows inter_subset_left h.1) z.1 disjoint_sdiff_self_right).elim


lemma not_all {Y : Finset V} (ne : Y ≠ univ) : Yᶜ.Nonempty := by
  by_contra h
  have z := not_nonempty_iff_eq_empty.mp h
  exact ne (by simpa using congrArg (fun a : Finset V => aᶜ) z)

lemma strip_D (U T Y : Finset V) (hy : C.onD T Y) (ht : T.card ≤ 1) :
    excess (fun X => (X ∩ U).Nonempty) C.G ≤ C.strip U Tᶜ Y := by
  have y : Y ≠ univ := by
    intro eq
    have u := C.f_size (C.df hy)
    rw [eq,univ_inter,card_compl,C.n] at u
    omega
  have pos : num (fun X => (X ∩ U).Nonempty ∧ C.G Xᶜ) ≤
      num (fun X => C.reflectQ U Tᶜ X Y) := by
    exact num_le fun X h => ⟨⟨C.fg (C.df hy), Or.inl h.1⟩,Or.inl (Or.inl ⟨h.2,Or.inl (not_all y)⟩)⟩
  have neg : num (fun X => C.simple U Tᶜ X Y) ≤ num (C.rem U) := by
    refine num_le fun X h => ?_
    obtain ⟨_,_,A,a,B,b,k,g,_⟩ := C.simple_left h
    refine ⟨A,a,?_,g⟩
    rcases k.2 with r|r
    · exact r
    have z := C.pure_grow (inter_subset_inter b (Subset.refl Tᶜ)) ⟨k.1,r⟩
    exact (z.2 hy).elim
  exact sub_le_sub pos neg

lemma strip_tip (U T Y : Finset V) (hy : C.onTip T Y) :
    num C.M + num (C.frozen U) ≤ C.strip U Tᶜ Y := by
  obtain ⟨⟨f,d⟩,s⟩ := hy
  have y : Y ≠ univ := by
    have a := C.f_size f
    intro h
    rw [h,card_univ,C.n] at a
    omega
  have pos : num C.G + num C.M ≤ num (fun X => C.reflectQ U Tᶜ X Y) := by
    have t (X : Finset V) : C.Q U Tᶜ X Y := by
      unfold Q
      rw [inter_eq_left.mpr s]
      exact ⟨C.fg f,Or.inr d⟩
    rw [← mass C.G]
    refine num_two (fun X h => ⟨t X,Or.inl (Or.inl ⟨h,Or.inl (not_all y)⟩)⟩)
      (fun X h => ⟨t X,Or.inr (Or.inl ?_)⟩) ?_
    · simpa using (show C.M X ∧ C.F Y from ⟨h,f⟩)
    · exact fun X h m => (C.dual X).mp h (C.fg (C.M_to_F m))
  have neg : num (fun X => C.simple U Tᶜ X Y) + num (C.frozen U) ≤ num C.G := by
    refine num_two (fun X h => (C.simple_left h).1) (fun X h => C.fg (C.df h.1)) ?_
    intro X h hx
    obtain ⟨_,_,A,a,B,b,k,g,j⟩ := C.simple_left h
    rcases k.2 with t|t
    · exact hx.2 ⟨A,a,t,g⟩
    have eq : B ∩ Tᶜ = Y := by
      have u : B ∩ Tᶜ ⊆ Y := inter_subset_left.trans b
      by_contra ne
      exact t (((C.no_spare _).mp f).2 _ (Finset.ssubset_iff_subset_ne.mpr ⟨u,ne⟩) k.1)
    have e : Y ⊆ B := eq ▸ inter_subset_left
    rcases j with l|l
    · obtain ⟨i,hi⟩ := l
      exact (mem_sdiff.mp hi).2 (e (mem_sdiff.mp hi).1)
    · exact (C.pure_grow (sdiff_subset : X \ A ⊆ X) ⟨g,l⟩).2 hx.1
  unfold strip
  omega


lemma strip_other (U T Y : Finset V) (hy : ¬ C.onD T Y) :
    - bit (Y = univ) * num C.D ≤ C.strip U Tᶜ Y := by
  by_cases g : C.G (Y ∩ Tᶜ)
  · have neg := num_le (P := fun X => C.simple U Tᶜ X Y) (Q := C.G)
      (fun X h => (C.simple_left h).1)
    have pos : num C.G ≤ num (fun X => C.reflectQ U Tᶜ X Y) + bit (Y = univ) * num C.D := by
      rw [← mass C.G, ← mass C.D]
      unfold num
      rw [Finset.mul_sum,← sum_add_distrib]
      refine sum_le_sum fun X _ => ?_
      by_cases x : C.G Xᶜ
      · by_cases t : Y = univ ∧ C.D Xᶜ
        · rw [show bit (Y = univ) = 1 by simp [bit,t.1],
            show bit (C.D Xᶜ) = 1 by simp [bit,t.2]]
          simp only [bit,x,if_true]
          split <;> omega
        have u : C.reflectQ U Tᶜ X Y := by
          refine ⟨⟨g, Or.inr hy⟩,Or.inl (Or.inl ⟨x,?_⟩)⟩
          by_cases e : Y = univ
          · exact Or.inr (fun a => t ⟨e,a⟩)
          · exact Or.inl (not_all e)
        simp only [bit,x,u,if_true]
        split_ifs <;> omega
      · simp only [bit,x,if_false]
        split_ifs <;> omega
    unfold strip
    rw [neg_mul]
    omega
  · have z : num (fun X => C.simple U Tᶜ X Y) = 0 := by
      exact sum_eq_zero fun X _ => if_neg (fun h => g (C.simple_left h).2.1)
    have pos (P : Finset V → Prop) : 0 ≤ num P := by
      exact sum_nonneg fun X _ => by unfold bit; split <;> omega
    unfold strip
    rw [z,sub_zero,neg_mul]
    have u : 0 ≤ bit (Y = univ) := by unfold bit; split <;> omega
    exact le_trans (neg_nonpos.mpr (mul_nonneg u (pos C.D))) (pos _)

lemma strip_weight (U T Y : Finset V) (ht : T.card ≤ 1) :
    bit (C.onD T Y) * excess (fun X => (X ∩ U).Nonempty) C.G +
      bit (C.onTip T Y) * (num C.M + num (C.frozen U)) - bit (Y = univ) * num C.D ≤
        C.strip U Tᶜ Y := by
  have pos : 0 ≤ bit (Y = univ) * num C.D := by
    apply mul_nonneg
    · unfold bit; split <;> omega
    exact sum_nonneg fun X _ => by unfold bit; split <;> omega
  by_cases d : C.onD T Y
  · have v : ¬ C.onTip T Y := by
      rintro ⟨h,s⟩
      exact h.2 (by simpa [onD,inter_eq_left.mpr s] using d)
    rw [show bit (C.onD T Y) = 1 by simp [bit,d],
      show bit (C.onTip T Y) = 0 by simp [bit,v], one_mul,zero_mul,add_zero]
    exact (sub_le_self _ pos).trans (C.strip_D U T Y d ht)
  rw [show bit (C.onD T Y) = 0 by simp [bit,d],zero_mul,zero_add]
  by_cases t : C.onTip T Y
  · rw [show bit (C.onTip T Y) = 1 by simp [bit,t],one_mul]
    exact (sub_le_self _ pos).trans (C.strip_tip U T Y t)
  rw [show bit (C.onTip T Y) = 0 by simp [bit,t],zero_mul,zero_sub,← neg_mul]
  exact C.strip_other U T Y d

lemma pay (U T : Finset V) (ht : T.card ≤ 1) :
    num (C.onD T) * excess (fun X => (X ∩ U).Nonempty) C.G +
      num (C.onTip T) * (num C.M + num (C.frozen U)) - num C.D ≤
      area (C.reflectQ U Tᶜ) - area (C.simple U Tᶜ) := by
  have h := sum_le_sum (s := univ) fun Y _ => C.strip_weight U T Y ht
  simp only [strip,sum_sub_distrib,sum_add_distrib,← Finset.sum_mul] at h
  have one : (∑ Y : Finset V, bit (Y = univ)) = 1 := by
    change num (fun X : Finset V => X = univ) = 1
    rw [num_eq]
    simp
    exact card_eq_one.mpr ⟨univ, by ext; simp⟩
  rw [one,one_mul] at h
  rw [area_swap, area_swap (C.simple U Tᶜ)]
  exact h

end Core
end Retain.Twins

namespace Retain.Twins.Core
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (C : Core V)
variable {S T X Y A B : Finset V}

/-- In this predicate the argument Z is the complement of the first mask. -/
def lossLeft (S Z : Finset V) :=
  S.card ≤ 19 ∧ ((S.card = 6 ∧ Z ⊆ S) ∨ Z.card ≤ 2)

def lossRight (T Y : Finset V) :=
  T.Nonempty ∧ T ⊆ Y ∧ C.F (Y ∩ Tᶜ)ᶜ

lemma loss_exception (gx : ¬ C.G X) (p : C.packed X Y) : C.D Xᶜ ∧ Y = univ := by
  have ng := C.packed_not_H p
  have g := (C.dual X).mpr gx
  constructor
  · by_contra d
    exact ng (Or.inl (Or.inl ⟨g,Or.inr d⟩))
  · apply (Finset.compl_eq_empty_iff Y).mp
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact ng (Or.inl (Or.inl ⟨g,Or.inl ⟨i,hi⟩⟩))

/-- On large masks the two winning coordinates are both pure. -/
lemma loss_simple (S : Finset V) (t : T.card ≤ 1) (gx : C.G X) (gy : C.G (Y ∩ Tᶜ))
    (sx : 13 ≤ X.card) (sy : 13 ≤ Y.card) : C.simple Sᶜ Tᶜ X Y := by
  have nx : ¬ C.D X := by
    intro d
    have u := C.f_size (C.df d)
    omega
  have ny : ¬ C.D (Y ∩ Tᶜ) := by
    intro d
    have u := C.f_size (C.df d)
    have a := Finset.card_le_card_sdiff_add_card (s := Y) (t := T)
    rw [Finset.sdiff_eq_inter_compl] at a
    omega
  refine ⟨∅, empty_subset _, Y, Subset.refl _, ⟨gy,Or.inr ny⟩, ?_⟩
  rw [sdiff_empty]
  exact Or.inl ⟨gx,Or.inr nx⟩

/-- If the complement on the second side of the local witness is minimal,
the remaining win has to use the first side. -/
lemma loss_two_holes (gt : C.G Tᶜ) (a : A ⊆ X) (b : B ⊆ Y)
    (f : C.F (A ∩ Sᶜ)ᶜ) (m : C.M (B ∩ Tᶜ)ᶜ)
    (r : C.H (X \ A) (Y \ B)) (ny : ¬ C.G (Y ∩ Tᶜ)) : Xᶜ.card ≤ 2 := by
  have ua : X \ A ⊆ (A ∩ Sᶜ)ᶜ := by
    intro i hi
    exact mem_compl.mpr (fun h => (mem_sdiff.mp hi).2 (mem_inter.mp h).1)
  have vb : Y \ B ⊆ (B ∩ Tᶜ)ᶜ := by
    intro i hi
    exact mem_compl.mpr (fun h => (mem_sdiff.mp hi).2 (mem_inter.mp h).1)
  have g : C.G (X \ A) := by
    rcases C.O_of_small f ua r with l | v
    · exact l.1
    have eq := C.M_eq m vb v.1
    exfalso
    apply ny
    suffices h : Tᶜ ⊆ Y ∩ Tᶜ from C.grows h gt
    intro i hi
    refine mem_inter.mpr ⟨?_,hi⟩
    by_cases ib : i ∈ B
    · exact b ib
    have iv : i ∈ Y \ B := by
      rw [eq]
      exact mem_compl.mpr (fun hb => ib (mem_inter.mp hb).1)
    exact (mem_sdiff.mp iv).1
  have p := C.g_size g
  have k := C.f_size f
  have u := card_le_card (inter_subset_left : A ∩ Sᶜ ⊆ A)
  have v := Finset.card_add_card_compl (A ∩ Sᶜ)
  have w := Finset.card_add_card_compl X
  have z := Finset.card_sdiff_add_card_eq_card a
  omega

lemma loss_right (t : T.card ≤ 1) (gy : C.G Y) (b : B ⊆ Y)
    (f : C.F (B ∩ Tᶜ)ᶜ) (ny : ¬ C.G (Y ∩ Tᶜ)) : C.lossRight T Y := by
  have h : ¬ Y ⊆ Y ∩ Tᶜ := fun sub => ny (C.grows sub gy)
  obtain ⟨i,iy,n⟩ := Finset.not_subset.mp h
  have it : i ∈ T := by
    by_contra ht
    exact n (mem_inter.mpr ⟨iy,mem_compl.mpr ht⟩)
  have ty : T ⊆ Y := by
    intro j hj
    exact (Finset.card_le_one.mp t i it j hj) ▸ iy
  have sub : B ∩ Tᶜ ⊆ Y ∩ Tᶜ := inter_subset_inter b (Subset.refl _)
  exact ⟨⟨i,it⟩, ty, C.F_down f (Finset.compl_subset_compl.mpr sub) ((C.dual _).mpr ny)⟩

lemma loss_local (gs : C.G S) (gt : C.G Tᶜ) (t : T.card ≤ 1)
    (a : A ⊆ X) (b : B ⊆ Y) (gy : C.G Y) (ny : ¬ C.G (Y ∩ Tᶜ))
    (e : C.extra (A ∩ Sᶜ) (B ∩ Tᶜ)) (r : C.H (X \ A) (Y \ B)) :
    lossLeft S Xᶜ ∧ C.lossRight T Y := by
  have sub : S ⊆ (A ∩ Sᶜ)ᶜ := by
    intro i hi
    exact mem_compl.mpr (fun h => mem_compl.mp (mem_inter.mp h).2 hi)
  rcases e with ⟨m,f⟩ | ⟨f,m⟩
  · have e := C.M_eq m sub gs
    have k : S.card = 6 := by rw [e]; exact C.m_size m
    have xx : Xᶜ ⊆ S := by
      rw [e]
      exact Finset.compl_subset_compl.mpr (inter_subset_left.trans a)
    exact ⟨⟨by omega, Or.inl ⟨k,xx⟩⟩, C.loss_right t gy b f ny⟩
  · have k := (card_le_card sub).trans (C.f_size f)
    exact ⟨⟨by omega, Or.inr (C.loss_two_holes gt a b f m r ny)⟩,
      C.loss_right t gy b (C.M_to_F m) ny⟩

lemma loss_cases (gs : C.G S) (gt : C.G Tᶜ) (t : T.card ≤ 1)
    (h : C.both Sᶜ Tᶜ X Y) :
    C.simple Sᶜ Tᶜ X Y ∨ (C.D Xᶜ ∧ Y = univ) ∨ (X = univ ∧ C.D Yᶜ) ∨
      (lossLeft S Xᶜ ∧ C.lossRight T Y) := by
  obtain ⟨A,a,B,b,l,r⟩ := h
  have p : C.packed X Y :=
    ⟨A,a,B,b,C.H_grow inter_subset_left inter_subset_left l,r⟩
  by_cases gx : C.G X
  · by_cases gy : C.G Y
    · change C.H (A ∩ Sᶜ) (B ∩ Tᶜ) at l
      rcases l with o | e
      · have q : C.Q Sᶜ Tᶜ A B := by
          rcases o with bad | good
          · have ng := (C.dual S).mp (C.grows inter_subset_right bad.1)
            exact (ng gs).elim
          · exact good
        rcases r with o | e
        · exact Or.inl ⟨A,a,B,b,q,o⟩
        obtain ⟨sx,sy⟩ := C.extra_size e
        have z : B ∩ Tᶜ ⊆ Y ∩ Tᶜ := inter_subset_inter b (Subset.refl _)
        exact Or.inl (C.loss_simple S t gx (C.grows z q.1)
          (sx.trans (card_le_card sdiff_subset)) (sy.trans (card_le_card sdiff_subset)))
      · by_cases ly : C.G (Y ∩ Tᶜ)
        · obtain ⟨sx,sy⟩ := C.extra_size e
          exact Or.inl (C.loss_simple S t gx ly
            (sx.trans (card_le_card (inter_subset_left.trans a)))
            (sy.trans (card_le_card (inter_subset_left.trans b))))
        · exact Or.inr (Or.inr (Or.inr (C.loss_local gs gt t a b gy ly e r)))
    · obtain ⟨d,u⟩ := C.loss_exception gy ((C.packed_swap _ _).mp p)
      exact Or.inr (Or.inr (Or.inl ⟨u,d⟩))
  · exact Or.inr (Or.inl (C.loss_exception gx p))

/-- The two possible sets of missing first-side points have sizes at most
2^6 and 1+21+210 respectively. -/
lemma loss_left_count (n : Fintype.card V = 21) (S : Finset V) :
    num (lossLeft S) ≤ if S.card ≤ 19 then 296 else 0 := by
  by_cases hs : S.card ≤ 19
  · rw [if_pos hs,num_eq]
    let M : Finset (Finset V) := if S.card = 6 then S.powerset else ∅
    let U : Finset V := univ
    let P : Finset (Finset V) := (U.powersetCard 0 ∪ U.powersetCard 1) ∪ U.powersetCard 2
    have km : M.card ≤ 64 := by
      by_cases k : S.card = 6 <;> norm_num [M,k,card_powerset]
    have kp : P.card ≤ 232 := by
      have a := card_union_le (U.powersetCard 0) (U.powersetCard 1)
      have b := card_union_le (U.powersetCard 0 ∪ U.powersetCard 1) (U.powersetCard 2)
      have e : U.card = 21 := by rw [show U = univ from rfl,card_univ,n]
      have k : Nat.choose 21 2 = 210 := by decide
      rw [card_powersetCard,card_powersetCard,e] at a
      rw [card_powersetCard 2,e,k] at b
      change (U.powersetCard 0 ∪ U.powersetCard 1 ∪ U.powersetCard 2).card ≤ 232
      simp only [Nat.choose_zero_right,Nat.choose_one_right] at a
      omega
    have sub : univ.filter (lossLeft S) ⊆ M ∪ P := by
      intro Z hz
      rcases (mem_filter.mp hz).2.2 with ⟨k,s⟩ | l
      · exact mem_union.mpr (Or.inl (by simpa [M,k] using s))
      · apply mem_union.mpr
        right
        have u : Z ⊆ U := subset_univ _
        rcases (show Z.card = 0 ∨ Z.card = 1 ∨ Z.card = 2 by omega) with z|z|z
        · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_powersetCard.mpr ⟨u,z⟩))))
        · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_powersetCard.mpr ⟨u,z⟩))))
        · exact mem_union.mpr (Or.inr (mem_powersetCard.mpr ⟨u,z⟩))
    have bound := (card_le_card sub).trans (card_union_le M P)
    omega
  · simp [num,bit,lossLeft,hs]

lemma loss_right_count (T : Finset V)
    (hf : ∀ i : V, num (fun X => C.F X ∧ i ∈ X) = 1953) :
    num (C.lossRight T) ≤ 1953 := by
  by_cases n : T.Nonempty
  · obtain ⟨i,hi⟩ := n
    rw [← hf i, num_eq, num_eq]
    apply Int.ofNat_le.mpr
    apply Finset.card_le_card_of_injOn (fun Y : Finset V => (Y ∩ Tᶜ)ᶜ)
    · intro Y hy
      have a : C.lossRight T Y := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_univ _, a.2.2,
        mem_compl.mpr (fun h => mem_compl.mp (mem_inter.mp h).2 hi)⟩
    · intro X hx Y hy hxy
      have a : C.lossRight T X := (mem_filter.mp hx).2
      have b : C.lossRight T Y := (mem_filter.mp hy).2
      have z : X ∩ Tᶜ = Y ∩ Tᶜ := by
        simpa only [compl_compl] using congrArg (fun Z : Finset V => Zᶜ) hxy
      ext j
      by_cases hj : j ∈ T
      · exact iff_of_true (a.2.1 hj) (b.2.1 hj)
      · simpa [hj] using (Finset.ext_iff.mp z j)
  · simp [num,bit,lossRight,n]

lemma loss_bit {A B D E F : Prop} (h : A → B ∨ D ∨ E ∨ F) :
    bit A ≤ bit B + bit D + bit E + bit F := by
  have pos (P : Prop) : 0 ≤ bit P := by unfold bit; split <;> omega
  have b := pos B
  have d := pos D
  have e := pos E
  have f := pos F
  by_cases a : A
  · have z : bit A = 1 := by simp [bit,a]
    rcases h a with u|u|u|u
    · have : bit B = 1 := by simp [bit,u]
      omega
    · have : bit D = 1 := by simp [bit,u]
      omega
    · have : bit E = 1 := by simp [bit,u]
      omega
    · have : bit F = 1 := by simp [bit,u]
      omega
  · have z : bit A = 0 := by simp [bit,a]
    omega

lemma extra_loss (S T : Finset V) (gs : C.G S) (gt : C.G Tᶜ) (t : T.card ≤ 1)
    (hd : num C.D = 1176) (hf : ∀ i : V, num (fun X => C.F X ∧ i ∈ X) = 1953) :
    area (C.both Sᶜ Tᶜ) ≤ area (C.simple Sᶜ Tᶜ) + 2*1176 +
      (if S.card ≤ 19 then 1953*296 else 0) := by
  have a : area (C.both Sᶜ Tᶜ) ≤ area (C.simple Sᶜ Tᶜ) +
      area (fun X Y : Finset V => C.D Xᶜ ∧ Y = univ) +
      area (fun X Y : Finset V => X = univ ∧ C.D Yᶜ) +
      area (fun X Y : Finset V => lossLeft S Xᶜ ∧ C.lossRight T Y) := by
    unfold area num
    simp only [← sum_add_distrib]
    exact sum_le_sum fun X _ => sum_le_sum fun Y _ => loss_bit (C.loss_cases gs gt t)
  rw [rectangle (fun X => C.D Xᶜ) (fun Y : Finset V => Y = univ),
      rectangle (fun X : Finset V => X = univ) (fun Y => C.D Yᶜ),
      rectangle (fun X => lossLeft S Xᶜ) (C.lossRight T),
      mass C.D, mass (lossLeft S), hd] at a
  have one : num (fun X : Finset V => X = univ) = 1 := by
    rw [num_eq]
    simp
    exact card_eq_one.mpr ⟨univ, by ext; simp⟩
  rw [one] at a
  have left := loss_left_count C.n S
  have right := C.loss_right_count T hf
  have nn : 0 ≤ num (C.lossRight T) := by rw [num_eq]; exact Int.natCast_nonneg _
  have cap := mul_le_mul left right nn (by split <;> norm_num)
  by_cases s : S.card ≤ 19
  · rw [if_pos s] at cap ⊢
    omega
  · rw [if_neg s] at cap ⊢
    omega

end Retain.Twins.Core

namespace Retain.Twins.Core

open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (C : Core V)

noncomputable def oppGamma (S : Finset V) :=
  excess (fun X => (X ∩ Sᶜ).Nonempty) C.G

def oppFresh (S X : Finset V) : Prop := C.D (X ∩ S) ∧ X ≠ univ ∧ ¬ C.F X

def oppExtra (Y : Finset V) : Prop := C.D Y ∧ ¬ C.M Y

lemma oppGamma_nonneg (S : Finset V) : 0 ≤ C.oppGamma S :=
  excess_nonneg (fun _ _ h u => u.mono (inter_subset_inter h (Subset.refl _))) C.grows

/-- Keep any specified first-coordinate settings in the opposite-section sum. -/
lemma opp_filter (S T : Finset V) (P : Finset V → Prop) (a : ℤ)
    (h : ∀ X, P X → a ≤ excess (C.inside S T X) (C.H Xᶜ)) :
    num P * a ≤ C.cost S T := by
  refine le_trans ?_ (C.opposite S T)
  unfold num
  rw [Finset.sum_mul]
  refine sum_le_sum fun X _ => ?_
  by_cases d : P X
  · simpa only [bit, if_pos d, one_mul] using h X d
  · have hn : 0 ≤ excess (C.inside S T X) (C.H Xᶜ) := by
      apply excess_nonneg
      · intro U W s p
        exact C.H_grow (Subset.refl _) (inter_subset_inter s (Subset.refl _)) p
      · intro U W s p
        exact C.H_grow (Subset.refl _) s p
    simpa only [bit, if_neg d, zero_mul] using hn

lemma opp_inside {S X : Finset V} (T : Finset V) (d : C.D (X ∩ S)) :
    C.inside S T X = (fun Y => (Y ∩ T).Nonempty) := by
  funext Y
  apply propext
  constructor
  · intro h
    have o := C.O_of_small (C.df d) (Subset.refl _) h
    rcases o with ⟨_,s | nd⟩ | ⟨g,_⟩
    · exact s
    · exact False.elim (nd d)
    · exact card_pos.mp (lt_of_lt_of_le (by decide : 0 < 6) (C.g_size g))
  · intro h
    exact Or.inl (Or.inl ⟨C.fg (C.df d),Or.inl h⟩)

lemma opp_ordinary {X : Finset V} (g : C.G X) (x : X ≠ univ) (Y : Finset V) :
    C.O Xᶜ Y ↔ C.G Y := by
  have u : Xᶜ.Nonempty :=
    nonempty_iff_ne_empty.mpr (fun e => x ((Finset.compl_eq_empty_iff X).mp e))
  constructor
  · rintro (h|h)
    · exact False.elim ((C.dual X).mp h.1 g)
    · exact h.1
  · exact fun h => Or.inr ⟨h,Or.inl u⟩

lemma opp_plain {X : Finset V} (g : C.G X) (x : X ≠ univ) (f : ¬ C.F X) :
    C.H Xᶜ = C.G := by
  have m : ¬ C.M X := fun h => f (C.M_to_F h)
  funext Y
  simp only [H,C.opp_ordinary g x Y,extra,compl_compl,m,f,false_and,or_false]

lemma opp_first_filtered (S T : Finset V) :
    num (C.oppFresh S) * C.oppGamma Tᶜ ≤ C.cost S T := by
  apply C.opp_filter
  rintro X ⟨d,x,f⟩
  have g : C.G X := C.grows inter_subset_left (C.fg (C.df d))
  rw [C.opp_inside T d,C.opp_plain g x f]
  simp only [oppGamma,compl_compl,le_refl]

/-- An additional disjoint occurrence is encoded by a minimal win and one point of T. -/
lemma opp_error (T : Finset V) (Q : Finset V → Prop) (hq : Monotone Q)
    (incl : ∀ X, C.G X → Q X) (extraQ : ∀ X, Q X → C.G X ∨ C.M Xᶜ) :
    excess (fun X => (X ∩ T).Nonempty) C.G - num C.M * (T.card : ℤ) ≤
      excess (fun X => (X ∩ T).Nonempty) Q := by
  let P := fun X : Finset V => (X ∩ T).Nonempty
  let D := fun (R : Finset V → Prop) (X : Finset V) => ∃ U ⊆ X, P U ∧ R (X \ U)
  let M := (univ : Finset (Finset V)).filter C.M
  let E := (M ×ˢ T).image fun p => insert p.2 (p.1)ᶜ
  have cover : univ.filter (D Q) ⊆ univ.filter (D C.G) ∪ E := by
    intro X hx
    obtain ⟨hx,U,u,⟨v,hv⟩,q⟩ := mem_filter.mp hx
    obtain ⟨vu,vt⟩ := mem_inter.mp hv
    have vx := u vu
    have y : Q (X \ {v}) := hq (sdiff_subset_sdiff (Subset.refl _) (singleton_subset_iff.mpr vu)) q
    rcases extraQ _ y with g|m
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,{v},singleton_subset_iff.mpr vx,
        ⟨v,mem_inter.mpr ⟨mem_singleton_self v,vt⟩⟩,g⟩)
    · apply mem_union_right
      refine mem_image.mpr ⟨((X \ {v})ᶜ,v),
        mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,m⟩,vt⟩,?_⟩
      change insert v ((X \ {v})ᶜ)ᶜ = X
      rw [compl_compl,sdiff_singleton_eq_erase,insert_erase vx]
  have bound : E.card ≤ M.card * T.card := by
    rw [← card_product]
    exact card_image_le
  have disj : num (D Q) ≤ num (D C.G) + num C.M * (T.card : ℤ) := by
    have h := (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add (le_refl _) bound))
    rw [num_eq,num_eq,num_eq]
    exact_mod_cast h
  have refl : num (fun X => P X ∧ C.G Xᶜ) ≤ num (fun X => P X ∧ Q Xᶜ) := by
    rw [num_eq,num_eq]
    apply Int.ofNat_le.mpr
    apply card_le_card
    intro X hx
    obtain ⟨x,p,g⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨x,p,incl _ g⟩
  change num (fun X => P X ∧ C.G Xᶜ) - num (D C.G) - num C.M * (T.card : ℤ) ≤
    num (fun X => P X ∧ Q Xᶜ) - num (D Q)
  omega

lemma opp_second_filtered (S T : Finset V) (s : 8 < S.card) :
    num (fun X => C.oppExtra (X ∩ S)) *
      (C.oppGamma Tᶜ - num C.M * (T.card : ℤ)) ≤ C.cost S T := by
  apply C.opp_filter
  rintro X ⟨d,m⟩
  have g : C.G X := C.grows inter_subset_left (C.fg (C.df d))
  have x : X ≠ univ := by
    intro hx
    have sz := C.f_size (C.df d)
    rw [hx,univ_inter] at sz
    omega
  have nm : ¬ C.M X := by
    intro h
    apply m
    rw [C.M_eq h inter_subset_left (C.fg (C.df d))]
    exact h
  rw [C.opp_inside T d,oppGamma,compl_compl]
  apply C.opp_error
  · intro U W a p
    exact C.H_grow (Subset.refl _) a p
  · intro Y gy
    exact Or.inl ((C.opp_ordinary g x Y).mpr gy)
  · intro Y hy
    rcases hy with o|e
    · exact Or.inl ((C.opp_ordinary g x Y).mp o)
    · rcases e with ⟨mx,_⟩ | ⟨_,my⟩
      · exact False.elim (nm (by simpa only [compl_compl] using mx))
      · exact Or.inr my

/-- Every excluded mask in F contains a minimal win of S, which accounts
for at most 37 masks. The other exclusion is the full mask. -/
lemma opp_fresh_lower (S : Finset V)
    (hf : ∀ m, C.M m → num (fun X => C.F X ∧ m ⊆ X) ≤ 37) :
    num (fun X => C.D (X ∩ S)) - 37 * num (fun m => C.M m ∧ m ⊆ S) - 1 ≤
      num (C.oppFresh S) := by
  let L := univ.filter fun X => C.D (X ∩ S)
  let K := univ.filter (C.oppFresh S)
  let I := univ.filter fun m => C.M m ∧ m ⊆ S
  let Z := fun m : Finset V => univ.filter fun X => C.F X ∧ m ⊆ X
  have cover : L ⊆ (K ∪ {univ}) ∪ I.biUnion Z := by
    intro X hx
    obtain ⟨u,d⟩ := mem_filter.mp hx
    by_cases x : X = univ
    · exact mem_union_left _ (mem_union_right _ (mem_singleton.mpr x))
    by_cases f : C.F X
    · obtain ⟨A,a,m⟩ := C.minimal_inside (C.fg (C.df d))
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨A,mem_filter.mpr ⟨mem_univ _,m,a.trans inter_subset_right⟩,
          mem_filter.mpr ⟨u,f,a.trans inter_subset_left⟩⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨u,d,x,f⟩))
  have bound : (I.biUnion Z).card ≤ I.card * 37 := by
    apply card_biUnion_le_card_mul
    intro m hm
    have b := hf m (mem_filter.mp hm).2.1
    rw [num_eq] at b
    exact_mod_cast b
  have h : L.card ≤ K.card + 1 + I.card * 37 := by
    have h1 : (K ∪ {univ}).card ≤ K.card + 1 := by
      simpa only [card_singleton] using card_union_le K ({univ} : Finset (Finset V))
    exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add h1 bound))
  rw [num_eq,num_eq,num_eq]
  change (L.card : ℤ) - 37 * (I.card : ℤ) - 1 ≤ (K.card : ℤ)
  omega

lemma opp_first (S T : Finset V)
    (hf : ∀ m, C.M m → num (fun X => C.F X ∧ m ⊆ X) ≤ 37) :
    (num (fun X => C.D (X ∩ S)) - 37 * num (fun m => C.M m ∧ m ⊆ S) - 1) *
      C.oppGamma Tᶜ ≤ C.cost S T :=
  (mul_le_mul_of_nonneg_right (C.opp_fresh_lower S hf) (C.oppGamma_nonneg Tᶜ)).trans
    (C.opp_first_filtered S T)

lemma opp_second (S T : Finset V) (s : 8 < S.card) (hm : num C.M = 147) :
    num (fun X => C.oppExtra (X ∩ S)) *
      (C.oppGamma Tᶜ - 147 * (T.card : ℤ)) ≤ C.cost S T := by
  have h := C.opp_second_filtered S T s
  rw [hm] at h
  exact h

end Retain.Twins.Core

namespace Retain.Twins.Core

open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (C : Core V)

/-- Inputs from the scalar table and the extension counts.
The large-setting count 336 comes from 84·4. -/
structure OppData (K : Core V) : Prop where
  massM : num K.M = 147
  extensions : ∀ m, K.M m → num (fun X => K.F X ∧ m ⊆ X) ≤ 37
  small : ∀ S, K.G S → S.card ≤ 16 →
    1721 ≤ num (fun X => K.D (X ∩ S)) - 37 * num (fun m => K.M m ∧ m ⊆ S) - 1
  win : ∀ S, K.G S → S.card ≤ 19 → 2160 ≤ K.oppGamma S
  large : ∀ S, K.G S → 17 ≤ S.card → S.card ≤ 19 →
    336 ≤ num (fun X => K.oppExtra (X ∩ S)) ∧ 20736 ≤ K.oppGamma S
  lose : ∀ S, ¬ K.G S → 13 ≤ S.card → 33054 ≤ K.oppGamma S

lemma opp_small (h : C.OppData) {S T : Finset V} (g : C.G S)
    (s : S.card ≤ 16) (ht : 2160 ≤ C.oppGamma Tᶜ) :
    3154914 < C.cost S T := by
  have l := h.small S g s
  have a := mul_le_mul l ht (by norm_num) (by omega)
  exact lt_of_lt_of_le (by norm_num : (3154914 : ℤ) < 1721 * 2160)
    (a.trans (C.opp_first S T h.extensions))

lemma opp_large (h : C.OppData) {S T : Finset V} (g : C.G S) (v : C.G Tᶜ)
    (l : 17 ≤ S.card) (s : S.card ≤ 19) (u : 17 ≤ Tᶜ.card) (t : Tᶜ.card ≤ 19) :
    3154914 < C.cost S T := by
  have m := (h.large S g l s).1
  have e := (h.large Tᶜ v u t).2
  have t4 : T.card ≤ 4 := by
    rw [Finset.card_compl,C.n] at u
    omega
  have b : 20148 ≤ C.oppGamma Tᶜ - 147 * (T.card : ℤ) := by omega
  have z := mul_le_mul m b (by norm_num) (by omega)
  exact lt_of_lt_of_le (by norm_num : (3154914 : ℤ) < 336 * 20148)
    (z.trans (C.opp_second S T (by omega) h.massM))

lemma opp_both_losing (h : C.OppData) {S T : Finset V} (w : C.H S T)
    (s : ¬ C.G S) (t : ¬ C.G T) :
    3154914 < C.cost Sᶜ Tᶜ := by
  have e : C.extra S T := Or.resolve_left w (fun o =>
    Or.elim o (fun a => s a.1) (fun a => t a.1))
  have f : C.F Sᶜ := by
    rcases e with ⟨m,_⟩ | ⟨f,_⟩
    · exact C.M_to_F m
    · exact f
  have fs := C.f_size f
  have gt := h.lose T t (C.extra_size e).2
  apply C.opp_small h (C.fg f) (by omega)
  rw [compl_compl]
  omega

lemma opp_two_winning (h : C.OppData) {S T : Finset V} (g : C.G S) (v : C.G Tᶜ)
    (s : S.card ≤ 19) (t : Tᶜ.card ≤ 19) :
    3154914 < C.cost S T ∨ 3154914 < C.cost Sᶜ Tᶜ := by
  by_cases a : S.card ≤ 16
  · exact Or.inl (C.opp_small h g a (h.win Tᶜ v t))
  by_cases b : Tᶜ.card ≤ 16
  · right
    rw [C.cost_swap]
    apply C.opp_small h v b
    rw [compl_compl]
    exact h.win S g s
  exact Or.inl (C.opp_large h g v (by omega) s (by omega) t)

lemma opp_oriented (h : C.OppData)
    (tiny : ∀ S T : Finset V, C.G S → C.G Tᶜ → T.card ≤ 1 → 3154914 < C.cost Sᶜ Tᶜ)
    {S T : Finset V} (g : C.G S) (v : C.G Tᶜ) :
    3154914 < C.cost S T ∨ 3154914 < C.cost Sᶜ Tᶜ := by
  by_cases s : S.card ≤ 19
  · by_cases t : Tᶜ.card ≤ 19
    · exact C.opp_two_winning h g v s t
    · right
      apply tiny S T g v
      rw [Finset.card_compl,C.n] at t
      omega
  · left
    have b := tiny Tᶜ Sᶜ v (by simpa only [compl_compl] using g)
      (by rw [Finset.card_compl,C.n]; omega)
    rw [compl_compl,compl_compl,C.cost_swap] at b
    exact b

/-- Reduction of all complementary winning partitions to the last case. -/
lemma opp_cover (h : C.OppData)
    (tiny : ∀ S T : Finset V, C.G S → C.G Tᶜ → T.card ≤ 1 → 3154914 < C.cost Sᶜ Tᶜ) :
    ∀ S T : Finset V, C.H S T → C.H Sᶜ Tᶜ →
      3154914 < C.cost S T ∨ 3154914 < C.cost Sᶜ Tᶜ := by
  intro S T w v
  by_cases l : C.G S
  · by_cases r : C.G Tᶜ
    · exact C.opp_oriented h tiny l r
    · have e := C.opp_both_losing h v (fun g => (C.dual S).mp g l) r
      rw [compl_compl,compl_compl] at e
      exact Or.inl e
  · by_cases r : C.G T
    · have a := C.opp_oriented h tiny r ((C.dual S).mpr l)
      rw [C.cost_swap T S,C.cost_swap Tᶜ Sᶜ] at a
      exact a
    · exact Or.inr (C.opp_both_losing h w l r)

end Retain.Twins.Core

namespace Retain.Twins.Core

open Finset Retain.Pure
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (C : Core V)

lemma opp_bits {a b c d e : Prop} (h : a → b ∨ c ∨ d) (k : e → c ∧ d) :
    bit a + bit e ≤ bit b + bit c + bit d := by
  unfold bit
  split_ifs <;> first | omega | tauto

lemma opp_plenty (hm : num C.M = 147) (hf : num C.F = 5439) :
    1099511627776 ≤ (total C.family univ 2 : ℤ) + 1577457 := by
  have a : area (fun X Y => C.G X ∧ C.G Y) + area (fun X Y => C.M X ∧ C.M Y) ≤
      area (fun X Y : Finset V => Pack C.family (X.disjSum Y) 2) +
      area (fun X Y => C.M X ∧ C.F Y) + area (fun X Y => C.F X ∧ C.M Y) := by
    unfold area num
    simp only [← sum_add_distrib]
    refine sum_le_sum fun X _ => sum_le_sum fun Y _ => ?_
    apply opp_bits
    · rintro ⟨x,y⟩
      by_cases h : Pack C.family (X.disjSum Y) 2
      · exact Or.inl h
      have bad : C.H Xᶜ Yᶜ := by
        by_contra nh
        apply h
        rw [C.two,toLeft_disjSum,toRight_disjSum]
        exact (C.packed_iff X Y).mpr nh
      have e : C.extra Xᶜ Yᶜ := Or.resolve_left bad (fun o =>
        Or.elim o (fun u => (C.dual X).mp u.1 x) (fun u => (C.dual Y).mp u.1 y))
      right
      simpa only [extra,compl_compl] using e
    · rintro ⟨x,y⟩
      exact ⟨⟨x,C.M_to_F y⟩,⟨C.M_to_F x,y⟩⟩
  rw [rectangle C.G C.G, rectangle C.M C.M, rectangle C.M C.F, rectangle C.F C.M,
    hm,hf,C.half,← pair_eq (fun X => Pack C.family X 2)] at a
  unfold total cnt
  omega

lemma opp_no_partition (h : C.OppData) (hf : num C.F = 5439)
    (tiny : ∀ S T : Finset V, C.G S → C.G Tᶜ → T.card ≤ 1 → 3154914 < C.cost Sᶜ Tᶜ) :
    ¬ ∃ B : Fin 2 → Finset (V ⊕ V), (Pairwise fun i j => Disjoint (B i) (B j)) ∧
      (∀ i, B i ⊆ univ) ∧ (∀ v ∈ (univ : Finset (V ⊕ V)), ∃ i, v ∈ B i) ∧
      (∀ i, Pack C.family (B i) 1) ∧
      let A := (univ : Finset (V ⊕ V)).powerset.filter fun X => Pack C.family X 2
      let Z := A \ univ.biUnion (avoidsOne C.family B univ)
      let J := A \ univ.biUnion (fun i : Fin 2 => good C.family B univ (univ.erase i))
      2^2 * (2*(good C.family B univ univ).card +
        (∑ i, (blank C.family B univ univ i).card) + Z.card + J.card) ≤
        2 * 2^(univ : Finset (V ⊕ V)).card := by
  rintro ⟨B,sep,sub,cover,win,budget⟩
  have small (i : Fin 2) : C.cost (B i).toLeft (B i).toRight ≤ 3154914 := by
    have g := matching_retention_single_gap C.family univ C.family_ne (by decide)
      C.rank C.strong B sep sub cover win budget i
    rw [C.gap_eq,card_univ,Fintype.card_sum,C.n] at g
    have d := C.opp_plenty h.massM hf
    norm_num at g
    omega
  have b : B 1 = (B 0)ᶜ := by
    ext v
    rw [mem_compl]
    constructor
    · exact fun h1 h0 => disjoint_left.mp (sep (by decide : (0 : Fin 2) ≠ 1)) h0 h1
    · intro h0
      obtain ⟨i,hi⟩ := cover v (mem_univ v)
      fin_cases i
      · exact False.elim (h0 hi)
      · exact hi
  have v := (C.one _).mp (win 1)
  have z := small 1
  rw [b,compl_left,compl_right] at v z
  rcases C.opp_cover h tiny _ _ ((C.one _).mp (win 0)) v with lo | hi
  · exact (small 0).not_gt lo
  · exact z.not_gt hi

end Retain.Twins.Core

namespace Retain.Twins
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def restricted (P : Finset V → Prop) (S : Finset V) :=
  num (fun X => P X ∧ X ⊆ S)

lemma cylinder (P : Finset V → Prop) (S : Finset V) :
    num (fun X => P (X ∩ S)) = restricted P S * (2 : ℤ) ^ Sᶜ.card := by
  unfold restricted
  rw [num_eq,num_eq]
  suffices h : (univ.filter (fun X => P (X ∩ S))).card =
      ((univ.filter fun X => P X ∧ X ⊆ S) ×ˢ Sᶜ.powerset).card by
    rw [h, card_product,card_powerset,Nat.cast_mul,Nat.cast_pow]
    norm_num only

  apply card_bij (fun X _ => (X ∩ S, X \ S))
  · intro X hx
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2, inter_subset_right⟩,
      mem_powerset.mpr fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2⟩
  · intro X _ Y _ h
    obtain ⟨a,b⟩ := Prod.mk.inj h
    ext i
    have a' := Finset.ext_iff.mp a i
    have b' := Finset.ext_iff.mp b i
    simp only [mem_inter,mem_sdiff] at a' b'
    tauto
  · rintro ⟨X,Y⟩ h
    obtain ⟨a,b⟩ := mem_product.mp h
    obtain ⟨_,p,s⟩ := mem_filter.mp a
    have y := mem_powerset.mp b
    change Y ⊆ Sᶜ at y
    have e : (X ∪ Y) ∩ S = X := by
      ext i
      simp only [mem_inter,mem_union]
      have h : i ∈ Y → i ∉ S := fun m => mem_compl.mp (y m)
      exact ⟨fun t => t.1.resolve_right (fun k => h k t.2),fun t => ⟨.inl t,s t⟩⟩
    have d : (X ∪ Y) \ S = Y := by
      ext i
      simp only [mem_union,mem_sdiff]
      exact ⟨fun t => t.1.resolve_left (fun k => t.2 (s k)),
        fun t => ⟨.inr t,mem_compl.mp (y t)⟩⟩
    exact ⟨X ∪ Y,mem_filter.mpr ⟨mem_univ _,e.symm ▸ p⟩, Prod.ext e d⟩

lemma omit_one (P : Finset V → Prop) (i : V) :
    restricted P ({i}ᶜ) + num (fun X => P X ∧ i ∈ X) = num P := by
  unfold restricted num
  rw [← sum_add_distrib]
  refine sum_congr rfl fun X _ => ?_
  have e : X ⊆ {i}ᶜ ↔ i ∉ X := by simp [subset_iff]
  by_cases h : i ∈ X <;> simp only [e,bit,h] <;> simp

lemma no_point (P : Finset V → Prop) : restricted P (∅ᶜ) = num P := by
  simp [restricted]

end Retain.Twins
namespace Retain.Twins.Core
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (C : Core V)

lemma frozen_min (U : Finset V) : num C.M ≤ num (C.frozen U) := by
  apply num_le
  intro X h
  refine ⟨C.md h,?_⟩
  rintro ⟨A,a,⟨i,hi⟩,g⟩
  have e := C.M_eq h sdiff_subset g
  have m : i ∈ X \ A := e.symm ▸ a (mem_inter.mp hi).1
  exact (mem_sdiff.mp m).2 (mem_inter.mp hi).1

lemma frozen_almost (U : Finset V) (hu : U.card ≤ 1)
    (sizeD : ∀ X, C.D X → X.card ≤ 7) :
    num C.D ≤ num (C.frozen U) + num C.M := by
  let L := fun X => C.D X ∧ C.rem U X
  have a : num C.D = num (C.frozen U) + num L := by
    unfold num
    rw [← sum_add_distrib]
    refine sum_congr rfl fun X _ => ?_
    by_cases h : C.rem U X <;> simp [L,frozen,bit,h]
  rw [a]
  gcongr
  have k (X : Finset V) (hx : L X) :
      C.M (X \ U) ∧ X = (X \ U) ∪ U := by
    obtain ⟨d,Y,y,⟨i,m⟩,g⟩ := hx
    obtain ⟨u,v⟩ := mem_inter.mp m
    have uy : U ⊆ Y := fun j h => (card_le_one_iff.mp hu v h) ▸ u
    have a : C.G (X \ U) := C.grows (fun _ h => mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun m => (mem_sdiff.mp h).2 (uy m)⟩) g
    refine ⟨(C.m_iff _).mpr ⟨a,?_⟩,(sdiff_union_of_subset (uy.trans y)).symm⟩
    intro Z z gz
    have t : X \ U ⊂ X := Finset.ssubset_iff_subset_ne.mpr
      ⟨sdiff_subset,fun e => (mem_sdiff.mp (e.symm ▸ y u : i ∈ X \ U)).2 v⟩
    have r := sizeD X d
    have b := C.g_size gz
    have c := card_lt_card z
    have f := card_lt_card t
    omega
  rw [num_eq,num_eq]
  apply Int.ofNat_le.mpr
  apply card_le_card_of_injOn (fun X => X \ U)
  · exact fun X h => mem_filter.mpr ⟨mem_univ _,(k X (mem_filter.mp h).2).1⟩
  · intro X x Y y eq
    change X \ U = Y \ U at eq
    exact (k X (mem_filter.mp x).2).2.trans ((congrArg (fun a => a ∪ U) eq).trans
      (k Y (mem_filter.mp y).2).2.symm)


lemma tip_count (I : Finset V) :
    restricted C.tip I + restricted C.D I = restricted C.F I := by
  unfold restricted num
  rw [← sum_add_distrib]
  refine sum_congr rfl fun X _ => ?_
  by_cases h : C.D X
  · simp [tip,h,C.df h,bit]
  · simp [tip,h,bit]

lemma single_counts (T : Finset V) (t : T.card ≤ 1)
    (hd : num C.D = 1176) (hf : num C.F = 5439)
    (dd : ∀ i : V, num (fun X => C.D X ∧ i ∈ X) = 385)
    (ff : ∀ i : V, num (fun X => C.F X ∧ i ∈ X) = 1953) :
    (num (C.onD T) = 1176 ∧ num (C.onTip T) = 4263) ∨
    (num (C.onD T) = 1582 ∧ num (C.onTip T) = 2695) := by
  have v := C.tip_count Tᶜ
  have z : num (C.onD T) = restricted C.D Tᶜ * (2 : ℤ)^T.card := by
    have c := cylinder C.D Tᶜ
    rw [compl_compl] at c
    exact c
  rw [z]
  change (_ ∧ restricted C.tip Tᶜ = 4263) ∨ (_ ∧ restricted C.tip Tᶜ = 2695)
  by_cases h : T.card = 0
  · have e := card_eq_zero.mp h
    subst T
    simp only [no_point,hd,hf,card_empty,pow_zero,mul_one] at v ⊢
    left
    exact ⟨trivial,by omega⟩
  obtain ⟨i,e⟩ := card_eq_one.mp (show T.card = 1 by omega)
  subst T
  have a := omit_one C.D i
  have b := omit_one C.F i
  rw [dd,hd] at a
  rw [ff,hf] at b
  rw [card_singleton,pow_one]
  omega

lemma last_case (S T : Finset V) (gs : C.G S) (gt : C.G Tᶜ) (t : T.card ≤ 1)
    (hm : num C.M = 147) (hd : num C.D = 1176) (hf : num C.F = 5439)
    (dd : ∀ i : V, num (fun X => C.D X ∧ i ∈ X) = 385)
    (ff : ∀ i : V, num (fun X => C.F X ∧ i ∈ X) = 1953)
    (sizeD : ∀ X, C.D X → X.card ≤ 7)
    (hg : S.card ≤ 19 → 2160 ≤ C.oppGamma S) :
    3154914 < C.cost Sᶜ Tᶜ := by
  have a := C.pay Sᶜ T t
  change num (C.onD T) * C.oppGamma S + _ - _ ≤ _ at a
  have e := C.extra_loss S T gs gt t hd ff
  have r : area (C.reflectQ Sᶜ Tᶜ) ≤
      area (fun X Y => C.inside Sᶜ Tᶜ X Y ∧ C.H Xᶜ Yᶜ) := by
    unfold area
    refine sum_le_sum fun X _ => num_le fun Y h => ?_
    exact ⟨Or.inl (Or.inr h.1),h.2⟩
  have y := C.single_counts T t hd hf dd ff
  unfold cost
  rw [hd,hm] at a
  by_cases hs : S.card ≤ 19
  · rw [if_pos hs] at e
    have b := hg hs
    have c := C.frozen_min Sᶜ
    rcases y with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v] at a <;> omega
  · rw [if_neg hs] at e
    have b := C.oppGamma_nonneg S
    have c := C.frozen_almost Sᶜ (by rw [card_compl,C.n]; omega) sizeD
    rcases y with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v] at a <;> omega

end Retain.Twins.Core

open Finset Retain Retain.Pure Retain.Twins in
/-- Take two copies of a 21-point self-dual game. Assume the minimal, deleted and extended wins satisfy the core and section hypotheses, including the point counts. For the saturated rank-two family obtained by allowing gifts from the opposite copy and the extra reflected pairs, every winning partition violates the proposed block budget. -/
theorem matching_retention_twin_obstruction {V : Type} [Fintype V] [DecidableEq V]
    (C : Core V) (h : C.OppData) (hd : num C.D = 1176) (hf : num C.F = 5439)
    (dd : ∀ i : V, num (fun X => C.D X ∧ i ∈ X) = 385)
    (ff : ∀ i : V, num (fun X => C.F X ∧ i ∈ X) = 1953)
    (sizeD : ∀ X, C.D X → X.card ≤ 7) :
    ¬ ∃ B : Fin 2 → Finset (V ⊕ V), (Pairwise fun i j => Disjoint (B i) (B j)) ∧
      (∀ i, B i ⊆ univ) ∧ (∀ v ∈ (univ : Finset (V ⊕ V)), ∃ i, v ∈ B i) ∧
      (∀ i, Pack C.family (B i) 1) ∧
      let A := (univ : Finset (V ⊕ V)).powerset.filter fun X => Pack C.family X 2
      let Z := A \ univ.biUnion (avoidsOne C.family B univ)
      let J := A \ univ.biUnion (fun i : Fin 2 => good C.family B univ (univ.erase i))
      2^2 * (2*(good C.family B univ univ).card +
        (∑ i, (blank C.family B univ univ i).card) + Z.card + J.card) ≤
        2 * 2^(univ : Finset (V ⊕ V)).card := by
  apply C.opp_no_partition h hf
  exact fun S T g v t => C.last_case S T g v t h.massM hd hf dd ff sizeD (h.win S g)
