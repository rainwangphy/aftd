import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiPruningColumn
import AFTD.Kb.Tcs.BonsaiPruningColumnSpec
import AFTD.Kb.Tcs.BonsaiTerminalProduct
import AFTD.Kb.Tcs.BonsaiHookExcessBound
import AFTD.Kb.Tcs.BonsaiFringeCount
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiHookTwoSizes
import AFTD.Kb.Tcs.BonsaiDescendants
import AFTD.Kb.GameTheoryEconomics.Strict
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_terminal_projection_identity

Topic: combinatorics   Node: 83bdfeebf375

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Corollary 7.7. General endpoint identity suggested by experiments 66051, 66062 and 66064.

Suppose k<n and strict depth plus descendant leaf count is at most L+e at each vertex with at least n−k descendants, where L counts all leaves. For 2q+e≤k and t^(q+1)=0 in a commutative ring, sum the pruning columns at −1 multiplied by (−t)^j over 0≤j≤q with j+L+e≤n. This equals the sum over those large vertices attaining the bound of their terminal products, signed by strict depth and multiplied by t to the number of vertices neither ancestors nor descendants.
-/

namespace BonsaiProjection
open Finset Polynomial
open scoped Classical
noncomputable section
variable {n k j e : ℕ} {A : Fin n → Fin n → Prop}
private abbrev D (A : Fin n → Fin n → Prop) := bonsai_descendants A
private abbrev leaves (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) :=
  U.filter fun x => (D A x).card = 1
private def hull (A : Fin n → Fin n → Prop) (S : Finset (Fin n)) :=
  univ.filter fun y => ∃ z ∈ S, A y z
private def tips (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) :=
  U.filter fun y => ∀ z ∈ U, A y z → y = z
private def strict (A : Fin n → Fin n → Prop) (x : Fin n) :=
  (D (fun y z => A z y) x).erase x

private theorem self (hA : is_bonsai_ancestor_order A) (x : Fin n) :
    x ∈ D A x := (bonsai_descendants_mem _ _ _).mpr (hA.1 _)

private theorem has_tip (hA : is_bonsai_ancestor_order A)
    {U : Finset (Fin n)} {x : Fin n} (hx : x ∈ U) :
    ∃ y ∈ tips A U, A x y := by
  obtain ⟨y,hy,hh⟩ := exists_min_image (U ∩ D A x) (fun z => (D A z).card)
    ⟨x,mem_inter.mpr ⟨hx,self hA _⟩⟩
  obtain ⟨hu,hd⟩ := mem_inter.mp hy
  refine ⟨y,mem_filter.mpr ⟨hu,?_⟩,(bonsai_descendants_mem _ _ _).mp hd⟩
  intro z hz hyz
  apply bonsai_descendants_injective hA
  symm
  exact eq_of_subset_of_card_le (bonsai_descendants_nested hA hyz)
    (hh z (mem_inter.mpr ⟨hz,bonsai_descendants_nested hA
      ((bonsai_descendants_mem _ _ _).mp hd) ((bonsai_descendants_mem _ _ _).mpr hyz)⟩))

private theorem leaf_below (hA : is_bonsai_ancestor_order A) (x : Fin n) :
    ∃ y ∈ leaves A (D A x), A x y := by
  obtain ⟨y,hy,hxy⟩ := has_tip hA (mem_univ x)
  have one : D A y = {y} := by
    ext z
    rw [mem_singleton]
    constructor
    · intro h
      exact ((mem_filter.mp hy).2 z (mem_univ _) ((bonsai_descendants_mem _ _ _).mp h)).symm
    · rintro rfl; exact self hA _
  exact ⟨y,mem_filter.mpr ⟨(bonsai_descendants_mem _ _ _).mpr hxy,by rw [one,card_singleton]⟩,hxy⟩

private theorem tip_max (hA : is_bonsai_ancestor_order A) {U : Finset (Fin n)}
    {x : Fin n} (hx : tips A U ⊆ D A x) :
    (tips A U).card ≤ (leaves A (D A x)).card := by
  choose f hf h using leaf_below hA
  apply card_le_card_of_injOn f
  · intro y hy
    exact mem_filter.mpr ⟨bonsai_descendants_nested hA ((bonsai_descendants_mem _ _ _).mp
      (hx hy)) (mem_filter.mp (hf y)).1,(mem_filter.mp (hf y)).2⟩
  · intro y hy z hz he
    have hyz := h y
    rw [he] at hyz
    rcases hA.2.2.2.2 y z (f z) hyz (h z) with u|u
    · exact (mem_filter.mp hy).2 _ (mem_filter.mp hz).1 u
    · exact ((mem_filter.mp hz).2 _ (mem_filter.mp hy).1 u).symm

private theorem tip_min (hA : is_bonsai_ancestor_order A) {U : Finset (Fin n)}
    (hu : n - U.card = j) :
    bonsai_fringe_count A 1 ≤ (tips A U).card + j := by
  have incl : leaves A univ ⊆ tips A U ∪ Uᶜ := by
    intro x hx
    by_cases h : x ∈ U
    · refine mem_union.mpr (.inl (mem_filter.mpr ⟨h,?_⟩))
      intro z _ hz
      have he : {x} = D A x := eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (self hA x)) (by rw [card_singleton,(mem_filter.mp hx).2])
      have hmem : z ∈ D A x := (bonsai_descendants_mem _ _ _).mpr hz
      rw [← he,mem_singleton] at hmem
      exact hmem.symm
    · exact mem_union.mpr (.inr (mem_compl.mpr h))
  have c := (card_le_card incl).trans (card_union_le _ _)
  rw [card_compl,Fintype.card_fin,hu] at c
  exact c

private theorem sub_hull (hA : is_bonsai_ancestor_order A) (S : Finset (Fin n)) :
    S ⊆ hull A S := fun x hx => mem_filter.mpr ⟨mem_univ _,x,hx,hA.1 _⟩

private theorem hull_mono {S T : Finset (Fin n)} (h : S ⊆ T) :
    hull A S ⊆ hull A T := by
  intro x hx
  obtain ⟨_,z,hz,hxz⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_univ _,z,h hz,hxz⟩

private theorem tips_sub (hA : is_bonsai_ancestor_order A) (S : Finset (Fin n)) :
    tips A (hull A S) ⊆ S := by
  intro x hx
  obtain ⟨h,g⟩ := mem_filter.mp hx
  obtain ⟨_,z,hz,hxz⟩ := mem_filter.mp h
  rw [g _ (sub_hull hA S hz) hxz]
  exact hz

private theorem hull_eq (hA : is_bonsai_ancestor_order A)
    {S T : Finset (Fin n)} (hl : tips A (hull A S) ⊆ T) (hu : T ⊆ hull A S) :
    hull A T = hull A S := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨_,y,hy,hxy⟩ := mem_filter.mp hx
    obtain ⟨_,z,hz,hyz⟩ := mem_filter.mp (hu hy)
    exact mem_filter.mpr ⟨mem_univ _,z,hz,hA.2.2.1 _ _ _ hxy hyz⟩
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := has_tip hA hx
    exact mem_filter.mpr ⟨mem_univ _,y,hl hy,hxy⟩

private def fiber (A : Fin n → Fin n → Prop) (x : Fin n) (U : Finset (Fin n)) (i : ℕ) :=
  (univ.powersetCard (n-i)).filter fun S => S ⊆ D A x ∧ hull A S = U

variable {R : Type} [CommRing R] {q : ℕ}
private abbrev depth (A : Fin n → Fin n → Prop) (x : Fin n) :=
  (D (fun y z => A z y) x).card - 1
private abbrev L (A : Fin n → Fin n → Prop) (x : Fin n) := leaves A (D A x)
private def chain (A : Fin n → Fin n → Prop) (x y : Fin n) :=
  (D A x).filter fun w => A w y ∧ (L A w).card = 1
private abbrev Choice (A : Fin n → Fin n → Prop) (x : Fin n) :=
  ∀ y : ↥(L A x), ↥(chain A x y)
private def point {x : Fin n} (f : Choice A x) (y : ↥(L A x)) : Fin n := f y
private def marked {x : Fin n} (f : Choice A x) := univ.image (point f)
private def cut {x : Fin n} (f : Choice A x) := hull A (marked f)
private def cost {x : Fin n} (f : Choice A x) := ∑ y, ((D A (point f y)).card - 1)

private theorem leD {x y : Fin n} (h : y ∈ D A x) : A x y :=
  (bonsai_descendants_mem A x y).mp h
private theorem inD {x y : Fin n} (h : A x y) : y ∈ D A x :=
  (bonsai_descendants_mem A x y).mpr h
private theorem lsub (hA : is_bonsai_ancestor_order A)
    {x y : Fin n} (h : A x y) : L A y ⊆ L A x := by
  intro v hv
  obtain ⟨a,b⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨bonsai_descendants_nested hA h a,b⟩
private theorem lst {x w : Fin n} {y : ↥(L A x)} (h : w ∈ chain A x y) :
    L A w = {y.val} := by
  obtain ⟨_,p,c⟩ := mem_filter.mp h
  symm
  exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr
    ⟨inD p,(mem_filter.mp y.property).2⟩)) (by rw [c,card_singleton])
private theorem dsub (hA : is_bonsai_ancestor_order A)
    {x w : Fin n} {y : ↥(L A x)} (h : w ∈ chain A x y) :
    D A w ⊆ chain A x y := by
  intro u hu
  have p := lsub hA (leD hu)
  rw [lst (y:=y) h] at p
  obtain ⟨v,hv,_⟩ := leaf_below hA u
  have eq : v = y.val := mem_singleton.mp (p hv)
  have t : L A u = {y.val} := Subset.antisymm p
    (singleton_subset_iff.mpr (eq ▸ hv))
  exact mem_filter.mpr ⟨bonsai_descendants_nested hA (leD (mem_filter.mp h).1) hu,
    leD (mem_filter.mp (show y.val ∈ L A u by rw [t]; exact mem_singleton_self _)).1,
    by rw [t,card_singleton]⟩

private theorem chain_sum (hA : is_bonsai_ancestor_order A) (x : Fin n)
    (y : ↥(L A x)) (t : R) :
    ∑ i ∈ range (chain A x y).card, t^i =
      ∑ w : ↥(chain A x y), t^((D A w).card-1) := by
  have im (w : Fin n) (h : w ∈ chain A x y) :
      (D A w).card - 1 ∈ range (chain A x y).card := by
    have c := card_le_card (dsub hA (y:=y) h)
    have b := card_pos.mpr (show (D A w).Nonempty from ⟨_,self hA _⟩)
    exact mem_range.mpr (by omega)
  have inj : Set.InjOn (fun w => (D A w).card-1) (chain A x y : Set (Fin n)) := by
    intro v hv w hw e
    have a := card_pos.mpr (show (D A v).Nonempty from ⟨_,self hA _⟩)
    have b := card_pos.mpr (show (D A w).Nonempty from ⟨_,self hA _⟩)
    change (D A v).card - 1 = (D A w).card - 1 at e
    apply bonsai_descendants_injective hA
    rcases hA.2.2.2.2 v w y (mem_filter.mp hv).2.1 (mem_filter.mp hw).2.1 with h|h
    · exact eq_of_subset_of_card_le (bonsai_descendants_nested hA h) (by
        change (D A v).card ≤ (D A w).card; omega) |>.symm
    · exact eq_of_subset_of_card_le (bonsai_descendants_nested hA h) (by
        change (D A w).card ≤ (D A v).card; omega)
  have eq : (chain A x y).image (fun w => (D A w).card-1) = range (chain A x y).card :=
    eq_of_subset_of_card_le (image_subset_iff.mpr im) (by rw [card_range,card_image_of_injOn inj])
  rw [← eq,sum_image inj,univ_eq_attach]
  exact (sum_attach (chain A x y) (fun z => t^((D A z).card-1))).symm

private theorem terminal (hA : is_bonsai_ancestor_order A) (x : Fin n) (t : R) :
    bonsai_terminal_product A x t = ∑ f : Choice A x, t^(cost f) := by
  change (∏ y ∈ L A x, ∑ i ∈ range (chain A x y).card, t^i) = _
  rw [← prod_attach,attach_eq_univ]
  simp_rw [chain_sum hA]
  rw [Fintype.prod_sum]
  refine sum_congr rfl ?_
  intro f _
  exact prod_pow_eq_pow_sum _ _ _

private theorem one_to_one (hA : is_bonsai_ancestor_order A) {x : Fin n}
    {f g : Choice A x} {y z : ↥(L A x)} (h : A (point f y) (point g z)) : y = z := by
  have c := lsub hA h
  have a : L A (point f y) = {y.val} := lst (y:=y) (f y).property
  have b : L A (point g z) = {z.val} := lst (y:=z) (g z).property
  rw [a,b] at c
  exact Subtype.ext (mem_singleton.mp (c (mem_singleton_self _))).symm

private theorem sub_mark {x : Fin n} (f : Choice A x) :
    marked f ⊆ D A x := by
  intro v hv
  obtain ⟨y,_,rfl⟩ := mem_image.mp hv
  exact (mem_filter.mp (f y).property).1

private theorem cut_tip (hA : is_bonsai_ancestor_order A) {x : Fin n} (f : Choice A x) :
    tips A (cut f) = marked f := by
  refine Subset.antisymm (tips_sub hA _) ?_
  intro v hv
  refine mem_filter.mpr ⟨sub_hull hA _ hv,?_⟩
  intro w hw hvw
  obtain ⟨_,u,hu,hwu⟩ := mem_filter.mp hw
  obtain ⟨y,_,rfl⟩ := mem_image.mp hv
  obtain ⟨z,_,rfl⟩ := mem_image.mp hu
  obtain rfl := one_to_one hA (f:=f) (g:=f) (hA.2.2.1 _ _ _ hvw hwu)
  exact hA.2.1 _ _ hvw hwu

private theorem marked_card (hA : is_bonsai_ancestor_order A) {x : Fin n} (f : Choice A x) :
    (marked f).card = (L A x).card := by
  have h : Function.Injective (point f) := by
    intro y z a
    exact one_to_one hA (f:=f) (g:=f) (y:=y) (z:=z) (by rw [a]; exact hA.1 _)
  rw [marked,card_image_of_injective _ h,card_univ,Fintype.card_coe]

private theorem cut_inj (hA : is_bonsai_ancestor_order A) (x : Fin n) :
    Function.Injective (cut (A:=A) (x:=x)) := by
  intro f g he
  have eq := (cut_tip hA f).symm.trans ((congrArg (tips A) he).trans (cut_tip hA g))
  funext y
  have hy : point f y ∈ marked g := eq ▸ (show point f y ∈ marked f from
    mem_image.mpr ⟨y,mem_univ _,rfl⟩)
  obtain ⟨z,_,hz⟩ := mem_image.mp hy
  obtain rfl := one_to_one hA (f:=g) (g:=f) (y:=z) (z:=y) (by rw [hz]; exact hA.1 _)
  exact Subtype.ext hz.symm

private theorem cut_onto (hA : is_bonsai_ancestor_order A)
    {x : Fin n} {S : Finset (Fin n)} (hx : S ⊆ D A x)
    (c : (tips A (hull A S)).card = (L A x).card) : ∃ f : Choice A x, cut f = hull A S := by
  let U := hull A S
  let M := tips A U
  have md : M ⊆ D A x := (tips_sub hA S).trans hx
  choose a ha h using leaf_below hA
  have incl : M.image a ⊆ L A x := by
    intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact lsub hA (leD (md hy)) (ha y)
  have eq_of (v : Fin n) (hv : v ∈ M) (w : Fin n) (hw : w ∈ M)
      (u : Fin n) (p : A v u) (q : A w u) : v = w := by
    rcases hA.2.2.2.2 _ _ _ p q with g|g
    · exact (mem_filter.mp hv).2 _ (mem_filter.mp hw).1 g
    · exact ((mem_filter.mp hw).2 _ (mem_filter.mp hv).1 g).symm
  have inj : Set.InjOn a (M : Set (Fin n)) := by
    intro v hv w hw e
    exact eq_of v hv w hw _ (h v) (e.symm ▸ h w)
  have all : M.image a = L A x := eq_of_subset_of_card_le incl (by
    rw [card_image_of_injOn inj]; exact le_of_eq c.symm)
  have pick (y : ↥(L A x)) : ∃ w ∈ M, a w = y.val := by
    exact mem_image.mp (show y.val ∈ M.image a from
      (show L A x ⊆ M.image a from all.ge) y.property)
  choose b hb he using pick
  have ok (y : ↥(L A x)) : b y ∈ chain A x y := by
    refine mem_filter.mpr ⟨md (hb y),by rw [← he]; exact h _,?_⟩
    have unique : L A (b y) = {y.val} := by
      ext v
      rw [mem_singleton]
      constructor
      · intro hv
        have p := lsub hA (leD (md (hb y))) hv
        let z : ↥(L A x) := ⟨v,p⟩
        have g : A (b z) v := by change A (b z) z.val; rw [← he z]; exact h _
        have eq := eq_of _ (hb z) _ (hb y) v g (leD (mem_filter.mp hv).1)
        exact ((he z).symm.trans (congrArg a eq)).trans (he y)
      · intro hv
        rw [hv,← he]
        exact ha _
    rw [unique,card_singleton]
  let f : Choice A x := fun y => ⟨b y,ok y⟩
  have fm : marked f = M := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro v hv
      obtain ⟨y,_,rfl⟩ := mem_image.mp hv
      exact hb y
    · rw [marked_card hA]; exact le_of_eq c
  refine ⟨f,?_⟩
  unfold cut
  rw [fm]
  exact hull_eq hA (Subset.refl _) (filter_subset _ _)

private theorem outside (hA : is_bonsai_ancestor_order A)
    {x : Fin n} {S : Finset (Fin n)} (hx : S ⊆ D A x) (ne : S.Nonempty) :
    hull A S \ D A x = strict A x := by
  ext y
  rw [mem_sdiff,strict,mem_erase]
  constructor
  · rintro ⟨h,g⟩
    obtain ⟨_,z,hz,p⟩ := mem_filter.mp h
    exact ⟨fun e => g (e.symm ▸ self hA _),inD ((hA.2.2.2.2 x y z (leD (hx hz)) p).resolve_left
      (fun t => g (inD t)))⟩
  · rintro ⟨h,g⟩
    obtain ⟨z,hz⟩ := ne
    have p : A y x := leD (A:=fun a b => A b a) g
    exact ⟨mem_filter.mpr ⟨mem_univ _,z,hz,hA.2.2.1 _ _ _ p (leD (hx hz))⟩,
      fun t => h (hA.2.1 _ _ p (leD t))⟩

private theorem outside_card (hA : is_bonsai_ancestor_order A)
    {x : Fin n} {S : Finset (Fin n)} (hx : S ⊆ D A x) (ne : S.Nonempty) :
    (hull A S ∩ D A x).card + depth A x = (hull A S).card := by
  have u := card_sdiff_add_card_eq_card (show hull A S ∩ D A x ⊆ hull A S from inter_subset_left)
  have m : hull A S \ (hull A S ∩ D A x) = hull A S \ D A x := by ext; simp
  rw [m,outside hA hx ne,strict,card_erase_of_mem
    (show x ∈ D (fun u v => A v u) x from inD (A:=fun u v => A v u) (hA.1 x)),add_comm] at u
  exact u

private theorem nonempty (hA : is_bonsai_ancestor_order A) {x : Fin n} (f : Choice A x) :
    (marked f).Nonempty := by
  obtain ⟨y,hy,_⟩ := leaf_below hA x
  exact ⟨_,mem_image.mpr ⟨⟨y,hy⟩,mem_univ _,rfl⟩⟩

private theorem cut_inside (hA : is_bonsai_ancestor_order A) {x : Fin n} (f : Choice A x) :
    (D A x \ cut f).card = cost f := by
  let s (y : ↥(L A x)) := (D A (point f y)).erase (point f y)
  have apart (y z : ↥(L A x)) (w : Fin n) (h : A (point f y) w) (g : A (point f z) w) :
      y = z := by
    rcases hA.2.2.2.2 _ _ _ h g with a|a
    · exact one_to_one hA a
    · exact (one_to_one hA a).symm
  have hd : (↑(univ : Finset ↥(L A x)) : Set ↥(L A x)).PairwiseDisjoint s := by
    intro y _ z _ h
    exact disjoint_left.mpr fun w hy hz => h
      (apart y z w (leD (mem_erase.mp hy).2) (leD (mem_erase.mp hz).2))
  have eq : D A x \ cut f = univ.biUnion s := by
    ext w
    rw [mem_sdiff,mem_biUnion]
    constructor
    · rintro ⟨hw,nw⟩
      obtain ⟨y,hy,hwy⟩ := leaf_below hA w
      let z : ↥(L A x) := ⟨y,lsub hA (leD hw) hy⟩
      have t : ¬ A w (point f z) := fun a =>
        nw (mem_filter.mpr ⟨mem_univ _,_,mem_image.mpr ⟨z,mem_univ _,rfl⟩,a⟩)
      have p : A (point f z) y := (mem_filter.mp (f z).property).2.1
      exact ⟨z,mem_univ _,mem_erase.mpr
        ⟨fun e => t (e ▸ hA.1 _),inD ((hA.2.2.2.2 _ _ _ hwy p).resolve_left t)⟩⟩
    · rintro ⟨y,_,hy⟩
      obtain ⟨ne,hh⟩ := mem_erase.mp hy
      have p : point f y ∈ D A x := (mem_filter.mp (f y).property).1
      refine ⟨bonsai_descendants_nested hA (leD p) hh,?_⟩
      intro g
      obtain ⟨_,v,hv,hwv⟩ := mem_filter.mp g
      obtain ⟨z,_,rfl⟩ := mem_image.mp hv
      obtain rfl := one_to_one hA (f:=f) (g:=f) (hA.2.2.1 _ _ _ (leD hh) hwv)
      exact ne (hA.2.1 _ _ hwv (leD hh))
  rw [eq,card_biUnion hd]
  exact sum_congr rfl fun y _ => card_erase_of_mem (self hA _)

private theorem cut_card (hA : is_bonsai_ancestor_order A) {x : Fin n} (f : Choice A x) :
    n-(cut f).card = n-(D A x).card-depth A x + cost f := by
  have a := outside_card hA (sub_mark f) (nonempty hA f)
  change (cut f ∩ D A x).card + depth A x = (cut f).card at a
  have b := cut_inside hA f
  rw [card_sdiff] at b
  have c := card_le_card (show D A x ∪ strict A x ⊆ univ from subset_univ _)
  have hd : Disjoint (D A x) (strict A x) := by
    apply disjoint_left.mpr
    intro y hy hg
    exact (mem_erase.mp hg).1 (hA.2.1 _ _ (leD (A:=fun u v => A v u) (mem_erase.mp hg).2) (leD hy))
  rw [card_union_of_disjoint hd,card_univ,Fintype.card_fin,strict,card_erase_of_mem
    (show x ∈ D (fun u v => A v u) x from inD (A:=fun u v => A v u) (hA.1 x))] at c
  have le := card_le_card (inter_subset_right (s₁:=cut f) (s₂:=D A x))
  unfold depth at *
  omega

private def active (A : Fin n → Fin n → Prop) (k e : ℕ) (x : Fin n) : Prop :=
  n-k ≤ (D A x).card ∧ depth A x + (L A x).card = bonsai_fringe_count A 1+e
private def avail (A : Fin n → Fin n → Prop) (k : ℕ) (x : Fin n) (U : Finset (Fin n)) : Prop :=
  ∃ i ≤ k, (fiber A x U i).Nonempty
private def good (A : Fin n → Fin n → Prop) (k e q : ℕ) (x : Fin n) (U : Finset (Fin n)) : Prop :=
  n-U.card ≤ q ∧ avail A k x U ∧ depth A x + (tips A U).card = bonsai_fringe_count A 1+e

private theorem basics (hA : is_bonsai_ancestor_order A) (hk : k < n)
    {x : Fin n} {U : Finset (Fin n)} (h : avail A k x U) :
    n-k ≤ (D A x).card ∧ (U ∩ D A x).card + depth A x = U.card ∧
      (tips A U).card ≤ (L A x).card ∧ (tips A U).card ≤ (U ∩ D A x).card := by
  obtain ⟨i,hi,S,hs⟩ := h
  obtain ⟨p,b,rfl⟩ := mem_filter.mp hs
  have c := (mem_powersetCard.mp p).2
  have l := card_le_card b
  have m := (tips_sub hA S).trans b
  exact ⟨by omega,outside_card hA b (card_pos.mp (by omega)),tip_max hA m,
    card_le_card (subset_inter (filter_subset _ _) m)⟩

private theorem saturated (hA : is_bonsai_ancestor_order A) (hk : k < n)
    (ha : bonsai_hook_excess_bound A k e) {x : Fin n} {U : Finset (Fin n)}
    (h : good A k e q x U) : active A k e x ∧ ∃ f : Choice A x, cut f = U := by
  obtain ⟨_,hb,c⟩ := h
  obtain ⟨s,_,d,_⟩ := basics hA hk hb
  have a : depth A x + (L A x).card ≤ bonsai_fringe_count A 1 + e := ha x s
  refine ⟨⟨s,by omega⟩,?_⟩
  obtain ⟨i,hi,S,hs⟩ := hb
  obtain ⟨p,b,rfl⟩ := mem_filter.mp hs
  exact cut_onto hA b (by omega)

private theorem cut_good (hA : is_bonsai_ancestor_order A) (hq : 2*q+e ≤ k)
    {x : Fin n} (h : active A k e x) (f : Choice A x) (hc : n-(cut f).card ≤ q) :
    good A k e q x (cut f) := by
  have c : (tips A (cut f)).card = (L A x).card := by rw [cut_tip hA,marked_card hA]
  refine ⟨hc,?_,by rw [c]; exact h.2⟩
  have d := h.2
  have a := tip_min hA (U:=cut f) rfl
  have b := outside_card hA (sub_mark f) (nonempty hA f)
  let W := cut f ∩ D A x
  change W.card + depth A x = (cut f).card at b
  have le : W.card ≤ n := by simpa using card_le_univ W
  refine ⟨n-W.card,by omega,W,mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨subset_univ _,by omega⟩,inter_subset_right,?_⟩⟩
  apply hull_eq hA _ inter_subset_left
  change tips A (cut f) ⊆ W
  rw [cut_tip hA]
  exact subset_inter (sub_hull hA _) (sub_mark f)

private theorem contribution (hA : is_bonsai_ancestor_order A) (hk : k < n)
    (ha : bonsai_hook_excess_bound A k e) (hq : 2*q+e ≤ k) (t : R) (ht : t^(q+1) = 0)
    (x : Fin n) :
    (∑ U ∈ univ.filter (good A k e q x), (-1:R)^(depth A x) * t^(n-U.card)) =
      if active A k e x then
        (-1:R)^(depth A x) * t^(n-(D A x).card-depth A x) * bonsai_terminal_product A x t
      else 0 := by
  split
  next h =>
    rw [terminal hA,Finset.mul_sum]
    symm
    let Y := univ.filter fun f : Choice A x => n-(cut f).card ≤ q
    have ex (f : Choice A x) (_ : f ∈ univ) (a : f ∉ Y) :
        (-1:R)^(depth A x) * t^(n-(D A x).card-depth A x) * t^(cost f) = 0 := by
      have lt : q+1 ≤ n-(cut f).card := Nat.lt_of_not_ge
        (fun g => a (mem_filter.mpr ⟨mem_univ _,g⟩))
      rw [mul_assoc,← pow_add,← cut_card hA]
      obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le lt
      rw [hz,pow_add,ht,zero_mul,mul_zero]
    rw [← sum_subset (subset_univ Y) ex]
    refine sum_bij (fun f _ => cut f) ?_ ?_ ?_ ?_
    · exact fun f hf => mem_filter.mpr ⟨mem_univ _,cut_good hA hq h f (mem_filter.mp hf).2⟩
    · exact fun _ _ _ _ g => cut_inj hA x g
    · intro U hu
      have p := (mem_filter.mp hu).2
      obtain ⟨f,rfl⟩ := (saturated hA hk ha p).2
      exact ⟨f,mem_filter.mpr ⟨mem_univ _,p.1⟩,rfl⟩
    · intro f _
      rw [cut_card hA,pow_add,mul_assoc]
  next h =>
    exact sum_eq_zero fun U hu => False.elim (h (saturated hA hk ha (mem_filter.mp hu).2).1)

private def terms (A : Fin n → Fin n → Prop) (k e j : ℕ) (x : Fin n) (U : Finset (Fin n)) :
    Polynomial ℕ :=
  if avail A k x U then
    X^(n-(U ∩ D A x).card) * (X+1)^((U ∩ D A x).card-(tips A U).card-(n-j-bonsai_fringe_count A 1-e))
  else 0

private theorem term_eq (hA : is_bonsai_ancestor_order A) (hk : k < n)
    (ha : bonsai_hook_excess_bound A k e) (x : Fin n) (U : Finset (Fin n))
    (t : R) (hu : n-U.card = j) (hj : j+bonsai_fringe_count A 1+e ≤ n) (hj' : j ≤ q) :
    (-t)^j * (terms A k e j x U).eval₂ (Nat.castRingHom R) (-1) =
      if good A k e q x U then (-1:R)^(depth A x) * t^(n-U.card) else 0 := by
  by_cases h : avail A k x U
  · obtain ⟨a,b,c,d⟩ := basics hA hk h
    have p : depth A x + (L A x).card ≤ bonsai_fringe_count A 1+e := ha x a
    have l : U.card ≤ n := by simpa using card_le_univ U
    have u : n-(U ∩ D A x).card = j + depth A x := by omega
    unfold terms
    rw [if_pos h,eval₂_mul,eval₂_pow,eval₂_X,eval₂_pow,eval₂_add,eval₂_X,eval₂_one,neg_add_cancel]
    split
    next g =>
      have gt := g.2.2
      have zero : (U ∩ D A x).card - (tips A U).card - (n-j-bonsai_fringe_count A 1-e) = 0 := by omega
      rw [zero,pow_zero,mul_one,u,hu,pow_add,neg_eq_neg_one_mul t,mul_pow]
      have pow : (-1:R)^j * (-1)^j = 1 := by rw [← mul_pow]; simp
      linear_combination ((-1:R)^(depth A x)*t^j) * pow
    next g =>
      have ne : depth A x + (tips A U).card ≠ bonsai_fringe_count A 1+e :=
        fun z => g ⟨by omega,h,z⟩
      have pos : (U ∩ D A x).card - (tips A U).card - (n-j-bonsai_fringe_count A 1-e) ≠ 0 := by omega
      rw [zero_pow pos,mul_zero,mul_zero]
  · have g : ¬ good A k e q x U := fun p => h p.2.1
    simp [terms,h,g]

private def degrees (A : Fin n → Fin n → Prop) (e q : ℕ) :=
  (range (q+1)).filter fun j => j+bonsai_fringe_count A 1+e ≤ n

private theorem sum_one (hA : is_bonsai_ancestor_order A) (hk : k < n)
    (ha : bonsai_hook_excess_bound A k e) (x : Fin n) (q : ℕ) (t : R) :
    (∑ j ∈ degrees A e q, ∑ U ∈ univ.filter (fun U : Finset (Fin n) => n-U.card = j),
      (-t)^j * (terms A k e j x U).eval₂ (Nat.castRingHom R) (-1)) =
    ∑ U ∈ univ.filter (good A k e q x), (-1:R)^(depth A x) * t^(n-U.card) := by
  let val (U : Finset (Fin n)) :=
    if good A k e q x U then (-1:R)^(depth A x) * t^(n-U.card) else 0
  let C := univ.filter fun U : Finset (Fin n) => n-U.card ∈ degrees A e q
  calc
    _ = ∑ j ∈ degrees A e q, ∑ U ∈ univ.filter (fun U : Finset (Fin n) => n-U.card = j),
        val U := by
      refine sum_congr rfl fun j hj => sum_congr rfl fun U hu => ?_
      exact term_eq hA hk ha x U t (mem_filter.mp hu).2 (mem_filter.mp hj).2
        (mem_range_succ_iff.mp (mem_filter.mp hj).1)
    _ = ∑ U ∈ C, val U := sum_fiberwise_eq_sum_filter univ (degrees A e q) (fun U => n-U.card) val
    _ = ∑ U, val U := by
      refine sum_subset (subset_univ _) ?_
      intro U _ nh
      apply if_neg
      intro g
      obtain ⟨c,h,d⟩ := g
      obtain ⟨_,b,_,a⟩ := basics hA hk h
      have f : U.card ≤ n := by simpa using card_le_univ U
      exact nh (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_range_succ_iff.mpr c,by omega⟩⟩)
    _ = _ := by rw [sum_filter]

private theorem result {n k e q : ℕ} {A : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hk : k < n) (ha : bonsai_hook_excess_bound A k e)
    (hq : 2*q+e ≤ k) (R : Type) [CommRing R] (t : R) (ht : t^(q+1) = 0) :
    let L := bonsai_fringe_count A 1
    let d := fun x => (bonsai_descendants (fun y z => A z y) x).card - 1
    let s := fun x => (bonsai_descendants A x).card
    let l := fun x => ((bonsai_descendants A x).filter
      (fun y => (bonsai_descendants A y).card = 1)).card
    (∑ j ∈ (Finset.range (q+1)).filter (fun j => j+L+e ≤ n),
      (-t)^j * (bonsai_pruning_column A k e j).eval₂ (Nat.castRingHom R) (-1)) =
    ∑ x ∈ Finset.univ.filter (fun x => n-k ≤ s x ∧ d x + l x = L+e),
      (-1 : R)^(d x) * t^(n-s x-d x) * bonsai_terminal_product A x t := by
  have eq (j : ℕ) : bonsai_pruning_column A k e j =
      ∑ x, ∑ U ∈ univ.filter (fun U : Finset (Fin n) => n-U.card = j),
        terms A k e j x U := by
    unfold bonsai_pruning_column
    refine sum_congr rfl fun x _ => sum_congr rfl fun U _ => ?_
    unfold terms avail fiber hull tips
    congr 1
  dsimp only
  have aa : univ.filter (fun x => n-k ≤ (D A x).card ∧ depth A x + (L A x).card =
      bonsai_fringe_count A 1+e) = univ.filter (active A k e) := by
    ext x
    simp [active]
  rw [aa]
  change (∑ j ∈ degrees A e q, (-t)^j * (bonsai_pruning_column A k e j).eval₂
    (Nat.castRingHom R) (-1)) =
    ∑ x ∈ univ.filter (active A k e), (-1:R)^(depth A x) *
      t^(n-(D A x).card-depth A x) * bonsai_terminal_product A x t
  simp_rw [eq,eval₂_finsetSum,Finset.mul_sum]
  rw [sum_comm,sum_filter]
  exact sum_congr rfl fun x _ =>
    (sum_one hA hk ha x q t).trans (contribution hA hk ha hq t ht x)

end
end BonsaiProjection

theorem bonsai_terminal_projection_identity {n k e q : ℕ} {A : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hk : k < n) (ha : bonsai_hook_excess_bound A k e)
    (hq : 2*q+e ≤ k) (R : Type) [CommRing R] (t : R) (ht : t^(q+1) = 0) :
    let L := bonsai_fringe_count A 1
    let d := fun x => (bonsai_descendants (fun y z => A z y) x).card - 1
    let s := fun x => (bonsai_descendants A x).card
    let l := fun x => ((bonsai_descendants A x).filter
      (fun y => (bonsai_descendants A y).card = 1)).card
    (∑ j ∈ (Finset.range (q+1)).filter (fun j => j+L+e ≤ n),
      (-t)^j * (bonsai_pruning_column A k e j).eval₂ (Nat.castRingHom R) (-1)) =
    ∑ x ∈ Finset.univ.filter (fun x => n-k ≤ s x ∧ d x + l x = L+e),
      (-1 : R)^(d x) * t^(n-s x-d x) * bonsai_terminal_product A x t := by
  exact BonsaiProjection.result hA hk ha hq R t ht
