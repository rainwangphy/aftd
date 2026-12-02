import AFTD.Prelude
import AFTD.Kb.Tcs.Op1370IncomparableStrictShattering
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Bit
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.G

/-!
# op1370_separated_support_strict_defect

Topic: combinatorics   Node: 238071e02b68

Provenance: helper lemma. arXiv:2611.37859, Section 4, Lemma 4.5. The separated-support case, using strict shattering for the terminal count.

On a finite ground set let D and I be downsets and color their complementary intersection C compatibly along inclusions. Suppose W is outside D, its complement is outside I, there are two colors in C, and any two members agreeing with W in a common coordinate have the same color. Then twice the size of D intersect I strictly exceeds twice the size of C plus the number of oriented complementary pairs of different colors in C.
-/

open Finset
set_option autoImplicit false
namespace IncomparableSlice
noncomputable section
variable {α : Type*} [DecidableEq α]
abbrev F (α : Type*) := Finset (Finset α)
abbrev Pred (α : Type*) := Finset α → Prop
def bit (p : Prop) : ℤ := by classical exact if p then 1 else 0
def reg (V : Finset α) (D I : Pred α) (a : Finset α) := D a ∧ I (V \ a)
def integrand (V : Finset α) (D I : Pred α) (c : Finset α → ℕ) (a : Finset α) : ℤ :=
  2*bit (D a ∧ I a)-2*bit (reg V D I a)-
    bit (reg V D I a ∧ reg V D I (V \ a) ∧ c a≠c (V \ a))
def energy (V : Finset α) (D I : Pred α) (c : Finset α → ℕ) : ℤ :=
  ∑ a∈V.powerset,integrand V D I c a
def lower (V : Finset α) (D : Pred α) := ∀ {a b},b⊆V → a⊆b → D b → D a
def compatible (V : Finset α) (D I : Pred α) (c : Finset α → ℕ) :=
  ∀ a⊆V,∀ b⊆V,reg V D I a → reg V D I b → a⊆b → c a=c b
def diverse (V : Finset α) (D I : Pred α) (c : Finset α → ℕ) :=
  ∃ a⊆V,∃ b⊆V,reg V D I a ∧ reg V D I b ∧ c a≠c b
def separated (V W : Finset α) (D I : Pred α) (c : Finset α→ℕ) :=
  ∀ a⊆V,∀ b⊆V,reg V D I a → reg V D I b → ∀ x∈V,
    (x∈a ↔ x∈W) → (x∈b ↔ x∈W) → c a=c b
abbrev liftAt {β : Type*} (x : α) (D : Finset α → β) : Finset α→β := fun a => D (insert x a)
end
end IncomparableSlice
open Finset IncomparableSlice
namespace IncomparableSlice
noncomputable section
variable {α : Type*} [DecidableEq α]
open scoped Classical
def region (V : Finset α) (D I : Pred α) := V.powerset.filter (reg V D I)
def pool (V : Finset α) (D I : Pred α) := V.powerset.filter (fun a => D a ∧ I a)
def crossed (V : Finset α) (C : F α) (c : Finset α → ℕ) :=
  C.filter fun a => V \ a ∈ C ∧ c a≠c (V \ a)
theorem energyCount (V : Finset α) (D I : Pred α) (c : Finset α→ℕ) :
    energy V D I c=2*((pool V D I).card:ℤ)-2*((region V D I).card:ℤ)-
      ((crossed V (region V D I) c).card:ℤ) := by
  classical
  have count (p : Finset α→Prop) : (∑ a∈V.powerset,bit (p a))=((V.powerset.filter p).card:ℤ) := by
    simp only [bit,natCast_card_filter]
  let nc (a : Finset α) := reg V D I a ∧ reg V D I (V \ a) ∧ c a≠c (V \ a)
  have ncset : V.powerset.filter nc=crossed V (region V D I) c := by
    ext a
    simp only [crossed,region,nc,mem_filter,mem_powerset]
    exact ⟨fun ⟨h,h₁,h₂,h₃⟩ => ⟨⟨h,h₁⟩,⟨sdiff_subset,h₂⟩,h₃⟩,
      fun ⟨⟨h,h₁⟩,⟨_,h₂⟩,h₃⟩ => ⟨h,h₁,h₂,h₃⟩⟩
  unfold energy integrand
  simp only [sum_sub_distrib,←mul_sum,count]
  rw [←ncset]
  dsimp only [pool,region,nc]
  congr!
def palette (C : F α) (c : Finset α→ℕ) := C.image c
def fibre (C : F α) (c : Finset α→ℕ) (i : ℕ) := C.filter (fun a => c a=i)
def support (V W : Finset α) (C : F α) (c : Finset α→ℕ) (i : ℕ) :=
  V.filter (fun x => ∃ a∈C,c a=i ∧ (x∈a ↔ x∈W))
def footprint (V : Finset α) (C : F α) := V.powerset.filter (fun a =>
  (∃ b∈C,a⊆b) ∧ (∃ d∈C,Disjoint a d))
def traces (M : Finset α) (C : F α) := C.image (fun a => a∩M)
theorem traceContains (V M : Finset α) (C : F α) (mv : M⊆V) :
    (traces M C).shatterer ⊆ footprint V C := by
  classical
  intro a ha
  have sh := mem_shatterer.mp ha
  obtain ⟨b,hb,ab⟩ := sh.exists_superset
  obtain ⟨S,cs,rfl⟩ := mem_image.mp hb
  have am := ab.trans (inter_subset_right (s₁:=S) (s₂:=M))
  obtain ⟨d,dd,emp⟩ := sh (empty_subset a)
  obtain ⟨T,ct,rfl⟩ := mem_image.mp dd
  refine mem_filter.mpr ⟨mem_powerset.mpr (am.trans mv),⟨_,cs,ab.trans inter_subset_left⟩,
    ⟨_,ct,disjoint_left.mpr ?_⟩⟩
  intro x xa xt
  have bad : x∈a∩(T∩M) := mem_inter.mpr ⟨xa,mem_inter.mpr ⟨xt,am xa⟩⟩
  simpa [emp] using bad
theorem footprintInPool {V : Finset α} {D I : Pred α} (hd : lower V D) (hi : lower V I) :
    footprint V (region V D I)⊆pool V D I := by
  intro a ha
  obtain ⟨aq,⟨b,hb,ab⟩,⟨d,hd',dis⟩⟩ := mem_filter.mp ha
  obtain ⟨bv,db,_⟩ := mem_filter.mp hb
  obtain ⟨_,_,id⟩ := mem_filter.mp hd'
  refine mem_filter.mpr ⟨aq,hd (mem_powerset.mp bv) ab db,hi sdiff_subset ?_ id⟩
  intro x xa
  exact mem_sdiff.mpr ⟨(mem_powerset.mp aq) xa,fun xd => disjoint_left.mp dis xa xd⟩
theorem disjSupports {V W : Finset α} {C : F α} {c : Finset α→ℕ}
    (sep : ∀ a∈C,∀ b∈C,∀ x∈V,(x∈a ↔ x∈W) → (x∈b ↔ x∈W) → c a=c b)
    {i j : ℕ} (ne : i≠j) : Disjoint (support V W C c i) (support V W C c j) := by
  apply disjoint_left.mpr; intro x xi xj
  obtain ⟨xv,a,ac,ai,xa⟩ := mem_filter.mp xi
  obtain ⟨_,b,bc,bj,xb⟩ := mem_filter.mp xj
  exact ne (ai.symm.trans ((sep a ac b bc x xv xa xb).trans bj))
theorem onlyVaries {V W : Finset α} {C : F α} (c : Finset α→ℕ) (scope : ∀ a∈C,a⊆V)
    {a : Finset α} (ac : a∈C) (i : ℕ) (ci : c a=i) :
    a \ support V W C c i=(V \ W) \ support V W C c i := by
  ext x; simp only [mem_sdiff]
  constructor
  · rintro ⟨xa,h⟩
    have xv := scope _ ac xa
    refine ⟨⟨xv,fun xw => h (mem_filter.mpr ⟨xv,a,ac,ci,iff_of_true xa xw⟩)⟩,h⟩
  · rintro ⟨⟨xv,nw⟩,nm⟩
    refine ⟨?_,nm⟩
    by_contra xa
    exact nm (mem_filter.mpr ⟨xv,a,ac,ci,iff_of_false xa nw⟩)
theorem combine {a b m : Finset α} (inSide : a∩m⊆b∩m) (out : a\m=b\m) : a⊆b := by
  intro x xa
  by_cases xm : x∈m
  · exact (mem_inter.mp (inSide (mem_inter.mpr ⟨xa,xm⟩))).1
  · have h : x∈a\m := mem_sdiff.mpr ⟨xa,xm⟩
    rw [out] at h; exact (mem_sdiff.mp h).1

theorem traceSize {V W : Finset α} {C : F α} (c : Finset α→ℕ) (scope : ∀ a∈C,a⊆V)
    (compatible' : ∀ a∈C,∀ b∈C,a⊆b → c a=c b)
    (sep : ∀ a∈C,∀ b∈C,∀ x∈V,(x∈a ↔ x∈W) → (x∈b ↔ x∈W) → c a=c b)
    (two : 1<(palette C c).card) {i : ℕ} (ic : i∈palette C c) :
    (fibre C c i).card+
      (if V\W∈C then (if i=c (V\W) then 0 else 2) else 1)
      ≤(traces (support V W C c i) C).shatterer.card := by
  classical
  let M := support V W C c i
  let z := V\W
  let L := traces M (fibre C c i)
  let H := traces M C
  have fix (a : Finset α) (ha : a∈fibre C c i) : a\M=z\M :=
    onlyVaries c scope (mem_filter.mp ha).1 i (mem_filter.mp ha).2
  have lsize : L.card=(fibre C c i).card := by
    apply card_image_of_injOn; intro a ha b hb same
    exact Subset.antisymm (combine same.le ((fix a ha).trans (fix b hb).symm))
      (combine same.ge ((fix b hb).trans (fix a ha).symm))
  have incl : L⊆H := image_subset_image (filter_subset _ C)
  have lne : L.Nonempty := by
    obtain ⟨a,ac,ai⟩ := mem_image.mp ic
    exact ⟨a∩M,mem_image.mpr ⟨a,mem_filter.mpr ⟨ac,ai⟩,rfl⟩⟩
  have extra : z∩M∈H := by
    obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp two
    have other : ∃ j∈palette C c,j≠i := by
      by_cases eq : u=i
      · exact ⟨v,hv,fun e => uv (eq.trans e.symm)⟩
      · exact ⟨u,hu,eq⟩
    obtain ⟨j,jc,ji⟩ := other
    obtain ⟨b,bc,bj⟩ := mem_image.mp jc
    let N := support V W C c j
    have dis : Disjoint M N := disjSupports sep ji.symm
    have eq : b\N=z\N := onlyVaries (W:=W) c scope bc j bj
    refine mem_image.mpr ⟨b,bc,?_⟩
    ext x; simp only [mem_inter]
    constructor
    · rintro ⟨xb,xm⟩
      have h : x∈b\N := mem_sdiff.mpr ⟨xb,disjoint_left.mp dis xm⟩
      rw [eq] at h; exact ⟨(mem_sdiff.mp h).1,xm⟩
    · rintro ⟨xz,xm⟩
      have h : x∈z\N := mem_sdiff.mpr ⟨xz,disjoint_left.mp dis xm⟩
      rw [←eq] at h; exact ⟨(mem_sdiff.mp h).1,xm⟩
  have sub : L∪{z∩M}⊆H := union_subset incl (singleton_subset_iff.mpr extra)
  have beyond : (L∪{z∩M}).card≤H.shatterer.card :=
    (card_le_card sub).trans (card_le_card_shatterer _)
  have recover (h : z∩M∈L) : z∈C ∧ c z=i := by
    obtain ⟨a,ha,eq⟩ := mem_image.mp h
    have az : a=z := Subset.antisymm (combine eq.le (fix a ha)) (combine eq.ge (fix a ha).symm)
    simpa [az] using mem_filter.mp ha
  change (fibre C c i).card+(if z∈C then (if i=c z then 0 else 2) else 1)≤H.shatterer.card
  rw [←lsize]
  by_cases zc : z∈C
  · rw [if_pos zc]
    by_cases same : i=c z
    · rw [if_pos same,add_zero]; exact (card_le_card incl).trans (card_le_card_shatterer _)
    rw [if_neg same]
    have cross (x) (hx : x∈L) (y) (hy : y∈({z∩M}:F α)) : ¬x⊆y ∧ ¬y⊆x := by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain rfl := mem_singleton.mp hy
      have ac := (mem_filter.mp ha).1
      have ai := (mem_filter.mp ha).2
      exact ⟨fun h => same (ai.symm.trans (compatible' a ac z zc (combine h (fix _ ha)))),
        fun h => same (ai.symm.trans (compatible' z zc a ac (combine h (fix _ ha).symm)).symm)⟩
    have big := (op_1370_incomparable_strict_shattering L {z∩M} lne (singleton_nonempty _) cross).trans_le
      (card_le_card (shatterer_mono sub))
    have nz : z∩M∉L := fun h => same (recover h).2.symm
    rw [union_singleton,card_insert_of_notMem nz] at big; omega
  · rw [if_neg zc]
    have nz : z∩M∉L := fun h => zc (recover h).1
    simpa [union_singleton,nz] using beyond
end
end IncomparableSlice
open Finset IncomparableSlice
namespace IncomparableSlice
noncomputable section
variable {α : Type*} [DecidableEq α]
open scoped Classical

theorem supportPacking {V W : Finset α} {C : F α} (c : Finset α→ℕ)
    (wv : W⊆V) (scope : ∀ a∈C,a⊆V) (nc : ∀ a∈C,¬a⊆W ∧ ¬W⊆a)
    (cc : ∀ a∈C,∀ b∈C,a⊆b → c a=c b)
    (sep : ∀ a∈C,∀ b∈C,∀ x∈V,(x∈a ↔ x∈W) → (x∈b ↔ x∈W) → c a=c b)
    (two : 1<(palette C c).card) :
    C.card+1+(crossed V C c).card≤(footprint V C).card := by
  classical
  let J := palette C c
  let M := support V W C c
  let S := fun i => (traces (M i) C).shatterer
  let H := J.biUnion fun i => (S i).erase ∅
  let z := V\W
  have cne : C.Nonempty := by
    obtain ⟨i,hi,_,_,_⟩ := one_lt_card.mp two
    obtain ⟨a,ha,_⟩ := mem_image.mp hi
    exact ⟨a,ha⟩
  have emp (i) : ∅∈S i := by
    obtain ⟨a,ac⟩ := cne
    apply mem_shatterer.mpr
    apply shatters_empty.mpr
    exact ⟨a∩M i,mem_image.mpr ⟨a,ac,rfl⟩⟩
  have inside (i) (a) (h : a∈S i) : a⊆M i := by
    obtain ⟨b,hb,ab⟩ := (mem_shatterer.mp h).exists_superset
    obtain ⟨d,_,rfl⟩ := mem_image.mp hb
    exact ab.trans inter_subset_right
  have dis : (J : Set ℕ).PairwiseDisjoint (fun i => (S i).erase ∅) := by
    intro i _ j _ ij
    apply disjoint_left.mpr
    intro a hai haj
    obtain ⟨a0,ai⟩ := mem_erase.mp hai
    obtain ⟨x,xa⟩ := nonempty_iff_ne_empty.mpr a0
    exact disjoint_left.mp (disjSupports sep ij) (inside i a ai xa)
      (inside j a (mem_erase.mp haj).2 xa)
  have counts : H.card+J.card=∑ i∈J,(S i).card := by
    change (J.biUnion _).card+J.card=_
    rw [card_biUnion dis]
    calc
      _ = (∑ i∈J,((S i).erase ∅).card)+(∑ _∈J,1) := by simp
      _ = _ := by
        rw [←sum_add_distrib]
        exact sum_congr rfl fun i _ => card_erase_add_one (emp i)
  let bonus (i : ℕ) := if z∈C then (if i=c z then 0 else 2) else 1
  have bon : J.card≤∑ i∈J,bonus i := by
    by_cases hz : z∈C
    · have hj : c z∈J := mem_image_of_mem _ hz
      have eq := sum_erase_add (s:=J) (f:=bonus) hj
      have twoeach : (∑ i∈J.erase (c z),bonus i)=(J.erase (c z)).card*2 :=
        sum_const_nat fun i hi => by simp [bonus,hz,(mem_erase.mp hi).1]
      have card := card_erase_add_one hj
      have zero : bonus (c z)=0 := by simp [bonus,hz]
      change 1<J.card at two
      omega
    · simp [bonus,hz]
  have base : C.card≤H.card := by
    have bound := sum_le_sum (s:=J) (f:=fun i => (fibre C c i).card+bonus i)
      (g:=fun i => (S i).card) (fun i hi => traceSize c scope cc sep two hi)
    have fibreCount : C.card=∑ i∈J,(fibre C c i).card := card_eq_sum_card_image c C
    rw [sum_add_distrib] at bound
    omega
  have hemp : (∅ : Finset α)∉H := by
    intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact (mem_erase.mp hi).1 rfl
  have hep : insert ∅ H⊆footprint V C := by
    intro a ha
    rcases mem_insert.mp ha with rfl | h
    · obtain ⟨t,ht⟩ := cne
      exact mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),⟨t,ht,empty_subset _⟩,
        ⟨t,ht,disjoint_empty_left _⟩⟩
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      exact traceContains V (M i) C (filter_subset _ _) (mem_erase.mp hi).2
  let K := crossed V C c
  have kep : K⊆footprint V C := by
    intro a ha
    obtain ⟨ac,bc,_⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨mem_powerset.mpr (scope _ ac),⟨a,ac,Subset.rfl⟩,
      ⟨V\a,bc,disjoint_left.mpr (fun _ h t => (mem_sdiff.mp t).2 h)⟩⟩
  have kd : Disjoint (insert ∅ H) K := by
    apply disjoint_left.mpr
    intro a ha hk
    obtain ⟨ac,bc,diff⟩ := mem_filter.mp hk
    let b := V\a
    obtain ⟨y,ya,yw⟩ := not_subset.mp (nc a ac).1
    obtain ⟨x,xw,xb⟩ := not_subset.mp (nc b bc).2
    have yv := scope a ac ya
    have yb : y∉b := fun h => (mem_sdiff.mp h).2 ya
    have ym : y∈M (c b) := mem_filter.mpr ⟨yv,b,bc,rfl,iff_of_false yb yw⟩
    have xv := wv xw
    have xa : x∈a := by by_contra h; exact xb (mem_sdiff.mpr ⟨xv,h⟩)
    have xm : x∈M (c a) := mem_filter.mpr ⟨xv,a,ac,rfl,iff_of_true xa xw⟩
    rcases mem_insert.mp ha with a0 | h
    · simpa [a0] using ya
    obtain ⟨i,_,ai⟩ := mem_biUnion.mp h
    have ai' := inside i a (mem_erase.mp ai).2
    by_cases ei : i=c a
    · exact disjoint_left.mp (disjSupports sep (fun e => diff (ei.symm.trans e))) (ai' ya) ym
    · exact disjoint_left.mp (disjSupports sep ei) (ai' xa) xm
  have incl := card_le_card (union_subset hep kep)
  rw [card_union_of_disjoint kd,card_insert_of_notMem hemp] at incl
  change C.card+1+K.card≤_
  omega
end
end IncomparableSlice

theorem op1370_separated_support_strict_defect {α : Type*} [DecidableEq α]
    (V W : Finset α) (D I : IncomparableSlice.Pred α) (c : Finset α→ℕ)
    (wv : W⊆V) (hd : IncomparableSlice.lower V D) (hi : IncomparableSlice.lower V I)
    (hc : IncomparableSlice.compatible V D I c) (dw : ¬D W) (iw : ¬I (V\W))
    (hdiv : IncomparableSlice.diverse V D I c) (hs : IncomparableSlice.separated V W D I c) :
    0<IncomparableSlice.energy V D I c := by
  classical
  let C := region V D I
  have sc (a) (ha : a∈C) : a⊆V := mem_powerset.mp (mem_filter.mp ha).1
  have nc (a) (ha : a∈C) : ¬a⊆W ∧ ¬W⊆a := by
    obtain ⟨_,da,ia⟩ := mem_filter.mp ha
    exact ⟨fun aw => iw (hi sdiff_subset (sdiff_subset_sdiff_right V aw) ia),fun wa => dw (hd (sc _ ha) wa da)⟩
  have cc (a) (ha : a∈C) (b) (hb : b∈C) : a⊆b → c a=c b := hc a (sc _ ha) b (sc _ hb) (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have sep (a) (ha : a∈C) (b) (hb : b∈C) : ∀ x∈V,(x∈a ↔ x∈W) → (x∈b ↔ x∈W) → c a=c b := hs a (sc _ ha) b (sc _ hb) (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have two : 1<(palette C c).card := by
    obtain ⟨a,av,b,bv,ra,rb,ne⟩ := hdiv
    exact one_lt_card.mpr ⟨_,mem_image_of_mem _ (show a∈C from mem_filter.mpr ⟨mem_powerset.mpr av,ra⟩),
      _,mem_image_of_mem _ (show b∈C from mem_filter.mpr ⟨mem_powerset.mpr bv,rb⟩),ne⟩
  have packed := (supportPacking c wv sc nc cc sep two).trans (card_le_card (footprintInPool hd hi))
  rw [energyCount]
  change C.card+1+(crossed V C c).card≤(pool V D I).card at packed
  change 0<2*((pool V D I).card:ℤ)-2*(C.card:ℤ)-((crossed V C c).card:ℤ)
  omega
