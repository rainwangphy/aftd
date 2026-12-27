import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiFiniteSpineWeights
import AFTD.Kb.Tcs.BonsaiTerminalRankOneIdeals
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder

/-!
# bonsai_level_stop_match

Topic: combinatorics   Node: 892eecc32ecd

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2536. Level counting for separated trees.

Let A,B be rooted ancestor orders with the same number of leaves. Suppose vertices of A with outdegree other than one have inclusive depths greater than g and differing by more than g. If the sizes of levels agree at all depths at least g then they agree everywhere, and precisely the same depths contain vertices of outdegree other than one in the two orders.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace BonsaiFar
open Finset Polynomial BonsaiCrown
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {n d L g i : ℕ} {A B : Fin n → Fin n → Prop} {x y z : Fin n}

def dep (A : Fin n → Fin n → Prop) (x : Fin n) := (upper A x).card
def level (A : Fin n → Fin n → Prop) (d : ℕ) := univ.filter fun x => dep A x = d
def kids (A : Fin n → Fin n → Prop) (x : Fin n) := (level A (dep A x + 1)).filter (A x)
def degree (A : Fin n → Fin n → Prop) (x : Fin n) := (kids A x).card
def stop (A : Fin n → Fin n → Prop) (x : Fin n) := degree A x ≠ 1
def far (A : Fin n → Fin n → Prop) (g : ℕ) :=
  (∀ x, stop A x → g < dep A x) ∧
  ∀ x y, stop A x → stop A y → x ≠ y → dep A x+g < dep A y ∨ dep A y+g < dep A x

def I (A : Fin n → Fin n → Prop) (x : Fin n) := BonsaiIdeals.ideals A (lower A x)
def R (A : Fin n → Fin n → Prop) (x : Fin n) :=
  I A x - 1 - X - X * ∑ y ∈ kids A x, (I A y - 1)
def total (A : Fin n → Fin n → Prop) (d : ℕ) :=
  ∑ x ∈ level A d, R A x

end
end BonsaiFar

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BonsaiFar
open Finset BonsaiCrown
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {n d g : ℕ} {A B : Fin n → Fin n → Prop} {x y z : Fin n}

@[simp] lemma mem_level : x ∈ level A d ↔ dep A x = d := by
  simp [level]

@[simp] lemma mem_kids : y ∈ kids A x ↔ dep A y = dep A x + 1 ∧ A x y := by
  simp [kids]

lemma dep_pos (ha : is_bonsai_ancestor_order A) (x : Fin n) : 0 < dep A x :=
  card_pos.mpr ⟨x,up.mpr (ha.1 x)⟩

lemma dep_le (A : Fin n → Fin n → Prop) (x : Fin n) : dep A x ≤ n := by
  simpa only [dep,card_univ,Fintype.card_fin] using
    card_le_card (subset_univ (upper A x))

lemma dep_mono (ha : is_bonsai_ancestor_order A) (h : A x y) : dep A x ≤ dep A y := by
  unfold dep
  apply card_le_card
  intro z hz
  exact up.mpr (ha.2.2.1 _ _ _ (up.mp hz) h)

lemma dep_lt (ha : is_bonsai_ancestor_order A) (h : A x y) (ne : x ≠ y) :
    dep A x < dep A y := by
  unfold dep
  apply card_lt_card
  refine ⟨fun z hz => up.mpr (ha.2.2.1 _ _ _ (up.mp hz) h),?_⟩
  intro back
  exact ne (ha.2.1 _ _ h (up.mp (back (up.mpr (ha.1 y)))))

lemma ancestor_eq (ha : is_bonsai_ancestor_order A) (h : A x z) (k : A y z)
    (e : dep A x = dep A y) : x = y := by
  by_contra ne
  rcases ha.2.2.2.2 _ _ _ h k with l|l
  · exact (dep_lt ha l ne).ne e
  · exact (dep_lt ha l (Ne.symm ne)).ne e.symm

lemma ancestor_at (ha : is_bonsai_ancestor_order A) (x : Fin n) (d : ℕ)
    (lo : 1 ≤ d) (hi : d ≤ dep A x) : ∃! y, dep A y = d ∧ A y x := by
  have inj : Set.InjOn (dep A) (↑(upper A x) : Set (Fin n)) := by
    intro y hy z hz e
    exact ancestor_eq ha (up.mp hy) (up.mp hz) e
  have sub : (upper A x).image (dep A) ⊆ Icc 1 (dep A x) := by
    intro b hb
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact mem_Icc.mpr ⟨dep_pos ha y,dep_mono ha (up.mp hy)⟩
  have e : (upper A x).image (dep A) = Icc 1 (dep A x) := by
    apply eq_of_subset_of_card_le sub
    rw [card_image_of_injOn inj,Nat.card_Icc] <;> simp [dep]
  have hd : d ∈ (upper A x).image (dep A) := by rw [e]; exact mem_Icc.mpr ⟨lo,hi⟩
  obtain ⟨y,hy,ey⟩ := mem_image.mp hd
  exact ⟨y,⟨ey,up.mp hy⟩,fun z hz => ancestor_eq ha hz.2 (up.mp hy) (hz.1.trans ey.symm)⟩

lemma level_kids (ha : is_bonsai_ancestor_order A) (hd : 1 ≤ d) :
    level A (d+1) = (level A d).biUnion (kids A) := by
  ext y
  rw [mem_level,mem_biUnion]
  constructor
  · intro e
    obtain ⟨x,⟨a,b⟩,_⟩ := ancestor_at ha y d hd (by omega)
    exact ⟨x,mem_level.mpr a,mem_kids.mpr ⟨by omega,b⟩⟩
  rintro ⟨x,hx,hy⟩
  rw [(mem_kids.mp hy).1,mem_level.mp hx]

lemma lower_kids (ha : is_bonsai_ancestor_order A) (x : Fin n) :
    (lower A x).erase x = (kids A x).biUnion (lower A) := by
  ext y
  rw [mem_erase,lo,mem_biUnion]
  constructor
  · rintro ⟨ne,h⟩
    obtain ⟨z,⟨e,k⟩,_⟩ := ancestor_at ha y (dep A x+1) (by omega) (dep_lt ha h ne.symm)
    have t : A x z := by
      rcases ha.2.2.2.2 _ _ _ h k with b|b
      · exact b
      have := dep_mono ha b
      omega
    exact ⟨z,mem_kids.mpr ⟨e,t⟩,lo.mpr k⟩
  rintro ⟨z,hz,h⟩
  obtain ⟨e,t⟩ := mem_kids.mp hz
  refine ⟨?_,ha.2.2.1 _ _ _ t (lo.mp h)⟩
  have u := dep_mono ha (lo.mp h)
  intro eq
  rw [eq] at u
  omega

lemma disjoint_kids (ha : is_bonsai_ancestor_order A) (ne : x ≠ y) :
    Disjoint (kids A x) (kids A y) := by
  refine disjoint_left.mpr ?_
  intro z hx hy
  obtain ⟨e,h⟩ := mem_kids.mp hx
  obtain ⟨f,k⟩ := mem_kids.mp hy
  exact ne (ancestor_eq ha h k (by omega))

lemma tip_zero (ha : is_bonsai_ancestor_order A) :
    x ∈ BonsaiLeaf.tips A univ ↔ degree A x = 0 := by
  constructor
  · intro hx
    have top := (mem_filter.mp hx).2
    unfold degree
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨e,h⟩ := mem_kids.mp hy
    have z := top y (mem_univ _) h
    rw [z] at e
    omega
  intro hx
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro y _ h
  by_contra ne
  have mem : y ∈ (lower A x).erase x := mem_erase.mpr ⟨Ne.symm ne,lo.mpr h⟩
  rw [lower_kids ha] at mem
  obtain ⟨z,hz,_⟩ := mem_biUnion.mp mem
  exact (card_pos.mpr ⟨z,hz⟩).ne' hx

lemma tip_stop (ha : is_bonsai_ancestor_order A) (hx : x ∈ BonsaiLeaf.tips A univ) :
    stop A x := by
  unfold stop
  rw [(tip_zero ha).mp hx]
  decide

lemma level_zero (ha : is_bonsai_ancestor_order A) : (level A 0).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact (dep_pos ha x).ne' (mem_level.mp hx)

lemma root_level (ha : is_bonsai_ancestor_order A) (hr : ∀ y, A x y) :
    level A 1 = {x} := by
  have eq : upper A x = {x} := by
    ext y
    rw [up,mem_singleton]
    refine ⟨fun h => ha.2.1 _ _ h (hr _),?_⟩
    rintro rfl
    exact ha.1 _
  have e : dep A x = 1 := by rw [dep,eq,card_singleton]
  ext y
  rw [mem_level,mem_singleton]
  refine ⟨fun h => ancestor_eq ha (ha.1 y) (hr y) (h.trans e.symm),?_⟩
  rintro rfl
  exact e

lemma level_one (ha : is_bonsai_ancestor_order A) : (level A 1).card = 1 := by
  obtain ⟨r,hr⟩ := ha.2.2.2.1
  rw [root_level ha hr,card_singleton]

lemma level_step (ha : is_bonsai_ancestor_order A) (hd : 1 ≤ d) :
    (level A (d+1)).card = ∑ x ∈ level A d, degree A x := by
  rw [level_kids ha hd]
  unfold degree
  apply card_biUnion
  intro x _ y _ ne
  exact disjoint_kids ha ne

lemma flat_step (ha : is_bonsai_ancestor_order A) (hd : 1 ≤ d)
    (h : ∀ x ∈ level A d, degree A x = 1) :
    (level A (d+1)).card = (level A d).card := by
  rw [level_step ha hd,sum_const_nat h,mul_one]

lemma up_step (ha : is_bonsai_ancestor_order A) (hd : 1 ≤ d)
    (h : ∀ x ∈ level A d, 1 ≤ degree A x) :
    (level A d).card ≤ (level A (d+1)).card := by
  rw [level_step ha hd,card_eq_sum_ones]
  exact sum_le_sum h

lemma stop_eq (fa : far A g) (hx : stop A x) (hy : stop A y)
    (e : dep A x = dep A y) : x = y := by
  by_contra ne
  have := fa.2 _ _ hx hy ne
  omega

lemma stop_step (ha : is_bonsai_ancestor_order A) (fa : far A g) (hx : stop A x) :
    (level A (dep A x+1)).card + 1 = (level A (dep A x)).card + degree A x := by
  have e : x ∈ level A (dep A x) := mem_level.mpr rfl
  have rest (y : Fin n) (hy : y ∈ (level A (dep A x)).erase x) : degree A y = 1 := by
    obtain ⟨ne,hy⟩ := mem_erase.mp hy
    by_contra bad
    exact ne (stop_eq fa bad hx (mem_level.mp hy))
  rw [level_step ha (dep_pos ha x),← add_sum_erase _ _ e,sum_const_nat rest,mul_one]
  have := card_erase_add_one e
  omega

def tipDepths (A : Fin n → Fin n → Prop) : Finset ℕ :=
  (BonsaiLeaf.tips A univ).image (dep A)

lemma off_tips (ha : is_bonsai_ancestor_order A) (hd : d ∉ tipDepths A) :
    ∀ x ∈ level A d, 1 ≤ degree A x := by
  intro x hx
  by_contra! bad
  exact hd (mem_image.mpr ⟨x,(tip_zero ha).mpr (by omega),mem_level.mp hx⟩)

/-- Every visible decrease forces a leaf. The decreases of the first tree
already use as many distinct depths as there are leaves of the second. -/
lemma tipDepths_eq (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (fa : far A g)
    (leaf : (BonsaiLeaf.tips A univ).card = (BonsaiLeaf.tips B univ).card)
    (eq : ∀ d, g ≤ d → (level A d).card = (level B d).card) :
    tipDepths A = tipDepths B := by
  have inj : Set.InjOn (dep A) (↑(BonsaiLeaf.tips A univ) : Set (Fin n)) := by
    intro x hx y hy e
    exact stop_eq fa (tip_stop ha hx) (tip_stop ha hy) e
  apply eq_of_subset_of_card_le
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    have s := tip_stop ha hx
    have gd := fa.1 x s
    have drop := stop_step ha fa s
    rw [(tip_zero ha).mp hx,eq _ (by omega : g ≤ dep A x+1),eq _ gd.le] at drop
    by_contra bad
    have u := up_step hb (dep_pos ha x) (off_tips hb bad)
    omega
  unfold tipDepths
  rw [card_image_of_injOn inj,leaf]
  exact card_image_le

lemma early_one (ha : is_bonsai_ancestor_order A) (fa : far A g)
    (l : 1 ≤ d) (u : d ≤ g) : (level A d).card = 1 := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases e : d=0
    · subst d
      exact level_one ha
    have pos : 1 ≤ d := by omega
    have f : ∀ x ∈ level A d, degree A x = 1 := by
      intro x hx
      by_contra ne
      have := fa.1 x ne
      have h := mem_level.mp hx
      omega
    exact (flat_step ha pos f).trans (ih pos (by omega))

lemma early_mono (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (fa : far A g) (t : tipDepths A = tipDepths B)
    {a b : ℕ} (lo : 1 ≤ a) (ab : a ≤ b) (hi : b ≤ g) :
    (level B a).card ≤ (level B b).card := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases e : a=b+1
    · rw [e]
    have ne : b ∉ tipDepths B := by
      rw [← t]
      intro h
      obtain ⟨x,hx,f⟩ := mem_image.mp h
      have := fa.1 x (tip_stop ha hx)
      omega
    exact (ih (by omega) (by omega)).trans (up_step hb (by omega) (off_tips hb ne))

lemma force_stop (ha : is_bonsai_ancestor_order A) (hd : 1 ≤ d)
    (ne : (level A (d+1)).card ≠ (level A d).card) :
    ∃ x, dep A x = d ∧ stop A x := by
  by_contra bad
  apply ne
  refine flat_step ha hd ?_
  intro x hx
  by_contra f
  exact bad ⟨x,mem_level.mp hx,f⟩

lemma level_match (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (fa : far A g)
    (leaf : (BonsaiLeaf.tips A univ).card = (BonsaiLeaf.tips B univ).card)
    (eq : ∀ d, g ≤ d → (level A d).card = (level B d).card) :
    (∀ d, (level A d).card = (level B d).card) ∧
    (∀ x, stop A x → ∃ y, dep B y = dep A x ∧ stop B y) ∧
    (∀ y, stop B y → ∃ x, dep A x = dep B y ∧ stop A x) := by
  have t := tipDepths_eq ha hb fa leaf eq
  have all (d : ℕ) : (level A d).card = (level B d).card := by
    by_cases h : g ≤ d
    · exact eq d h
    by_cases z : d = 0
    · subst d
      rw [level_zero ha,level_zero hb]
    have p : 1 ≤ d := by omega
    have q : d ≤ g := by omega
    have u := early_mono ha hb fa t (a:=1) le_rfl p q
    have v := early_mono ha hb fa t p q le_rfl
    rw [level_one hb] at u
    rw [← eq g le_rfl,early_one ha fa (p.trans q) le_rfl] at v
    rw [early_one ha fa p q]
    exact le_antisymm u v
  refine ⟨all,?_,?_⟩
  · intro x hx
    apply force_stop hb (dep_pos ha x)
    have e := stop_step ha fa hx
    rw [← all,← all]
    unfold stop at hx
    omega
  intro y hy
  by_cases hd : dep B y ∈ tipDepths B
  · rw [← t] at hd
    obtain ⟨x,hx,e⟩ := mem_image.mp hd
    exact ⟨x,e,tip_stop ha hx⟩
  have u := off_tips hb hd
  have m : y ∈ level B (dep B y) := mem_level.mpr rfl
  have v : 1 < degree B y := lt_of_le_of_ne (u y m) (Ne.symm hy)
  have inc : (level B (dep B y)).card < (level B (dep B y+1)).card := by
    rw [level_step hb (dep_pos hb y),card_eq_sum_ones]
    exact sum_lt_sum u ⟨y,m,v⟩
  apply force_stop ha (dep_pos hb y)
  rw [all,all]
  exact inc.ne'

end
end BonsaiFar

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BonsaiFar
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {n : ℕ} {A B : Fin n → Fin n → Prop} {x y z : Fin n}

private lemma ordered_above (ha : is_bonsai_ancestor_order A) (hx : A x z) (hy : A y z)
    (d : dep A x ≤ dep A y) : A x y := by
  rcases ha.2.2.2.2 x y z hx hy with h | h
  · exact h
  by_cases e : y = x
  · subst y
    exact ha.1 x
  exact (d.not_gt (dep_lt ha h e)).elim

/-- Along a unary chain the first stop precedes every stop below the chain. -/
lemma first_stop (ha : is_bonsai_ancestor_order A) (x : Fin n) :
    ∃! p : Fin n, stop A p ∧ A x p ∧ ∀ z, stop A z → A x z → A p z := by
  have aux : ∀ m : ℕ, ∀ t : Fin n, n < dep A t + m →
      ∃ p : Fin n, stop A p ∧ A t p ∧ ∀ z, stop A z → A t z → A p z := by
    intro m
    induction m with
    | zero =>
      intro t ht
      have h := dep_le A t
      omega
    | succ m ih =>
      intro t ht
      by_cases c : stop A t
      · exact ⟨t,c,ha.1 t,fun _ _ h => h⟩
      have one : (kids A t).card = 1 := by
        by_contra bad
        exact c bad
      obtain ⟨u,hu⟩ := card_eq_one.mp one
      have mem : u ∈ kids A t := by rw [hu,mem_singleton]
      obtain ⟨du,tu⟩ := mem_kids.mp mem
      obtain ⟨p,sp,up,below⟩ := ih u (by omega)
      refine ⟨p,sp,ha.2.2.1 _ _ _ tu up,?_⟩
      intro z sz tz
      have ne : t ≠ z := by
        intro e
        exact c (e.symm ▸ sz)
      have lt := dep_lt ha tz ne
      obtain ⟨v,⟨dv,vz⟩,_⟩ := ancestor_at ha z (dep A t+1) (by omega) (by omega)
      have tv := ordered_above ha tz vz (by omega)
      have hv : v ∈ kids A t := mem_kids.mpr ⟨dv,tv⟩
      rw [hu,mem_singleton] at hv
      subst v
      exact below z sz vz
  obtain ⟨p,sp,xp,below⟩ := aux (n+1) x (by omega)
  refine ⟨p,⟨sp,xp,below⟩,?_⟩
  rintro q ⟨sq,xq,beside⟩
  exact ha.2.1 _ _ (beside p sp xp) (below q sq xq)

/-- Match a vertex by taking the ancestor of its matched first stop at the
original depth. This preserves the complete set of descending stops. -/
private lemma match_vertex (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (f : {x : Fin n // stop A x} ≃ {x : Fin n // stop B x})
    (hd : ∀ x : {z : Fin n // stop A z}, dep A x.val = dep B (f x).val)
    (he : ∀ x y : {z : Fin n // stop A z}, A x.val y.val ↔ B (f x).val (f y).val)
    (x : Fin n) :
    ∃ y : Fin n, dep B y = dep A x ∧
      ∀ z : {z : Fin n // stop A z}, A x z.val ↔ B y (f z).val := by
  obtain ⟨p,⟨sp,xp,below⟩,_⟩ := first_stop ha x
  let P : {z : Fin n // stop A z} := ⟨p,sp⟩
  have le : dep A x ≤ dep B (f P).val := (dep_mono ha xp).trans_eq (hd P)
  obtain ⟨y,⟨dy,yp⟩,_⟩ := ancestor_at hb (f P).val (dep A x) (dep_pos ha x) le
  refine ⟨y,dy,?_⟩
  intro z
  constructor
  · intro xz
    exact hb.2.2.1 _ _ _ yp ((he P z).mp (below z.val z.property xz))
  intro yz
  obtain ⟨q,⟨sq,yq,under⟩,_⟩ := first_stop hb y
  obtain ⟨r,er⟩ := f.surjective (⟨q,sq⟩ : {w : Fin n // stop B w})
  have fr : (f r).val = q := congrArg Subtype.val er
  have rp : A r.val p := (he r P).mpr (by
    rw [fr]
    exact under _ (f P).property yp)
  have rz : A r.val z.val := (he r z).mpr (by
    rw [fr]
    exact under _ (f z).property yz)
  have dr : dep A x ≤ dep A r.val := by
    rw [hd r,fr,← dy]
    exact dep_mono hb yq
  exact ha.2.2.1 _ _ _ (ordered_above ha xp rp dr) rz

/-- The depth and ancestor order of the stops determine the entire tree. -/
lemma stop_iso (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (f : {x : Fin n // stop A x} ≃ {x : Fin n // stop B x})
    (hd : ∀ x : {z : Fin n // stop A z}, dep A x.val = dep B (f x).val)
    (he : ∀ x y : {z : Fin n // stop A z}, A x.val y.val ↔ B (f x).val (f y).val) :
    ∃ e : Equiv.Perm (Fin n), ∀ x y, A x y ↔ B (e x) (e y) := by
  choose F dF inc using match_vertex ha hb f hd he
  have eq (x y : Fin n) : A x y ↔ B (F x) (F y) := by
    obtain ⟨p,⟨sp,yp,_⟩,_⟩ := first_stop ha y
    let P : {z : Fin n // stop A z} := ⟨p,sp⟩
    have h := (inc y P).mp yp
    constructor
    · intro xy
      apply ordered_above hb ((inc x P).mp (ha.2.2.1 _ _ _ xy yp)) h
      rw [dF x,dF y]
      exact dep_mono ha xy
    intro xy
    apply ordered_above ha ((inc x P).mpr (hb.2.2.1 _ _ _ xy h)) yp
    rw [← dF x,← dF y]
    exact dep_mono hb xy
  have inj : Function.Injective F := by
    intro x y h
    exact ha.2.1 x y ((eq x y).mpr (by rw [h]; exact hb.1 _))
      ((eq y x).mpr (by rw [h]; exact hb.1 _))
  exact ⟨Equiv.ofBijective F (Finite.injective_iff_bijective.mp inj),eq⟩

end
end BonsaiFar

open Finset BonsaiFar in
theorem bonsai_level_stop_match {n g : ℕ} {A B : Fin n → Fin n → Prop}
    (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (fa : far A g)
    (leaf : (BonsaiLeaf.tips A univ).card = (BonsaiLeaf.tips B univ).card)
    (eq : ∀ d, g ≤ d → (level A d).card = (level B d).card) :
    (∀ d, (level A d).card = (level B d).card) ∧
    (∀ x, stop A x → ∃ y, dep B y = dep A x ∧ stop B y) ∧
    (∀ y, stop B y → ∃ x, dep A x = dep B y ∧ stop A x) := by
  exact BonsaiFar.level_match ha hb fa leaf eq
