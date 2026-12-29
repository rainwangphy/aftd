import AFTD.Prelude
import AFTD.Kb.Tcs.HasIndexOneOa
import AFTD.Kb.Tcs.HasIndexOneOaThreeFiveOdd
import AFTD.Kb.Tcs.OaThreeFiveOddFactorFamily
import AFTD.Kb.Tcs.OaThreeFiveTernaryScaling
import AFTD.Kb.Tcs.OaThreeFiveTernaryInflation
import AFTD.Kb.Tcs.OaThreeFiveTernaryHoleRows
import AFTD.Kb.Tcs.HasIndexOneOaThreeFiveFourDvd
import AFTD.Kb.Tcs.ZmodDiffIsUnitOfCoprimeSix
import AFTD.Kb.Tcs.OaThreeFiveThreeBatches

/-!
# oa_three_five_small_overlap_families

Topic: combinatorics   Node: 5c8f5fe3edd7

Provenance: original. Related work: OP-4505. New use of overlapping sections in the setting of https://arxiv.org/pdf/2612.40199, Sections 2 and 3, Appendix A.1. Compare https://doi.org/10.1016/j.jcta.2024.105864, Theorems 1.5 and 1.6. The 11-letter starred arrays are from experiments 91443, 91450, 91456. See also oa_cross_rows, 91536 and 91550. Experiments 91433 and 91453.

For any odd natural number g at least seventeen with three not dividing g or nine dividing g, there are index-one orthogonal arrays of strength three and degree five at both orders 77g+13 and 99g+17.
-/

namespace OAThirteen

open Finset

private abbrev K := ZMod 13
private abbrev Point := K × K
private abbrev Batch := K ⊕ Fin 4
private abbrev Col := Fin 5

private def slope (i : Col) : K := (i.val : K) + 1

private def entry (p : Point) (i : Col) : K := p.1 + slope i * p.2

private lemma nonzero : ∀ i : Col, slope i ≠ 0 := by decide +kernel

private lemma different : ∀ i j : Col, i ≠ j → slope i ≠ slope j := by
  decide +kernel

private lemma pair (i j : Col) (ij : i ≠ j) (a b : K) :
    ∃! d, entry d i = a ∧ entry d j = b := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  let f (d : Point) := (entry d i, entry d j)
  have bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    intro d e h
    have hi : entry d i = entry e i := congrArg Prod.fst h
    have hj : entry d j = entry e j := congrArg Prod.snd h
    unfold entry at hi hj
    have eq : d.2 = e.2 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr (different i j ij))
      linear_combination hi - hj
    rw [eq] at hi
    exact Prod.ext (add_right_cancel hi) eq
  simpa only [f, Prod.mk.injEq] using bij.existsUnique (a,b)

-- Thirteen parallel batches use first coordinates 0 through 10.
-- The remaining two rows are split into batches of lengths 11, 7, 7, 1.
private def small : Finset K := {0,1,2,3,4,5,6,7,8,9,10}
private def chosen : Finset K := {0,5,6,7,8,9}
private def rest : Finset K := {1,2,3,4,10,11,12}

private def mixed : Finset Point :=
  insert (11,11) (({12} : Finset K) ×ˢ chosen)

private def block : Batch → Finset Point
  | .inl b => small ×ˢ ({b} : Finset K)
  | .inr l => ![({11} : Finset K) ×ˢ small, mixed,
                 ({12} : Finset K) ×ˢ rest, {(11,12)}] l

private lemma sizes (l : Batch) :
    (block l).card = 1 ∨ (block l).card = 7 ∨ (block l).card = 11 := by
  rcases l with b | l
  · right
    right
    rw [block, card_product, card_singleton, mul_one]
    decide +kernel
  fin_cases l <;> decide +kernel

private def extra (a b : K) : Fin 4 :=
  if a = 11 then (if b ∈ small then 0 else if b = 11 then 1 else 3)
  else if b ∈ chosen then 1 else 2

-- The only points to check here are in rows 11 and 12.
private lemma extra_mem : ∀ a : K, a ∉ small → ∀ b : K, ∀ l : Fin 4,
    (a,b) ∈ block (.inr l) ↔ l = extra a b := by
  decide +kernel

private lemma partition (p : Point) : ∃! l, p ∈ block l := by
  obtain ⟨a,b⟩ := p
  by_cases ha : a ∈ small
  · have ne := (show ∀ x : K, x ∈ small → x ≠ 11 ∧ x ≠ 12 by decide +kernel) a ha
    refine ⟨.inl b, by simp [block, ha], ?_⟩
    rintro (c | l) h
    · change (a,b) ∈ small ×ˢ ({c} : Finset K) at h
      have e : b = c := mem_singleton.mp (mem_product.mp h).2
      exact congrArg Sum.inl e.symm
    · fin_cases l <;> simp [block, mixed] at h <;> grind
  · refine ⟨.inr (extra a b), (extra_mem a ha b _).mpr rfl, ?_⟩
    rintro (c | l) h
    · change (a,b) ∈ small ×ˢ ({c} : Finset K) at h
      exact (ha (mem_product.mp h).1).elim
    · exact congrArg Sum.inr ((extra_mem a ha b l).mp h)

private lemma fixed_first (a : K) (s : Finset K) (i : Col) :
    Set.InjOn (fun d => entry d i) ↑((({a} : Finset K) ×ˢ s) : Finset Point) := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  rintro ⟨x,y⟩ hx ⟨w,z⟩ hw eq
  change (x,y) ∈ ({a} : Finset K) ×ˢ s at hx
  change (w,z) ∈ ({a} : Finset K) ×ˢ s at hw
  have ex : x = a := mem_singleton.mp (mem_product.mp hx).1
  have ew : w = a := mem_singleton.mp (mem_product.mp hw).1
  subst x w
  change a + slope i * y = a + slope i * z at eq
  exact Prod.ext rfl (mul_left_cancel₀ (nonzero i) (add_left_cancel eq))

private lemma fixed_second (b : K) (i : Col) :
    Set.InjOn (fun d => entry d i) ↑(block (.inl b)) := by
  rintro ⟨x,y⟩ hy ⟨w,z⟩ hz eq
  change (x,y) ∈ small ×ˢ ({b} : Finset K) at hy
  change (w,z) ∈ small ×ˢ ({b} : Finset K) at hz
  have ey : y = b := mem_singleton.mp (mem_product.mp hy).2
  have ez : z = b := mem_singleton.mp (mem_product.mp hz).2
  subst y z
  change x + slope i * b = w + slope i * b at eq
  exact Prod.ext (add_right_cancel eq) rfl

-- The six second coordinates in chosen avoid the extra point in all five columns.
private lemma avoid : ∀ i : Col, ∀ b : K, b ∈ chosen →
    entry (12,b) i ≠ entry (11,11) i := by
  decide +kernel

private lemma mixed_inj (i : Col) :
    Set.InjOn (fun d => entry d i) ↑mixed := by
  have hn : (11,11) ∉ (↑(({12} : Finset K) ×ˢ chosen) : Set Point) := by
    change (11,11) ∉ (({12} : Finset K) ×ˢ chosen)
    decide +kernel
  rw [mixed, coe_insert, Set.injOn_insert hn]
  refine ⟨fixed_first 12 chosen i, ?_⟩
  rintro ⟨⟨a,b⟩, hm, he⟩
  change (a,b) ∈ ({12} : Finset K) ×ˢ chosen at hm
  have ha : a = 12 := mem_singleton.mp (mem_product.mp hm).1
  subst a
  exact avoid i b (mem_product.mp hm).2 he

private lemma injective (l : Batch) (i : Col) :
    Set.InjOn (fun d => entry d i) ↑(block l) := by
  rcases l with b | l
  · exact fixed_second b i
  fin_cases l
  · exact fixed_first 11 small i
  · exact mixed_inj i
  · exact fixed_first 12 rest i
  · change Set.InjOn (fun d => entry d i) ↑({(11,12)} : Finset Point)
    rw [coe_singleton]
    exact Set.injOn_singleton _ _

end OAThirteen

open OAThirteen in
theorem oa_thirteen_schedule :
    ∃ (D : Type) (u : D → Fin 5 → ZMod 13) (B : Fin 17 → Finset D),
      (∀ i j, i ≠ j → ∀ a b, ∃! d, u d i = a ∧ u d j = b) ∧
      (∀ d, ∃! l, d ∈ B l) ∧
      (∀ l i, Set.InjOn (fun d => u d i) ↑(B l)) ∧
      (∀ l, (B l).card = 1 ∨ (B l).card = 7 ∨ (B l).card = 11) := by
  let e : Batch ≃ Fin 17 := Fintype.equivFinOfCardEq (by simp [Batch, K, ZMod.card])
  refine ⟨Point, entry, fun l => block (e.symm l), pair, ?_,
    fun l => injective (e.symm l), fun l => sizes (e.symm l)⟩
  intro d
  obtain ⟨l, hl, unique⟩ := partition d
  refine ⟨e l, by simpa using hl, ?_⟩
  intro j hj
  exact e.symm.injective ((unique _ hj).trans (e.symm_apply_apply l).symm)

namespace OAcross

-- Relabel within columns so that each batch is supported on the same
-- set of letters, using the zeroth column to number its words.
lemma schedule_of_words {J D H : Type} [Fintype H] [DecidableEq H]
    {u : D → I → H} {B : J → Finset D}
    (pair : ∀ i j, i ≠ j → ∀ a b, ∃! d, u d i = a ∧ u d j = b)
    (part : ∀ d, ∃! l, d ∈ B l)
    (inj : ∀ l i, Set.InjOn (fun d => u d i) ↑(B l)) :
    ∃ (E : J → I → H ≃ H) (P : J → Finset H),
      schedule E P ∧ ∀ l, (P l).card = (B l).card := by
  classical
  let f (l : J) (i : I) := fun d : ↥(B l) => u d.val i
  have fi (l : J) (i : I) : Function.Injective (f l i) :=
    fun d e he => Subtype.ext (inj l i d.property e.property he)
  choose E hE using fun l i => Equiv.Perm.exists_extending_pair _ _ (fi l i) (fi l 0)
  let P (l : J) := (B l).image (fun d => u d 0)
  refine ⟨E,P,?_,fun l => Finset.card_image_of_injOn (inj l 0)⟩
  intro i j ij a b
  obtain ⟨d,⟨hi,hj⟩,ud⟩ := pair i j ij a b
  obtain ⟨l,hl,ul⟩ := part d
  have ha : E l i a = u d 0 := hi ▸ hE l i ⟨d,hl⟩
  have hb : E l j b = u d 0 := hj ▸ hE l j ⟨d,hl⟩
  refine ⟨l,⟨ha.trans hb.symm,ha.symm ▸ Finset.mem_image_of_mem _ hl⟩,?_⟩
  rintro p ⟨hab,hp⟩
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hp
  have xd := ud x ⟨(E p i).injective ((hE p i ⟨x,hx⟩).trans he),
    (E p j).injective ((hE p j ⟨x,hx⟩).trans (he.trans hab))⟩
  exact ul p (xd ▸ hx)

end OAcross

theorem oa_three_five_thirteen_holes {g : ℕ} (hg : 17 ≤ g) (og : Odd g)
    (h3 : ¬ 3 ∣ g ∨ 9 ∣ g) : has_index_one_oa 3 5 (77*g + 13) := by
  obtain ⟨D,u,B,pair,part,inj,sizes⟩ := oa_thirteen_schedule
  obtain ⟨E,P,sched,cp⟩ := OAcross.schedule_of_words (u := u) (B := B) pair part inj
  obtain ⟨G,cG,fG,cg,v,hv⟩ := OAweave.oddLabels (by omega) og h3
  let _ := cG
  let _ := fG
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let t : Fin 5 → ZMod 7 := fun i => i.val + 1
  have hu : ∀ i, IsUnit (t i) := by
    intro i
    apply isUnit_iff_ne_zero.mpr
    unfold t
    fin_cases i <;> decide
  have ht : ∀ i j, i ≠ j → IsUnit (t i - t j) := by
    intro i j ij
    simpa [t] using zmod_diff_isUnit_of_coprime_six 7 (by decide) (by decide) i j ij
  let F := ZMod 7 × OAcross.F11
  have patch (S : Finset (ZMod 13)) (hs : S.card = 0 ∨ S.card = 1 ∨ S.card = 7 ∨ S.card = 11) :
      OAcross.layout F Finset.univ (OAcross.matchRule S) := by
    refine OAcross.cross (r := 1) (by decide) (by rw [ZMod.card]; decide)
      (by rw [ZMod.card,ZMod.card]) t hu ht S ?_
    rw [ZMod.card,ZMod.card]
    omega
  have star : OAcross.layout F (Finset.univ : Finset (ZMod 13)) OAcross.never := by
    have eq : OAcross.matchRule (∅ : Finset (ZMod 13)) = OAcross.never := by
      funext i a k b
      simp [OAcross.matchRule,OAcross.never]
    rw [← eq]
    exact patch ∅ (Or.inl rfl)
  have cf : Fintype.card F = 77 := by rw [Fintype.card_prod,ZMod.card,ZMod.card]
  have base : has_index_one_oa 3 5 (Fintype.card F) := by
    rw [cf]
    exact has_index_one_oa_three_five_odd (by decide) (by decide)
  have ho : has_index_one_oa 3 5 (Fintype.card (ZMod 13)) := by
    rw [ZMod.card]
    exact has_index_one_oa_three_five_odd (by decide) (by decide)
  have result := OAcross.assemble sched star (fun j => patch (P j) (by rw [cp]; exact Or.inr (sizes j)))
    base ho (by rwa [Fintype.card_fin,cg]) v hv
  rwa [cf,cg,ZMod.card] at result

set_option maxHeartbeats 1000000

namespace OANine
open Finset OAternary
noncomputable section

private abbrev Label (F : Type) [Zero F] :=
  Option (Bool × {x : F // x ≠ 0})

variable {F : Type} [Field F]

-- Take all noncentral lines in two directions and the central line
-- in a third direction. Each selected line has just one point on no other.
private def active (a b : F) : Label F → Prop
  | none => a = b
  | some (false, x) => a = x.val
  | some (true, x) => b = x.val

private def center : Label F → F × F
  | none => (0, 0)
  | some (false, x) => (x.val, 0)
  | some (true, x) => (0, x.val)

private def direction : Label F → Fin 3
  | none => 0
  | some (false, _) => 1
  | some (true, _) => 2

section
variable [Fintype F] [DecidableEq F]

private def lines (a b : F) : Finset (Label F) := by
  classical
  exact univ.filter (active a b)

private lemma mem_lines (a b : F) (h : Label F) :
    h ∈ lines a b ↔ active a b h := by
  classical
  simp [lines]

private lemma lines_card (a b : F) : (lines a b).card ≤ 3 := by
  suffices (lines a b).card ≤ (univ : Finset (Fin 3)).card by simpa
  apply card_le_card_of_injOn direction (fun _ _ => mem_univ _)
  intro x hx y hy e
  have ax := (mem_lines a b x).mp hx
  have ay := (mem_lines a b y).mp hy
  rcases x with _ | ⟨_ | _, u⟩ <;> rcases y with _ | ⟨_ | _, v⟩ <;>
    simp [direction] at e ⊢
  · simp only [active] at ax ay
    exact Subtype.ext (ax.symm.trans ay)
  · simp only [active] at ax ay
    exact Subtype.ext (ax.symm.trans ay)

private lemma lines_center (h : Label F) :
    lines (center h).1 (center h).2 = {h} := by
  have nz (x : {x : F // x ≠ 0}) : x.val ≠ 0 := x.property
  have zn (x : {x : F // x ≠ 0}) : 0 ≠ x.val := Ne.symm x.property
  ext k
  rw [mem_lines, mem_singleton]
  rcases h with _ | ⟨_ | _, u⟩ <;> rcases k with _ | ⟨_ | _, v⟩ <;>
    simp [active, center, Subtype.ext_iff, nz, zn, eq_comm]

private lemma lines_single (a b : F) (h : Label F) :
    lines a b = {h} ↔ a = (center h).1 ∧ b = (center h).2 := by
  constructor
  · intro e
    have only (k : Label F) (hk : active a b k) : k = h := by
      have hh := (mem_lines a b k).mpr hk
      rw [e] at hh
      exact mem_singleton.mp hh
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · rw [← only none (ha.trans hb.symm)]
        exact ⟨ha,hb⟩
      · rw [← only (some (true, ⟨b,hb⟩)) rfl]
        exact ⟨ha,rfl⟩
    · have hl := only (some (false, ⟨a,ha⟩)) rfl
      by_cases hb : b = 0
      · rw [← hl]
        exact ⟨rfl,hb⟩
      · have hr := only (some (true, ⟨b,hb⟩)) rfl
        have := hl.trans hr.symm
        simp at this
  · rintro ⟨rfl, rfl⟩
    exact lines_center _

private def labels (e : Label F ≃ ZMod 17) (a b : F) :=
  (lines a b).map e.toEmbedding

private lemma mem_labels (e : Label F ≃ ZMod 17) (a b : F) (h : ZMod 17) :
    h ∈ labels e a b ↔ active a b (e.symm h) := by
  rw [labels, mem_map_equiv, mem_lines]

private lemma labels_single (e : Label F ≃ ZMod 17) (a b : F) (h : ZMod 17) :
    labels e a b = {h} ↔
      a = (center (e.symm h)).1 ∧ b = (center (e.symm h)).2 := by
  have he : ({h} : Finset (ZMod 17)) = ({e.symm h} : Finset (Label F)).map e.toEmbedding := by
    simp
  rw [labels, he, map_inj, lines_single]

end

variable [Fintype F]

-- All three incidence assertions reduce to injectivity of three
-- measurements on the quadratic polynomial coefficients.
omit [Field F] in
private lemma unique_three (A B C : F × F × F → F)
    (hi : ∀ d f, A d = A f → B d = B f → C d = C f → d = f) (a b c : F) :
    ∃! t, A t = a ∧ B t = b ∧ C t = c := by
  let g (t : F × F × F) := (A t, B t, C t)
  have inj : Function.Injective g := by
    intro d f he
    simp only [g, Prod.mk.injEq] at he
    exact hi d f he.1 he.2.1 he.2.2
  obtain ⟨d,hd⟩ := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨inj, rfl⟩ |>.2 (a,b,c)
  simp only [g, Prod.mk.injEq] at hd
  refine ⟨d, hd, ?_⟩
  rintro f ⟨h1,h2,h3⟩
  exact hi f d (h1.trans hd.1.symm) (h2.trans hd.2.1.symm) (h3.trans hd.2.2.symm)

private def measure (r : F) (d : F × F × F) := d.2.1 + r*d.2.2

omit [Fintype F] in
private lemma two_measures {r s : F} (hrs : r ≠ s) {d f : F × F × F}
    (hr : measure r d = measure r f) (hs : measure s d = measure s f) :
    d.2.2 = f.2.2 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hrs)
  unfold measure at hr hs
  linear_combination hr - hs

private lemma incident {r s x y : F} (hrs : r ≠ s) (hxy : x ≠ y)
    (hr : x+y ≠ r) (hs : x+y ≠ s) (h : Label F) (a b : F) :
    ∃! d, active (measure r d) (measure s d) h ∧ poly d x = a ∧ poly d y = b := by
  rcases h with _ | ⟨_ | _, u⟩
  · have eq (d : F × F × F) : active (measure r d) (measure s d) none ↔
        measure r d - measure s d = 0 := sub_eq_zero.symm
    simp only [eq]
    apply unique_three
    intro d f h0 hx hy
    apply poly_pair hxy hx hy
    apply mul_left_cancel₀ (sub_ne_zero.mpr hrs)
    unfold measure at h0
    linear_combination h0
  · simp only [active]
    apply unique_three
    intro d f h0 hx hy
    exact poly_pair hxy hx hy (two_measures hr (slope hxy hx hy) h0)
  · simp only [active]
    apply unique_three
    intro d f h0 hx hy
    exact poly_pair hxy hx hy (two_measures hs (slope hxy hx hy) h0)

private lemma isolated {r s : F} (hrs : r ≠ s) (x a b c : F) :
    ∃! d, measure r d = a ∧ measure s d = b ∧ poly d x = c := by
  apply unique_three
  intro d f hr hs hx
  have hc := two_measures hrs hr hs
  unfold measure at hr
  rw [hc] at hr
  have hb := add_right_cancel hr
  unfold poly at hx
  rw [hb, hc] at hx
  exact Prod.ext (add_right_cancel (add_right_cancel hx)) (Prod.ext hb hc)

-- A second assignment has five classes of size three, one class of size two
-- and three empty classes, indexed by the quadratic coefficient.
private def bucket (h : ZMod 17) : Fin 9 := ⟨h.val / 3, by have := h.val_lt; omega⟩

private def batch (a : Fin 9) := univ.filter fun h : ZMod 17 => bucket h = a

private lemma batch_card : ∀ a : Fin 9,
    (batch a).card = 0 ∨ (batch a).card = 2 ∨ (batch a).card = 3 := by decide +kernel

private lemma batch_pair (e : F ≃ Fin 9) {x y : F} (hxy : x ≠ y) (h : ZMod 17) (a b : F) :
    ∃! d : F × F × F, h ∈ batch (e d.2.2) ∧ poly d x = a ∧ poly d y = b := by
  have eq (d : F × F × F) : h ∈ batch (e d.2.2) ↔ d.2.2 = e.symm (bucket h) := by
    simp only [batch, mem_filter, mem_univ, true_and]
    constructor
    · intro h0
      exact e.injective (h0.symm.trans (e.apply_symm_apply _).symm)
    · intro h0
      rw [h0, e.apply_symm_apply]
  simp only [eq]
  apply unique_three
  intro d f hc hx hy
  exact poly_pair hxy hx hy hc

end
end OANine

open OANine OAternary in
theorem oa_nine_matching_sections :
    ∃ (G T : Type) (fg : Fintype G) (u : T → Fin 5 → G) (S : T → Finset (ZMod 17)),
      @Fintype.card G fg = 9 ∧
      (∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → ∀ x y z, ∃! t,
        u t i = x ∧ u t j = y ∧ u t k = z) ∧
      (∀ j k : Fin 5, j ≠ k → ∀ h x y, ∃! t,
        h ∈ S t ∧ u t j = x ∧ u t k = y) ∧
      (∀ k : Fin 5, ∀ h z, ∃! t, S t = {h} ∧ u t k = z) ∧
      (∀ t, (S t).card ≤ 3) ∧
      ∃ S' : T → Finset (ZMod 17),
        (∀ j k : Fin 5, j ≠ k → ∀ h x y, ∃! t,
          h ∈ S' t ∧ u t j = x ∧ u t k = y) ∧
        (∀ t, (S' t).card = 0 ∨ (S' t).card = 2 ∨ (S' t).card = 3) := by
  classical
  let F := GaloisField 3 2
  let : Fintype F := Fintype.ofFinite _
  have hf : Fintype.card F = 9 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]
    norm_num
  have hn : Fintype.card {x : F // x ≠ 0} = 8 := by
    change Fintype.card {x : F // ¬ x = 0} = 8
    rw [Fintype.card_subtype_compl (fun x : F => x = 0), Fintype.card_subtype_eq, hf]
  let e : Label F ≃ ZMod 17 := Fintype.equivOfCardEq (by
    simp [Label, hn, ZMod.card])
  let v : F ≃ Fin 9 := Fintype.equivFinOfCardEq hf
  let L : (ZMod 3 × ZMod 3) ≃ₗ[ZMod 3] F :=
    Classical.choice (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by
      rw [Module.finrank_prod, Module.finrank_self, GaloisField.finrank 3 (by decide)]))
  let t : Fin 5 → ZMod 3 × ZMod 3 := ![(0,0),(1,0),(2,0),(0,1),(1,1)]
  let r := L (0,2)
  let s := L (2,2)
  have hrs : r ≠ s := L.injective.ne (by decide)
  have hi : Function.Injective t := by
    intro i j
    exact (show ∀ i j, t i = t j → i = j by unfold t; decide +kernel) i j
  have avoid : ∀ j k, j ≠ k → t j + t k ≠ (0,2) ∧ t j + t k ≠ (2,2) := by
    unfold t
    decide +kernel
  let u (d : F × F × F) (i : Fin 5) := poly d (L (t i))
  let S (d : F × F × F) := labels e (measure r d) (measure s d)
  refine ⟨F, F × F × F, inferInstance, u, S, hf, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j k hij hik hjk x y z
    apply unique_three
    intro d f ha hb hc
    exact poly_inj (L.injective.ne (hi.ne hij)) (L.injective.ne (hi.ne hik))
      (L.injective.ne (hi.ne hjk)) ha hb hc
  · intro j k hjk h x y
    have hr : L (t j) + L (t k) ≠ r := by
      rw [← map_add]
      exact L.injective.ne (avoid j k hjk).1
    have hs : L (t j) + L (t k) ≠ s := by
      rw [← map_add]
      exact L.injective.ne (avoid j k hjk).2
    simp only [S, mem_labels]
    exact incident hrs (L.injective.ne (hi.ne hjk)) hr hs (e.symm h) x y
  · intro k h z
    simp only [S, labels_single, and_assoc]
    exact isolated hrs (L (t k)) (center (e.symm h)).1 (center (e.symm h)).2 z
  · intro d
    simpa only [S, labels, Finset.card_map] using lines_card (measure r d) (measure s d)
  · refine ⟨fun d => batch (v d.2.2), ?_, fun d => batch_card _⟩
    intro j k hjk h x y
    exact batch_pair v (L.injective.ne (hi.ne hjk)) h x y

theorem oa_three_five_overlapping_sections {g : ℕ} (hg : 17 ≤ g) (og : Odd g)
    (h3 : ¬ 3 ∣ g ∨ 9 ∣ g) : has_index_one_oa 3 5 (99*g + 17) := by
  obtain ⟨G,T,fg,u,S,card,h0,h1,h2,hs,S',h1',hs'⟩ := oa_nine_matching_sections
  let _ := fg
  have m := OAcross.inner (u := u) (S := S) (S' := S') oa_eleven_stars h0 h1 h2 hs h1' hs'
  obtain ⟨Y,r,f,cy,t,ht⟩ := OAweave.oddLabels (by omega) og h3
  let _ := r
  let _ := f
  let P : Unit → Finset (ZMod 17) := fun _ => Finset.univ
  have hp (a : ZMod 17) : ∃! j, a ∈ P j :=
    ⟨(),Finset.mem_univ _,fun j _ => Subsingleton.elim _ _⟩
  have ct : Fintype.card (G × OAcross.F11) = 99 := by rw [Fintype.card_prod,card,ZMod.card]
  have base : has_index_one_oa 3 5 (Fintype.card (G × OAcross.F11)) :=
    has_index_one_oa_three_five_odd (by omega) (by rw [ct]; decide)
  have ho : has_index_one_oa 3 5 (Fintype.card (ZMod 17)) := by
    rw [ZMod.card]
    exact has_index_one_oa_three_five_odd (by decide) (by decide)
  have matchP (j : Unit) : OAcross.layout (G × OAcross.F11) Finset.univ (OAcross.matchRule (P j)) := by
    have eq : OAcross.matchRule (P j) = (fun _ a _ b => a = b) := by
      funext i a k b
      simp [OAcross.matchRule,P]
    rw [eq]
    exact m.2
  have build := OAcross.outer hp m.1 matchP base ho (by simpa [ZMod.card,cy] using hg)
    t ht (fun i => (i.val : ZMod 17)) (zmod_diff_isUnit_of_coprime_six 17 (by decide) (by decide))
  rwa [ct,cy,ZMod.card] at build

theorem oa_three_five_small_overlap_families {g : ℕ} (hg : 17 ≤ g) (og : Odd g)
    (h3 : ¬ 3 ∣ g ∨ 9 ∣ g) :
    has_index_one_oa 3 5 (77*g + 13) ∧ has_index_one_oa 3 5 (99*g + 17) := by
  exact ⟨oa_three_five_thirteen_holes hg og h3, oa_three_five_overlapping_sections hg og h3⟩
