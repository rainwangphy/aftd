import AFTD.Prelude
import AFTD.Kb.Tcs.UlamRiffleExpansion
import AFTD.Kb.Tcs.UlamBlockDensity
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamTransitiveChartCount
import AFTD.Kb.Tcs.UlamThreeShadowHoles
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# ulam_five_blocks

Topic: combinatorics   Node: 074d673707ce

Provenance: helper lemma. IN-3904, OP-4544. For the t=3 two-list support approach to Conjecture 1 in arXiv:2403.02276 and the second question in arXiv:2612.40620 §6. See state/campaigns/ulam_three_anticode/riffle.md and the finite proof notes. Related global estimates in arXiv:2307.01356.

A row consists of five ordered lists partitioning d labels. For each of the four edges 01, 12, 23 and 24, merge its two lists in all possible interleavings and place all four resulting lists in the specified order of gaps. If H contains all these four-list outputs of rows in T and is smaller than (d+3)!/M, then k times the number of rows is at most (d+1) times the size of H. One may choose M depending on k alone.
-/

open Finset UBound UCutRank
open scoped Classical
namespace UFourGaps
noncomputable section
variable {d : ℕ}
abbrev Row (d : ℕ) := (Fin d → Fin 5) × Word d
abbrev Shape (d : ℕ) := (Fin d → Fin 4) × (Fin d → Fin d → Prop)
def sizes (u : Row d) (v : Fin 5) : ℕ := (part u.1 v univ).card
def merge : Fin 4 → Fin 5 → Fin 4 :=
  ![![0,0,1,2,3], ![0,1,1,2,3], ![0,1,2,2,3], ![0,1,3,2,3]]
def liftCode (c : Fin d → Fin 4) (p : Fin d → ℕ) : Shape d :=
  (c, fun i j => c i = c j ∧ p i < p j)
def outer (e : Fin 4) (v : Shape d) : Shape d :=
  (v.1, fun i j => v.1 i ≠ e ∧ v.2 i j)
def merged (e : Fin 4) (u : Row d) := merge e ∘ u.1
def part4 (c : Fin d → Fin 4) (e : Fin 4) := univ.filter fun i => c i = e
def zone (e : Fin 4) (u : Row d) := part4 (merged e u) e
def key (e : Fin 4) (u : Row d) := outer e (liftCode (merged e u) (pos u.2))
def Valid (u : Row d) := UChart.Follows u.1 u.2
def Forced (H : Finset (Shape d)) (u : Row d) : Prop :=
  ∀ (e : Fin 4) (p : Fin d → ℕ),
    (∀ i j, u.1 i = u.1 j → (p i < p j ↔ pos u.2 i < pos u.2 j)) →
    (∀ i j, merged e u i = merged e u j → p i = p j → i = j) →
    liftCode (merged e u) p ∈ H
def subRows (T : Finset (Row d)) (e : Fin 4) (o : Shape d) :=
  T.filter fun u => key e u = o
def subHoles (H : Finset (Shape d)) (e : Fin 4) (o : Shape d) :=
  H.filter fun v => outer e v = o
def splitRows (T : Finset (Row d)) (e : Fin 4) (o : Shape d) (l : ℕ) :=
  (subRows T e o).filter fun u => sizes u (lft e) = l
def num (e : Fin 4) (o : Shape d) := (part4 o.1 e).card

lemma merge_eq (e : Fin 4) (i : Fin 5) : merge e i = e ↔ i = lft e ∨ i = rgt e := by
  revert i e
  decide
lemma merge_inj (e : Fin 4) {i j : Fin 5} (h : merge e i = merge e j) (ne : merge e i ≠ e) : i = j := by
  revert e i j
  decide
lemma sep (e : Fin 4) : lft e ≠ rgt e := by revert e; decide

lemma zone_mem (e : Fin 4) (u : Row d) (i : Fin d) : i ∈ zone e u ↔ u.1 i = lft e ∨ u.1 i = rgt e := by
  simp [zone, part4,merged,merge_eq]
lemma key_zone {e : Fin 4} {u : Row d} {o : Shape d} (h : key e u = o) :
    zone e u = part4 o.1 e := by subst o; rfl
lemma key_merged {e : Fin 4} {u v : Row d} (h : key e u = key e v) :
    merged e u = merged e v := congrArg Prod.fst h

lemma key_order {e : Fin 4} {u v : Row d} (h : key e u = key e v)
    {i j : Fin d} (hi : i ∉ zone e u) (eq : u.1 i = u.1 j) :
    pos u.2 i < pos u.2 j ↔ pos v.2 i < pos v.2 j := by
  have p : merged e u i ≠ e := fun t => hi (mem_filter.mpr ⟨mem_univ _,t⟩)
  have q : merged e u i = merged e u j := congrArg (merge e) eq
  have t := congrArg (fun o : Shape d => o.2 i j) h
  change (merged e u i ≠ e ∧ merged e u i = merged e u j ∧ pos u.2 i < pos u.2 j) =
    (merged e v i ≠ e ∧ merged e v i = merged e v j ∧ pos v.2 i < pos v.2 j) at t
  rw [← key_merged h] at t
  exact ⟨fun lt => ((Iff.of_eq t).mp ⟨p,q,lt⟩).2.2,
    fun lt => ((Iff.of_eq t).mpr ⟨p,q,lt⟩).2.2⟩

lemma key_color {e : Fin 4} {u v : Row d} (h : key e u = key e v)
    {i : Fin d} (hi : i ∉ zone e u) : u.1 i = v.1 i :=
  merge_inj e (congrFun (key_merged h) i) (fun t => hi (mem_filter.mpr ⟨mem_univ _,t⟩))

lemma key_sizes {e : Fin 4} {u v : Row d} (h : key e u = key e v) (i : Fin 5)
    (l : i ≠ lft e) (r : i ≠ rgt e) : sizes u i = sizes v i := by
  have aux {u v : Row d} (h : key e u = key e v) (j : Fin d) (eq : u.1 j = i) :
      v.1 j = i := by
    have miss : j ∉ zone e u := by rw [zone_mem,eq]; exact fun a => a.elim l r
    exact (key_color h miss).symm.trans eq
  unfold sizes part
  congr 1
  ext j
  simpa only [mem_filter,mem_univ,true_and] using (show u.1 j = i ↔ v.1 j = i from
    ⟨aux h j,aux h.symm j⟩)

lemma key_total (e : Fin 4) (u : Row d) :
    sizes u (lft e) + sizes u (rgt e) = num e (key e u) := by
  have dis : Disjoint (part u.1 (lft e) univ) (part u.1 (rgt e) univ) := by
    refine disjoint_left.mpr fun i h g => ?_
    exact sep e ((mem_filter.mp h).2.symm.trans (mem_filter.mp g).2)
  have both : zone e u = part u.1 (lft e) univ ∪ part u.1 (rgt e) univ := by
    ext i; simp only [zone_mem,mem_union,part,mem_filter,mem_univ,true_and]
  change _ = (zone e u).card
  rw [both,card_union_of_disjoint dis]
  rfl

lemma row_ext {u v : Row d} (hu : Valid u) (hv : Valid v) (eq : u.1 = v.1)
    (same : ∀ i j, u.1 i = u.1 j → (pos u.2 i < pos u.2 j ↔ pos v.2 i < pos v.2 j)) :
    u = v := by
  refine Prod.ext eq (UBound.fill _ _ ∅ ?_ (by simp))
  intro i _ j _
  rcases lt_trichotomy (u.1 i) (u.1 j) with l|l|l
  · exact iff_of_true (hu i j l) (hv i j (by rw [← eq]; exact l))
  · exact same i j l
  exact iff_of_false (hu j i l).not_gt (hv j i (by rw [← eq]; exact l)).not_gt

end
end UFourGaps

open Finset UBound UCutRank
open scoped Classical
namespace UFourGaps
noncomputable section
variable {d m : ℕ}

-- The enumeration of the merged class is fixed by the outer record.
private def zoneChart (e : Fin 4) (f : Fin m → Fin d) (u : Row d) : Prop :=
  ∀ i, merged e u i = e ↔ ∃ a, f a = i

private lemma edge_chart (e : Fin 4) (o : Shape d) :
    ∃ f : Fin (num e o) → Fin d, Function.Injective f ∧
      ∀ u : Row d, key e u = o → zoneChart e f u := by
  let Z := part4 o.1 e
  let φ : Fin (num e o) ≃ ↥Z := (Z.orderIsoOfFin rfl).toEquiv
  let f (i : Fin (num e o)) := (φ i).val
  refine ⟨f, fun _ _ h => φ.injective (Subtype.ext h), ?_⟩
  intro u hk i
  have eq : merged e u i = e ↔ i ∈ Z := by
    rw [show Z = zone e u from (key_zone hk).symm]
    simp [zone, part4]
  rw [eq]
  constructor
  · intro hi
    obtain ⟨j, hj⟩ := φ.surjective ⟨i, hi⟩
    exact ⟨j, congrArg Subtype.val hj⟩
  · rintro ⟨a, rfl⟩
    exact (φ a).property

private def edgeList (e : Fin 4) (f : Fin m → Fin d) (u : Row d) : Pool m :=
  univ.filter fun a => u.1 (f a) = lft e

private lemma edge_color {e : Fin 4} {f : Fin m → Fin d} {u : Row d}
    (inside : zoneChart e f u) (i : Fin m) :
    u.1 (f i) = if i ∈ edgeList e f u then lft e else rgt e := by
  have z : u.1 (f i) = lft e ∨ u.1 (f i) = rgt e :=
    (merge_eq e _).mp ((inside (f i)).mpr ⟨i, rfl⟩)
  by_cases h : i ∈ edgeList e f u
  · rw [if_pos h]
    exact (mem_filter.mp h).2
  rw [if_neg h]
  exact z.resolve_left (fun eq => h (mem_filter.mpr ⟨mem_univ _, eq⟩))

private lemma edge_mark_card {e : Fin 4} {f : Fin m → Fin d} {u : Row d}
    (fi : Function.Injective f) (inside : zoneChart e f u) :
    (edgeList e f u).card = sizes u (lft e) := by
  have he : (edgeList e f u).image f = part u.1 (lft e) univ := by
    ext i
    constructor
    · intro hi
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩
    · intro hi
      have eq : u.1 i = lft e := (mem_filter.mp hi).2
      have zm : merged e u i = e := (merge_eq e _).mpr (Or.inl eq)
      obtain ⟨a, rfl⟩ := (inside i).mp zm
      exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, eq⟩, rfl⟩
  rw [sizes, ← he, card_image_of_injective _ fi]

private lemma edge_initial {e : Fin 4} {f : Fin m → Fin d} {u : Row d} {r : Word m}
    (inside : zoneChart e f u) (valid : Valid u)
    (ord : ∀ i j, pos r i < pos r j ↔ pos u.2 (f i) < pos u.2 (f j)) :
    Lead r (edgeList e f u) := by
  intro i hi j hj
  have lr : lft e < rgt e := by fin_cases e <;> decide
  apply (ord i j).mpr
  apply valid
  rw [edge_color inside i, edge_color inside j, if_pos hi, if_neg hj]
  exact lr

private lemma edge_prefix {w : Word m} {S : Pool m} (h : Lead w S) (i : Fin m) :
    i ∈ S ↔ pos w i < S.card := by
  let A := univ.filter fun j => pos w j < pos w i
  have size : A.card = pos w i := count_preceding w i
  rw [← size]
  constructor
  · intro hi
    have sub : A ⊆ S := by
      intro j hj
      by_contra hn
      exact ((mem_filter.mp hj).2).asymm (h i hi j hn)
    exact card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨i, hi, by simp [A]⟩)
  · intro lt
    by_contra hi
    have sub : S ⊆ A := fun j hj => mem_filter.mpr ⟨mem_univ _, h j hj i hi⟩
    exact lt.not_ge (card_le_card sub)

-- The choice of the first list and the concatenated order recover the row.
private lemma edge_unique {e : Fin 4} {f : Fin m → Fin d} {u v : Row d}
    (hkey : key e u = key e v) (vu : Valid u) (vv : Valid v)
    (iu : zoneChart e f u) (iv : zoneChart e f v)
    (side : edgeList e f u = edgeList e f v)
    (ord : ∀ i j, pos u.2 (f i) < pos u.2 (f j) ↔ pos v.2 (f i) < pos v.2 (f j)) :
    u = v := by
  have colors : u.1 = v.1 := by
    funext x
    by_cases hx : x ∈ zone e u
    · obtain ⟨i, rfl⟩ := (iu x).mp (mem_filter.mp hx).2
      rw [edge_color iu i, edge_color iv i, side]
    exact key_color hkey hx
  apply row_ext vu vv colors
  intro i j eq
  by_cases hi : i ∈ zone e u
  · have mi : merged e u i = e := (mem_filter.mp hi).2
    have mj : merged e u j = e := by
      change merge e (u.1 j) = e
      rw [← eq]
      exact mi
    obtain ⟨a, rfl⟩ := (iu i).mp mi
    obtain ⟨b, rfl⟩ := (iu j).mp mj
    exact ord a b
  exact key_order hkey hi eq

-- Each hole can record at most one permutation of the merged class.
private def edgeOrders (B : Finset (Shape d)) (f : Fin m → Fin d) : Fam m :=
  univ.filter fun w => ∃ c ∈ B, ∀ i j, c.2 (f i) (f j) ↔ pos w i < pos w j

private lemma edge_card (B : Finset (Shape d)) (f : Fin m → Fin d) :
    (edgeOrders B f).card ≤ B.card := by
  let G := edgeOrders B f
  have has (w : ↥G) : ∃ h : ↥B, ∀ i j, h.val.2 (f i) (f j) ↔ pos w.val i < pos w.val j := by
    obtain ⟨h, hh, rel⟩ := (mem_filter.mp w.property).2
    exact ⟨⟨h, hh⟩, rel⟩
  choose χ good using has
  have inj : Function.Injective χ := by
    intro x y he
    apply Subtype.ext
    refine UBound.fill _ _ ∅ ?_ (by simp)
    intro i _ j _
    have h := good x i j
    rw [he] at h
    exact h.symm.trans (good y i j)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective χ inj

-- A shuffle prescribes the scores on the merged class. Outside it retain the
-- original scores, which preserve the outer record.
private lemma edge_lifts (H : Finset (Shape d)) {e : Fin 4} {o : Shape d} {u : Row d}
    {f : Fin m → Fin d} (forced : Forced H u) (hk : key e u = o)
    (fi : Function.Injective f) (inside : zoneChart e f u) {r w : Word m}
    (ord : ∀ i j, pos r i < pos r j ↔ pos u.2 (f i) < pos u.2 (f j))
    (a : Same w r (edgeList e f u)) (b : Same w r (univ \ edgeList e f u)) :
    w ∈ edgeOrders (subHoles H e o) f := by
  let p := Function.extend f (pos w) (pos u.2)
  have inn (i : Fin m) : p (f i) = pos w i := fi.extend_apply _ _ _
  have out (i : Fin d) (hi : merged e u i ≠ e) : p i = pos u.2 i :=
    Function.extend_apply' (f := f) _ _ _ (mt (inside i).mpr hi)
  have keep : ∀ i j, u.1 i = u.1 j → (p i < p j ↔ pos u.2 i < pos u.2 j) := by
    intro i j eq
    have hmerge : merged e u i = merged e u j := congrArg (merge e) eq
    by_cases hi : merged e u i = e
    · obtain ⟨x, rfl⟩ := (inside i).mp hi
      obtain ⟨y, rfl⟩ := (inside j).mp (hmerge.symm.trans hi)
      rw [inn, inn]
      have both : x ∈ edgeList e f u ↔ y ∈ edgeList e f u := by simp [edgeList, eq]
      refine Iff.trans ?_ (ord x y)
      by_cases h : x ∈ edgeList e f u
      · exact a x h y (both.mp h)
      exact b x (mem_sdiff.mpr ⟨mem_univ _, h⟩) y (mem_sdiff.mpr ⟨mem_univ _, mt both.mpr h⟩)
    rw [out i hi, out j (fun hj => hi (hmerge.trans hj))]
  have distinct : ∀ i j, merged e u i = merged e u j → p i = p j → i = j := by
    intro i j hm he
    by_cases hi : merged e u i = e
    · obtain ⟨x, rfl⟩ := (inside i).mp hi
      obtain ⟨y, rfl⟩ := (inside j).mp (hm.symm.trans hi)
      rw [inn, inn] at he
      exact congrArg f (pos_inj w he)
    rw [out i hi, out j (fun hj => hi (hm.trans hj))] at he
    exact pos_inj u.2 he
  have outer_eq : outer e (liftCode (merged e u) p) = key e u := by
    apply Prod.ext
    · rfl
    funext i j
    apply propext
    change (merged e u i ≠ e ∧ merged e u i = merged e u j ∧ p i < p j) ↔
      (merged e u i ≠ e ∧ merged e u i = merged e u j ∧ pos u.2 i < pos u.2 j)
    refine and_congr_right fun hi => and_congr_right fun h => ?_
    rw [out i hi, out j (fun hj => hi (h.trans hj))]
  refine mem_filter.mpr ⟨mem_univ _, liftCode (merged e u) p,
    mem_filter.mpr ⟨forced e p keep distinct, outer_eq.trans hk⟩, ?_⟩
  intro i j
  change (merged e u (f i) = merged e u (f j) ∧ p (f i) < p (f j)) ↔ pos w i < pos w j
  have mi (x) : merged e u (f x) = e := (inside _).mpr ⟨x, rfl⟩
  simp [mi, inn]

lemma edge_bounds {k C : ℕ} (expand : ∀ (n : ℕ) (H : Fam n), C * H.card < n.factorial →
    ∀ T : Finset (Pool n × Word n), (∀ u ∈ T, Lead u.2 u.1 ∧
      ∀ w : Word n, Same w u.2 u.1 → Same w u.2 (univ \ u.1) → w ∈ H) →
      k * T.card ≤ (n+1) * H.card)
    (T : Finset (Row d)) (H : Finset (Shape d)) (ok : ∀ u ∈ T, Valid u ∧ Forced H u)
    (e : Fin 4) (o : Shape d) :
    let a := (subHoles H e o).card
    let m := num e o
    (∀ l, (splitRows T e o l).card ≤ a) ∧
      (C * a < m.factorial → k * (subRows T e o).card ≤ (m+1)*a) := by
  let m := num e o
  obtain ⟨f, fi, fm⟩ := edge_chart e o
  let A := subRows T e o
  let G := edgeOrders (subHoles H e o) f
  have req (u : Row d) : ∃ r : Word m, ∀ i j,
      pos r i < pos r j ↔ pos u.2 (f i) < pos u.2 (f j) :=
    UChart.order_of_positions (fun i => pos u.2 (f i)) (fun _ _ h => fi (pos_inj u.2 h))
  choose r ord using req
  have hk (u : Row d) (hu : u ∈ A) : key e u = o := (mem_filter.mp hu).2
  have good (u : Row d) (hu : u ∈ A) : Valid u ∧ Forced H u := ok u (mem_filter.mp hu).1
  have point (u : Row d) (hu : u ∈ A) : Lead (r u) (edgeList e f u) ∧
      ∀ w : Word m, Same w (r u) (edgeList e f u) →
        Same w (r u) (univ \ edgeList e f u) → w ∈ G :=
    ⟨edge_initial (fm u (hk u hu)) (good u hu).1 (ord u),
      fun _ a b => edge_lifts H (good u hu).2 (hk u hu) fi (fm u (hk u hu)) (ord u) a b⟩
  have decode (u : Row d) (hu : u ∈ A) (v : Row d) (hv : v ∈ A)
      (side : edgeList e f u = edgeList e f v) (eq : r u = r v) : u = v := by
    refine edge_unique ((hk u hu).trans (hk v hv).symm) (good u hu).1 (good v hv).1
      (fm u (hk u hu)) (fm v (hk v hv)) side ?_
    intro i j
    rw [← ord u i j, ← ord v i j, eq]
  have smallG : G.card ≤ (subHoles H e o).card := edge_card _ _
  constructor
  · intro l
    refine le_trans ?_ smallG
    refine card_le_card_of_injOn r ?_ ?_
    · intro u hu
      exact (point u (mem_filter.mp hu).1).2 _ (Same.refl _ _) (Same.refl _ _)
    intro u hu v hv eq
    obtain ⟨ua, lu⟩ := mem_filter.mp hu
    obtain ⟨va, lv⟩ := mem_filter.mp hv
    refine decode u ua v va ?_ eq
    have uc : (edgeList e f u).card = l := (edge_mark_card fi (fm u (hk u ua))).trans lu
    have vc : (edgeList e f v).card = l := (edge_mark_card fi (fm v (hk v va))).trans lv
    ext i
    rw [edge_prefix (point u ua).1, edge_prefix (point v va).1, uc, vc, eq]
  · intro small
    let code (u : Row d) : Pool m × Word m := (edgeList e f u, r u)
    have inj : Set.InjOn code ↑A := by
      intro u hu v hv he
      exact decode u hu v hv (congrArg Prod.fst he) (congrArg Prod.snd he)
    have small' : C * G.card < m.factorial := (Nat.mul_le_mul_left C smallG).trans_lt small
    have b := expand m G small' (A.image code) (by
      intro p hp
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
      exact point u hu)
    rw [card_image_of_injOn inj] at b
    exact b.trans (Nat.mul_le_mul_left _ smallG)

end
end UFourGaps

open Finset UBound UCutRank
open scoped Classical
namespace UFourGaps
noncomputable section
variable {d : ℕ}

-- The chart on positions is fixed by the five sizes of a valid row.
private def vecColor (u : Row d) (j : Fin d) : Fin 5 := u.1 (u.2 j)

private lemma vec_size (u : Row d) (i : Fin 5) :
    (part (vecColor u) i univ).card = sizes u i := by
  unfold sizes
  apply card_equiv u.2
  intro j
  exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
    fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩⟩

private lemma vec_edge (u : Row d) (e : Fin 4) :
    (edge (vecColor u) e univ).card = num e (key e u) := by
  change _ = (zone e u).card
  apply card_equiv u.2
  intro j
  rw [zone_mem]
  exact ⟨fun h => (mem_filter.mp h).2,
    fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

private lemma vec_order {u : Row d} (hu : Valid u) :
    UChart.Follows (vecColor u) (Equiv.refl (Fin d)) := by
  intro i j h
  simpa [pos] using hu (u.2 i) (u.2 j) h

private lemma vec_unique {u v : Row d} (hu : Valid u) (hv : Valid v)
    (hs : sizes u = sizes v) : vecColor u = vecColor v := by
  apply UChart.unique (vec_order hu) (vec_order hv)
  intro i
  exact (vec_size u i).trans ((congrFun hs i).trans (vec_size v i).symm)

private lemma vec_inj {u v : Row d} (hu : Valid u) (hv : Valid v)
    (hs : sizes u = sizes v) (hw : u.2.symm = v.2.symm) : u = v := by
  have eq : u.2 = v.2 := congrArg Equiv.symm hw
  have hu' : UChart.Follows u.1 u.2 := hu
  have hv' : UChart.Follows v.1 u.2 := by rw [eq]; exact hv
  exact Prod.ext (UChart.unique hu' hv' (fun i => congrFun hs i)) eq

-- Off the chosen edge, sending an occupant to its new position is a strictly
-- increasing self-map of its original color class of positions.
private lemma vec_fixed {u v : Row d} {e : Fin 4} (col : vecColor u = vecColor v)
    (hk : key e u = key e v) (i : Fin d) (hi : i ∉ edge (vecColor u) e univ) :
    u.2 i = v.2 i := by
  let C := {j : Fin d // vecColor u j = vecColor u i}
  have outside (j : C) : u.2 j.val ∉ zone e u := by
    intro h
    have m := (zone_mem e u (u.2 j.val)).mp h
    change vecColor u j.val = lft e ∨ vecColor u j.val = rgt e at m
    rw [j.property] at m
    exact hi (mem_filter.mpr ⟨mem_univ _, m⟩)
  have stable (j : C) : vecColor u (v.2.symm (u.2 j.val)) = vecColor u i := by
    calc
      _ = vecColor v (v.2.symm (u.2 j.val)) := congrFun col _
      _ = v.1 (u.2 j.val) := by simp [vecColor]
      _ = u.1 (u.2 j.val) := (key_color hk (outside j)).symm
      _ = _ := j.property
  let f : C → C := fun j => ⟨v.2.symm (u.2 j.val), stable j⟩
  have mono : StrictMono f := by
    intro j k lt
    have same : u.1 (u.2 j.val) = u.1 (u.2 k.val) := j.property.trans k.property.symm
    change pos v.2 (u.2 j.val) < pos v.2 (u.2 k.val)
    apply (key_order hk (outside j) same).mp
    simpa only [pos, Equiv.symm_apply_apply] using (show j.val.val < k.val.val from lt)
  have fixed : f ⟨i, rfl⟩ = ⟨i, rfl⟩ := mono.apply_eq
  have eq : v.2.symm (u.2 i) = i := congrArg (fun j : C => j.val) fixed
  exact v.2.symm_apply_eq.mp eq

private lemma vec_split_sizes {e : Fin 4} {u v : Row d} (hk : key e u = key e v)
    (hl : sizes u (lft e) = sizes v (lft e)) : sizes u = sizes v := by
  funext i
  by_cases left : i = lft e
  · subst i
    exact hl
  by_cases right : i = rgt e
  · subst i
    have h := key_total e u
    rw [hk, hl, ← key_total e v] at h
    exact Nat.add_left_cancel h
  exact key_sizes hk i left right

private def vecFamily (A : Finset (Row d)) (s : Fin 5 → ℕ) : Fam d :=
  (A.filter fun v => sizes v = s).image fun v => v.2.symm

private lemma vec_lift (A : Finset (Row d)) (valid : ∀ u ∈ A, Valid u)
    (u : Row d) (hu : u ∈ A) (e : Fin 4) :
    (splitRows A e (key e u) (sizes u (lft e))).card ≤
      (slab (vecFamily A (sizes u)) (edge (vecColor u) e univ) u.2.symm).card := by
  have extract (v : Row d) (hv : v ∈ splitRows A e (key e u) (sizes u (lft e))) :
      v ∈ A ∧ key e v = key e u ∧ sizes v = sizes u := by
    obtain ⟨ho, hl⟩ := mem_filter.mp hv
    obtain ⟨ha, hk⟩ := mem_filter.mp ho
    exact ⟨ha, hk, vec_split_sizes hk hl⟩
  refine card_le_card_of_injOn (fun v : Row d => v.2.symm) ?_ ?_
  · intro v hv
    obtain ⟨ha, hk, hs⟩ := extract v hv
    have mem : v.2.symm ∈ vecFamily A (sizes u) := by
      unfold vecFamily
      exact mem_image.mpr ⟨v, mem_filter.mpr ⟨ha, hs⟩, rfl⟩
    refine mem_filter.mpr ⟨mem, ?_⟩
    intro i hi
    exact vec_fixed (vec_unique (valid u hu) (valid v ha) hs.symm) hk.symm i hi
  · intro v hv w hw eq
    obtain ⟨ha, _, hs⟩ := extract v hv
    obtain ⟨hb, _, ht⟩ := extract w hw
    exact vec_inj (valid v ha) (valid w hb) (hs.trans ht.symm) eq

lemma vector_dense {b γ δ : ℝ} (hb : 0 < b)
    (rule : ∀ {n : ℕ} (c : Fin n → Fin 5)
      (_ : ∀ u, 2*b ≤ frac c u univ) (A : Fam n) (_ : A.Nonempty),
      (∀ w ∈ A, ∀ e, γ * ((edge c e univ).card.factorial:ℝ) ≤
        (slab A (edge c e univ) w).card) → δ * (n.factorial:ℝ) ≤ A.card)
    (A : Finset (Row d)) (valid : ∀ u ∈ A, Valid u)
    (rich : ∀ u ∈ A, ∀ e, γ * ((num e (key e u)).factorial:ℝ) ≤
      (splitRows A e (key e u) (sizes u (lft e))).card)
    (u : Row d) (hu : u ∈ A) (large : ∀ i, 2*b*(d:ℝ) ≤ sizes u i) (dp : 0 < d) :
    δ * (d.factorial:ℝ) ≤ (A.filter fun v => sizes v = sizes u).card := by
  have fat (i : Fin 5) : 2*b ≤ frac (vecColor u) i univ := by
    rw [frac, vec_size, card_univ, Fintype.card_fin]
    exact (le_div_iff₀ (by exact_mod_cast dp : 0 < (d:ℝ))).mpr (large i)
  have ne : (vecFamily A (sizes u)).Nonempty := by
    unfold vecFamily
    exact ⟨u.2.symm, mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, rfl⟩, rfl⟩⟩
  have lim : (vecFamily A (sizes u)).card ≤ (A.filter fun v => sizes v = sizes u).card := by
    unfold vecFamily
    exact card_image_le
  refine le_trans (rule (vecColor u) fat (vecFamily A (sizes u)) ne ?_) (by exact_mod_cast lim)
  intro w hw e
  unfold vecFamily at hw
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
  obtain ⟨ha, hs⟩ := mem_filter.mp hv
  have col := vec_unique (valid u hu) (valid v ha) hs.symm
  rw [col, vec_edge, ← hs]
  exact (rich v ha e).trans (by exact_mod_cast vec_lift A valid v ha e)

end
end UFourGaps

open Finset UBound
open scoped Classical
namespace UFourGaps
noncomputable section
variable {d s : ℕ} {A T : Finset (Row d)} {H : Finset (Shape d)}

def lengths (T : Finset (Row d)) (e : Fin 4) (o : Shape d) :=
  (subRows T e o).image fun u => sizes u (lft e)

def toll (T : Finset (Row d)) (e : Fin 4) (o : Shape d) : ℕ :=
  (if (subRows T e o).Nonempty then d+1 else 0) + (lengths T e o).card

def budget (T : Finset (Row d)) (H : Finset (Shape d)) :=
  ∑ e : Fin 4, ∑ v ∈ H, toll T e (outer e v)

lemma size_le (u : Row d) (i : Fin 5) : sizes u i ≤ d := by
  simpa only [sizes,num,Fintype.card_fin] using card_le_univ (part u.1 i univ)

lemma num_le (e : Fin 4) (o : Shape d) : num e o ≤ d := by
  simpa only [sizes,num,Fintype.card_fin] using card_le_univ (part4 o.1 e)

lemma toll_le (T : Finset (Row d)) (e : Fin 4) (o : Shape d) : toll T e o ≤ 2*(d+1) := by
  have sub : lengths T e o ⊆ range (d+1) := by
    intro i hi
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le (size_le _ _))
  have m := card_le_card sub
  rw [card_range] at m
  unfold toll
  split <;> omega

lemma budget_le (T : Finset (Row d)) (H : Finset (Shape d)) :
    budget T H ≤ 8*(d+1)*H.card := by
  calc
    _ ≤ ∑ _e : Fin 4, ∑ _v ∈ H, 2*(d+1) :=
      sum_le_sum fun e _ => sum_le_sum fun v _ => toll_le T e (outer e v)
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]; ring

lemma toll_mono (sub : A ⊆ T) (e : Fin 4) (o : Shape d) : toll A e o ≤ toll T e o := by
  have rel : subRows A e o ⊆ subRows T e o := filter_subset_filter _ sub
  unfold toll
  refine Nat.add_le_add ?_ (card_le_card (image_mono (fun u => sizes u (lft e)) rel))
  split_ifs with a t
  · exact le_rfl
  · exact (t (a.mono rel)).elim
  all_goals omega

lemma budget_drop (H : Finset (Shape d)) (sub : A ⊆ T)
    (e : Fin 4) (o : Shape d) (r : ℕ) (h : r + toll A e o ≤ toll T e o) :
    r * (subHoles H e o).card + budget A H ≤ budget T H := by
  have row : r * (subHoles H e o).card + (∑ v ∈ H, toll A e (outer e v)) ≤
      ∑ v ∈ H, toll T e (outer e v) := by
    rw [mul_comm,← smul_eq_mul,← sum_const,subHoles,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    split_ifs with eq
    · rw [eq]; exact h
    rw [zero_add]
    exact toll_mono sub e _
  let f (i : Fin 4) := if i = e then r * (subHoles H e o).card else 0
  have z : r * (subHoles H e o).card = ∑ i, f i := by simp [f]
  rw [z,budget,budget,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases eq : i = e
  · subst i
    simpa only [f,if_pos rfl] using row
  rw [show f i = 0 by simp [f,eq],zero_add]
  exact sum_le_sum fun _ _ => toll_mono sub _ _

lemma remove_whole (T : Finset (Row d)) (e : Fin 4) (o : Shape d)
    (some : (subRows T e o).Nonempty) :
    d+1 + toll (T \ subRows T e o) e o ≤ toll T e o := by
  let X := subRows T e o
  have nil : subRows (T \ X) e o = ∅ := by
    apply eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨m,q⟩ := mem_filter.mp hu
    exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,q⟩)
  change d+1 + toll (T \ X) e o ≤ _
  simp [toll,lengths,nil,some]

lemma remove_size (T : Finset (Row d)) (e : Fin 4) (o : Shape d) (l : ℕ)
    (some : (splitRows T e o l).Nonempty) :
    1 + toll (T \ splitRows T e o l) e o ≤ toll T e o := by
  let X := splitRows T e o l
  have lt : (lengths (T \ X) e o).card < (lengths T e o).card := by
    apply card_lt_card
    refine (ssubset_iff_of_subset (image_mono (fun u => sizes u (lft e)) (show subRows (T \ X) e o ⊆ subRows T e o
      from filter_subset_filter _ sdiff_subset))).mpr ⟨l,?_,?_⟩
    · obtain ⟨u,hu⟩ := some
      exact mem_image.mpr ⟨u,(mem_filter.mp hu).1,(mem_filter.mp hu).2⟩
    intro mem
    obtain ⟨u,hu,eq⟩ := mem_image.mp mem
    obtain ⟨m,q⟩ := mem_filter.mp hu
    exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp m).1,q⟩,eq⟩)
  have ne : (subRows T e o).Nonempty := some.mono (filter_subset _ _)
  change 1 + toll (T \ X) e o ≤ _
  unfold toll
  rw [if_pos ne]
  split <;> omega

def Dense (A : Finset (Row d)) (H : Finset (Shape d)) (s : ℕ) :=
  ∀ u ∈ A, ∀ e : Fin 4,
    let o := key e u
    (d+1) * (subHoles H e o).card < s * (subRows A e o).card ∧
    (subHoles H e o).card < s * (splitRows A e o (sizes u (lft e))).card

lemma pruning (large : 8*(d+1)*H.card < s*T.card) :
    ∃ A ⊆ T, A.Nonempty ∧ Dense A H s := by
  let candidates := T.powerset.filter fun B => budget B H < s*B.card
  have non : T ∈ candidates :=
    mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),(budget_le _ _).trans_lt large⟩
  obtain ⟨A,ha,best⟩ := candidates.exists_min_image card ⟨_,non⟩
  obtain ⟨am,less⟩ := mem_filter.mp ha
  have sub := mem_powerset.mp am
  have any : A.Nonempty := by
    by_contra! empty
    simp [empty] at less
  have erase_bound (X : Finset (Row d)) (sx : X ⊆ A) (hx : X.Nonempty)
      (b : ℕ) (drop : b + budget (A \ X) H ≤ budget A H) : b < s * X.card := by
    have cmp : s*(A \ X).card ≤ budget (A \ X) H := by
      by_contra! lt
      have sm := best (A \ X) (mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans sub),lt⟩)
      rw [card_sdiff_of_subset sx] at sm
      have p := card_pos.mpr hx
      have size := card_le_card sx
      omega
    have eq : s*(A \ X).card + s*X.card = s*A.card := by
      rw [← Nat.left_distrib,card_sdiff_of_subset sx,Nat.sub_add_cancel (card_le_card sx)]
    omega
  refine ⟨A,sub,any,?_⟩
  intro u hu e
  let o := key e u
  let l := sizes u (lft e)
  have a : u ∈ subRows A e o := mem_filter.mpr ⟨hu,rfl⟩
  have b : u ∈ splitRows A e o l := mem_filter.mpr ⟨a,rfl⟩
  constructor
  · exact erase_bound _ (filter_subset _ _) ⟨_,a⟩ _
      (budget_drop H sdiff_subset e o (d+1) (remove_whole A e o ⟨_,a⟩))
  · have t := budget_drop H sdiff_subset e o 1 (remove_size A e o l ⟨_,b⟩)
    rw [one_mul] at t
    exact erase_bound _ ((filter_subset _ _).trans (filter_subset _ _)) ⟨_,b⟩ _ t
end
end UFourGaps

open Finset UBound
open scoped Classical
namespace UFourGaps
noncomputable section
variable {d s q C : ℕ} {A T : Finset (Row d)} {H : Finset (Shape d)}

def SplitCap (T : Finset (Row d)) (H : Finset (Shape d)) : Prop :=
  ∀ (e : Fin 4) o l, (splitRows T e o l).card ≤ (subHoles H e o).card

lemma over_sizes {T : Finset (Row d)} (cap : SplitCap T H) (e : Fin 4) (o : Shape d) :
    (subRows T e o).card ≤ (lengths T e o).card * (subHoles H e o).card := by
  let f (u : Row d) := sizes u (lft e)
  have mem (u) (hu : u ∈ subRows T e o) : f u ∈ lengths T e o := mem_image_of_mem _ hu
  calc
    _ = ∑ l ∈ lengths T e o, (splitRows T e o l).card := by
      simpa only [splitRows,f,sum_const,smul_eq_mul,mul_one] using
        (sum_fiberwise_of_maps_to (g:=f) mem (fun _ => (1:ℕ))).symm
    _ ≤ ∑ _l ∈ lengths T e o, (subHoles H e o).card :=
      sum_le_sum fun _ _ => cap _ _ _
    _ = _ := by rw [sum_const,smul_eq_mul]

lemma trace_upper (cap : SplitCap T H) : T.card ≤ (d+1)*H.card := by
  let e : Fin 4 := 0
  let O := T.image (key e)
  have mem (u) (hu : u ∈ T) : key e u ∈ O := mem_image_of_mem _ hu
  have count := sum_fiberwise_of_maps_to mem (fun _ => (1:ℕ))
  have loss : ∑ o ∈ O, (subHoles H e o).card ≤ H.card := by
    rw [show (∑ o ∈ O, (subHoles H e o).card) = (H.filter fun v => outer e v ∈ O).card by
      exact sum_card_fiberwise_eq_card_filter H O (outer e)]
    exact card_filter_le _ _
  calc
    _ = ∑ o ∈ O, (subRows T e o).card := by simpa [subRows] using count.symm
    _ ≤ ∑ o ∈ O, (d+1)*(subHoles H e o).card := by
      refine sum_le_sum fun o _ => (over_sizes cap e o).trans (Nat.mul_le_mul_right _ ?_)
      have sub : lengths T e o ⊆ range (d+1) := by
        intro i hi
        obtain ⟨u,_,rfl⟩ := mem_image.mp hi
        exact mem_range.mpr (Nat.lt_succ_of_le (size_le _ _))
      simpa only [card_range] using card_le_card sub
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ loss

lemma windows (rich : Dense A H s) (cap : SplitCap A H)
    (u : Row d) (hu : u ∈ A) (e : Fin 4) :
    d+1 < s * (lengths A e (key e u)).card := by
  let o := key e u
  have h := (rich u hu e).1
  have v := h.trans_le (Nat.mul_le_mul_left s (over_sizes cap e o))
  rw [← Nat.mul_assoc] at v
  by_contra! bad
  exact v.not_ge (Nat.mul_le_mul_right _ bad)

-- Each move can vary the sizes at its endpoints while keeping both large.
lemma middle_sizes (rich : Dense A H s) (cap : SplitCap A H) (qs : 4*q*s ≤ d+1)
    (u : Row d) (hu : u ∈ A) (e : Fin 4) :
    ∃ f : Fin q → Row d, (∀ i, f i ∈ A ∧ key e (f i) = key e u ∧
      q ≤ sizes (f i) (lft e) ∧ q ≤ sizes (f i) (rgt e)) ∧
      Function.Injective (fun i => sizes (f i) (lft e)) ∧
      Function.Injective (fun i => sizes (f i) (rgt e)) := by
  let o := key e u
  let L := lengths A e o
  let m := num e o
  let S := L.filter (fun l => q ≤ l ∧ l + q ≤ m)
  have fits (l) (hl : l ∈ L) : l ≤ m := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hl
    have k := key_total e v
    rw [(mem_filter.mp hv).2] at k
    unfold m; omega
  have big : 4*q < L.card := by
    have h := qs.trans_lt (windows rich cap u hu e)
    rw [Nat.mul_comm (4*q)] at h
    by_contra! small
    exact h.not_ge (Nat.mul_le_mul_left _ small)
  have sub : L ⊆ S ∪ (range q ∪ (range q).image (fun i => m-i)) := by
    intro l hl
    have b := fits l hl
    by_cases h : q ≤ l ∧ l+q ≤ m
    · exact mem_union_left _ (mem_filter.mpr ⟨hl,h⟩)
    refine mem_union_right _ ?_
    by_cases low : l < q
    · exact mem_union_left _ (mem_range.mpr low)
    exact mem_union_right _ (mem_image.mpr ⟨m-l,mem_range.mpr (by omega),by omega⟩)
  have sq : q ≤ S.card := by
    have ub : (range q ∪ (range q).image (fun i => m-i)).card ≤ q + q := by
      refine (card_union_le _ _).trans (Nat.add_le_add (card_range _).le ?_)
      exact card_image_le.trans (card_range _).le
    have g := (card_le_card sub).trans (card_union_le _ _)
    omega
  let ix : Fin q ↪ ↥S := (Fin.castLEEmb sq).trans (Fintype.equivFinOfCardEq
    (show Fintype.card ↥S = S.card by simp)).symm.toEmbedding
  have sel (i : Fin q) := mem_filter.mp (ix i).property
  choose f hf eq using fun i : Fin q => mem_image.mp (sel i).1
  have ini : Function.Injective (fun i => sizes (f i) (lft e)) := by
    intro i j h
    apply ix.injective
    exact Subtype.ext ((eq i).symm.trans (h.trans (eq j)))
  have add (i : Fin q) : sizes (f i) (lft e) + sizes (f i) (rgt e) = m := by
    rw [key_total,(mem_filter.mp (hf i)).2]
  refine ⟨f,?_,ini,?_⟩
  · intro i
    have pair := (mem_filter.mp (hf i))
    refine ⟨pair.1,pair.2,?_,?_⟩
    · rw [eq]; exact (sel i).2.1
    have t := (sel i).2.2
    rw [← eq i] at t
    have a := add i
    omega
  intro i j h
  apply ini
  change sizes (f i) (rgt e) = sizes (f j) (rgt e) at h
  change sizes (f i) (lft e) = sizes (f j) (lft e)
  have a := add i
  have b := add j
  omega
end
end UFourGaps

open Finset UBound
open scoped Classical
namespace UFourGaps
noncomputable section
variable {d s q : ℕ} {A : Finset (Row d)} {H : Finset (Shape d)}

def longRows (A : Finset (Row d)) (q : ℕ) := A.filter (fun u => ∀ i, q ≤ sizes u i)

lemma grow (rich : Dense A H s) (cap : SplitCap A H) (qs : 4*q*s ≤ d+1) (ne : A.Nonempty) :
    q^4 ≤ ((longRows A q).image sizes).card := by
  choose f ok il ir using fun (e : Fin 4) (u : ↥A) => middle_sizes rich cap qs u.val u.property e
  let go (e : Fin 4) (u : ↥A) (i : Fin q) : ↥A := ⟨f e u i,(ok e u i).1⟩
  let len (v : ↥A) := sizes v.val
  have left (e u i) : q ≤ len (go e u i) (lft e) := (ok e u i).2.2.1
  have right (e u i) : q ≤ len (go e u i) (rgt e) := (ok e u i).2.2.2
  have keep (e : Fin 4) (j : Fin 5) (l : j ≠ lft e) (r : j ≠ rgt e)
      (u : ↥A) (i : Fin q) : len (go e u i) j = len u j :=
    key_sizes (ok e u i).2.1 j l r
  obtain ⟨u,hu⟩ := ne
  let v : ↥A := ⟨u,hu⟩
  let a (i : Fin 4 → Fin q) := go 0 v (i 0)
  let b (i : Fin 4 → Fin q) := go 1 (a i) (i 1)
  let c (i : Fin 4 → Fin q) := go 2 (b i) (i 2)
  let t (i : Fin 4 → Fin q) := go 3 (c i) (i 3)
  have s0 (i) : len (t i) 0 = len (a i) 0 := by
    unfold t c b
    rw [keep 3 0 (by decide) (by decide),keep 2 0 (by decide) (by decide),
      keep 1 0 (by decide) (by decide)]
  have s1 (i) : len (t i) 1 = len (b i) 1 := by
    unfold t c
    rw [keep 3 1 (by decide) (by decide),keep 2 1 (by decide) (by decide)]
  have s3 (i) : len (t i) 3 = len (c i) 3 :=
    keep 3 3 (by decide) (by decide) _ _
  have lenok (i) : ∀ j, q ≤ len (t i) j := by
    intro j
    fin_cases j
    · change q ≤ len (t i) 0
      rw [s0]; exact left 0 v _
    · change q ≤ len (t i) 1
      rw [s1]; exact left 1 (a i) _
    · exact left 3 (c i) _
    · change q ≤ len (t i) 3
      rw [s3]; exact right 2 (b i) _
    · exact right 3 (c i) _
  have inj : Function.Injective (fun i => len (t i)) := by
    intro i j h
    have eq (r : Fin 5) : len (t i) r = len (t j) r := congrFun h r
    have e0 : i 0 = j 0 := il 0 v ((s0 i).symm.trans ((eq 0).trans (s0 j)))
    have ea : a i = a j := by unfold a; rw [e0]
    have p1 := (s1 i).symm.trans ((eq 1).trans (s1 j))
    unfold b at p1
    rw [ea] at p1
    have e1 : i 1 = j 1 := il 1 (a j) p1
    have eb : b i = b j := by unfold b; rw [ea,e1]
    have p2 := (s3 i).symm.trans ((eq 3).trans (s3 j))
    unfold c at p2
    rw [eb] at p2
    have e2 : i 2 = j 2 := ir 2 (b j) p2
    have ec : c i = c j := by unfold c; rw [eb,e2]
    have p3 := eq 4
    unfold t at p3
    rw [ec] at p3
    have e3 : i 3 = j 3 := ir 3 (c j) p3
    funext x
    fin_cases x
    · exact e0
    · exact e1
    · exact e2
    · exact e3
  have sub : (univ.image fun i => len (t i)) ⊆ (longRows A q).image sizes := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    exact mem_image.mpr ⟨(t i).val, mem_filter.mpr ⟨(t i).property,lenok i⟩, rfl⟩
  simpa only [card_image_of_injective _ inj,card_univ,Fintype.card_fun,Fintype.card_fin]
    using card_le_card sub

lemma add_sizes {w : ℝ} (ne : A.Nonempty) (rich : Dense A H s) (cap : SplitCap A H)
    (qs : 4*q*s ≤ d+1)
    (bound : ∀ u ∈ A, (∀ i, q ≤ sizes u i) →
      w ≤ ((A.filter fun v => sizes v = sizes u).card:ℝ)) :
    q^4 * w ≤ (A.card:ℝ) := by
  let R := (longRows A q).image sizes
  have many : q^4 ≤ R.card := grow rich cap qs ne
  by_cases pos : 0 ≤ w
  · calc
      _ ≤ (R.card:ℝ)*w := mul_le_mul_of_nonneg_right (by exact_mod_cast many) pos
      _ = ∑ _ ∈ R, w := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ r ∈ R, ((A.filter fun v => sizes v = r).card:ℝ) := by
        refine sum_le_sum fun r hr => ?_
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hr
        exact bound _ (mem_filter.mp hu).1 (mem_filter.mp hu).2
      _ ≤ _ := by
        exact_mod_cast (sum_card_fiberwise_eq_card_filter A R sizes).le.trans (card_filter_le _ _)
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (le_of_not_ge pos)).trans (Nat.cast_nonneg _)
end
end UFourGaps

open Finset UBound UCutRank
open scoped Classical
namespace UFourGaps
noncomputable section
variable {d s q C : ℕ} {A T : Finset (Row d)} {H : Finset (Shape d)}

def Expand (s C : ℕ) := ∀ (n : ℕ) (H : Fam n), C * H.card < n.factorial →
    ∀ T : Finset (Pool n × Word n), (∀ u ∈ T, Lead u.2 u.1 ∧
      ∀ w : Word n, Same w u.2 u.1 → Same w u.2 (univ \ u.1) → w ∈ H) →
      s * T.card ≤ (n+1) * H.card

lemma edge_rich (sp : 0 < s) (cp : 0 < C) (expands : Expand s C)
    (rich : Dense A H s) (ok : ∀ u ∈ A, Valid u ∧ Forced H u) (u : Row d) (hu : u ∈ A)
    (e : Fin 4) :
    1/((C:ℝ)*s) * ((num e (key e u)).factorial:ℝ) ≤
      (splitRows A e (key e u) (sizes u (lft e))).card := by
  let o := key e u
  let l := (subHoles H e o).card
  let m := num e o
  have thick : m.factorial ≤ C*l := by
    by_contra! thin
    have b := (edge_bounds expands A H ok e o).2 thin
    exact (rich u hu e).1.not_ge
      (b.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (num_le e o))))
  have charge := (rich u hu e).2
  have h := thick.trans (Nat.mul_le_mul_left C charge.le)
  rw [← Nat.mul_assoc] at h
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  exact_mod_cast h

lemma edge_lower (sp : 0 < s) (cp : 0 < C) (expands : Expand s C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {d : ℕ} (_ : 0 < d) (q : ℕ) (_ : 4*q*s ≤ d+1) (_ : d+1 ≤ 8*s*q)
      (T : Finset (Row d)) (H : Finset (Shape d)),
      (∀ u ∈ T, Valid u ∧ Forced H u) →
      8*(d+1)*H.card < s*T.card →
      (q:ℝ)^4 * (δ*d.factorial) ≤ ((d:ℝ)+1)*H.card := by
  let b := 1/(16*(s:ℝ))
  let γ := 1/((C:ℝ)*s)
  have bp : 0 < b := by unfold b; positivity
  have gp : 0 < γ := by unfold γ; positivity
  obtain ⟨δ,dp,rule⟩ := ulam_block_density bp gp
  refine ⟨δ,dp,?_⟩
  intro d hd q lo hi T H ok large
  obtain ⟨A,sub,ne,rich⟩ := pruning large
  have sat (u) (h : u ∈ A) := ok u (sub h)
  have cap : SplitCap A H := fun e o => (edge_bounds expands A H sat e o).1
  have low : 2*b*(d:ℝ) ≤ q := by
    have high : (d:ℝ)+1 ≤ 8*s*(q:ℝ) := by exact_mod_cast hi
    unfold b
    field_simp
    linarith only [high]
  refine le_trans (add_sizes ne rich cap lo ?_) (by exact_mod_cast trace_upper cap)
  intro u hu h
  have lens (i) : 2*b*(d:ℝ) ≤ sizes u i := low.trans (by exact_mod_cast h i)
  exact vector_dense bp rule A (fun _ hw => (sat _ hw).1)
    (edge_rich sp cp expands rich sat) u hu lens hd

lemma param_q (sp : 0 < s) (large : 8*s ≤ d+1) :
    ∃ q : ℕ, 4*q*s ≤ d+1 ∧ d+1 ≤ 8*s*q := by
  let q := (d+1)/(4*s)
  have lo : 4*s*q ≤ d+1 := Nat.mul_div_le _ _
  have hi : d+1 < (q+1)*(4*s) :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0 < 4*s)).mp (Nat.lt_succ_self _)
  refine ⟨q,by linarith only [lo],?_⟩
  linarith only [large,hi]

lemma factorial_upper (d : ℕ) :
    (d+3).factorial ≤ 27*(d+1)^3*d.factorial := by
  rw [Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ]
  calc
    _ ≤ 3*(d+1) * (3*(d+1) * (3*(d+1) * d.factorial)) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega)
        (Nat.mul_le_mul_right _ (by omega)))
    _ = _ := by ring

lemma param_M (s : ℕ) {δ : ℝ} (dp : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ ∀ d q h : ℕ, 0 < h → M*h < (d+3).factorial →
      (8*s ≤ d+1) ∧
      (d+1 ≤ 8*s*q → ((d:ℝ)+1)*h < (q:ℝ)^4 * (δ*d.factorial)) := by
  obtain ⟨L,hL⟩ := exists_nat_gt (27*(8*(s:ℝ))^4/δ)
  let M := (8*s+3).factorial + L
  have fp := Nat.factorial_pos (8*s+3)
  refine ⟨M,by unfold M; omega,?_⟩
  intro d q h hp few
  have sm := (Nat.le_mul_of_pos_right M hp).trans_lt few
  have big : 8*s ≤ d+1 := by
    by_contra! t
    have le := Nat.factorial_le (show d+3 ≤ 8*s+3 by omega)
    unfold M at sm
    omega
  refine ⟨big,?_⟩
  intro hi
  have mult : 27*(8*(s:ℝ))^4 < M*δ :=
    (div_lt_iff₀ dp).mp (hL.trans_le (by exact_mod_cast (show L ≤ M by unfold M; omega)))
  have prod : (M:ℝ)*h < 27*((d:ℝ)+1)^3*d.factorial :=
    by exact_mod_cast few.trans_le (factorial_upper d)
  have high : ((d:ℝ)+1)^4 ≤ (8*(s:ℝ)*q)^4 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hi) _
  have a := mul_lt_mul_of_pos_right mult (show (0:ℝ) < h*((d:ℝ)+1) by positivity)
  have b := mul_lt_mul_of_pos_right prod (show (0:ℝ) < δ*((d:ℝ)+1) by positivity)
  have c := mul_le_mul_of_nonneg_right high (show (0:ℝ) ≤ 27*δ*d.factorial by positivity)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 27*(8*(s:ℝ))^4 by positivity)
  linarith only [a,b,c]

end
end UFourGaps

open Finset UBound UFourGaps
open scoped Classical

theorem ulam_five_blocks (k : ℕ) (hk : 0 < k) :
    ∃ M : ℕ, 0 < M ∧ ∀ {d : ℕ} (T : Finset (Row d)) (H : Finset (Shape d)),
      M * H.card < (d+3).factorial →
      (∀ u ∈ T, Valid u ∧ Forced H u) →
      k * T.card ≤ (d+1) * H.card := by
  let s := 8*k
  have sp : 0 < s := by unfold s; positivity
  obtain ⟨C,cp,ex⟩ := ulam_riffle_expansion s sp
  obtain ⟨δ,dp,low⟩ := edge_lower sp cp ex
  obtain ⟨M,mp,high⟩ := param_M s dp
  refine ⟨M,mp,?_⟩
  intro d T H few ok
  by_contra! bad
  have hp : 0 < H.card := by
    by_contra! zero
    have ub := trace_upper (T:=T) (H:=H) (fun e o => (edge_bounds ex T H ok e o).1)
    rw [show H.card = 0 by omega,mul_zero] at ub
    rw [show T.card = 0 by omega,mul_zero] at bad
    omega
  have big := (high d 0 H.card hp few).1
  obtain ⟨q,l,h⟩ := param_q sp big
  have large : 8*(d+1)*H.card < s*T.card := by
    unfold s
    linarith only [bad]
  exact ((high d q H.card hp few).2 h).not_ge (low (by omega) q l h T H ok large)
