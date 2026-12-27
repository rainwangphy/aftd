import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourLayerCriterion

/-!
# ef1_four_tiny_secretive

Topic: fair_division   Node: 5512dfac696a

Provenance: helper lemma. For ef1_four_equal_layer_secretive. OP-4560, Section 6 of https://hexagonmath.org/2612.03439v2. For the secretive guarantee with monotone goods see https://cdn.aaai.org/ojs/3995/3995-13-7054-1-10-20190704.pdf, pp. 6–7. The balanced construction uses the two-color matching bound discussed at https://web.math.princeton.edu/~nalon/PDFS/Publications/The%20chromatic%20number%20of%20Kneser%20hypergraphs.pdf#page=2.

For at most three items and three arbitrary known valuations, four slots suffice to assign the three known observers distinct acceptable slots after reserving any one slot. Each comparison to any slot allows one deletion in total.
-/

namespace EfBalanced
open Finset
namespace Tiny

abbrev Obj := Finset (Fin 3)
abbrev Row := Obj → ℝ
def Fits (v : Values 3) (B : Slots 3) (i : Fin 3) (p : Fin 4) : Prop :=
  ∀ q, Accept (v i) (B p) (B q)

variable {v : Values 3} {B : Slots 3}

lemma reserve (hs : Split B) (a : Fin 3 → Fin 4) (ha : Function.Injective a)
    (d : Fin 4) (hd : ∀ i, a i ≠ d)
    (hm : ∀ i, Fits v B i (a i)) (hb : ∀ i, Fits v B i d) : Supported v := by
  refine ⟨B,hs,fun s => ⟨fun i => Equiv.swap d s (a i),
    (Equiv.swap d s).injective.comp ha,?_,?_⟩⟩
  · intro i h
    exact hd i ((Equiv.swap d s).injective (h.trans (Equiv.swap_apply_left d s).symm))
  intro i
  change Fits v B i (Equiv.swap d s (a i))
  by_cases e : a i = s
  · rw [e,Equiv.swap_apply_right]; exact hb i
  rw [Equiv.swap_apply_of_ne_of_ne (hd i) e]
  exact hm i

set_option maxHeartbeats 1000000 in
lemma fill (hs : Split B) {i j : Fin 3} (h : i ≠ j)
    (p q r d : Fin 4) (hne : p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ p ≠ d ∧ q ≠ d ∧ r ≠ d)
    (hp : Fits v B i p) (hq : Fits v B j q)
    (hr : ∀ k, k ≠ i → k ≠ j → Fits v B k r)
    (hd : ∀ k, Fits v B k d) : Supported v := by
  let a (k : Fin 3) := if k = i then p else if k = j then q else r
  obtain ⟨hpq,hpr,hqr,hpd,hqd,hrd⟩ := hne
  have hi : Function.Injective a := by
    intro x y he
    by_contra hxy
    have : x = i ∨ x = j ∨ y = i ∨ y = j := by omega
    unfold a at he
    split_ifs at he <;> grind
  refine reserve hs a hi d (by intro k; unfold a; split_ifs <;> grind) ?_ hd
  intro k
  by_cases e : k = i
  · subst k; simpa [a] using hp
  by_cases f : k = j
  · subst k; simpa [a,e] using hq
  simpa [a,e,f] using hr k e f

def Pair (u : Row) (x y z : Fin 3) : Prop :=
  u ∅ ≤ u {x,y} ∨ (u ∅ ≤ u {y} ∧ u {z} ≤ u {y})
def Single (u : Row) (x y z : Fin 3) : Prop :=
  u {x} ≤ u {z} ∨ u {y} ≤ u {z}
def Empty (u : Row) (x y : Fin 3) : Prop :=
  u {x} ≤ u ∅ ∨ u {y} ≤ u ∅ ∨ u {x,y} ≤ u ∅

variable {x y z : Fin 3}

set_option maxHeartbeats 1000000 in
lemma two (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : ((∀ k, Empty (v k) x y) ∧
      ∃ i j, i ≠ j ∧ Pair (v i) x y z ∧ Single (v j) x y z) ∨
     ((∀ k, Pair (v k) x y z) ∧
      ∃ i, Single (v i) x y z ∧ ∀ j, j ≠ i → Empty (v j) x y) ∨
     ((∀ k, Single (v k) x y z) ∧
      ∃ i, Pair (v i) x y z ∧ ∀ j, j ≠ i → Empty (v j) x y)) : Supported v := by
  let D : Slots 3 := ![{x,y},{z},∅,∅]
  have hs : Split D := by
    intro g
    by_cases hg : g = z
    · subst g
      refine ⟨1,by simp [D],fun p hp => ?_⟩
      fin_cases p <;> simp [D,hxz.symm,hyz.symm] at hp ⊢
    have H : ∀ x y z g : Fin 3, x ≠ y → x ≠ z → y ≠ z → g ≠ z → g ∈ ({x,y} : Obj) := by decide +kernel
    refine ⟨0,H x y z g hxy hxz hyz hg,fun p hp => ?_⟩
    fin_cases p <;> simp [D,hg] at hp ⊢
  have hc : ({x,y} : Obj).card = 2 := by simp [hxy]
  have hd : Disjoint ({x,y} : Obj) {z} := by simp [hxz,hyz,hxz.symm,hyz.symm]
  have p (i) (hi : Pair (v i) x y z) : Fits v D i 0 := by
    have h0 : Accept (v i) {x,y} ∅ := by
      rcases hi with hp|hp
      · exact Or.inl hp
      exact drop_left _ (by simp) (by simp : ({y} : Obj) ⊆ {x,y}) (by simp [hc,hxy]) hp.1
    have h1 : Accept (v i) {x,y} {z} := by
      rcases hi with hp|hp
      · exact drop_right _ hd (empty_subset _) (by simp) hp
      exact drop_left _ hd (by simp : ({y} : Obj) ⊆ {x,y}) (by simp [hc,hxy]) hp.2
    intro q
    fin_cases q
    · exact Or.inl le_rfl
    · exact h1
    · exact h0
    · exact h0
  have s (i) (hi : Single (v i) x y z) : Fits v D i 1 := by
    have h0 : Accept (v i) {z} ∅ := drop_left _ (by simp) (empty_subset _) (by simp [D]) le_rfl
    intro q
    fin_cases q
    · change Accept (v i) {z} {x,y}
      rcases hi with hx|hy
      · exact drop_right _ hd.symm (by simp : ({x} : Obj) ⊆ {x,y}) (by simp [hc,hxy]) hx
      exact drop_right _ hd.symm (by simp : ({y} : Obj) ⊆ {x,y}) (by simp [hc,hxy]) hy
    · exact Or.inl le_rfl
    · exact h0
    · exact h0
  have e (i) (hi : Empty (v i) x y) : Fits v D i 2 := by
    intro q
    fin_cases q
    · change Accept (v i) ∅ {x,y}
      rcases hi with hx|hy|hp
      · exact drop_right _ (by simp) (by simp : ({x} : Obj) ⊆ {x,y}) (by simp [hc,hxy]) hx
      · exact drop_right _ (by simp) (by simp : ({y} : Obj) ⊆ {x,y}) (by simp [hc,hxy]) hy
      exact Or.inl hp
    · exact drop_right _ (by simp : Disjoint (∅ : Obj) {z}) (empty_subset _) (by simp [D]) le_rfl
    · exact Or.inl le_rfl
    · exact Or.inl le_rfl
  rcases h with ⟨he,i,j,hij,hi,hj⟩|⟨hp,i,hi,hj⟩|⟨ht,i,hi,hj⟩
  · exact fill hs hij 0 1 2 3 (by decide) (p i hi) (s j hj)
      (fun k _ _ => e k (he k)) (fun k => e k (he k))
  · obtain ⟨j,hji⟩ := exists_ne i
    exact fill hs hji.symm 1 2 3 0 (by decide) (s i hi) (e j (hj j hji))
      (fun k hn _ => e k (hj k hn)) (fun k => p k (hp k))
  obtain ⟨j,hji⟩ := exists_ne i
  exact fill hs hji.symm 0 2 3 1 (by decide) (p i hi) (e j (hj j hji))
    (fun k hn _ => e k (hj k hn)) (fun k => s k (ht k))

lemma whole (hxy : x ≠ y) (hxz : x ≠ z) (i : Fin 3)
    (hp : v i ∅ ≤ v i {x,y}) (hl : ∀ j, v j {z,x} ≤ v j ∅) : Supported v := by
  let D : Slots 3 := ![univ,∅,∅,∅]
  have hs : Split D := by
    intro g
    refine ⟨0,by simp [D],fun p hp => ?_⟩
    fin_cases p <;> simp [D] at hp ⊢
  have h0 : Accept (v i) univ ∅ :=
    drop_left _ (by simp) (subset_univ _) (by simp [hxy]) hp
  have a : Fits v D i 0 := by
    intro q
    fin_cases q
    · exact Or.inl le_rfl
    · exact h0
    · exact h0
    · exact h0
  have b (j) : Fits v D j 1 := by
    have he : Accept (v j) ∅ univ :=
      drop_right _ (by simp) (subset_univ _) (by simp [hxz.symm]) (hl j)
    intro q
    fin_cases q
    · exact he
    · exact Or.inl le_rfl
    · exact Or.inl le_rfl
    · exact Or.inl le_rfl
  obtain ⟨j,hji⟩ := exists_ne i
  exact fill hs hji.symm 0 1 2 3 (by decide) a (b j) (fun k _ _ => b k) b

def Only (u : Row) (y : Fin 3) : Prop :=
  u ∅ ≤ u {y} ∧ ∀ x, x ≠ y → u {x} ≤ u ∅

lemma twin {i j : Fin 3} (hij : i ≠ j)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hi : Only (v i) y) (hj : Only (v j) y) (hord : v i {x} ≤ v i {z}) :
    Supported v := by
  have both (k) (hk : k = i ∨ k = j) : Only (v k) y := by
    rcases hk with rfl|rfl
    · exact hi
    · exact hj
  have own (k) (hk : k = i ∨ k = j) : Pair (v k) x y z :=
    Or.inr ⟨(both k hk).1,((both k hk).2 z hyz.symm).trans (both k hk).1⟩
  by_cases he : ∀ k, Empty (v k) x y
  · exact two hxy hxz hyz (Or.inl ⟨he,j,i,hij.symm,own j (Or.inr rfl),Or.inl hord⟩)
  obtain ⟨k,hk⟩ := not_forall.mp he
  have ik : i ≠ k := by rintro rfl; exact hk (Or.inl (hi.2 x hxy))
  have jk : j ≠ k := by rintro rfl; exact hk (Or.inl (hj.2 x hxy))
  have rest (t : Fin 3) (h : t ≠ k) : t = i ∨ t = j := by omega
  have hhigh : v k ∅ ≤ v k {x,y} := le_of_not_ge (fun h => hk (Or.inr (Or.inr h)))
  by_cases hs : Single (v k) x y z
  · refine two hxy hxz hyz (Or.inr (Or.inl ⟨?_,k,hs,fun t ht => Or.inl ((both t (rest t ht)).2 x hxy)⟩))
    intro t
    by_cases h : t = k
    · subst t; exact Or.inl hhigh
    exact own t (rest t h)
  have allS (t) : Single (v t) z x y := by
    left
    by_cases h : t = k
    · subst t; exact le_of_not_ge (fun h => hs (Or.inr h))
    exact ((both t (rest t h)).2 z hyz.symm).trans (both t (rest t h)).1
  have em (t) (ht : t ≠ k) : Empty (v t) z x := Or.inl ((both t (rest t ht)).2 z hyz.symm)
  by_cases hp : v k ∅ ≤ v k {z,x}
  · exact two hxz.symm hyz.symm hxy (Or.inr (Or.inr ⟨allS,k,Or.inl hp,em⟩))
  by_cases ht : ∀ t, v t {z,x} ≤ v t ∅
  · exact whole hxy hxz k hhigh ht
  push Not at ht
  obtain ⟨t,ht⟩ := ht
  obtain ⟨a,ha⟩ := exists_ne t
  refine two hxz.symm hyz.symm hxy (Or.inl ⟨?_,t,a,ha.symm,Or.inl ht.le,allS a⟩)
  intro b
  by_cases h : b = k
  · subst b; exact Or.inr (Or.inr (le_of_not_ge hp))
  exact em b h

def Can (u : Row) (x : Fin 3) : Prop :=
  u ∅ ≤ u {x} ∨ ∀ t, u {t} ≤ u ∅

set_option maxHeartbeats 1000000 in
lemma three (v : Values 3) : Supported v := by
  classical
  by_contra hno
  have different (i j y) (hij : i ≠ j) (hi : Only (v i) y) (hj : Only (v j) y) : False := by
    obtain ⟨x,z,hxy,hxz,hyz⟩ := (show ∀ y : Fin 3, ∃ x z, x ≠ y ∧ x ≠ z ∧ y ≠ z by decide) y
    rcases le_total (v i {x}) (v i {z}) with h|h
    · exact hno (twin hij hxy hxz hyz hi hj h)
    exact hno (twin hij hyz.symm hxz.symm hxy.symm hi hj h)
  have covered (x) : ∃ i, Can (v i) x := by
    by_contra! hn
    have neg (i) : v i {x} ≤ v i ∅ := le_of_not_ge fun h => hn i (Or.inl h)
    obtain ⟨y,z,hxy,hxz,hyz,ho⟩ :
        ∃ y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ v 0 {z} ≤ v 0 {y} := by
      obtain ⟨a,b,hxa,hxb,hab⟩ := (show ∀ x : Fin 3, ∃ a b, x ≠ a ∧ x ≠ b ∧ a ≠ b by decide) x
      rcases le_total (v 0 {b}) (v 0 {a}) with h|h
      · exact ⟨a,b,hxa,hxb,hab,h⟩
      exact ⟨b,a,hxb,hxa,hab.symm,h⟩
    have pos (i) : v i ∅ ≤ v i {y} ∨ v i ∅ ≤ v i {z} := by
      by_contra! bad
      apply hn i
      right
      intro t
      rcases (show t = x ∨ t = y ∨ t = z by omega) with e|e|e
      · rw [e]; exact neg i
      · rw [e]; exact bad.1.le
      · rw [e]; exact bad.2.le
    have hy : v 0 ∅ ≤ v 0 {y} := (pos 0).elim id (fun h => h.trans ho)
    by_cases h : ∃ j, j ≠ 0 ∧ v j ∅ ≤ v j {z}
    · obtain ⟨j,hj,h⟩ := h
      exact hno (two hxy hxz hyz (Or.inl ⟨fun i => Or.inl (neg i),0,j,hj.symm,
        Or.inr ⟨hy,ho⟩,Or.inl ((neg j).trans h)⟩))
    have hy' (j : Fin 3) (hj : j ≠ 0) : Only (v j) y := by
      have low : ¬v j ∅ ≤ v j {z} := fun b => h ⟨j,hj,b⟩
      refine ⟨(pos j).resolve_right low,fun t ht => ?_⟩
      rcases (show t = x ∨ t = z by omega) with e|e
      · rw [e]; exact neg j
      rw [e]; exact le_of_not_ge low
    exact different 1 2 y (by decide) (hy' 1 (by decide)) (hy' 2 (by decide))
  let N (i : Fin 3) := univ.filter fun x => Can (v i) x
  have hall (A : Finset (Fin 3)) : A.card ≤ (A.biUnion N).card := by
    by_contra! hlt
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
    have mem (i) (hi : i ∈ A) (x) (hx : Can (v i) x) : x ∈ A.biUnion N :=
      mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    have hp : 0 < (A.biUnion N).card := by
      by_cases h : ∃ x, v a ∅ ≤ v a {x}
      · obtain ⟨x,hx⟩ := h
        exact card_pos.mpr ⟨x,mem a ha x (Or.inl hx)⟩
      exact card_pos.mpr ⟨0,mem a ha 0 (Or.inr fun x => le_of_not_ge (fun hx => h ⟨x,hx⟩))⟩
    have hlt3 : A.card < 3 := by
      by_contra! hh
      have he : A = univ := eq_of_subset_of_card_le (subset_univ _) (by simpa using hh)
      have he' : A.biUnion N = univ := by
        refine Subset.antisymm (subset_univ _) (fun x _ => ?_)
        obtain ⟨i,hi⟩ := covered x
        exact mem i (by rw [he];simp) x hi
      rw [he',he] at hlt
      exact (lt_irrefl _ hlt)
    obtain ⟨y,hy⟩ := card_eq_one.mp (show (A.biUnion N).card = 1 by omega)
    obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < A.card by omega)
    have only (k) (hk : k ∈ A) : Only (v k) y := by
      have force (x) (hx : Can (v k) x) : x = y := by
        have h := mem k hk x hx
        rw [hy] at h
        exact mem_singleton.mp h
      have low (x) (hx : x ≠ y) : v k {x} ≤ v k ∅ :=
        le_of_not_ge fun h => hx (force x (Or.inl h))
      refine ⟨?_,low⟩
      by_contra! hn
      obtain ⟨x,hx⟩ := exists_ne y
      apply hx
      apply force
      right
      intro t
      by_cases e : t = y
      · rw [e]; exact hn.le
      exact low t e
    exact different i j y hij (only i hi) (only j hj)
  obtain ⟨a,ha,hN⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  let D : Slots 3 := ![{0},{1},{2},∅]
  have he (x : Fin 3) : D x.castSucc = {x} := by fin_cases x <;> rfl
  have hs : Split D := by
    intro x
    refine ⟨x.castSucc,by simp [he],fun p hp => ?_⟩
    fin_cases p <;> fin_cases x <;> simp [D] at hp ⊢
  refine hno (reserve hs (fun i => (a i).castSucc) ((Fin.castSucc_injective _).comp ha) 3
    (fun i => Fin.castSucc_ne_last (a i)) ?_ ?_)
  · intro i p
    rw [he]
    have hc : Can (v i) (a i) := (mem_filter.mp (hN i)).2
    have hsingle (z : Fin 3) : Accept (v i) {a i} {z} := by
      by_cases e : a i = z
      · rw [e]; exact Or.inl le_rfl
      have hd : Disjoint ({a i} : Obj) {z} := by simp [e]
      rcases hc with h|h
      · exact drop_right _ hd (empty_subset _) (by simp) h
      exact drop_left _ hd (empty_subset _) (by simp) (h z)
    fin_cases p
    · exact hsingle 0
    · exact hsingle 1
    · exact hsingle 2
    · exact drop_left _ (by simp : Disjoint ({a i} : Obj) ∅) (empty_subset _) (by simp [D]) le_rfl
  intro i p
  have hsingle (z : Fin 3) : Accept (v i) ∅ {z} :=
    drop_right _ (by simp) (empty_subset _) (by simp [D]) le_rfl
  fin_cases p
  · exact hsingle 0
  · exact hsingle 1
  · exact hsingle 2
  · exact Or.inl le_rfl

end Tiny

theorem tiny {m : ℕ} (hm : m ≤ 3) (v : Values m) : Supported v := by
  let R (T : Finset (Fin 3)) := univ.filter fun x : Fin m => Fin.castLE hm x ∈ T
  have hmem (x : Fin m) (T) : x ∈ R T ↔ Fin.castLE hm x ∈ T := by simp [R]
  have he (T : Finset (Fin 3)) (x : Fin m) : R (T.erase (Fin.castLE hm x)) = (R T).erase x := by
    ext y
    simp [hmem]
  obtain ⟨B,hB,hR⟩ := Tiny.three (fun i T => v i (R T))
  refine ⟨fun p => R (B p),fun x => ?_,fun s => ?_⟩
  · simpa only [hmem] using hB (Fin.castLE hm x)
  obtain ⟨a,ha,hs,h⟩ := hR s
  refine ⟨a,ha,hs,fun i p => ?_⟩
  rcases h i p with good|⟨g,hg,good⟩
  · exact Or.inl good
  change v i (R ((B p).erase g)) ≤ v i (R ((B (a i)).erase g)) at good
  by_cases hx : ∃ x : Fin m, Fin.castLE hm x = g
  · obtain ⟨x,rfl⟩ := hx
    refine Or.inr ⟨x,?_,?_⟩
    · simpa only [mem_union,hmem] using hg
    rw [he,he] at good
    exact good
  have eq (T : Finset (Fin 3)) : R (T.erase g) = R T := by
    ext x
    rw [hmem,hmem,mem_erase,and_iff_right (show Fin.castLE hm x ≠ g from fun h => hx ⟨x,h⟩)]
  rw [eq,eq] at good
  exact Or.inl good
end EfBalanced

open EfBalanced in
theorem ef1_four_tiny_secretive {m : ℕ} (hm : m ≤ 3) (v : Values m) :
    Supported v := by
  exact tiny hm v
