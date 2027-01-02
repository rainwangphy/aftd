import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxEnvyFreeParetoRound
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods

/-!
# efx_ordered_pair_lift

Topic: fair_division   Node: 74628c81d9af

Provenance: helper lemma. OP-7, IN-4019. General completion question following efx_envy_free_pareto_round, step 72. Compare arXiv:2612.45371, Theorem 11 on three agents with two reference bundles, and arXiv:2503.01368 on extension with fixed goods. Construction suggested by experiment 102737.

Given positive additive utilities on m goods for n agents and an arbitrary ranking, add two goods per agent and assign these new pairs. Values remain positive and the original m goods retain their values. The partial assignment is strictly envy-free, each holder prefers her bundle to the whole remaining pool, and it is Pareto efficient over its multiset of sizes. Every complete EFX allocation retaining these pairs induces EFX on the remaining goods with no earlier row envying a later one.
-/

set_option maxHeartbeats 1000000
namespace EfxStair
open EfxRound EfxTwin Finset
variable {n m : ℕ}

abbrev Code (n m : ℕ) := Fin m ⊕ (Fin n × Bool)
abbrev Packets (n m : ℕ) := Code n m ≃ Fin (m + n*2)
variable (e : Packets n m) (r : Fin n → ℕ) (u : Fin n → Fin m → ℝ) (δ : ℝ)

def old (i : Fin n) := ({e (.inr (i,false)), e (.inr (i,true))} : Finset _)
def free (x : Fin m) := e (.inl x)
def pool := univ.image (free e)

noncomputable def big (i : Fin n) := additive_valuation (u i) univ + 5
noncomputable def price (i : Fin n) (g : Fin (m+n*2)) : ℝ :=
  match e.symm g with
  | .inl x => u i x
  | .inr (j,b) => if i = j then big u i else
      if r i < r j then (if b then δ else 2*big u i - 2*δ) else big u i - δ

lemma separation {α : Type} [Fintype α] (f : α → ℝ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ a, 0 < f a → 2*d < f a := by
  classical
  suffices ∀ D : Finset α, ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ a ∈ D, 0 < f a → 2*d < f a by
    simpa using this univ
  intro D
  induction D using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert x D _ ih =>
    obtain ⟨d,h,p,k⟩ := ih
    by_cases hx : 0 < f x
    · refine ⟨min d (f x / 3),lt_min h (by linarith),(min_le_left _ _).trans p,?_⟩
      intro a ha ga
      rcases mem_insert.mp ha with ha|m
      · subst a
        linarith only [ga,min_le_right d (f x/3)]
      linarith only [k a m ga,min_le_left d (f x/3)]
    refine ⟨d,h,p,?_⟩
    intro a ha ga
    rcases mem_insert.mp ha with rfl|m
    · exact (hx ga).elim
    exact k a m ga

lemma gap :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ i S T, additive_valuation (u i) S ≤
      additive_valuation (u i) T + 2*d → additive_valuation (u i) S ≤ additive_valuation (u i) T := by
  obtain ⟨d,hd,sm,h⟩ := separation (fun z : Fin n × Finset (Fin m) × Finset (Fin m) =>
    additive_valuation (u z.1) z.2.1 - additive_valuation (u z.1) z.2.2)
  refine ⟨d,hd,sm,?_⟩
  intro i S T h0
  by_contra! high
  have w := h (i,S,T) (sub_pos.mpr high)
  dsimp at w
  linarith only [h0,w]

lemma freeInj : Function.Injective (free e) := fun _ _ eq => Sum.inl.inj (e.injective eq)

lemma poolSize : (pool e).card = m := by
  rw [pool,card_image_of_injective _ (freeInj _),card_univ,Fintype.card_fin]

lemma distinct (i : Fin n) : e (.inr (i,false)) ≠ e (.inr (i,true)) := by simp

lemma two (i : Fin n) : (old e i).card = 2 := by simp [old]

lemma apart : is_partial_allocation (old e) := by
  intro i j h
  simp [old, Finset.disjoint_left,h]

lemma outside (i) : Disjoint (pool e) (old e i) := by
  simp [pool,free,old,Finset.disjoint_left]

lemma all (g) : g ∈ pool e ∨ ∃ i, g ∈ old e i := by
  obtain ⟨x,rfl⟩ := e.surjective g
  rcases x with a|⟨i,b⟩
  · exact .inl (mem_image.mpr ⟨a,mem_univ _,rfl⟩)
  · right
    use i
    cases b <;> simp [old]

lemma amount {u : Fin n → Fin m → ℝ} (hu : ∀ i g, 0 ≤ u i g) (i : Fin n) :
    5 ≤ big u i := by
  have h : 0 ≤ additive_valuation (u i) univ := sum_nonneg fun g _ => hu i g
  unfold big
  linarith

lemma amount' {u : Fin n → Fin m → ℝ} (hu : ∀ i g, 0 ≤ u i g) (i : Fin n) (x : Fin m) :
    u i x < big u i := by
  have h : u i x ≤ additive_valuation (u i) univ :=
    single_le_sum (f:=u i) (fun g _ => hu i g) (mem_univ x)
  unfold big
  linarith

lemma pos (hu : ∀ i g, 0 < u i g) (hd : 0 < δ) (small : δ ≤ 1) :
    ∀ i g, 0 < price e r u δ i g := by
  intro i g
  have := amount (fun i g => (hu i g).le) i
  obtain ⟨x,rfl⟩ := e.surjective g
  rcases x with a|⟨j,b⟩
  · simpa [price] using hu i a
  · simp only [price,Equiv.symm_apply_apply]
    split_ifs <;> linarith

lemma paid (i) : additive_valuation (price e r u δ i) (old e i) = 2*big u i := by
  simp [old,additive_valuation,price,two_mul]

lemma seen {i j} (ne : i ≠ j) :
    additive_valuation (price e r u δ i) (old e j) =
      if r i < r j then 2*big u i - δ else 2*big u i - 2*δ := by
  simp [old,additive_valuation,price,ne]
  split <;> ring

lemma rigid (hu : ∀ i g, 0 ≤ u i g) (hd : 0 < δ)
    (Y : Fin n → Finset (Fin (m+n*2))) (dy : is_partial_allocation Y)
    (sz : ∀ i, (Y i).card = 2)
    (ok : ∀ i, additive_valuation (price e r u δ i) (old e i) ≤
        additive_valuation (price e r u δ i) (Y i)) : Y = old e := by
  by_contra bad
  obtain ⟨i,ne⟩ := Function.ne_iff.mp bad
  let A := univ.filter (fun j => Y j ≠ old e j)
  obtain ⟨j,hj,top⟩ := A.exists_max_image r ⟨i,mem_filter.mpr ⟨mem_univ _,ne⟩⟩
  have diff : Y j ≠ old e j := (mem_filter.mp hj).2
  have cheap : ∀ g ∈ Y j, g ∉ old e j → price e r u δ j g < big u j := by
    intro g h ng
    obtain ⟨x,rfl⟩ := e.surjective g
    rcases x with a|⟨k,b⟩
    · simpa [price] using amount' hu j a
    have jk : j ≠ k := by
      rintro rfl
      cases b <;> simp [old] at ng
    have gt : ¬r j < r k := by
      intro lt
      have no : Y k = old e k := by
        by_contra h
        exact lt.not_ge (top k (mem_filter.mpr ⟨mem_univ _,h⟩))
      apply disjoint_left.mp (dy j k jk) h
      rw [no]
      cases b <;> simp [old]
    simp [price,jk,gt,hd]
  have le : ∀ g ∈ Y j, price e r u δ j g ≤ big u j := by
    intro g hg
    by_cases p : g ∈ old e j
    · simp only [old,mem_insert,mem_singleton] at p
      rcases p with rfl|rfl <;> simp [price]
    exact (cheap g hg p).le
  obtain ⟨g,hg,ng⟩ : ∃ g ∈ Y j, g ∉ old e j := by
    by_contra! h
    exact diff (eq_of_subset_of_card_le (fun g hg => h g hg) (by rw [sz,two]))
  have less := sum_lt_sum le ⟨g,hg,cheap g hg ng⟩
  rw [sum_const,sz,nsmul_eq_mul,Nat.cast_ofNat] at less
  exact less.not_ge ((paid e r u δ j).symm.trans_le (ok j))

lemma keep (σ : Fin (m+n*2) → Fin n) (fix : ∀ i, old e i ⊆ bundle_of σ i)
    (i j : Fin n) :
    additive_valuation (price e r u δ i) (bundle_of σ j) =
      additive_valuation (price e r u δ i) (old e j) +
        additive_valuation (u i) (bundle_of (σ ∘ free e) j) := by
  let B := (bundle_of (σ ∘ free e) j).image (free e)
  have sub : B ⊆ pool e := image_subset_image (subset_univ _)
  have eq : bundle_of σ j = old e j ∪ B := by
    ext g
    constructor
    · intro h
      rcases all e g with h'|⟨k,hk⟩
      · obtain ⟨x,_,rfl⟩ := mem_image.mp h'
        exact mem_union_right _ (mem_image.mpr ⟨x,by simpa [bundle_of] using h,rfl⟩)
      have t : k = j := (mem_filter.mp (fix k hk)).2.symm.trans (mem_filter.mp h).2
      exact mem_union_left _ (t ▸ hk)
    · intro h
      rcases mem_union.mp h with a|a
      · exact fix j a
      obtain ⟨x,hx,rfl⟩ := mem_image.mp a
      simpa [bundle_of] using hx
  rw [eq,additive_valuation,sum_union ((outside e j).symm.mono_right sub)]
  unfold B
  rw [sum_image (freeInj e).injOn]
  simp [price,free,additive_valuation]

lemma restriction (small : ∀ i S T, additive_valuation (u i) S ≤
      additive_valuation (u i) T + 2*δ → additive_valuation (u i) S ≤ additive_valuation (u i) T)
    (hd : 0 < δ) (σ : Fin (m+n*2) → Fin n)
    (h : is_efx_goods (price e r u δ) σ) (fix : ∀ i, old e i ⊆ bundle_of σ i) :
    is_efx_goods u (σ ∘ free e) ∧
    ∀ i j, r i < r j → additive_valuation (u i) (bundle_of (σ ∘ free e) j) ≤
      additive_valuation (u i) (bundle_of (σ ∘ free e) i) := by
  have test (i j : Fin n) (ne : i ≠ j) (g) (hg : g ∈ bundle_of σ j) :
      additive_valuation (price e r u δ i) (old e j) +
        additive_valuation (u i) (bundle_of (σ ∘ free e) j) ≤
      2*big u i + additive_valuation (u i) (bundle_of (σ ∘ free e) i) +
        price e r u δ i g := by
    rw [← keep e r u δ σ fix i j, ← paid e r u δ i, ← keep e r u δ σ fix i i]
    have eq := sum_erase_add (bundle_of σ j) (price e r u δ i) hg
    change additive_valuation _ _ + _ = additive_valuation _ _ at eq
    exact eq.symm.trans_le (add_le_add_left (h i j ne g hg) _)
  constructor
  · intro i j ne x hx
    have t := test i j ne (free e x) (by simpa [bundle_of] using hx)
    have a : price e r u δ i (free e x) = u i x := by simp [free,price]
    rw [a,seen e r u δ ne] at t
    have z := sum_erase_add (bundle_of (σ ∘ free e) j) (u i) hx
    change additive_valuation (u i) ((bundle_of (σ ∘ free e) j).erase x) + u i x =
      additive_valuation (u i) (bundle_of (σ ∘ free e) j) at z
    apply small
    split at t <;> linarith only [hd,z,t]
  · intro i j lt
    have ne : i ≠ j := fun e => lt.ne (congrArg r e)
    have t := test i j ne (e (.inr (j,true))) (fix j (by simp [old]))
    have a : price e r u δ i (e (.inr (j,true))) = δ := by simp [price,ne,lt]
    rw [a,seen e r u δ ne,if_pos lt] at t
    apply small
    linarith only [t]

end EfxStair
open Finset EfxRound EfxStair

theorem efx_ordered_pair_lift {m n : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 < u i g) (r : Fin n → ℕ) :
    ∃ (v : Fin n → Fin (m+n*2) → ℝ) (X : Fin n → Finset (Fin (m+n*2)))
        (U : Finset (Fin (m+n*2))) (p : Fin m → Fin (m+n*2)),
      (∀ i g, 0 < v i g) ∧ is_partial_allocation X ∧ (∀ i, (X i).card = 2) ∧
      U.card = m ∧ (∀ i, Disjoint U (X i)) ∧ (∀ g, g ∈ U ∨ ∃ i, g ∈ X i) ∧
      Function.Injective p ∧ U = univ.image p ∧ (∀ i g, v i (p g) = u i g) ∧
      (∀ i j, i ≠ j → additive_valuation (v i) (X j) < additive_valuation (v i) (X i)) ∧
      (∀ i, additive_valuation (v i) U < additive_valuation (v i) (X i)) ∧
      FullEff v X univ ∧
      ∀ σ, is_efx_goods v σ → (∀ i, X i ⊆ bundle_of σ i) →
        is_efx_goods u (σ ∘ p) ∧
        ∀ i j, r i < r j → additive_valuation (u i) (bundle_of (σ ∘ p) j) ≤
          additive_valuation (u i) (bundle_of (σ ∘ p) i) := by
  let e : Packets n m := Fintype.equivFinOfCardEq (by simp [EfxStair.Code])
  obtain ⟨δ,hd,sm,gap'⟩ := gap u
  have hn (i x) := (hu i x).le
  refine ⟨price e r u δ,old e,pool e,free e,pos e r u δ hu hd sm,apart e,two e,poolSize e,
    outside e,EfxStair.all e,freeInj e,rfl,?_,?_,?_,?_,restriction e r u δ gap' hd⟩
  · intro i g
    simp [price,free]
  · intro i j ne
    rw [paid,seen e r u δ ne]
    split <;> linarith
  · intro i
    rw [paid,pool,additive_valuation,sum_image (freeInj e).injOn]
    have z := amount hn i
    unfold big at z ⊢
    simp only [price,free,Equiv.symm_apply_apply,additive_valuation] at *
    linarith
  · intro Y p d _ sz ge
    have eq := rigid e r u δ hn hd Y d (fun i => (sz i).trans (two e _)) ge
    rw [eq]
    exact fun _ => le_rfl
