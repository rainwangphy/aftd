import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubsidyIffDuplicateWelfare
import AFTD.Kb.GameTheoryEconomics.CommonRankBelowTopEfxEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# monotone_short_slots_efc_subsidies

Topic: fair_division   Node: 041ee7278561

Provenance: original. Related work: OP-4563. Reassignment via subsidy_iff_duplicate_welfare as in common_rank_below_top_efx_envy_freeable. Compare arXiv:2610.14994, Theorems 2.1 and 5.1. Experiments 85012 and 85124.

Let n agents have monotone nonnegative valuations for m indivisible goods. Fix natural numbers t and c with 0 < t < n, a specified group I of at most c−t agents, and a number of goods m between (n−t)(c+1)+t(t+1) and (n−t)(c+1)+tc inclusive. There exists a complete allocation with nonnegative subsidies eliminating envy. Exactly t agents receive at most c goods each and everyone else gets c+1. From each bundle one can remove a common set of at most c goods so that all t recipients of the smaller bundles and all members of I value the remainder no more than their own untrimmed bundle, before subsidies.
-/

section
open Finset

namespace Guard

/-- Payments on agents supporting a prescribed optimal slot assignment. -/
lemma solidPrices {n : ℕ} (w : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n))
    (hπ : ∀ ρ : Equiv.Perm (Fin n), (∑ j, w (ρ j) j) ≤ ∑ j, w (π j) j) :
    ∃ p : Fin n → ℝ, ∀ j i, w i j + p i ≤ w (π j) j + p (π j) := by
  classical
  let v := fun j i => w i j
  let W := fun d : Fin n → Fin n => ∑ j, v j (d j)
  obtain ⟨d, _, hd⟩ := exists_max_image univ W ⟨id, mem_univ _⟩
  obtain ⟨τ, r, _, he⟩ := (subsidy_iff_duplicate_welfare v (W d - W id)).mpr (by
    intro _ _ g _
    refine ⟨Equiv.refl _, ?_⟩
    change W g ≤ W id + (W d - W id)
    linarith only [hd g (mem_univ _)])
  let p := fun i => r (τ.symm i)
  have upper (j i) : w i j + p i ≤ w (τ j) j + p (τ j) := by
    simpa only [v, p, Equiv.apply_symm_apply, Equiv.symm_apply_apply] using he j (τ.symm i)
  refine ⟨p, ?_⟩
  intro j i
  refine (upper j i).trans ?_
  by_contra! h
  have hs : (∑ b, (w (π b) b + p (π b))) < ∑ b, (w (τ b) b + p (τ b)) :=
    sum_lt_sum (fun b _ => upper b (π b)) ⟨j, mem_univ _, h⟩
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp π p, Equiv.sum_comp τ p] at hs
  linarith only [hs, hπ τ]

/-- On replacing dummy slots, if every old dummy recipient has nonnegative
value on every replacement then every new dummy recipient gets nonnegative value. -/
lemma solid {n : ℕ} (w z : Fin n → Fin n → ℝ) (D : Finset (Fin n))
    (π σ : Equiv.Perm (Fin n))
    (hw : ∀ i j, j ∈ D → w i j = 0)
    (hz : ∀ i j, j ∉ D → z i j = w i j)
    (hπ : ∀ ρ : Equiv.Perm (Fin n), (∑ j, w (ρ j) j) ≤ ∑ j, w (π j) j)
    (hσ : ∀ ρ : Equiv.Perm (Fin n), (∑ j, z (ρ j) j) ≤ ∑ j, z (σ j) j)
    (hh : ∀ k ∈ D, ∀ j ∈ D, 0 ≤ z (π k) j) :
    ∀ j ∈ D, 0 ≤ z (σ j) j := by
  classical
  obtain ⟨p, hp⟩ := solidPrices w π hπ
  obtain ⟨q, hq⟩ := solidPrices z σ hσ
  intro j hj
  obtain ⟨k, hk, hmax⟩ := exists_max_image D (fun b => q (π b) - p (π b)) ⟨j, hj⟩
  let a := q (π k) - p (π k)
  let f := fun i => max (q i - p i) a
  have low (b) (hb : b ∈ D) : f (π b) ≤ a := max_le (hmax b hb) le_rfl
  -- Outside D the change in payments increases weakly along each reassignment.
  have up (b) : f (π b) ≤ f (σ b) := by
    by_cases hb : b ∈ D
    · exact (low b hb).trans (le_max_right _ _)
    have hw' := hp b (σ b)
    have hz' := hq b (π b)
    rw [hz (π b) b hb, hz (σ b) b hb] at hz'
    unfold f
    exact max_le_max (by linarith only [hw', hz']) le_rfl
  by_contra! hbad
  have hw' := hp k (σ j)
  rw [hw (σ j) k hk, hw (π k) k hk] at hw'
  have gt : a < q (σ j) - p (σ j) := by
    unfold a
    linarith only [hw', hq j (π k), hh k hk j hj, hbad]
  have strict : f (π j) < f (σ j) :=
    lt_of_le_of_lt (low j hj) (lt_of_lt_of_le gt (le_max_left _ _))
  have hs : (∑ b, f (π b)) < ∑ b, f (σ b) :=
    sum_lt_sum (fun b _ => up b) ⟨j, mem_univ _, strict⟩
  rw [Equiv.sum_comp π f, Equiv.sum_comp σ f] at hs
  exact lt_irrefl _ hs

end Guard
end

section
open Finset

namespace Guard

-- Matchings on a common set of rows can be exchanged simultaneously.
lemma splicePerm {n : ℕ} (P Q : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (h : S.image P = S.image Q) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i, τ i = if i ∈ S then P i else Q i := by
  classical
  let f (i : Fin n) := if i ∈ S then P i else Q i
  have same (i : Fin n) : f i ∈ S.image Q ↔ i ∈ S := by
    constructor
    · intro hi
      by_contra out
      rw [show f i = Q i from if_neg out] at hi
      obtain ⟨j,hj,e⟩ := mem_image.mp hi
      exact out (Q.injective e ▸ hj)
    · intro hi
      rw [← h, show f i = P i from if_pos hi]
      exact mem_image_of_mem _ hi
  have inj : Function.Injective f := by
    intro i j he
    have hm : i ∈ S ↔ j ∈ S := by rw [← same i, ← same j, he]
    by_cases hi : i ∈ S
    · apply P.injective
      simpa only [f, if_pos hi, if_pos (hm.mp hi)] using he
    · apply Q.injective
      simpa only [f, if_neg hi, if_neg (mt hm.mpr hi)] using he
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), fun _ => rfl⟩

-- Follow the alternating path from j, stopping before the next dummy slot.
-- Swapping the old dummy assignments at the two ends closes up the path.
lemma closePath {n : ℕ} (π σ : Equiv.Perm (Fin n)) (D : Finset (Fin n))
    (j : Fin n) (hj : j ∈ D) :
    ∃ (S : Finset (Fin n)) (k : Fin n), j ∈ S ∧ k ∈ D ∧
      (∀ x ∈ S, x ∈ D → x = j) ∧
      S.image ((Equiv.swap j k).trans π) = S.image σ := by
  classical
  let r (x y : Fin n) := σ x = π y ∧ y ∉ D
  let S := univ.filter (Relation.ReflTransGen r j)
  have reach (x : Fin n) : x ∈ S ↔ Relation.ReflTransGen r j x :=
    ⟨fun hx => (mem_filter.mp hx).2, fun hx => mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have start : j ∈ S := (reach j).mpr .refl
  have prev (y : Fin n) (hy : y ∈ S) (hne : y ≠ j) :
      y ∉ D ∧ π y ∈ S.image σ := by
    obtain ⟨x,hx,he,hout⟩ :=
      (Relation.ReflTransGen.cases_tail ((reach y).mp hy)).resolve_left hne
    exact ⟨hout,mem_image.mpr ⟨x,(reach x).mpr hx,he⟩⟩
  have exitD : ∃ k ∈ D, π k ∈ S.image σ := by
    by_contra absent
    have sub : S.image σ ⊆ (S.erase j).image π := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      let y := π.symm (σ x)
      have e : π y = σ x := π.apply_symm_apply _
      have hy : y ∉ D := fun h => absent ⟨y,h,mem_image.mpr ⟨x,hx,e.symm⟩⟩
      have mem : y ∈ S := (reach y).mpr (((reach x).mp hx).tail ⟨e.symm,hy⟩)
      exact mem_image.mpr ⟨y,mem_erase.mpr ⟨fun h => hy (h.symm ▸ hj),mem⟩,e⟩
    have bound := card_le_card sub
    rw [card_image_of_injective _ σ.injective,card_image_of_injective _ π.injective] at bound
    exact (not_le_of_gt (card_erase_lt_of_mem start)) bound
  obtain ⟨k,hk,he⟩ := exitD
  refine ⟨S,k,start,hk,fun x hx h => by
    by_contra ne
    exact (prev x hx ne).1 h,?_⟩
  apply eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    change π (Equiv.swap j k x) ∈ S.image σ
    by_cases h : x = j
    · rw [h,Equiv.swap_apply_left]
      exact he
    have xk : x ≠ k := fun e => (prev x hx h).1 (e.symm ▸ hk)
    rw [Equiv.swap_apply_of_ne_of_ne h xk]
    exact (prev x hx h).2
  · rw [card_image_of_injective _ σ.injective,
        card_image_of_injective _ ((Equiv.swap j k).trans π).injective]

lemma grow {n : ℕ} (w z : Fin n → Fin n → ℝ) (D : Finset (Fin n)) (a : Fin n)
    (ha : a ∈ D) (π : Equiv.Perm (Fin n)) (hw : ∀ i j, j ∈ D → w i j = 0)
    (hz : ∀ i j, j ≠ a → z i j = w i j)
    (hπ : ∀ ρ : Equiv.Perm (Fin n), (∑ j, w (ρ j) j) ≤ ∑ j, w (π j) j) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ ρ : Equiv.Perm (Fin n), (∑ j, z (ρ j) j) ≤ ∑ j, z (σ j) j) ∧
      ∀ j ∈ D.erase a, ∃ k ∈ D, σ j = π k := by
  classical
  let W (ρ : Equiv.Perm (Fin n)) := ∑ j, w (ρ j) j
  let Z (ρ : Equiv.Perm (Fin n)) := ∑ j, z (ρ j) j
  let good (ρ : Equiv.Perm (Fin n)) :=
    (D.erase a).filter fun j => ∃ k ∈ D, ρ j = π k
  let A := univ.filter fun ρ => ∀ τ, Z τ ≤ Z ρ
  have init : A.Nonempty := by
    obtain ⟨ρ,_,best⟩ := exists_max_image univ Z univ_nonempty
    exact ⟨ρ,mem_filter.mpr ⟨mem_univ _,fun τ => best τ (mem_univ _)⟩⟩
  obtain ⟨σ,hσ,hmax⟩ := exists_max_image A (fun ρ => (good ρ).card) init
  have opt : ∀ ρ, Z ρ ≤ Z σ := (mem_filter.mp hσ).2
  refine ⟨σ,opt,?_⟩
  intro j hj
  by_contra bad
  obtain ⟨ja,jD⟩ := mem_erase.mp hj
  obtain ⟨S,k,start,hk,onlyJ,he⟩ := closePath π σ D j jD
  let P := (Equiv.swap j k).trans π
  have old : W P = W π := by
    unfold W
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ D
    · rw [hw _ x hx,hw _ x hx]
    have xj : x ≠ j := fun e => hx (e.symm ▸ jD)
    have xk : x ≠ k := fun e => hx (e.symm ▸ hk)
    change w (π (Equiv.swap j k x)) x = _
    rw [Equiv.swap_apply_of_ne_of_ne xj xk]
  obtain ⟨τ,ht⟩ := splicePerm P σ S he
  obtain ⟨υ,hu⟩ := splicePerm σ P S he.symm
  have total : Z τ + W υ = Z σ + W P := by
    unfold Z W
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [ht x,hu x]
    by_cases hx : x ∈ S
    · have xa : x ≠ a := fun e => ja ((onlyJ x hx (e.symm ▸ ha)).symm.trans e)
      rw [if_pos hx,if_pos hx,hz _ x xa,hz _ x xa,add_comm]
    · rw [if_neg hx,if_neg hx]
  have hτ : τ ∈ A := by
    refine mem_filter.mpr ⟨mem_univ _,fun ρ => (opt ρ).trans ?_⟩
    have bound : W υ ≤ W π := hπ υ
    linarith only [total,bound,old]
  have gain : good σ ⊂ good τ := by
    constructor
    · intro x hx
      obtain ⟨hxd,hgood⟩ := mem_filter.mp hx
      have out : x ∉ S := by
        intro h
        have e := onlyJ x h (mem_erase.mp hxd).2
        exact bad (e ▸ hgood)
      refine mem_filter.mpr ⟨hxd,?_⟩
      rw [ht x,if_neg out]
      exact hgood
    · intro sub
      have hit : j ∈ good τ := by
        refine mem_filter.mpr ⟨hj,k,hk,?_⟩
        rw [ht j,if_pos start]
        change π (Equiv.swap j k j) = π k
        rw [Equiv.swap_apply_left]
      exact bad (mem_filter.mp (sub hit)).2
  exact (not_le_of_gt (card_lt_card gain)) (hmax τ hτ)

end Guard
end

section
open Finset

namespace Guard

/-- Within a pool of goods, maximize the total singleton value of disjoint
reservations for the active agents. An unused good cannot improve any row. -/
lemma localReserve {n m t : ℕ} (I : Finset (Fin n)) (P : Finset (Fin m))
    (ht : 0 < t) (hm : I.card * t ≤ P.card) (v : Fin n → Fin m → ℝ) :
    ∃ (S : Fin n → Finset (Fin m)) (M : Fin n → ℝ),
      (∀ i ∈ I, S i ⊆ P ∧ (S i).card = t) ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (S i) (S j)) ∧
      (∀ i ∈ I, ∀ g ∈ S i, M i ≤ v i g) ∧
      ∀ i ∈ I, ∀ g ∈ P, (∀ j ∈ I, g ∉ S j) → v i g ≤ M i := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥I × Fin t) (β := ↥P)
    (by rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_coe]; exact hm)
  let w := fun (i : ↥I) (g : ↥P) => v i.val g.val
  let W := fun f : (↥I × Fin t) ↪ ↥P => ∑ x, w x.1 (f x)
  obtain ⟨f, _, best⟩ := exists_max_image univ W ⟨e, mem_univ _⟩
  let B := fun i : ↥I => univ.image fun b : Fin t => (f (i, b)).val
  let S := fun i : Fin n => if hi : i ∈ I then B ⟨i, hi⟩ else ∅
  have nt : (univ : Finset (Fin t)).Nonempty := ⟨⟨0, ht⟩, mem_univ _⟩
  choose a _ha small using fun i : ↥I =>
    exists_min_image univ (fun b : Fin t => w i (f (i, b))) nt
  let L := fun i : ↥I => w i (f (i, a i))
  let M := fun i : Fin n => if hi : i ∈ I then L ⟨i, hi⟩ else 0
  have inj {x y : ↥I × Fin t} (h : (f x).val = (f y).val) : x = y :=
    f.injective (Subtype.ext h)
  refine ⟨S, M, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [S, dif_pos hi]
    constructor
    · intro g hg
      obtain ⟨b, _, rfl⟩ := mem_image.mp hg
      exact (f (⟨i, hi⟩, b)).property
    · have row : Function.Injective (fun b : Fin t => (f (⟨i, hi⟩, b)).val) :=
        fun _ _ h => congrArg Prod.snd (inj h)
      unfold B
      rw [card_image_of_injective _ row, card_univ, Fintype.card_fin]
  · intro i hi j hj ne
    simp only [S, dif_pos hi, dif_pos hj]
    apply disjoint_left.mpr
    intro g gi gj
    obtain ⟨b, _, eb⟩ := mem_image.mp gi
    obtain ⟨c, _, ec⟩ := mem_image.mp gj
    exact ne (congrArg (fun x : ↥I × Fin t => x.1.val) (inj (eb.trans ec.symm)))
  · intro i hi g hg
    simp only [S, dif_pos hi] at hg
    simp only [M, dif_pos hi]
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hg
    exact small ⟨i, hi⟩ b hb
  · intro i hi g gp hg
    simp only [M, dif_pos hi]
    let z : ↥P := ⟨g, gp⟩
    have free (x : ↥I × Fin t) : f x ≠ z := by
      intro eq
      apply hg x.1.val x.1.property
      simp only [S, dif_pos x.1.property]
      exact mem_image.mpr ⟨x.2, mem_univ _, congrArg Subtype.val eq⟩
    let j : ↥I := ⟨i, hi⟩
    let x : ↥I × Fin t := (j, a j)
    let d := f.trans (Equiv.swap (f x) z).toEmbedding
    by_contra! h
    have gain : w x.1 (f x) < w x.1 (d x) := by
      rw [show d x = z from Equiv.swap_apply_left _ _]
      exact h
    apply (best d (mem_univ _)).not_gt
    change (∑ y, w y.1 (f y)) < ∑ y, w y.1 (d y)
    refine sum_lt_sum ?_ ⟨x, mem_univ _, gain⟩
    intro y _
    by_cases hy : y = x
    · subst y
      exact gain.le
    have fixed : d y = f y :=
      Equiv.swap_apply_of_ne_of_ne (fun hxy => hy (f.injective hxy)) (free y)
    exact le_of_eq (congrArg (w y.1) fixed.symm)

end Guard
end

section
open Finset

namespace Guard

/-- Extend a disjoint family inside the pool to a partition while respecting the cap. -/
lemma fillExtend {n m c : ℕ} (D : Finset (Fin n)) (P : Finset (Fin m))
    (W : Fin n → Finset (Fin m)) (hp : P.card ≤ D.card * c)
    (hw : ∀ j ∈ D, W j ⊆ P ∧ (W j).card ≤ c)
    (dw : ∀ j ∈ D, ∀ k ∈ D, j ≠ k → Disjoint (W j) (W k)) :
    ∃ T : Fin n → Finset (Fin m), (∀ j ∈ D, T j ⊆ P ∧ (T j).card ≤ c) ∧
      (∀ j ∈ D, W j ⊆ T j) ∧
      (∀ j ∈ D, ∀ k ∈ D, j ≠ k → Disjoint (T j) (T k)) ∧
      ∀ g ∈ P, ∃ j ∈ D, g ∈ T j := by
  classical
  let ok (T : Fin n → Finset (Fin m)) :=
    (∀ j ∈ D, T j ⊆ P ∧ (T j).card ≤ c) ∧ (∀ j ∈ D, W j ⊆ T j) ∧
    (∀ j ∈ D, ∀ k ∈ D, j ≠ k → Disjoint (T j) (T k))
  let A := univ.filter ok
  have init : W ∈ A := mem_filter.mpr ⟨mem_univ _, hw, fun _ _ => Subset.rfl, dw⟩
  obtain ⟨T, ht, best⟩ := exists_max_image A (fun U => ∑ j ∈ D, (U j).card) ⟨W, init⟩
  obtain ⟨bound, keep, sep⟩ := (mem_filter.mp ht).2
  refine ⟨T, bound, keep, sep, ?_⟩
  intro g hg
  by_contra missing
  have fresh (i) (hi : i ∈ D) : g ∉ T i := fun h => missing ⟨i, hi, h⟩
  have proper : D.biUnion T ⊂ P := by
    constructor
    · intro x hx
      obtain ⟨i, hi, h⟩ := mem_biUnion.mp hx
      exact (bound i hi).1 h
    · exact fun h => missing (mem_biUnion.mp (h hg))
  have room : ∃ j ∈ D, (T j).card < c := by
    by_contra! full
    have total : (∑ _j ∈ D, c) ≤ ∑ j ∈ D, (T j).card := sum_le_sum full
    rw [sum_const, smul_eq_mul] at total
    have small := card_lt_card proper
    rw [card_biUnion (fun i hi k hk ne => sep i hi k hk ne)] at small
    exact (small.trans_le hp).not_ge total
  obtain ⟨j, hj, free⟩ := room
  let U (i : Fin n) := if i = j then insert g (T j) else T i
  have bump : U j = insert g (T j) := if_pos rfl
  have same (i) (hi : i ≠ j) : U i = T i := if_neg hi
  have inc (i) : T i ⊆ U i := by
    by_cases eq : i = j
    · subst i
      rw [bump]
      exact subset_insert _ _
    simpa only [same i eq] using (show T i ⊆ T i from Subset.rfl)
  have good : ok U := by
    refine ⟨?_, fun i hi => (keep i hi).trans (inc i), ?_⟩
    · intro i hi
      by_cases eq : i = j
      · subst i
        rw [bump, card_insert_of_notMem (fresh j hj)]
        exact ⟨insert_subset hg (bound j hj).1, free⟩
      rw [same i eq]
      exact bound i hi
    · intro i hi k hk ne
      by_cases ei : i = j
      · subst i
        rw [bump, same k ne.symm]
        exact disjoint_insert_left.mpr ⟨fresh k hk, sep j hj k hk ne⟩
      rw [same i ei]
      by_cases ek : k = j
      · subst k
        rw [bump]
        exact disjoint_insert_right.mpr ⟨fresh i hi, sep i hi j hj ne⟩
      rw [same k ek]
      exact sep i hi k hk ne
  have gain : (∑ i ∈ D, (T i).card) < ∑ i ∈ D, (U i).card := by
    refine sum_lt_sum (fun i _ => card_le_card (inc i)) ⟨j, hj, ?_⟩
    rw [bump, card_insert_of_notMem (fresh j hj)]
    exact Nat.lt_succ_self _
  exact gain.not_ge (best U (mem_filter.mpr ⟨mem_univ _, good⟩))

/-- Split the pool so that every part meets every prescribed set. -/
lemma fill {n m t c : ℕ} (D : Finset (Fin n)) (P : Finset (Fin m))
    (S : Fin n → Finset (Fin m)) (ht : 0 < t) (hd : D.card = t)
    (hc : t ≤ c) (hp : P.card ≤ t*c)
    (hs : ∀ i ∈ D, S i ⊆ P ∧ (S i).card = t)
    (ds : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (S i) (S j)) :
    ∃ T : Fin n → Finset (Fin m), (∀ j ∈ D, T j ⊆ P ∧ (T j).card ≤ c) ∧
      (∀ i ∈ D, ∀ j ∈ D, ((T j) ∩ S i).Nonempty) ∧
      (∀ j ∈ D, ∀ k ∈ D, j ≠ k → Disjoint (T j) (T k)) ∧
      ∀ g ∈ P, ∃ j ∈ D, g ∈ T j := by
  classical
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < D.card by rw [hd]; exact ht)
  let slot (j : Fin n) : ↥D := if h : j ∈ D then ⟨j, h⟩ else ⟨a, ha⟩
  have slot_eq (j) (hj : j ∈ D) : (slot j).val = j := by simp [slot, hj]
  let e (i : ↥D) : ↥D ≃ ↥(S i.val) :=
    Finset.equivOfCardEq (hd.trans (hs i.val i.property).2.symm)
  let W (j : Fin n) := univ.image fun i : ↥D => (e i (slot j)).val
  have bound (j) (_hj : j ∈ D) : W j ⊆ P ∧ (W j).card ≤ c := by
    constructor
    · intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact (hs i.val i.property).1 (e i (slot j)).property
    · unfold W
      apply card_image_le.trans
      rw [card_univ, Fintype.card_coe, hd]
      exact hc
  have sep (j) (hj : j ∈ D) (k) (hk : k ∈ D) (ne : j ≠ k) : Disjoint (W j) (W k) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨i, _, hi⟩ := mem_image.mp hx
    obtain ⟨l, _, hl⟩ := mem_image.mp hy
    by_cases eq : i = l
    · subst l
      have same : slot j = slot k := (e i).injective (Subtype.ext (hi.trans hl.symm))
      exact ne ((slot_eq j hj).symm.trans ((congrArg Subtype.val same).trans (slot_eq k hk)))
    have hdis := ds i.val i.property l.val l.property (fun h => eq (Subtype.ext h))
    have mi : x ∈ S i.val := by
      rw [← hi]
      exact (e i (slot j)).property
    have ml : x ∈ S l.val := by
      rw [← hl]
      exact (e l (slot k)).property
    exact disjoint_left.mp hdis mi ml
  obtain ⟨T, hT, keep, dis, cov⟩ := fillExtend D P W (c := c) (by rw [hd]; exact hp) bound sep
  refine ⟨T, hT, ?_, dis, cov⟩
  intro i hi j hj
  let r : ↥D := ⟨i, hi⟩
  refine ⟨(e r (slot j)).val, mem_inter.mpr ⟨keep j hj ?_, (e r (slot j)).property⟩⟩
  exact mem_image.mpr ⟨r, mem_univ _, rfl⟩

end Guard
end

section
open Finset

namespace Guard

/-- Give each slot a distinct representative of each prescribed set and of L. -/
lemma markers {n m : ℕ} (I J : Finset (Fin n)) (Q : Fin n → Finset (Fin m))
    (L : Finset (Fin m)) (hL : L.card = J.card)
    (hQ : ∀ i ∈ I, (Q i).card = J.card)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Q i) (Q j))
    (hl : ∀ i ∈ I, Disjoint (Q i) L) :
    ∃ B : Fin n → Finset (Fin m),
      (∀ j ∈ J, B j ⊆ L ∪ I.biUnion Q ∧ (B j).card = I.card+1) ∧
      (∀ j ∈ J, ∀ k ∈ J, j ≠ k → Disjoint (B j) (B k)) ∧
      (∀ j ∈ J, ((B j) ∩ L).Nonempty) ∧
      ∀ j ∈ J, ∀ i ∈ I, ((B j) ∩ Q i).Nonempty := by
  classical
  let R : Option ↥I → Finset (Fin m)
    | none => L
    | some i => Q i.val
  have size (a : Option ↥I) : (R a).card = J.card := by
    cases a with
    | none => exact hL
    | some i => exact hQ i.val i.property
  have sub (a : Option ↥I) : R a ⊆ L ∪ I.biUnion Q := by
    intro x hx
    cases a with
    | none => exact mem_union_left _ hx
    | some i => exact mem_union_right _ (mem_biUnion.mpr ⟨i.val, i.property, hx⟩)
  have sep (a b : Option ↥I) (ne : a ≠ b) : Disjoint (R a) (R b) := by
    cases a with
    | none =>
      cases b with
      | none => exact (ne rfl).elim
      | some j => exact (hl j.val j.property).symm
    | some i =>
      cases b with
      | none => exact hl i.val i.property
      | some j =>
        exact hd i.val i.property j.val j.property (fun h => ne (congrArg some (Subtype.ext h)))
  let e (a : Option ↥I) : ↥J ≃ ↥(R a) := Finset.equivOfCardEq (size a).symm
  let f (j : ↥J) (a : Option ↥I) := (e a j).val
  have row (j k : ↥J) (a b : Option ↥I) (h : f j a = f k b) : a = b := by
    by_contra ne
    have mem : f j a ∈ R b := by
      rw [h]
      exact (e b k).property
    exact disjoint_left.mp (sep a b ne) (e a j).property mem
  have inj (j : ↥J) : Function.Injective (f j) := fun a b h => row j j a b h
  let B (j : Fin n) : Finset (Fin m) := if h : j ∈ J then univ.image (f ⟨j, h⟩) else ∅
  have slot (j) (hj : j ∈ J) : B j = univ.image (f ⟨j, hj⟩) := dif_pos hj
  have hit (j) (hj : j ∈ J) (a : Option ↥I) : (B j ∩ R a).Nonempty := by
    rw [slot j hj]
    exact ⟨f ⟨j, hj⟩ a, mem_inter.mpr
      ⟨mem_image_of_mem _ (mem_univ a), (e a ⟨j, hj⟩).property⟩⟩
  refine ⟨B, ?_, ?_, fun j hj => hit j hj none, fun j hj i hi => hit j hj (some ⟨i, hi⟩)⟩
  · intro j hj
    rw [slot j hj]
    constructor
    · intro x hx
      obtain ⟨a, _, rfl⟩ := mem_image.mp hx
      exact sub a (e a ⟨j, hj⟩).property
    · rw [card_image_of_injective _ (inj ⟨j, hj⟩), card_univ, Fintype.card_option,
        Fintype.card_coe]
  · intro j hj k hk ne
    rw [slot j hj, slot k hk]
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨a, _, ha⟩ := mem_image.mp hx
    obtain ⟨b, _, hb⟩ := mem_image.mp hy
    have ab := row ⟨j, hj⟩ ⟨k, hk⟩ a b (ha.trans hb.symm)
    subst b
    have eq : (⟨j, hj⟩ : ↥J) = ⟨k, hk⟩ := (e a).injective (Subtype.ext (ha.trans hb.symm))
    exact ne (congrArg Subtype.val eq)

end Guard
end

section
namespace Guard
open Finset
set_option maxHeartbeats 1300000
variable {n m t c s : ℕ}

abbrev Goods (m : ℕ) := Finset (Fin m)
abbrev Market (n m : ℕ) := Fin n → Goods m → ℝ

variable (v : Market n m) (M : Fin n → ℝ) (S : Fin n → Goods m)

noncomputable def weight (D : Finset (Fin n)) (B : Fin n → Goods m)
    (i j : Fin n) : ℝ := if j ∈ D then 0 else v i (B j) - M i

def Opt (w : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ ρ : Equiv.Perm (Fin n), (∑ j, w (ρ j) j) ≤ ∑ j, w (π j) j

def Low (g : Fin m) : Prop := ∀ i, v i {g} ≤ M i


variable (I : Finset (Fin n))

def Marked (X : Goods m) : Prop :=
  (∃ g ∈ X, Low v M g) ∧ ∀ i ∈ I, M i ≤ v i X

lemma marked_mono (hv : ∀ i, is_monotone_valuation (v i)) (X Y : Goods m)
    (h : Marked v M I X) (le : X ⊆ Y) : Marked v M I Y := by
  obtain ⟨⟨g,hg,low⟩,big⟩ := h
  exact ⟨⟨g,le hg,low⟩,fun i hi => (big i hi).trans ((hv _).2 _ _ le)⟩

/-- D contains the unfilled positions. P is the remaining pool. Each set
indexed by J is reserved for a different large bundle. -/
structure Stage (t c s k : ℕ) where
  D : Finset (Fin n)
  P : Goods m
  J : Finset (Fin n)
  L : Fin n → Goods m
  B : Fin n → Goods m
  π : Equiv.Perm (Fin n)
  hd : D.card = k+t
  hp : P.card = k*(c+1)+s
  hl : J.card = k
  sub : ∀ x ∈ J, L x ⊆ P ∧ (L x).card = I.card+1
  dis : ∀ x ∈ J, ∀ y ∈ J, x ≠ y → Disjoint (L x) (L y)
  mark : ∀ x ∈ J, Marked v M I (L x)
  keep : ∀ j ∈ D, S (π j) ⊆ P
  apart : ∀ j ∈ D, ∀ x ∈ J, Disjoint (S (π j)) (L x)
  opt : Opt (weight v M D B) π
  full : ∀ j ∉ D, (B j).card = c+1 ∧ Marked v M I (B j)
  split : ∀ j ∉ D, Disjoint (B j) P
  sep : ∀ j ∉ D, ∀ b ∉ D, j ≠ b → Disjoint (B j) (B b)
  cover : ∀ g, g ∈ P ∨ ∃ j ∉ D, g ∈ B j

lemma start (k : ℕ) (hk : n = k+t) (hk0 : 0 < k) (hm : m = k*(c+1)+s)
    (hc : t+I.card ≤ c) (hs : t*t ≤ s) (ht : 0 < t)
    (hv : ∀ i, is_monotone_valuation (v i)) :
    ∃ (S : Fin n → Goods m) (M : Fin n → ℝ), (∀ i, (S i).card = t) ∧
      (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
      (∀ i, ∀ g ∈ S i, M i ≤ v i {g}) ∧ Nonempty (Stage v M S I t c s k) := by
  classical
  have num : I.card * k + n*t + k ≤ m := by
    have h := Nat.mul_le_mul_left k hc
    rw [mul_add] at h
    rw [hm,Nat.mul_succ, mul_comm I.card,show n*t = k*t+t*t by rw [hk,add_mul]]
    omega
  obtain ⟨Q,U,bound,dq,top,rem⟩ := localReserve I (univ : Goods m) hk0
    (by rw [card_univ,Fintype.card_fin]; omega) (fun i g => v i {g})
  let P := (I.biUnion Q)ᶜ
  have pc : n*t + k ≤ P.card := by
    have q : (I.biUnion Q).card ≤ I.card*k := by
      apply card_biUnion_le.trans
      calc
        _ = ∑ _i ∈ I, k := sum_congr rfl (fun i h => (bound i h).2)
        _ ≤ I.card*k := by simp
    unfold P
    rw [card_compl,Fintype.card_fin]
    omega
  obtain ⟨V,M,sv,dv,high,low⟩ := localReserve univ P ht
    (by rw [card_univ,Fintype.card_fin]; omega) (fun i g => v i {g})
  have sz (i) := (sv i (mem_univ i)).2
  have ds (i j) := dv i (mem_univ i) j (mem_univ j)
  have mx (i) (hi : i ∈ I) : M i ≤ U i := by
    obtain ⟨g,hg⟩ := card_pos.mp (show 0 < (V i).card by rw [sz]; exact ht)
    refine (high i (mem_univ _) g hg).trans (rem i hi g (mem_univ _) ?_)
    exact fun j hj e => mem_compl.mp ((sv i (mem_univ _)).1 hg)
      (mem_biUnion.mpr ⟨j,hj,e⟩)
  have room : k ≤ (P \ univ.biUnion V).card := by
    have b := card_le_card_sdiff_add_card (s:=P) (t:=univ.biUnion V)
    have ub : (univ.biUnion V).card ≤ n*t := by
      apply card_biUnion_le.trans
      simp [sz]
    omega
  obtain ⟨L,ls,lh⟩ := exists_subset_card_eq room
  obtain ⟨J,_,jh⟩ := exists_subset_card_eq
    (show k ≤ (univ : Finset (Fin n)).card by rw [card_univ,Fintype.card_fin]; omega)
  have ql (i) (hi : i ∈ I) : Disjoint (Q i) L :=
    disjoint_left.mpr fun g hg h => mem_compl.mp (mem_sdiff.mp (ls h)).1
      (mem_biUnion.mpr ⟨i,hi,hg⟩)
  obtain ⟨F,fb,fd,fl,fq⟩ := markers I J Q L (lh.trans jh.symm)
    (fun i hi => (bound i hi).2.trans jh.symm) dq ql
  have mark (x) (hx : x ∈ J) : Marked v M I (F x) := by
    obtain ⟨g,hg⟩ := fl x hx
    obtain ⟨h,h'⟩ := mem_inter.mp hg
    obtain ⟨gp,gv⟩ := mem_sdiff.mp (ls h')
    refine ⟨⟨g,h,fun i => low i (mem_univ _) g gp
      (fun j hj e => gv (mem_biUnion.mpr ⟨j,hj,e⟩))⟩,?_⟩
    intro i hi
    obtain ⟨b,hb⟩ := fq x hx i hi
    obtain ⟨h1,h2⟩ := mem_inter.mp hb
    exact ((mx _ hi).trans (top i hi b h2)).trans ((hv i).2 _ _ (singleton_subset_iff.mpr h1))
  refine ⟨V,M,sz,ds,fun i => high i (mem_univ _),
    ⟨⟨univ,univ,J,F,fun _ => ∅,Equiv.refl _,by simpa using hk,
    by simpa using hm,jh,fun x h => ⟨subset_univ _,(fb x h).2⟩,fd,mark,
    fun _ _ => subset_univ _,?_,?_,?_,?_,?_,fun g => Or.inl (mem_univ _)⟩⟩⟩
  · intro i _ x hx
    refine disjoint_left.mpr fun g hg h => ?_
    change g ∈ V i at hg
    rcases mem_union.mp ((fb x hx).1 h) with a|a
    · exact (mem_sdiff.mp (ls a)).2 (mem_biUnion.mpr ⟨i,mem_univ _,hg⟩)
    exact mem_compl.mp ((sv i (mem_univ _)).1 hg) a
  · intro ρ
    simp [weight]
  all_goals intro j h; exact False.elim (h (mem_univ _))

lemma step {k : ℕ} (hc : t+I.card ≤ c) (hs : (t+1)*t ≤ s)
    (hv : ∀ i, is_monotone_valuation (v i))
    (size : ∀ i, (S i).card = t) (A : Stage v M S I t c s (k+1)) :
    Nonempty (Stage v M S I t c s k) := by
  classical
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.D.card by rw [A.hd]; omega)
  obtain ⟨g,hg⟩ := card_pos.mp (show 0 < A.J.card by rw [A.hl]; omega)
  let protectedSet := A.D.biUnion fun j => S (A.π j)
  have ub : protectedSet.card ≤ (k+1+t)*t := by
    apply card_biUnion_le.trans
    simp [size,A.hd]
  let F := A.J.biUnion A.L
  have room : c - I.card ≤ (A.P \ (protectedSet ∪ F)).card := by
    have b := card_le_card_sdiff_add_card (s := A.P) (t := protectedSet ∪ F)
    have u := card_union_le protectedSet F
    have uf : F.card ≤ (k+1)*(I.card+1) := by
      apply card_biUnion_le.trans
      calc
        _ = ∑ _i ∈ A.J, (I.card+1) := sum_congr rfl (fun i h => (A.sub i h).2)
        _ ≤ (k+1)*(I.card+1) := by simp [A.hl]
    rw [A.hp, Nat.succ_mul,Nat.mul_succ] at b
    rw [Nat.succ_mul,Nat.mul_succ] at uf
    rw [show (k+1+t)*t = k*t+(t+1)*t by ring] at ub
    have h := Nat.mul_le_mul_left k hc
    rw [mul_add] at h
    omega
  obtain ⟨T,ts,tc⟩ := exists_subset_card_eq room
  let X := A.L g ∪ T
  have xp : X ⊆ A.P := union_subset (A.sub _ hg).1 (fun _ h => (mem_sdiff.mp (ts h)).1)
  have miss (y) (hy : y ∈ T) : y ∉ protectedSet ∪ F := (mem_sdiff.mp (ts hy)).2
  have far (x) (hx : x ∈ A.J) : Disjoint (A.L x) T := disjoint_left.mpr fun y h hy =>
    miss y hy (mem_union_right _ (mem_biUnion.mpr ⟨x,hx,h⟩))
  have xc : X.card = c+1 := by
    unfold X
    rw [card_union_of_disjoint (far _ hg),(A.sub _ hg).2,tc]
    omega
  let D' := A.D.erase a
  let B' := Function.update A.B a X
  have old (j) (hj : j ≠ a) : B' j = A.B j := Function.update_of_ne hj _ _
  have eq : B' a = X := Function.update_self _ _ _
  obtain ⟨σ,ho,hr⟩ := grow (weight v M A.D A.B) (weight v M D' B') A.D a ha A.π
    (fun _ _ h => if_pos h) (fun i j h => by simp [weight,D',h,old _ h]) A.opt
  have nl (x) (hx : x ∈ A.J.erase g) : A.L x ⊆ A.P \ X := by
    obtain ⟨ne,hl⟩ := mem_erase.mp hx
    intro y hy
    refine mem_sdiff.mpr ⟨(A.sub _ hl).1 hy,fun h => ?_⟩
    rcases mem_union.mp h with e|e
    · exact disjoint_left.mp (A.dis _ hl _ hg ne) hy e
    exact disjoint_left.mp (far _ hl) hy e
  have aux (j) (hj : j ∈ D') : S (σ j) ⊆ A.P \ X ∧
      ∀ x ∈ A.J.erase g, Disjoint (S (σ j)) (A.L x) := by
    obtain ⟨r,dr,e⟩ := hr j hj
    rw [e]
    refine ⟨fun y h => mem_sdiff.mpr ⟨A.keep r dr h,fun hy => ?_⟩,
      fun x hx => A.apart r dr _ (mem_erase.mp hx).2⟩
    rcases mem_union.mp hy with hb|hy
    · exact disjoint_left.mp (A.apart r dr _ hg) h hb
    exact miss y hy (mem_union_left _ (mem_biUnion.mpr ⟨r,dr,h⟩))
  have cases' (j) (hj : j ∉ D') : j = a ∨ j ∉ A.D := by
    by_cases e : j = a
    · exact Or.inl e
    exact Or.inr (fun h => hj (mem_erase.mpr ⟨e,h⟩))
  refine ⟨⟨D',A.P \ X,A.J.erase g,A.L,B',σ,?_,?_,?_,
    fun x h => ⟨nl _ h,(A.sub _ (mem_erase.mp h).2).2⟩,
    fun x h y l => A.dis _ (mem_erase.mp h).2 _ (mem_erase.mp l).2,
    fun y h => A.mark _ (mem_erase.mp h).2,fun j hj => (aux j hj).1,
    fun j hj => (aux j hj).2,ho,?_,?_,?_,?_⟩⟩
  · rw [show D' = A.D.erase a from rfl,card_erase_of_mem ha,A.hd]
    omega
  · rw [card_sdiff_of_subset xp,xc,A.hp,Nat.succ_mul]
    omega
  · rw [card_erase_of_mem hg,A.hl]; omega
  · intro j hj
    rcases cases' j hj with rfl|h
    · rw [eq]; exact ⟨xc,marked_mono v M I hv _ _ (A.mark _ hg) subset_union_left⟩
    rw [old j (fun e => h (e.symm ▸ ha))]
    exact A.full _ h
  · intro j hj
    rcases cases' j hj with rfl|h
    · rw [eq]; exact disjoint_left.mpr fun y hy m => (mem_sdiff.mp m).2 hy
    rw [old j (fun e => h (e.symm ▸ ha))]
    exact Disjoint.mono_right sdiff_subset (A.split j h)
  · intro i hi j hj ne
    rcases cases' i hi with e|h
    · subst i
      have out := (cases' j hj).resolve_left (Ne.symm ne)
      rw [eq,old j (Ne.symm ne)]
      exact (Disjoint.mono_right xp (A.split _ out)).symm
    rw [old i (fun e => h (e.symm ▸ ha))]
    rcases cases' j hj with e|z
    · subst j; rw [eq]; exact Disjoint.mono_right xp (A.split _ h)
    rw [old j (fun e => z (e.symm ▸ ha))]
    exact A.sep i h j z ne
  intro y
  rcases A.cover y with h|⟨j,hj,hy⟩
  · by_cases hx : y ∈ X
    · exact Or.inr ⟨a,notMem_erase _ _,eq.symm ▸ hx⟩
    exact Or.inl (mem_sdiff.mpr ⟨h,hx⟩)
  refine Or.inr ⟨j,fun z => hj (mem_erase.mp z).2,?_⟩
  rw [old j (fun e => hj (e.symm ▸ ha))]
  exact hy

lemma finish {k : ℕ} (hv : ∀ i, is_monotone_valuation (v i)) (hc : t+I.card ≤ c) (hs : (t+1)*t ≤ s)
    (size : ∀ i, (S i).card = t) (A : Stage v M S I t c s k) :
    Nonempty (Stage v M S I t c s 0) := by
  induction k with
  | zero => exact ⟨A⟩
  | succ k ih => exact (step v M S I hc hs hv size A).elim ih

end Guard
end

section
namespace Guard
open Finset
set_option maxHeartbeats 1400000
variable {n m t c s : ℕ}

lemma sell (v : Market n m) (C : Fin n → Goods m)
    (sep : ∀ i j, i ≠ j → Disjoint (C i) (C j)) (cover : ∀ g, ∃ j, g ∈ C j)
    (M : Fin n → ℝ) :
    ∃ (A : Fin m → Fin n) (σ : Equiv.Perm (Fin n)),
      (∀ j, allocation_bundle A (σ j) = C j) ∧
      allocation_is_envy_freeable v A ∧ Opt (fun i j => v i (C j) - M i) σ := by
  classical
  choose B hB using cover
  have b (j) : allocation_bundle B j = C j := by
    ext g
    simp only [allocation_bundle,mem_filter,mem_univ,true_and]
    constructor
    · intro h
      rw [← h]; exact hB _
    intro hg
    by_contra ne
    exact disjoint_left.mp (sep _ _ ne) (hB g) hg
  obtain ⟨π,p,nn,paid⟩ := PersonalTop.reassign B v
  simp only [b] at paid
  let A := π.symm ∘ B
  have fiber (i) : allocation_bundle A i = C (π i) := by
    rw [← b]
    ext; simp [allocation_bundle,A,Equiv.symm_apply_eq]
  refine ⟨A,π.symm,fun j => by simp only [fiber,Equiv.apply_symm_apply],⟨p,nn,?_⟩,?_⟩
  · intro i j
    rw [fiber,fiber]
    exact paid i j
  intro ρ
  have cmp (j) : v (ρ j) (C j) + p (π.symm j) ≤
      v (ρ j) (C (π (ρ j))) + p (ρ j) := by simpa using paid (ρ j) (π.symm j)
  have total := sum_le_sum (s:=univ) (fun j _ => cmp j)
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp π.symm p,Equiv.sum_comp ρ p] at total
  have adj (τ : Equiv.Perm (Fin n)) :
      (∑ j, v (τ j) (C (π (τ j)))) = ∑ i, v i (C (π i)) :=
    Equiv.sum_comp τ (fun i => v i (C (π i)))
  rw [adj ρ] at total
  have e := adj π.symm
  simp only [Equiv.apply_symm_apply] at e
  simp only [sum_sub_distrib,Equiv.sum_comp ρ M,Equiv.sum_comp π.symm M]
  exact sub_le_sub (by rw [e]; exact le_of_add_le_add_right total) le_rfl

lemma complete (v : Market n m) (M : Fin n → ℝ) (S : Fin n → Goods m)
    (ht : 0 < t) (hc : t ≤ c) (hs : s ≤ t*c)
    (hv : ∀ i, is_monotone_valuation (v i))
    (sz : ∀ i, (S i).card = t) (ds : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (high : ∀ i, ∀ g ∈ S i, M i ≤ v i {g})
    (I : Finset (Fin n)) (R : Stage v M S I t c s 0) :
    ∃ (A : Fin m → Fin n) (E : Finset (Fin n)),
      E.card = t ∧ allocation_is_envy_freeable v A ∧
      (∀ i ∈ E, (allocation_bundle A i).card ≤ c ∧ M i ≤ v i (allocation_bundle A i)) ∧
      (∀ i ∉ E, (allocation_bundle A i).card = c+1 ∧
        Marked v M I (allocation_bundle A i)) := by
  classical
  have hD : R.D.card = t := by simpa using R.hd
  obtain ⟨T,bd,hit,apart,allP⟩ := fill R.D R.P (fun j => S (R.π j)) ht hD hc
    (by simpa [R.hp] using hs) (fun j h => ⟨R.keep j h,sz _⟩)
    (fun i _ j _ e => ds _ _ (fun f => e (R.π.injective f)))
  let C (j) := if j ∈ R.D then T j else R.B j
  have sep (i j) (ne : i ≠ j) : Disjoint (C i) (C j) := by
    unfold C
    split_ifs with hi hj hj
    · exact apart i hi j hj ne
    · exact Disjoint.mono_left (bd i hi).1 (R.split j hj).symm
    · exact Disjoint.mono_right (bd j hj).1 (R.split i hi)
    exact R.sep i hi j hj ne
  have cover (g) : ∃ j, g ∈ C j := by
    rcases R.cover g with h|⟨j,hj,hy⟩
    · obtain ⟨j,hj,hy⟩ := allP g h
      exact ⟨j,by simpa only [C,if_pos hj] using hy⟩
    exact ⟨j,by simpa only [C,if_neg hj] using hy⟩
  obtain ⟨A,σ,fiber,pay,opt⟩ := sell v C sep cover M
  have good (j) (hj : j ∈ R.D) : 0 ≤ v (σ j) (C j) - M (σ j) := by
    refine solid (weight v M R.D R.B) (fun i j => v i (C j) - M i) R.D R.π σ
      (fun _ _ h => if_pos h) (fun i b h => by simp [C,weight,h]) R.opt opt ?_ j hj
    intro k hk b hb
    obtain ⟨g,hg⟩ := hit k hk b hb
    obtain ⟨hg1,hg2⟩ := mem_inter.mp hg
    refine sub_nonneg.mpr ((high _ _ hg2).trans ((hv _).2 _ _ ?_))
    exact singleton_subset_iff.mpr (by simpa only [C,if_pos hb] using hg1)
  refine ⟨A,R.D.image σ,(card_image_of_injective _ σ.injective).trans hD,pay,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [fiber]
    exact ⟨by simpa only [C,if_pos hj] using (bd _ hj).2,sub_nonneg.mp (good _ hj)⟩
  intro i hi
  obtain ⟨j,rfl⟩ := σ.surjective i
  have hj : j ∉ R.D := fun h => hi (mem_image_of_mem _ h)
  rw [fiber,show C j = R.B j from if_neg hj]
  exact R.full _ hj

end Guard
end

open Finset Guard
set_option maxHeartbeats 1100000

theorem monotone_short_slots_efc_subsidies {n m t c : ℕ} (ht : 0 < t)
    (htn : t < n) (I : Finset (Fin n)) (hc : t+I.card ≤ c)
    (lo : (n-t)*(c+1)+(t+1)*t ≤ m) (hi : m ≤ (n-t)*(c+1)+t*c)
    (v : Fin n → Finset (Fin m) → ℝ) (hv : ∀ i, is_monotone_valuation (v i)) :
    ∃ (A : Fin m → Fin n) (E : Finset (Fin n)), E.card = t ∧
      allocation_is_envy_freeable v A ∧
      (∀ i ∈ E, (allocation_bundle A i).card ≤ c) ∧
      (∀ j ∉ E, (allocation_bundle A j).card = c+1) ∧
      ∀ j, ∃ R ⊆ allocation_bundle A j, R.card ≤ c ∧
        ∀ i ∈ E ∪ I, v i (allocation_bundle A j \ R) ≤ v i (allocation_bundle A i) := by
  classical
  let k := n-t
  let s := m-k*(c+1)
  change k*(c+1)+(t+1)*t ≤ m at lo
  change m ≤ k*(c+1)+t*c at hi
  have hk : n = k+t := by unfold k; omega
  have hm : m = k*(c+1)+s := by unfold s; omega
  have hs : (t+1)*t ≤ s := by omega
  have htc : t ≤ c := by omega
  have sm : t*t ≤ s := le_trans (Nat.mul_le_mul_right t (Nat.le_succ _)) hs
  obtain ⟨S,M,size,dis,high,⟨R⟩⟩ := start v I k hk (by unfold k; omega) hm hc sm ht hv
  obtain ⟨R'⟩ := finish v M S I hv hc hs size R
  obtain ⟨A,E,hE,paid,small,large⟩ := complete v M S ht htc
    (show s ≤ t*c by omega) hv size dis high I R'
  have prot (i) (h : i ∈ E ∪ I) : M i ≤ v i (allocation_bundle A i) := by
    by_cases e : i ∈ E
    · exact (small i e).2
    exact (large i e).2.2 i ((mem_union.mp h).resolve_left e)
  refine ⟨A,E,hE,paid,fun i h => (small i h).1,fun j h => (large j h).1,?_⟩
  intro j
  by_cases hj : j ∈ E
  · refine ⟨_,Subset.rfl,(small j hj).1,fun i _ => ?_⟩
    exact (hv i).2 _ _ (by simp)
  obtain ⟨sz,⟨g,hg,cheap⟩,_⟩ := large j hj
  refine ⟨(allocation_bundle A j).erase g,erase_subset _ _,?_,?_⟩
  · rw [card_erase_of_mem hg,sz]; omega
  intro i hi'
  apply le_trans _ ((cheap i).trans (prot i hi'))
  apply (hv i).2
  intro x hx
  obtain ⟨h,b⟩ := mem_sdiff.mp hx
  exact mem_singleton.mpr (by by_contra he; exact b (mem_erase.mpr ⟨he,h⟩))
