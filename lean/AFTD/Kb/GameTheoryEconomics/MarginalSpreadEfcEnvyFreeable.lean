import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AllocationIsEfc
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.PartialEfxEnvyFreeableFewLeftovers
import AFTD.Kb.GameTheoryEconomics.CommonRankBelowTopEfxEnvyFreeable

/-!
# marginal_spread_efc_envy_freeable

Topic: fair_division   Node: 745f97e308a1

Provenance: original. Related work: OP-4563, IN-3118. Completion of the partial market in partial_efx_envy_freeable_few_leftovers, using its tight paths and the reassignment technique of common_rank_below_top_efx_envy_freeable. Compare arXiv:2612.40813 on subsidies and near_uniform_marginals_no_ef1_subsidies for the deletion lower bound.

For any positive n and any natural m, suppose n normalized monotone nonnegative real valuations on subsets of m goods have every marginal gain at least a common positive real a. For each item g let δ_g be a real number bounding from above the difference between any two agents’ marginal gains from adding g to the same bundle missing g, in either order. Suppose q is a natural number and the sum of the δ_g over every set of fewer than n goods is at most q times a. There is a complete allocation that is EF up to q+1 goods and envy-freeable by nonnegative subsidies. Moreover, for each bundle j one subset of that bundle of size at most q+1 works for all observers i simultaneously, leaving i with weakly higher value for its own bundle than for the remainder.
-/

namespace EfcSpread
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

variable {n m : ℕ} {v : Fin n → Finset (Fin m) → ℝ} {a : ℝ}

/- Retain the utility thresholds from the partial allocation. At a zero
price bundle all observers are below threshold even before a deletion. -/
private lemma frontier (hn : 0 < n) (hv : ∀ i, v i ∅ = 0)
    (strict : ∀ i S g, g ∉ S → v i S < v i (insert g S)) :
    ∃ B u, Charity.Apart B ∧ Charity.OK v B u ∧
      (Charity.pool B).card < (univ.filter fun j => v j (B j) = u j).card := by
  obtain ⟨B,d,feas,opt⟩ := Charity.best v hv
  obtain ⟨u,good,esc⟩ := Charity.bestNet v B feas
  let z (j) := v j (B j) = u j
  obtain ⟨r,down⟩ := Charity.rank z
    (fun j i => v i (B j) = u i + (v j (B j) - u j)) esc
  let Z := univ.filter z
  refine ⟨B,u,d,good,?_⟩
  change (Charity.pool B).card < Z.card
  by_contra! h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card Z ≤ Fintype.card (Charity.pool B) by simpa using h)
  let D (j : Fin n) := if h : j ∈ Z then insert (e ⟨j,h⟩).val (B j) else ∅
  have separate (j k) (ne : j ≠ k) : Disjoint (D j) (B k) := by
    unfold D
    split
    · rename_i hj
      exact disjoint_insert_left.mpr
        ⟨fun bad => disjoint_left.mp (Charity.apart_pool B k) (e ⟨j,hj⟩).property bad,d j k ne⟩
    · simp
  have twice (j k) (ne : j ≠ k) : Disjoint (D j) (D k) := by
    by_cases hk : k ∈ Z
    · have ek : D k = insert (e ⟨k,hk⟩).val (B k) := dif_pos hk
      rw [ek]
      refine disjoint_insert_right.mpr ⟨?_,separate j k ne⟩
      unfold D
      split
      · rename_i hj
        intro bad
        rcases mem_insert.mp bad with eq|mem
        · exact ne (congrArg Subtype.val (e.injective (Subtype.ext eq.symm)))
        · exact disjoint_left.mp (Charity.apart_pool B j) (e ⟨k,hk⟩).property mem
      · simp
    · have ek : D k = ∅ := dif_neg hk
      simp [ek]
  have supply (j : Fin n) : ∃ U ⊆ D j, ∃ i, z j → Charity.Bid v u U i ∧ u i < v i U := by
    by_cases hZ : z j
    · have hj : j ∈ Z := mem_filter.mpr ⟨mem_univ _,hZ⟩
      have ed : D j = insert (e ⟨j,hj⟩).val (B j) := dif_pos hj
      have hi : u j < v j (D j) := by
        rw [ed,← show v j (B j) = u j from hZ]
        exact strict j _ _ (fun bad => disjoint_left.mp (Charity.apart_pool B j)
          (e ⟨j,hj⟩).property bad)
      obtain ⟨U,hs,i,ok⟩ := Charity.carve v u hn (D j) ⟨j,hi⟩
      exact ⟨U,hs,i,fun _ => ok⟩
    · exact ⟨∅,empty_subset _,j,fun h' => (hZ h').elim⟩
  choose T ts f bid using supply
  exact Charity.blocked v B u hn d good opt r down T f
    (fun j hj => ⟨(bid j hj).1,Or.inl (bid j hj).2⟩)
    (fun j k ne => Disjoint.mono_left (ts j) (separate j k ne))
    (fun j k ne _ => Disjoint.mono (ts j) (ts k) (twice j k ne))

/- Put the remaining goods on distinct zero price bundles. Each column
j is still cleared by its former owner up to the error c j. -/
private lemma fill {B : Fin n → Finset (Fin m)} {u : Fin n → ℝ}
    (hn : 0 < n) (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    (apart : Charity.Apart B) (good : Charity.OK v B u)
    (few : (Charity.pool B).card < (univ.filter fun j => v j (B j) = u j).card)
    (δ : Fin m → ℝ)
    (spread : ∀ i j S g, g ∉ S →
      v i (insert g S) - v i S ≤ v j (insert g S) - v j S + δ g) :
    ∃ (A : Fin m → Fin n) (c : Fin n → ℝ),
      (∑ j, c j) = (∑ g ∈ Charity.pool B, δ g) ∧
      (∀ j, u j ≤ v j (allocation_bundle A j)) ∧
      (∀ i j, v i (allocation_bundle A j) ≤ u i + (v j (allocation_bundle A j) - u j) + c j) ∧
      ∀ j, (allocation_bundle A j).Nonempty →
        ∃ g ∈ allocation_bundle A j, ∀ i, v i ((allocation_bundle A j).erase g) ≤ u i := by
  let Z := univ.filter fun j => v j (B j) = u j
  let P := Charity.pool B
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card P ≤ Fintype.card Z by simpa only [Fintype.card_coe] using few.le)
  let dest (g : Fin m) := if h : g ∈ P then (e ⟨g,h⟩).val else (⟨0,hn⟩ : Fin n)
  let extra (j : Fin n) := P.filter fun g => dest g = j
  let C (j : Fin n) := B j ∪ extra j
  have shape (j : Fin n) : extra j = ∅ ∨
      ∃ g, extra j = {g} ∧ g ∉ B j ∧ v j (B j) = u j := by
    rcases (extra j).eq_empty_or_nonempty with h|⟨g,hg⟩
    · exact .inl h
    obtain ⟨gp,gj⟩ := mem_filter.mp hg
    have eg : (e ⟨g,gp⟩).val = j := (dif_pos gp : dest g = (e ⟨g,gp⟩).val).symm.trans gj
    have zj : j ∈ Z := eg ▸ (e ⟨g,gp⟩).property
    refine .inr ⟨g,?_,fun bad => disjoint_left.mp (Charity.apart_pool B j) gp bad,
      (mem_filter.mp zj).2⟩
    apply Subset.antisymm _ (singleton_subset_iff.mpr hg)
    intro x hx
    obtain ⟨xp,xj⟩ := mem_filter.mp hx
    have ex : (e ⟨x,xp⟩).val = j := (dif_pos xp : dest x = (e ⟨x,xp⟩).val).symm.trans xj
    exact mem_singleton.mpr (congrArg Subtype.val (e.injective (Subtype.ext (ex.trans eg.symm))))
  have both (j k) (ne : j ≠ k) : Disjoint (C j) (C k) := by
    apply disjoint_left.mpr
    intro x hx hy
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact disjoint_left.mp (apart j k ne) hx hy
    · exact disjoint_left.mp (Charity.apart_pool B j) (mem_filter.mp hy).1 hx
    · exact disjoint_left.mp (Charity.apart_pool B k) (mem_filter.mp hx).1 hy
    · exact ne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have all (g : Fin m) : ∃ j, g ∈ C j := by
    by_cases h : g ∈ univ.biUnion B
    · obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
      exact ⟨j,mem_union_left _ hj⟩
    · exact ⟨dest g,mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr h,rfl⟩)⟩
  choose A hA using all
  have fiber (j) : allocation_bundle A j = C j := by
    ext g
    constructor
    · intro h
      exact (mem_filter.mp h).2 ▸ hA g
    · intro h
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_contra ne
      exact disjoint_left.mp (both _ _ ne) (hA g) h
  refine ⟨A,fun j => ∑ g ∈ extra j, δ g,sum_fiberwise P dest δ,?_,?_,?_⟩
  · intro j
    rw [fiber]
    exact (good.2.1 j).trans ((hv j).2.2 _ _ subset_union_left)
  · intro i j
    rw [fiber]
    rcases shape j with he|⟨g,he,hg,_⟩
    · simpa [C,he] using good.2.2.1 i j
    · have eq : C j = insert g (B j) := by ext x; simp [C,he]
      simp only [eq,he,sum_singleton]
      linarith only [good.2.2.1 i j,spread i j (B j) g hg]
  · intro j
    rw [fiber]
    rcases shape j with he|⟨g,he,hg,z⟩
    · have eq : C j = B j := by simp [C,he]
      rw [eq]
      rintro ⟨g,hg⟩
      exact ⟨g,hg,fun i => good.2.2.2 i j g hg⟩
    · have eq : C j = insert g (B j) := by ext x; simp [C,he]
      intro _
      refine ⟨g,by rw [eq]; exact mem_insert_self _ _,fun i => ?_⟩
      rw [eq,erase_insert hg]
      simpa [z] using good.2.2.1 i j

/- Subsidies make the new assignment maximize welfare. The sum of its
nonnegative slacks is bounded by the total spread of the leftover goods. -/
private lemma utility {A : Fin m → Fin n} {u c : Fin n → ℝ}
    (lo : ∀ j, u j ≤ v j (allocation_bundle A j))
    (up : ∀ i j, v i (allocation_bundle A j) ≤
      u i + (v j (allocation_bundle A j) - u j) + c j)
    (π : Equiv.Perm (Fin n)) (p : Fin n → ℝ)
    (paid : ∀ i j, v i (allocation_bundle A (π j)) + p j ≤
      v i (allocation_bundle A (π i)) + p i) (i : Fin n) :
    u i ≤ v i (allocation_bundle A (π i)) + ∑ j, c j := by
  let r j := v j (allocation_bundle A j) - u j
  let gap j := u j + r (π j) + c (π j) - v j (allocation_bundle A (π j))
  have nn (j) : 0 ≤ gap j := sub_nonneg.mpr (up j (π j))
  have cn (j) : 0 ≤ c j := by linarith only [up j j]
  have opt : (∑ j, v j (allocation_bundle A j)) ≤ ∑ j, v j (allocation_bundle A (π j)) := by
    have h := sum_le_sum (s := univ) fun j _ => paid j (π.symm j)
    simp only [π.apply_symm_apply,sum_add_distrib,Equiv.sum_comp π.symm p] at h
    exact le_of_add_le_add_right h
  have total : (∑ j, gap j) ≤ ∑ j, c j := by
    unfold gap
    rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,Equiv.sum_comp π r,Equiv.sum_comp π c]
    unfold r
    rw [sum_sub_distrib]
    linarith only [opt]
  have h := (single_le_sum (f := gap) (fun j _ => nn j) (mem_univ i)).trans total
  unfold gap r at h
  linarith only [h,lo (π i),cn (π i)]

private lemma shave (lb : ∀ i S g, g ∉ S → v i S + a ≤ v i (insert g S))
    (S : Finset (Fin m)) (q : ℕ) :
    ∃ R ⊆ S, R.card ≤ q ∧
      (S \ R = ∅ ∨ ∀ i, v i (S \ R) + (q:ℝ)*a ≤ v i S) := by
  induction q generalizing S with
  | zero => exact ⟨∅,empty_subset _,by simp,.inr (by simp)⟩
  | succ q ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact ⟨∅,empty_subset _,by simp,.inl (by simp)⟩
    obtain ⟨R,hr,hc,d⟩ := ih (S.erase x)
    refine ⟨insert x R,insert_subset hx (hr.trans (erase_subset _ _)),
      (card_insert_le _ _).trans (Nat.succ_le_succ hc),?_⟩
    rw [sdiff_insert,← erase_sdiff_comm]
    rcases d with e|d
    · exact .inl e
    right
    intro i
    have eq := lb i (S.erase x) x (notMem_erase _ _)
    rw [insert_erase hx] at eq
    push_cast
    linarith only [eq,d i]

private lemma complete (hn : 0 < n)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    (ha : 0 < a) (lb : ∀ i S g, g ∉ S → v i S + a ≤ v i (insert g S))
    (δ : Fin m → ℝ) (spread : ∀ i j S g, g ∉ S →
      v i (insert g S) - v i S ≤ v j (insert g S) - v j S + δ g)
    (q : ℕ) (small : ∀ D : Finset (Fin m), D.card < n → (∑ g ∈ D, δ g) ≤ (q:ℝ)*a) :
    ∃ A : Fin m → Fin n, allocation_is_envy_freeable v A ∧
      ∀ j, ∃ R ⊆ allocation_bundle A j, R.card ≤ q+1 ∧
        ∀ i, v i (allocation_bundle A j \ R) ≤ v i (allocation_bundle A i) := by
  obtain ⟨B,u,apart,good,few⟩ := frontier hn (fun i => (hv i).1)
    (fun i S g hg => (lt_add_of_pos_right (v i S) ha).trans_le (lb i S g hg))
  obtain ⟨A,c,total,lo,up,hide⟩ := fill hn hv apart good few δ spread
  obtain ⟨π,p,hp,paid⟩ := PersonalTop.reassign A v
  let C := π.symm ∘ A
  have fiber (i) : allocation_bundle C i = allocation_bundle A (π i) := by
    ext g
    simp [C,allocation_bundle,Equiv.symm_apply_eq]
  have cost : (∑ j, c j) ≤ (q:ℝ)*a := by
    rw [total]
    apply small
    exact few.trans_le (by simpa using card_le_univ (univ.filter fun j => v j (B j) = u j))
  refine ⟨C,⟨p,hp,?_⟩,?_⟩
  · intro i j
    rw [fiber,fiber]
    exact paid i j
  intro j
  rw [fiber]
  rcases (allocation_bundle A (π j)).eq_empty_or_nonempty with e|ne
  · refine ⟨∅,empty_subset _,by simp,fun i => ?_⟩
    rw [e,sdiff_empty]
    exact (hv i).2.2 _ _ (empty_subset _)
  obtain ⟨g,hg,low⟩ := hide _ ne
  obtain ⟨R,hr,hc,d⟩ := shave lb ((allocation_bundle A (π j)).erase g) q
  refine ⟨insert g R,insert_subset hg (hr.trans (erase_subset _ _)),
    (card_insert_le _ _).trans (Nat.succ_le_succ hc),?_⟩
  intro i
  rw [sdiff_insert,← erase_sdiff_comm,fiber]
  rcases d with e|d
  · rw [e]
    exact (hv i).2.2 _ _ (empty_subset _)
  linarith only [low i,d i,utility lo up π p paid i,cost]

end
end EfcSpread

open Finset in
theorem marginal_spread_efc_envy_freeable {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    (a : ℝ) (ha : 0 < a) (lb : ∀ i S g, g ∉ S → v i S + a ≤ v i (insert g S))
    (δ : Fin m → ℝ) (spread : ∀ i j S g, g ∉ S →
      v i (insert g S) - v i S ≤ v j (insert g S) - v j S + δ g)
    (q : ℕ) (small : ∀ D : Finset (Fin m), D.card < n → (∑ g ∈ D, δ g) ≤ (q:ℝ)*a) :
    ∃ A : Fin m → Fin n, allocation_is_efc (q+1) v A ∧ allocation_is_envy_freeable v A ∧
      ∀ j, ∃ R ⊆ allocation_bundle A j, R.card ≤ q+1 ∧
        ∀ i, v i (allocation_bundle A j \ R) ≤ v i (allocation_bundle A i) := by
  obtain ⟨A,paid,cut⟩ := EfcSpread.complete hn hv ha lb δ spread q small
  refine ⟨A,?_,paid,cut⟩
  intro i j
  obtain ⟨R,hr,hc,h⟩ := cut j
  exact ⟨R,hr,hc,h i⟩
