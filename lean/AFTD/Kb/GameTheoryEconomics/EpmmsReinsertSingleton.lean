import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsRejectedPairsExtend
import AFTD.Kb.GameTheoryEconomics.EpmmsEquivOfTakes
import AFTD.Kb.GameTheoryEconomics.EpmmsAllocationOfAcceptance
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.PairwiseMaximinShare
import AFTD.Kb.GameTheoryEconomics.IsAlphaEpmmsGoods
import AFTD.Kb.GameTheoryEconomics.EpmmsFailureIffDoubleSplit
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.Tcs.V

/-!
# epmms_reinsert_singleton

Topic: fair_division   Node: c4a39962d341

Provenance: helper lemma. arXiv:2612.28336, Lemma 2.6, instantiated at factor one. The proof also handles a feasible empty bundle by adding any good.

Removing an accepted singleton and one agent preserves the task of finding an exact EPMMS allocation. The remaining allocation and every witness are lifted by the order-preserving embeddings skipping the removed positions.
-/

set_option maxHeartbeats 2000000
open Finset E3130
namespace E3130
variable {m n : ℕ}
lemma vs_one (v : Fin m → ℝ) (hv : ∀ j, 0 ≤ v j) {A B : Goods m}
    (d : Disjoint A B) (c : B.card ≤ 1) : ok v A B := by
  by_contra h
  obtain ⟨V,_,W,w,e,f⟩ := (epmms_failure_iff_double_split v A B d).mp h
  have pos {D : Goods m} : 0 ≤ worth v D := sum_nonneg fun _ _ => hv _
  have lt : 0 < W.card := by
    by_contra! le
    have eq := card_eq_zero.mp (by omega : W.card = 0)
    have := pos.trans_lt e
    simp [eq,worth,additive_valuation] at this
  have eq := eq_of_subset_of_card_le w (by omega)
  rw [eq,sdiff_self] at f
  have := pos.trans_lt f
  simp [worth,additive_valuation] at this

lemma cons_part {x : Fin n → Goods m} {A : Goods m}
    (d : ∀ i j, i ≠ j → Disjoint (x i) (x j)) (a : ∀ j, Disjoint A (x j))
    (cov : ∀ g, g ∈ A ∨ ∃ j, g ∈ x j) : part (Fin.cons A x : Fin (n+1) → Goods m) := by
  constructor
  · intro i j ne
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (ne rfl).elim
    · simpa using a _
    · simpa using (a _).symm
    · simpa using d _ _ (fun e => ne (congrArg Fin.succ e))
  apply eq_univ_of_forall
  intro g
  rcases cov g with h|⟨j,h⟩
  · exact mem_biUnion.mpr ⟨0,mem_univ _,by simpa using h⟩
  exact mem_biUnion.mpr ⟨j.succ,mem_univ _,by simpa using h⟩

lemma back {u : Fin (n+1) → Fin m → ℝ} (hu : ∀ i g, 0 ≤ u i g)
    {σ : Fin m → Fin (n+1)} (ep : is_alpha_epmms_goods 1 u σ)
    (i) : takes u i (bundle_of σ i) := by
  obtain ⟨C,d,cov,ok'⟩ := ep i
  let A := bundle_of σ i
  change Fin n → Goods m at C
  have key (g) : (∃ j, g ∈ C j) ↔ g ∉ A := by
    have eq := congrArg (fun s : Goods m => g ∈ s) cov
    simpa [A] using eq
  have p : part (Fin.cons A C : Fin (n+1) → Goods m) := by
    apply cons_part d
    · exact fun j => disjoint_left.mpr fun g ga gj => (key g).mp ⟨j,gj⟩ ga
    · exact fun g => or_iff_not_imp_left.mpr (key g).mpr
  refine ⟨_,p,0,by simp [A],?_⟩
  intro j
  cases j using Fin.cases with
  | zero => simpa [A] using own _ (hu i) (bundle_of σ i)
  | succ j => simpa [ok,worth] using ok' j

def skip (g : Fin (m+1)) : Fin m ↪ Fin (m+1) := ⟨g.succAbove,Fin.succAbove_right_injective⟩
lemma skip_absent (g : Fin (m+1)) (A : Goods m) : g ∉ A.map (skip g) := by
  intro h
  obtain ⟨t,_,e⟩ := mem_map.mp h
  exact Fin.succAbove_ne g t e

lemma map_ok (v : Fin (m+1) → ℝ) (e : Fin m ↪ Fin (m+1)) {A B : Goods m}
    (d : Disjoint A B) (h : ok (fun j => v (e j)) A B) : ok v (A.map e) (B.map e) := by
  have lift {U : Goods (m+1)} {T : Goods m} (s : U ⊆ T.map e) :
      ∃ V ⊆ T, V.map e = U := by
    refine ⟨T.filter fun j => e j ∈ U,filter_subset _ _,?_⟩
    ext j
    constructor
    · intro a
      obtain ⟨k,hk,rfl⟩ := mem_map.mp a
      exact (mem_filter.mp hk).2
    intro a
    obtain ⟨k,hk,rfl⟩ := mem_map.mp (s a)
    exact mem_map_of_mem _ (mem_filter.mpr ⟨hk,a⟩)
  by_contra bad
  obtain ⟨S,hs,T,ht,p,q⟩ := (epmms_failure_iff_double_split _ _ _ ((disjoint_map _).mpr d)).mp bad
  obtain ⟨U,hu,rfl⟩ := lift hs
  obtain ⟨V,hv,rfl⟩ := lift ht
  apply (epmms_failure_iff_double_split _ _ _ d).mpr _ h
  refine ⟨U,hu,V,hv,?_⟩
  rw [← Finset.map_sdiff,← Finset.map_sdiff] at q
  simpa only [worth,additive_valuation,sum_map] using And.intro p q

lemma slack (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g)
    (i) (e : takes u i ∅) (g : Fin m) : takes u i {g} := by
  obtain ⟨x,hx,a,ae,sat⟩ := e
  let y := fun j => if j = a then ({g} : Goods m) else (x j).erase g
  have p : part y := by
    constructor
    · intro j k ne
      by_cases ja : j=a
      · subst j; simp [y,ne.symm]
      by_cases ka : k=a
      · subst k; simp [y,ja]
      simp only [y,if_neg ja,if_neg ka]
      exact (hx.1 _ _ ne).mono (erase_subset _ _) (erase_subset _ _)
    apply eq_univ_of_forall
    intro f
    by_cases fg : f=g
    · exact mem_biUnion.mpr ⟨a,mem_univ _,by simp [y,fg]⟩
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp (show f ∈ univ.biUnion x by rw [hx.2];simp)
    have ja : j ≠ a := by intro h; rw [h,ae] at hj; contradiction
    exact mem_biUnion.mpr ⟨j,mem_univ _,by simp [y,ja,fg,hj]⟩
  have ya : y a = {g} := by simp [y]
  refine ⟨y,p,a,ya,?_⟩
  intro j
  by_cases ja : a=j
  · subst j; rw [ya]; exact own _ (hu i) _
  have sub : y j ⊆ x j := by simp only [y,if_neg (Ne.symm ja)];exact erase_subset _ _
  have d := p.1 a j ja
  rw [ya] at d
  by_contra bad
  obtain ⟨S,hs,T,ht,h,k⟩ := (epmms_failure_iff_double_split _ _ _ d).mp bad
  have t := ht.trans sub
  have nn (A : Goods m) : 0 ≤ worth (u i) A := sum_nonneg fun _ _ => hu _ _
  apply (epmms_failure_iff_double_split _ ∅ _ (disjoint_empty_left _)).mpr _ (sat j)
  refine ⟨∅,Subset.refl _,T,t,?_,?_⟩
  · simpa [worth,additive_valuation] using (nn S).trans_lt h
  · have w := (nn _).trans_lt (k.trans_le (worth_mon _ (hu i) (sdiff_subset_sdiff sub (Subset.refl T))))
    simpa [worth,additive_valuation] using w
end E3130

theorem epmms_reinsert_singleton {n m : ℕ} (u : Fin (n+1) → Fin (m+1) → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (i : Fin (n+1)) (g : Fin (m+1)) (h : takes u i {g})
    (hr : ∃ σ : Fin m → Fin n, ∀ j,
      takes (fun k t => u (i.succAbove k) (g.succAbove t)) j (bundle_of σ j)) :
    Sol u := by
  obtain ⟨σ,sat⟩ := hr
  let τ : Fin (m+1) → Fin (n+1) := g.insertNth i fun t => i.succAbove (σ t)
  have same : τ g = i := by simp [τ]
  have rest (t) : τ (g.succAbove t) = i.succAbove (σ t) := by simp [τ]
  refine ⟨τ,epmms_allocation_of_acceptance u τ ?_⟩
  intro j
  by_cases ji : j=i
  · subst j
    have e : bundle_of τ i = {g} := by
      ext a
      by_cases ag : a=g
      · simp [bundle_of,ag,same]
      obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq ag
      simp [bundle_of,rest,Fin.succAbove_ne]
    rw [e];exact h
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ji
  have e : bundle_of τ (i.succAbove k) = (bundle_of σ k).map (skip g) := by
    ext a
    by_cases ag : a=g
    · subst a
      simp [bundle_of,same,Fin.ne_succAbove,skip,Fin.succAbove_ne]
    obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq ag
    rw [show g.succAbove t = skip g t from rfl,mem_map']
    simp [bundle_of,skip,rest]
  rw [e]
  obtain ⟨x,hx,a,ha,w⟩ := sat k
  let y := fun j => (x j).map (skip g)
  have dis (j l) (ne : j ≠ l) : Disjoint (y j) (y l) := (disjoint_map _).mpr (hx.1 _ _ ne)
  have miss (j) : Disjoint ({g} : Goods (m+1)) (y j) := disjoint_singleton_left.mpr (skip_absent g _)
  have all (t) : t ∈ ({g} : Goods (m+1)) ∨ ∃ j, t ∈ y j := by
    by_cases tg : t=g
    · exact Or.inl (mem_singleton.mpr tg)
    obtain ⟨s,rfl⟩ := Fin.exists_succAbove_eq tg
    obtain ⟨l,_,hl⟩ := mem_biUnion.mp (show s ∈ univ.biUnion x by rw [hx.2];simp)
    exact Or.inr ⟨l,mem_map_of_mem _ hl⟩
  rw [← ha]
  refine ⟨_,cons_part dis miss all,a.succ,by simp [y],?_⟩
  intro l
  cases l using Fin.cases with
  | zero =>
    rw [Fin.cons_zero]
    exact vs_one _ (hu _) (miss a).symm (by simp)
  | succ l =>
    rw [Fin.cons_succ]
    by_cases al : a=l
    · subst l; exact own _ (hu _) _
    have wl := w l
    rw [← ha] at wl
    exact map_ok (u _) (skip g) (hx.1 _ _ al) wl
