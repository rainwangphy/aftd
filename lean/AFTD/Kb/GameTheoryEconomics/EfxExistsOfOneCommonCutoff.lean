import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwoHelperReserveCut
import AFTD.Kb.GameTheoryEconomics.EfxOfBundleCardLeOne
import AFTD.Kb.GameTheoryEconomics.BundleOfPermuteAgents
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists

/-!
# efx_exists_of_one_common_cutoff

Topic: fair_division   Node: b9868e24f077

Provenance: original. Related work: OP-7, IN-3744. Generalize the joint-vacancy maximum of the three-agent argument. Compare arXiv:2301.10632 on identical valuations apart from two agents and arXiv:2410.13580 on three types. The cutoff is computed using just the helpers and the reference order.

For arbitrary natural numbers n,m each of n agents values every one of m goods strictly positively in the reals, with additive bundle values. Fix distinct agents p and q, a real-valued score w on all subsets of the goods which is strictly increasing under proper inclusion and injective on subsets, and a real K. Call a complete assignment σ available if one agent h equal to p or q values the bundle assigned to q at least as much as every bundle in σ after deletion of any one of its goods. This compares against every index j including q. Suppose some available assignment gives w-score at least K to every bundle at indices other than q. Suppose also that in every available assignment there is an index other than q whose bundle has w-score at most K. Finally, for every i distinct from both p and q and any disjoint subsets S,D of goods with w(S) ≥ K and w(D) ≤ K, agent i weakly prefers S to D. Then there is a complete EFX assignment for the given valuations.
-/

set_option maxHeartbeats 700000
namespace EfxReserveLevel
open Finset EfxTwin EfxReserveCut
variable {m n : ℕ}
variable {u : Fin n → Fin m → ℝ} {p q : Fin n} {σ : Fin m → Fin n}
variable {w : Bag m → ℝ} {K : ℝ}

def Ok (u : Fin n → Fin m → ℝ) (p q : Fin n) (σ : Fin m → Fin n) : Prop :=
  ∃ h, (h = p ∨ h = q) ∧ Good u σ h (X σ q)

def Cap (u : Fin n → Fin m → ℝ) (p q : Fin n) (w : Bag m → ℝ) (K : ℝ) :=
  ∀ ρ : Fin m → Fin n, Ok u p q ρ → ∃ j, j ≠ q ∧ w (X ρ j) ≤ K

lemma keep (e : Ok u p q σ) (π : Equiv.Perm (Fin n)) (hπ : π q = q) :
    Ok u p q (fun x => π.symm (σ x)) := by
  obtain ⟨h,hp,a⟩ := e
  refine ⟨h,hp,?_⟩
  intro j
  unfold X
  rw [bundle_of_permute_agents,bundle_of_permute_agents,hπ]
  exact a _

lemma setup (hu : ∀ i x, 0 < u i x) (hw : StrictMono w)
    (cap : Cap u p q w K) (hm : n ≤ m) : w ∅ < K := by
  let ρ : Fin m → Fin n := fun x => if h : x.val < n then ⟨x.val,h⟩ else q
  have ne (j : Fin n) : w ∅ < w (X ρ j) := by
    apply hw
    apply empty_ssubset.mpr
    exact ⟨⟨j.val,lt_of_lt_of_le j.isLt hm⟩,by simp [X,bundle_of,ρ,j.isLt]⟩
  have ok : Ok u p q ρ := by
    refine ⟨q,Or.inr rfl,?_⟩
    intro j
    by_cases b : j = q
    · rw [b]; exact pass_le (hu q) le_rfl
    have st (x : Fin m) (hx : x ∈ X ρ j) : x.val = j.val := by
      have y : ρ x = j := (mem_filter.mp hx).2
      unfold ρ at y
      split_ifs at y
      · exact congrArg Fin.val y
      · exact (b y.symm).elim
    intro x hx
    have d : (X ρ j).erase x = ∅ := by
      ext g
      simp only [mem_erase,notMem_empty,iff_false]
      exact fun v => v.1 (Fin.ext ((st g v.2).trans (st x hx).symm))
    rw [d]
    exact (sm (hu q)).monotone (empty_subset _)
  obtain ⟨j,_,hj⟩ := cap ρ ok
  exact (ne _).trans_le hj

lemma full (hu : ∀ i x, 0 < u i x) (cap : Cap u p q w K) (ρ : Fin m → Fin n)
    (ab : ∀ j, K < w (X ρ j)) : False := by
  obtain ⟨l,_,a⟩ := univ.exists_max_image (fun j => Row u p (X ρ j)) ⟨q,mem_univ _⟩
  let π := Equiv.swap q l
  have ok : Ok u p q (fun x => π.symm (ρ x)) := by
    refine ⟨p,Or.inl rfl,?_⟩
    intro j
    unfold X
    rw [bundle_of_permute_agents,bundle_of_permute_agents,show π q = l from Equiv.swap_apply_left _ _]
    exact pass_le (hu p) (a _ (mem_univ _))
  obtain ⟨j,_,b⟩ := cap _ ok
  unfold X at b
  rw [bundle_of_permute_agents] at b
  exact (ab _).not_ge b

lemma choose (pq : p ≠ q) (hu : ∀ i x, 0 < u i x) (hw : StrictMono w)
    (hi : Function.Injective w) (hm : n ≤ m) (cap : Cap u p q w K)
    (ex : ∃ ρ : Fin m → Fin n, Ok u p q ρ ∧ ∀ j, j ≠ q → K ≤ w (X ρ j)) :
    ∃ ρ : Fin m → Fin n, Ok u p q ρ ∧ w (X ρ p) = K ∧
      (∀ j, j ≠ p → j ≠ q → K < w (X ρ j)) ∧
      (∀ j, ∀ x ∈ X ρ j, w ((X ρ j).erase x) ≤ K) := by
  classical
  let F := univ.filter (fun τ : Fin m → Fin n => Ok u p q τ ∧ ∀ j, j ≠ q → K ≤ w (X τ j))
  obtain ⟨ρ,hr⟩ := ex
  obtain ⟨τ,ht,hmax⟩ := F.exists_max_image (fun a => (X a q).card) ⟨ρ,mem_filter.mpr ⟨mem_univ _,hr⟩⟩
  obtain ⟨ok,b⟩ := (mem_filter.mp ht).2
  obtain ⟨a,aq,da⟩ := cap τ ok
  let π := Equiv.swap p a
  have eq : π q = q := Equiv.swap_apply_of_ne_of_ne pq.symm aq.symm
  let σ : Fin m → Fin n := fun x => π.symm (τ x)
  have e (j) : X σ j = X τ (π j) := bundle_of_permute_agents τ π j
  have ok' : Ok u p q σ := keep ok π eq
  have all (j) (jq : j ≠ q) : K ≤ w (X σ j) := by
    rw [e]
    exact b _ fun l => jq (π.injective (l.trans eq.symm))
  have low : w (X σ p) = K := by
    apply le_antisymm _ (all p pq)
    rw [e,show π p = a from Equiv.swap_apply_left _ _]
    exact da
  have high (j) (jp : j ≠ p) (jq : j ≠ q) : K < w (X σ j) := by
    apply (all j jq).lt_of_ne
    intro c
    have z : X σ j = X σ p := hi (c.symm.trans low.symm)
    have d := sep σ jp
    rw [z,disjoint_self] at d
    have v := setup hu hw cap hm
    exact v.ne (by rw [← low,show X σ p = ∅ from d])
  refine ⟨σ,ok',low,high,?_⟩
  intro j x hx
  by_cases jp : j = p
  · subst j
    exact (hw.monotone (erase_subset x _)).trans low.le
  by_contra! gt
  by_cases jq : j = q
  · subst j
    obtain ⟨ν,c,d,f⟩ := recut pq (Split.move (P := X σ p) ⟨sep σ pq,rfl⟩ hx)
    apply full hu cap ν
    intro i
    by_cases ip : i = p
    · rw [ip,c,← low]; exact hw (ssubset_insert (disjoint_left.mp (sep σ pq).symm hx))
    by_cases iq : i = q
    · rwa [iq,d]
    rw [f i ip iq]
    exact high i ip iq
  obtain ⟨ν,c,d,f⟩ := recut (Ne.symm jq) (Split.move (P := X σ q) ⟨sep σ (Ne.symm jq),rfl⟩ hx)
  have big : X σ q ⊂ X ν q := by
    rw [c]
    exact ssubset_insert (disjoint_left.mp (sep σ jq) hx)
  apply (card_lt_card big).not_ge
  have t : X σ q = X τ q := by rw [e,eq]
  rw [t]
  apply hmax
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · obtain ⟨h,hp,g⟩ := ok'
    refine ⟨h,hp,?_⟩
    intro l
    by_cases lq : l = q
    · rw [lq]; exact pass_le (hu h) le_rfl
    apply pass_shrink (hu h) (g l) big.1
    by_cases lj : l = j
    · rw [lj,d]; exact erase_subset _ _
    rw [f l lq lj]
  · intro l lq
    by_cases lj : l = j
    · rw [lj,d]; exact gt.le
    rw [f l lq lj]
    exact all l lq

lemma lowFree (pq : p ≠ q) (hu : ∀ i x, 0 < u i x) (cap : Cap u p q w K)
    (big : ∀ j, j ≠ p → j ≠ q → K < w (X σ j))
    {Y Z} (d : Split (X σ p ∪ X σ q) Y Z) (fr : Free u σ p q Y Z) : w Y ≤ K := by
  obtain ⟨ρ,x,y,r⟩ := recut pq d
  have ok : Ok u p q ρ := by
    have h (i) (a : i = p ∨ i = q) (b : Takes u σ p q i Z Y) : Ok u p q ρ := by
      refine ⟨i,a,toGood hu (p := p) ?_⟩
      rw [y,x]
      refine ⟨b.1,?_⟩
      intro j jp jq
      rw [r j jp jq]; exact b.2 j jp jq
    exact fr.elim (h p (Or.inl rfl)) (h q (Or.inr rfl))
  obtain ⟨j,jq,jw⟩ := cap ρ ok
  by_cases jp : j = p
  · rwa [jp,x] at jw
  rw [r j jp jq] at jw
  exact ((big j jp jq).not_ge jw).elim

lemma finish (pq : p ≠ q) (hu : ∀ i x, 0 < u i x) (hw : StrictMono w)
    (hi : Function.Injective w) (cap : Cap u p q w K)
    (ex : ∃ ρ : Fin m → Fin n, Ok u p q ρ ∧ ∀ j, j ≠ q → K ≤ w (X ρ j))
    (agree : ∀ i, i ≠ p → i ≠ q → ∀ S D, Disjoint S D → K ≤ w S → w D ≤ K →
      Row u i D ≤ Row u i S) :
    ∃ ρ, is_efx_goods u ρ := by
  by_cases hm : n ≤ m
  · obtain ⟨σ,ok,a,b,c⟩ := choose pq hu hw hi hm cap ex
    have same (i) (ip : i ≠ p) (iq : i ≠ q) (j) (jq : j ≠ q) : Good u σ i (X σ j) := by
      intro l
      by_cases jl : j = l
      · rw [jl]; exact pass_le (hu i) le_rfl
      have v : K ≤ w (X σ j) := by
        by_cases jp : j = p
        · rw [jp,a]
        exact (b j jp jq).le
      intro x hx
      exact agree i ip iq _ _ (disjoint_of_subset_right (erase_subset _ _) (sep σ jl))
        v (c _ _ hx)
    apply EfxReserveCut.main (σ := σ) pq hu (fun i ip iq => same i ip iq i iq)
    · intro j jq
      let π := Equiv.swap p j
      have e : π q = q := Equiv.swap_apply_of_ne_of_ne pq.symm jq.symm
      exact ⟨π,e,Equiv.swap_apply_left _ _,fun i ip iq =>
        same i ip iq _ (fun l => iq (π.injective (l.trans e.symm)))⟩
    · obtain ⟨h,hp,y⟩ := ok
      rcases hp with rfl | rfl
      · exact Or.inl ⟨y _,fun j _ _ => y j⟩
      · exact Or.inr ⟨y _,fun j _ _ => y j⟩
    · intro x hx f
      have t := lowFree pq hu cap b (Split.move ⟨sep σ pq,rfl⟩ hx) f
      have gt : w (X σ p) < w (insert x (X σ p)) :=
        hw (ssubset_insert (disjoint_left.mp (sep σ pq).symm hx))
      exact gt.not_ge (t.trans a.ge)
    · intro Y Z d f i ip iq
      have sub : Y ⊆ X σ p ∪ X σ q := by rw [← d.2]; exact subset_union_left
      apply pass_le (hu i)
      exact agree i ip iq _ _
        (disjoint_of_subset_right sub (disjoint_union_right.mpr ⟨sep σ ip,sep σ iq⟩))
        (b i ip iq).le (lowFree pq hu cap b d f)
  · let ρ := Fin.castLE (le_of_not_ge hm)
    exact ⟨ρ,efx_of_bundle_card_le_one _ (fun i x => (hu i x).le) ρ (Fin.castLE_injective _)⟩
end EfxReserveLevel

theorem efx_exists_of_one_common_cutoff {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i x, 0 < u i x) (p q : Fin n) (pq : p ≠ q)
    (w : Finset (Fin m) → ℝ) (hw : StrictMono w) (hi : Function.Injective w) (K : ℝ) :
    let available := fun (σ : Fin m → Fin n) => ∃ h, (h = p ∨ h = q) ∧
      ∀ j, ∀ x ∈ bundle_of σ j, additive_valuation (u h) ((bundle_of σ j).erase x) ≤
        additive_valuation (u h) (bundle_of σ q)
    (∃ σ, available σ ∧ ∀ j, j ≠ q → K ≤ w (bundle_of σ j)) →
    (∀ σ, available σ → ∃ j, j ≠ q ∧ w (bundle_of σ j) ≤ K) →
    (∀ i, i ≠ p → i ≠ q → ∀ S D, Disjoint S D → K ≤ w S → w D ≤ K →
      additive_valuation (u i) D ≤ additive_valuation (u i) S) →
    ∃ ρ, is_efx_goods u ρ := by
  intro available ex cap agree
  exact EfxReserveLevel.finish pq hu hw hi (K := K) cap ex agree
