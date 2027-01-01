import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxCommonDominantExtension
import AFTD.Kb.GameTheoryEconomics.EfxAdditiveColumnFailureIff
import AFTD.Kb.GameTheoryEconomics.EfxExistsOfStrictlyPositiveProfiles
import AFTD.Kb.GameTheoryEconomics.EfxOfBundleCardLeOne
import AFTD.Kb.GameTheoryEconomics.IsEfxGoodsIffBundleTotals
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationBundleSumIte
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationEraseOfMem
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# efx_exists_of_nonsingleton_holder_slack

Topic: fair_division   Node: b75c27bfeba5

Provenance: original. Related work: OP-7, IN-3824. Conditional reduction of arXiv:2208.08782 §4.1 Open Problem 2 to the sole assertion efx_nonsingleton_holder_slack, without assuming smaller-agent existence. The duplication construction in arXiv:2504.03951 Appendix A.2 (Theorem 3.4) is used here with strictly positive finite values and with witnesses for all possible holders. The common dominant extension preserves holder ties under projection.

Assume the following for every n at least five, every finite list of goods with strictly positive real additive values for n agents, and every specified good g. If every agent can receive g in some complete EFX assignment and every complete EFX assignment gives the holder of g at least one further good, then in some complete EFX assignment the holder of g strictly prefers her own bundle to every one-good deletion from every other bundle. Under this hypothesis a complete EFX assignment exists for any positive number of agents, any finite number of goods and any nonnegative real additive item values. The EFX tests include deleting goods of value zero.
-/

set_option maxHeartbeats 700000
namespace EfxReplica
open Finset
variable {m n : ℕ}

def Tight (u : Fin n → Fin m → ℝ) (g : Fin m) : Prop :=
  (∀ i, ∃ σ, is_efx_goods u σ ∧ σ g = i) ∧
  ∀ σ, is_efx_goods u σ → ∃ j, σ g ≠ j ∧ ∃ x, σ x = j ∧
    additive_valuation (u (σ g)) (bundle_of σ j) =
      additive_valuation (u (σ g)) (bundle_of σ (σ g)) + u (σ g) x

lemma left (a : Fin n → Fin (n+1)) (k : Fin (n+1)) (ha : Function.Injective a)
    (hk : ∀ j, a j ≠ k) (i : Fin (n+1)) (hi : i ≠ k) : ∃ j, a j = i := by
  let f : Fin (n+1) → Fin (n+1) := Fin.cases k a
  have inj : Function.Injective f := by
    intro x y
    refine Fin.cases ?_ (fun j => ?_) x <;> refine Fin.cases ?_ (fun l => ?_) y
    · exact fun _ => rfl
    · simp only [f,Fin.cases_zero,Fin.cases_succ]
      exact fun e => (hk l e.symm).elim
    · simp only [f,Fin.cases_zero,Fin.cases_succ]
      exact fun e => (hk j e).elim
    · simp only [f,Fin.cases_succ]
      exact fun e => congrArg Fin.succ (ha e)
  obtain ⟨x,hx⟩ := (Finite.injective_iff_surjective.mp inj) i
  refine Fin.cases (motive := fun y => f y = i → ∃ j, a j = i)
    (fun h => (hi h.symm).elim) (fun j h => ⟨j,h⟩) x hx

lemma total {a : Fin n → Fin (n+1)} {k : Fin (n+1)} (ha : Function.Injective a)
    (hk : ∀ j, a j ≠ k) {v : Fin (n+1) → Fin (m+1) → ℝ} {u : Fin n → Fin m → ℝ}
    (hv : ∀ i x, v (a i) x.succ = u i x)
    {σ : Fin (m+1) → Fin (n+1)} {ρ : Fin m → Fin n}
    (hs : σ 0 = k) (ho : ∀ x, σ x.succ = a (ρ x)) (i j : Fin n) :
    additive_valuation (v (a i)) (bundle_of σ (a j)) =
      additive_valuation (u i) (bundle_of ρ j) := by
  rw [additive_valuation_bundle_sum_ite,Fin.sum_univ_succ,additive_valuation_bundle_sum_ite]
  simp only [hs,if_neg (hk j).symm,zero_add,ho,ha.eq_iff,hv]

lemma pack {a : Fin n → Fin (n+1)} {k : Fin (n+1)} (ha : Function.Injective a)
    (hk : ∀ j, a j ≠ k) {v : Fin (n+1) → Fin (m+1) → ℝ} {u : Fin n → Fin m → ℝ}
    (hv : ∀ i x, v (a i) x.succ = u i x)
    {ρ : Fin m → Fin n} (hr : is_efx_goods u ρ) :
    ∃ σ : Fin (m+1) → Fin (n+1), σ 0 = k ∧ (∀ x, σ x.succ = a (ρ x)) ∧
      bundle_of σ k = {0} ∧
      ∀ i j, i ≠ k → j ≠ k → i ≠ j → ∀ x ∈ bundle_of σ j,
        additive_valuation (v i) ((bundle_of σ j).erase x) ≤
          additive_valuation (v i) (bundle_of σ i) := by
  let σ : Fin (m+1) → Fin (n+1) := Fin.cases k (fun x => a (ρ x))
  have hs : σ 0 = k := rfl
  have ho (x : Fin m) : σ x.succ = a (ρ x) := by simp [σ]
  refine ⟨σ,hs,ho,?_,?_⟩
  · ext x
    refine Fin.cases ?_ (fun y => ?_) x
    · simp [bundle_of,mem_filter,hs]
    · simp [bundle_of,mem_filter,ho,hk]
  intro i j hi hj ij x hx
  obtain ⟨b,rfl⟩ := left a k ha hk i hi
  obtain ⟨c,rfl⟩ := left a k ha hk j hj
  have h := (mem_filter.mp hx).2
  rw [additive_valuation_erase_of_mem _ _ _ hx,sub_le_iff_le_add,
    total ha hk hv hs ho,total ha hk hv hs ho]
  have ne : x ≠ 0 := by intro e; exact hj (h.symm.trans (e ▸ hs))
  obtain ⟨y,rfl⟩ := Fin.exists_succ_eq_of_ne_zero ne
  rw [hv]
  exact (is_efx_goods_iff_bundle_totals _ _).1 hr b c
    (fun e => ij (congrArg a e)) y (ha ((ho y).symm.trans h))

lemma extend {a : Fin n → Fin (n+1)} {k : Fin (n+1)} (ha : Function.Injective a)
    (hk : ∀ j, a j ≠ k) {v : Fin (n+1) → Fin (m+1) → ℝ} {u : Fin n → Fin m → ℝ}
    (hv : ∀ i x, v (a i) x.succ = u i x) (hp : ∀ i x, 0 < v i x)
    (hbig : (∑ x : Fin m, v k x.succ) < v k 0)
    {ρ : Fin m → Fin n} (hr : is_efx_goods u ρ) :
    ∃ σ : Fin (m+1) → Fin (n+1), is_efx_goods v σ ∧ ∀ x, σ x.succ = a (ρ x) := by
  obtain ⟨σ,hs,ho,hk0,rest⟩ := pack ha hk hv hr
  refine ⟨σ,?_,ho⟩
  intro i j ne x hx
  by_cases hj : j = k
  · subst j
    rw [hk0,mem_singleton] at hx
    rw [hk0,hx,erase_singleton]
    simpa [additive_valuation] using sum_nonneg (s := bundle_of σ i) (fun y _ => (hp i y).le)
  by_cases hi : i = k
  · subst i
    rw [hk0]
    have hsub : (bundle_of σ j).erase x ⊆ univ.erase 0 := by
      intro y hy
      have e := (mem_filter.mp (mem_erase.mp hy).2).2
      exact mem_erase.mpr ⟨by intro he; subst y; exact hj (e.symm.trans hs),mem_univ _⟩
    have h := sum_le_sum_of_subset_of_nonneg (f := v k) hsub (fun y _ _ => (hp k y).le)
    have eq := sum_erase_add univ (v k) (mem_univ 0)
    rw [Fin.sum_univ_succ] at eq
    simp only [additive_valuation,sum_singleton]
    linarith
  exact rest i j hi hj ne x hx

lemma pull {a : Fin n → Fin (n+1)} {k : Fin (n+1)} (ha : Function.Injective a)
    (hk : ∀ j, a j ≠ k) {v : Fin (n+1) → Fin (m+1) → ℝ} {u : Fin n → Fin m → ℝ}
    (hv : ∀ i x, v (a i) x.succ = u i x) {g : Fin m} (ht : Tight u g)
    {σ : Fin (m+1) → Fin (n+1)} (he : is_efx_goods v σ)
    (hs : σ 0 = k) (ho : ∀ x : Fin m, σ x.succ ≠ k) :
    ∃ j, σ g.succ ≠ j ∧ ∃ x, σ x = j ∧
    additive_valuation (v (σ g.succ)) (bundle_of σ j) =
      additive_valuation (v (σ g.succ)) (bundle_of σ (σ g.succ)) + v (σ g.succ) x := by
  choose ρ hρ using fun x => left a k ha hk _ (ho x)
  have h := total ha hk hv hs (fun x => (hρ x).symm)
  have ok : is_efx_goods u ρ := by
    apply (is_efx_goods_iff_bundle_totals _ _).2
    intro i j ij x hx
    have b := (is_efx_goods_iff_bundle_totals _ _).1 he (a i) (a j)
      (ha.ne ij) x.succ ((hρ x).symm.trans (congrArg a hx))
    rwa [h,h,hv] at b
  obtain ⟨j,hj,x,hx,eq⟩ := ht.2 ρ ok
  rw [← hρ g]
  refine ⟨a j,ha.ne hj,x.succ,(hρ x).symm.trans (congrArg a hx),?_⟩
  rwa [h,h,hv]

lemma alone {v : Fin (n+1) → Fin (m+1) → ℝ} (hp : ∀ i x, 0 < v i x)
    {σ : Fin (m+1) → Fin (n+1)} (he : is_efx_goods v σ)
    (i : Fin (n+1)) (hne : i ≠ σ 0) (hbig : (∑ x : Fin m, v i x.succ) < v i 0) :
    ∀ x : Fin m, σ x.succ ≠ σ 0 := by
  have lt : additive_valuation (v i) (bundle_of σ i) < v i 0 := by
    rw [additive_valuation_bundle_sum_ite,Fin.sum_univ_succ,if_neg hne.symm,zero_add]
    refine lt_of_le_of_lt (sum_le_sum fun x _ => ?_) hbig
    split
    · exact le_rfl
    · exact (hp _ _).le
  intro x hx
  have ex : x.succ ∈ bundle_of σ (σ 0) := mem_filter.mpr ⟨mem_univ _,hx⟩
  have z : (0 : Fin (m+1)) ∈ (bundle_of σ (σ 0)).erase x.succ :=
    mem_erase.mpr ⟨(Fin.succ_ne_zero _).symm,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  exact lt.not_ge ((single_le_sum (f := v i) (fun y _ => (hp i y).le) z).trans (he i _ hne _ ex))

lemma expensive {v : Fin (n+1) → Fin (m+1) → ℝ} (hp : ∀ i x, 0 < v i x)
    (hm : n < m) {σ : Fin (m+1) → Fin (n+1)} (he : is_efx_goods v σ)
    (ho : ∀ x : Fin m, σ x.succ ≠ σ 0) :
    ∃ x : Fin m, v (σ 0) x.succ ≤ v (σ 0) 0 := by
  obtain ⟨x,y,ne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt σ (by simp; omega)
  have x0 : x ≠ 0 := by
    intro e
    subst x
    obtain ⟨z,rfl⟩ := Fin.exists_succ_eq_of_ne_zero ne.symm
    exact ho z h.symm
  have y0 : y ≠ 0 := by
    intro e
    subst y
    obtain ⟨z,rfl⟩ := Fin.exists_succ_eq_of_ne_zero ne
    exact ho z h
  obtain ⟨z,rfl⟩ := Fin.exists_succ_eq_of_ne_zero x0
  have single : bundle_of σ (σ 0) = {0} := by
    ext t
    simp only [bundle_of,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro ht
      by_contra p
      obtain ⟨b,rfl⟩ := Fin.exists_succ_eq_of_ne_zero p
      exact ho b ht
    · exact fun e => congrArg σ e
  have hy : y ∈ bundle_of σ (σ z.succ) := mem_filter.mpr ⟨mem_univ _,h.symm⟩
  have hz : z.succ ∈ (bundle_of σ (σ z.succ)).erase y :=
    mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have q := (single_le_sum (f := v (σ 0)) (fun t _ => (hp _ t).le) hz).trans
    (he _ _ (ho z).symm y hy)
  refine ⟨z,?_⟩
  simpa only [single,additive_valuation,sum_singleton] using q

lemma duplicate (u : Fin n → Fin m → ℝ) (g : Fin m) (hu : ∀ i x, 0 < u i x)
    (hm : n < m) (c : Fin n) (ht : Tight u g) :
    ∃ v : Fin (n+1) → Fin (m+1) → ℝ, (∀ i x, 0 < v i x) ∧ Tight v g.succ := by
  classical
  let t : Fin n → Fin m := fun i => (univ.exists_min_image (u i) ⟨g,mem_univ _⟩).choose
  have htmin (i x) : u i (t i) ≤ u i x :=
    (univ.exists_min_image (u i) ⟨g,mem_univ _⟩).choose_spec.2 x (mem_univ _)
  let p : Fin (n+1) → Fin n := Fin.cases c id
  let d (i : Fin n) := if i = c then (∑ x, u i x) + 1 else u i (t i) / 2
  let v (i : Fin (n+1)) : Fin (m+1) → ℝ := Fin.cases (d (p i)) (u (p i))
  have hv (i) (x : Fin m) : v i x.succ = u (p i) x := by simp [v]
  have hp (i x) : 0 < v i x := by
    refine Fin.cases (motive := fun y => 0 < v i y) ?_ (fun y => ?_) x
    · change 0 < d (p i)
      unfold d
      split
      · exact add_pos_of_nonneg_of_pos (sum_nonneg fun y _ => (hu _ y).le) one_pos
      · exact half_pos (hu _ _)
    · rw [hv]; exact hu _ _
  have big (k : Fin (n+1)) (hk : p k = c) : (∑ x : Fin m, v k x.succ) < v k 0 := by
    simp only [hv,v,Fin.cases_zero,d,if_pos hk]
    exact lt_add_one _
  let b (i : Fin n) := if i = c then (0 : Fin (n+1)) else i.succ
  have pb (i) : p (b i) = i := by
    by_cases h : i = c <;> simp [b,h,p]
  have bi : Function.Injective b := Function.LeftInverse.injective pb
  have bn (j) : b j ≠ c.succ := by
    by_cases h : j = c <;> simp [b,h,(Fin.succ_ne_zero c).symm]
  have pa (i) : p (Fin.succ i) = i := by simp [p]
  have vb (i x) : v (b i) (Fin.succ x) = u i x := by rw [hv,pb]
  have va (i x) : v (Fin.succ i) (Fin.succ x) = u i x := by rw [hv,pa]
  refine ⟨v,hp,?_,?_⟩
  · intro i
    refine Fin.cases (motive := fun j => ∃ σ, is_efx_goods v σ ∧ σ g.succ = j) ?_ (fun j => ?_) i
    · obtain ⟨ρ,hr,he⟩ := ht.1 c
      obtain ⟨σ,hs,hx⟩ := extend bi bn vb hp (big _ (pa c)) hr
      exact ⟨σ,hs,by rw [hx,he]; simp [b]⟩
    · obtain ⟨ρ,hr,he⟩ := ht.1 j
      obtain ⟨σ,hs,hx⟩ := extend (Fin.succ_injective n) Fin.succ_ne_zero va hp (big 0 rfl) hr
      exact ⟨σ,hs,by rw [hx,he]⟩
  · intro σ he
    have ho : ∀ x : Fin m, σ x.succ ≠ σ 0 := by
      by_cases h0 : 0 = σ 0
      · exact alone hp he c.succ (by rw [← h0]; exact Fin.succ_ne_zero _) (big _ (pa c))
      exact alone hp he 0 h0 (big 0 rfl)
    have pc : p (σ 0) = c := by
      obtain ⟨x,hx⟩ := expensive hp hm he ho
      rw [hv] at hx
      change u (p (σ 0)) x ≤ d (p (σ 0)) at hx
      by_contra hn
      simp only [d,if_neg hn] at hx
      exact (not_lt_of_ge hx) ((half_lt_self (hu _ _)).trans_le (htmin _ x))
    by_cases z : σ 0 = 0
    · exact pull (Fin.succ_injective n) Fin.succ_ne_zero va ht he z (by rwa [← z])
    obtain ⟨j,hj⟩ := Fin.exists_succ_eq_of_ne_zero z
    have eq : σ 0 = c.succ := by
      rw [←hj,pa] at pc
      rw [←hj,pc]
    exact pull bi bn vb ht he eq (by rwa [← eq])

end EfxReplica

namespace EfxReplica
open Finset
variable {m n : ℕ}

lemma withCompany (u : Fin n → Fin m → ℝ) (g : Fin m) (hu : ∀ i x, 0 < u i x)
    (ht : Tight u g) :
    ∃ v : Fin n → Fin (m+n) → ℝ, (∀ i x, 0 < v i x) ∧ Tight v (g.castAdd n) ∧
      ∀ σ, is_efx_goods v σ → bundle_of σ (σ (g.castAdd n)) ≠ {g.castAdd n} := by
  let M := fun i => (∑ x, u i x) + 1
  have hM (i) : (∑ x, u i x) < M i := lt_add_one _
  let v := EfxCommonLayer.val u M
  have iffE (σ) : is_efx_goods v σ ↔ Function.Bijective (EfxCommonLayer.layer σ) ∧
      is_efx_goods u (EfxCommonLayer.old σ) :=
    efx_common_dominant_extension u (fun i x => (hu i x).le) M hM σ
  refine ⟨v,?_,⟨?_,?_⟩,?_⟩
  · intro i x
    refine Fin.addCases (fun y => ?_) (fun y => ?_) x
    · simpa [v,EfxCommonLayer.val] using hu i y
    · simpa [v,EfxCommonLayer.val] using lt_of_le_of_lt (sum_nonneg (fun z _ => (hu i z).le)) (hM i)
  · intro i
    obtain ⟨ρ,h,e⟩ := ht.1 i
    let σ : Fin (m+n) → Fin n := Fin.addCases ρ id
    have ha : EfxCommonLayer.layer σ = id := by funext y; simp [EfxCommonLayer.layer,σ]
    have hb : EfxCommonLayer.old σ = ρ := by funext y; simp [EfxCommonLayer.old,σ]
    exact ⟨σ,(iffE _).2 (by rw [ha,hb]; exact ⟨Function.bijective_id,h⟩),by simp [σ,e]⟩
  · intro σ h
    obtain ⟨ha,hb⟩ := (iffE _).1 h
    obtain ⟨j,hj,x,hx,eq⟩ := ht.2 _ hb
    refine ⟨j,hj,x.castAdd n,hx,?_⟩
    have t := EfxCommonLayer.total (u := u) (M := M) ha
    unfold v
    rw [t,t]
    change additive_valuation (u (EfxCommonLayer.old σ g)) (bundle_of (EfxCommonLayer.old σ) j) +
      M _ = _
    rw [eq]
    simp only [EfxCommonLayer.old,EfxCommonLayer.val,Fin.addCases_left]
    ring
  · intro σ h e
    obtain ⟨x,hx⟩ := ((iffE _).1 h).1.2 (σ (g.castAdd n))
    have he : x.natAdd m ∈ bundle_of σ (σ (g.castAdd n)) := mem_filter.mpr ⟨mem_univ _,hx⟩
    rw [e,mem_singleton] at he
    have := congrArg Fin.val he
    simp only [Fin.val_natAdd,Fin.val_castAdd] at this
    omega

def Bad (n : ℕ) := ∃ (m : ℕ) (u : Fin n → Fin m → ℝ) (g : Fin m),
  n < m ∧ (∀ i x, 0 < u i x) ∧ Tight u g

lemma up (hn : 0 < n) (h : Bad n) : Bad (n+1) := by
  obtain ⟨m,u,g,hm,hp,ht⟩ := h
  obtain ⟨v,hv,hy⟩ := duplicate u g hp hm ⟨0,hn⟩ ht
  exact ⟨m+1,v,g.succ,by omega,hv,hy⟩

def Solved (n : ℕ) := ∀ (m : ℕ) (u : Fin n → Fin m → ℝ), (∀ i x, 0 ≤ u i x) →
  ∃ σ, is_efx_goods u σ

lemma step (prev : Solved n) (no : ¬ Bad (n+1)) : Solved (n+1) := by
  intro m
  apply efx_exists_of_strictly_positive_profiles
  intro u hu
  have nn (i x) := (hu i x).le
  by_cases few : m ≤ n+1
  · exact ⟨Fin.castLE few, efx_of_bundle_card_le_one _ nn _ (Fin.castLE_injective few)⟩
  obtain _|m := m
  · omega
  by_contra h
  let g : Fin (m+1) := 0
  have del (k : Fin (n+1)) : ∃ σ : Fin (m+1) → Fin (n+1), bundle_of σ k = {g} ∧
      ∀ i j, i ≠ k → j ≠ k → i ≠ j → ∀ x ∈ bundle_of σ j,
        additive_valuation (u i) ((bundle_of σ j).erase x) ≤
          additive_valuation (u i) (bundle_of σ i) := by
    obtain ⟨ρ,hr⟩ := prev m (fun i x => u (k.succAbove i) x.succ) (fun _ _ => nn _ _)
    obtain ⟨σ,_,_,hk,hσ⟩ := pack (v := u) Fin.succAbove_right_injective (Fin.succAbove_ne k)
      (fun _ _ => rfl) hr
    exact ⟨σ,hk,hσ⟩
  obtain ⟨s,hs,ha,ht⟩ := (efx_additive_column_failure_iff u g nn del).mp
    ⟨fun i => u i g, fun i => nn i g, by
      have eq : (fun i x => if x = g then u i g else u i x) = u := by
        funext i x
        by_cases ex : x = g <;> simp [ex]
      change ¬ ∃ σ, is_efx_goods (fun i x => if x = g then u i g else u i x) σ
      rwa [eq]⟩
  let v := fun (i : Fin (n+1)) (x : Fin (m+1)) => if x = g then s i else u i x
  apply no
  refine ⟨m+1,v,g,by omega,?_,ha,?_⟩
  · intro i x
    by_cases ex : x = g
    · simpa only [v,if_pos ex] using hs i
    · simpa only [v,if_neg ex] using hu i x
  · intro σ he
    obtain ⟨j,hj,x,hx,e⟩ := ht σ he
    rw [additive_valuation_erase_of_mem _ _ _ hx,sub_eq_iff_eq_add] at e
    exact ⟨j,hj,x,(mem_filter.mp hx).2,e⟩

end EfxReplica

theorem efx_exists_of_nonsingleton_holder_slack
    (hs : ∀ (n m : ℕ) (u : Fin n → Fin m → ℝ) (g : Fin m),
      5 ≤ n → (∀ i x, 0 < u i x) →
      (∀ i, ∃ σ : Fin m → Fin n, is_efx_goods u σ ∧ σ g = i) →
      (∀ σ : Fin m → Fin n, is_efx_goods u σ → bundle_of σ (σ g) ≠ {g}) →
      ∃ σ : Fin m → Fin n, is_efx_goods u σ ∧
        ∀ j, σ g ≠ j → ∀ x ∈ bundle_of σ j,
          additive_valuation (u (σ g)) ((bundle_of σ j).erase x) <
            additive_valuation (u (σ g)) (bundle_of σ (σ g)))
    (n m : ℕ) (hn : 0 < n) (u : Fin n → Fin m → ℝ) (hu : ∀ i x, 0 ≤ u i x) :
    ∃ σ : Fin m → Fin n, is_efx_goods u σ := by
  have impossible (r : ℕ) (hr : 0 < r) : ¬ EfxReplica.Bad r := by
    intro b
    have inc (k : ℕ) : EfxReplica.Bad (r+k) := by
      induction k with
      | zero => exact b
      | succ k ih => exact EfxReplica.up (n := r+k) (lt_of_lt_of_le hr (Nat.le_add_right r k)) ih
    obtain ⟨l,w,g,_,hp,ht⟩ := inc 5
    obtain ⟨v,hv,t,co⟩ := EfxReplica.withCompany w g hp ht
    obtain ⟨σ,hσ,hlt⟩ := hs (r+5) _ v (g.castAdd (r+5)) (by omega) hv t.1 co
    obtain ⟨j,hj,x,hx,e⟩ := t.2 σ hσ
    have mem : x ∈ bundle_of σ j := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
    have h := hlt _ hj x mem
    rw [additive_valuation_erase_of_mem _ _ _ mem,e,add_sub_cancel_right] at h
    exact lt_irrefl _ h
  have all (k : ℕ) : EfxReplica.Solved (k+1) := by
    induction k with
    | zero =>
      intro l w _
      exact ⟨fun _ => 0,fun i j ne => (ne (by apply Fin.ext; omega)).elim⟩
    | succ k ih => exact EfxReplica.step ih (impossible _ (by omega))
  obtain _ | n := n
  · omega
  exact all n m u hu
