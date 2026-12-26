import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubsidyOfFixedRowDeletions
import AFTD.Kb.GameTheoryEconomics.IsEnvyFreeWithSubsidy
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# monotone_goods_one_dollar_subsidy_one_short

Topic: fair_division   Node: fa11aab8a77f

Provenance: original. Related work: OP-4525, IN-2862. A cardinality condition for the one-dollar question in arXiv:2612.40813, Section 6. Motivated by experiment 81068.

Let m,n,k be natural numbers with m+1=n(k+1). There are n agents, one designated z, and m goods. Every agent has an arbitrary real valuation of subsets of goods. For each agent other than z, every set of size k+1 has value at least that of every set of size k. Also for each such agent, adding a good not yet present to any set of size k increases its value by at most one. There is a complete allocation with nonnegative payments of at most one to each agent such that every agent weakly prefers their own bundle with its payment to every other bundle with its payment. No conditions are imposed on z or on values at other sizes.
-/

set_option maxHeartbeats 1500000
namespace SubsidyLayer
open Finset
variable {n m k : ℕ}
def shape (k : ℕ) (σ : Fin m → Fin n) (a : Fin n) : Prop :=
  ∀ j, (bundle_of σ j).card = if j = a then k else k+1

lemma initial (hm : m+1 = n*(k+1)) (a : Fin n) : ∃ σ : Fin m → Fin n, shape k σ a := by
  let c := fun j : Fin n => if j = a then k else k+1
  have hc : (∑ j, c j) = m := by
    have h : (∑ j, (c j + if j = a then 1 else 0)) = ∑ _ : Fin n, (k+1) := by
      exact sum_congr rfl fun j _ => by by_cases h : j = a <;> simp [c,h]
    simpa [sum_add_distrib, ← hm] using h
  let E : Fin m ≃ (Σ j, Fin (c j)) := Fintype.equivOfCardEq (by
    simp [Fintype.card_sigma,hc])
  let σ := fun x => (E x).1
  refine ⟨σ,?_⟩
  intro j
  let f := fun i : Fin (c j) => E.symm ⟨j,i⟩
  have inj : Function.Injective f := by
    intro i l h
    have eq : (⟨j,i⟩ : Σ j, Fin (c j)) = ⟨j,l⟩ := E.symm.injective h
    simpa using eq
  have seteq : bundle_of σ j = Finset.univ.image f := by
    ext x
    simp only [bundle_of,mem_filter,mem_univ,true_and,mem_image,f,σ,Equiv.symm_apply_eq]
    change (E x).1 = j ↔ ∃ i : Fin (c j), (⟨j,i⟩ : Σ j, Fin (c j)) = E x
    cases E x with
    | mk l i =>
      constructor
      · intro h
        change l = j at h
        subst l
        exact ⟨i,rfl⟩
      · rintro ⟨r,q⟩
        exact congrArg Sigma.fst q.symm
  rw [seteq,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

lemma transfer {σ : Fin m → Fin n} {a b : Fin n} {e : Fin m}
    (hs : shape k σ a) (hb : b ≠ a) (he : σ e = b) :
    shape k (Function.update σ e a) b ∧
    bundle_of (Function.update σ e a) a = insert e (bundle_of σ a) ∧
    ∀ j, j ≠ b → j ≠ a → bundle_of (Function.update σ e a) j = bundle_of σ j := by
  have ha : σ e ≠ a := by rw [he]; exact hb
  have aa : bundle_of (Function.update σ e a) a = insert e (bundle_of σ a) := by
    ext x
    by_cases h : x = e <;> simp [bundle_of,h]
  have bb : bundle_of (Function.update σ e a) b = (bundle_of σ b).erase e := by
    ext x
    by_cases h : x = e <;> simp [bundle_of,h,hb.symm]
  have rest (j : Fin n) (hjb : j ≠ b) (hja : j ≠ a) :
      bundle_of (Function.update σ e a) j = bundle_of σ j := by
    ext x
    by_cases h : x = e <;> simp [bundle_of,h,hjb.symm,hja.symm,he]
  refine ⟨?_,aa,rest⟩
  intro j
  by_cases h : j = b
  · subst j
    rw [bb,card_erase_of_mem (by simp [bundle_of,he]),hs b,if_neg hb,if_pos rfl]
    omega
  rw [if_neg h]
  by_cases h' : j = a
  · subst j
    rw [aa,card_insert_of_notMem (by simp [bundle_of,ha]),hs a,if_pos rfl]
  rw [rest j h h',hs j,if_neg h']

noncomputable def score (v : Fin n → Finset (Fin m) → ℝ) (z : Fin n)
    (σ : Fin m → Fin n) (π : Equiv.Perm (Fin n)) :=
  ∑ i, if i = z then 0 else v i (bundle_of σ (π i))

lemma least (v : Fin n → Finset (Fin m) → ℝ) (z : Fin n) (hm : m+1 = n*(k+1)) :
    ∃ (σ : Fin m → Fin n) (a : Fin n) (π : Equiv.Perm (Fin n)),
      shape k σ a ∧ π z = a ∧
      (∀ ρ : Equiv.Perm (Fin n), ρ z = a → score v z σ ρ ≤ score v z σ π) ∧
      ∀ (τ : Fin m → Fin n) (b : Fin n), shape k τ b →
        ∃ ρ : Equiv.Perm (Fin n), ρ z = b ∧ score v z σ π ≤ score v z τ ρ := by
  classical
  let T (a : Fin n) := Finset.univ.filter fun π : Equiv.Perm (Fin n) => π z = a
  have init (a : Fin n) : (T a).Nonempty :=
    ⟨Equiv.swap z a,mem_filter.mpr ⟨mem_univ _,Equiv.swap_apply_left _ _⟩⟩
  choose best belongs best_le using fun σ a =>
    Finset.exists_max_image (T a) (score v z σ) (init a)
  let S := Finset.univ.filter fun q : (Fin m → Fin n) × Fin n => shape k q.1 q.2
  obtain ⟨σ,hσ⟩ := initial hm z
  obtain ⟨⟨τ,a⟩,hτ,hmin⟩ := Finset.exists_min_image S
    (fun q => score v z q.1 (best q.1 q.2)) ⟨(σ,z),mem_filter.mpr ⟨mem_univ _,hσ⟩⟩
  refine ⟨τ,a,best τ a,(mem_filter.mp hτ).2,(mem_filter.mp (belongs τ a)).2,?_,?_⟩
  · exact fun ρ h => best_le τ a ρ (mem_filter.mpr ⟨mem_univ _,h⟩)
  · exact fun μ b h => ⟨best μ b,(mem_filter.mp (belongs μ b)).2,
      hmin (μ,b) (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

lemma upper {v : Fin n → Finset (Fin m) → ℝ} {z a : Fin n}
    (hl : ∀ i, i ≠ z → ∀ S T : Finset (Fin m), S.card = k → T.card = k+1 → v i S ≤ v i T)
    {σ : Fin m → Fin n} (hs : shape k σ a)
    (π : Equiv.Perm (Fin n)) :
    ∃ ρ : Equiv.Perm (Fin n), ρ z = a ∧ score v z σ π ≤ score v z σ ρ := by
  by_cases h : π z = a
  · exact ⟨π,h,le_rfl⟩
  refine ⟨π.trans (Equiv.swap (π z) a),Equiv.swap_apply_left _ _,?_⟩
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i = z
  · simp [hi]
  rw [if_neg hi,if_neg hi,Equiv.trans_apply]
  by_cases ha : π i = a
  · rw [ha,Equiv.swap_apply_right]
    exact hl i hi _ _ ((hs _).trans (if_pos rfl)) ((hs _).trans (if_neg h))
  rw [Equiv.swap_apply_of_ne_of_ne (π.injective.ne hi) ha]

lemma lower {v : Fin n → Finset (Fin m) → ℝ} {z a b : Fin n}
    (hv : ∀ i, i ≠ z → ∀ (S : Finset (Fin m)) e, S.card = k → e ∉ S →
      v i (insert e S) - v i S ≤ 1)
    {σ : Fin m → Fin n} (hs : shape k σ a) (hb : b ≠ a)
    (e : Fin m) (he : σ e = b) (π : Equiv.Perm (Fin n)) (hp : π z = b) :
    score v z (Function.update σ e a) π ≤ score v z σ π + 1 := by
  obtain ⟨_,aa,rest⟩ := transfer hs hb he
  have tot : (∑ i, if π i = a then (1:ℝ) else 0) = 1 := by
    rw [Equiv.sum_comp π (fun i => if i = a then (1:ℝ) else 0)]
    simp
  unfold score
  conv_rhs => rhs; rw [← tot]
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i = z
  · simp [hi,hp,hb]
  rw [if_neg hi,if_neg hi]
  have hne : π i ≠ b := by rw [← hp]; exact π.injective.ne hi
  by_cases ha : π i = a
  · rw [if_pos ha,ha,aa]
    have h := hv i hi _ e ((hs a).trans (if_pos rfl)) (by simp [bundle_of,he,hb])
    linarith only [h]
  rw [if_neg ha,rest _ hne ha,add_zero]
end SubsidyLayer

theorem monotone_goods_one_dollar_subsidy_one_short {m n k : ℕ}
    (hm : m+1 = n*(k+1)) (v : Fin n → Finset (Fin m) → ℝ) (z : Fin n)
    (hv : ∀ i, i ≠ z → ∀ (S : Finset (Fin m)) e, S.card = k → e ∉ S → v i (insert e S) - v i S ≤ 1)
    (hl : ∀ i, i ≠ z → ∀ S T : Finset (Fin m), S.card = k → T.card = k+1 → v i S ≤ v i T) :
    ∃ (τ : Fin m → Fin n) (p : Fin n → ℝ),
      is_envy_free_with_subsidy v τ p ∧ ∀ i, p i ≤ 1 := by
  obtain ⟨σ,a,π,hs,hπ,high,low⟩ := SubsidyLayer.least v z hm
  apply subsidy_of_fixed_row_deletions v σ z 1
  intro x b f _
  obtain ⟨g,hg,le⟩ := SubsidyLayer.upper hl hs f
  have h := le.trans (high g hg)
  by_cases hb : b = a
  · exact ⟨π,hπ.trans hb.symm,h.trans (le_add_of_nonneg_right zero_le_one)⟩
  have pos : 0 < (bundle_of σ b).card := by rw [hs b,if_neg hb]; omega
  obtain ⟨e,he⟩ := Finset.card_pos.mp pos
  have hse : σ e = b := (Finset.mem_filter.mp he).2
  obtain ⟨ρ,hρ,hlo⟩ := low _ b (SubsidyLayer.transfer hs hb hse).1
  exact ⟨ρ,hρ,(h.trans hlo).trans (SubsidyLayer.lower hv hs hb e hse ρ hρ)⟩
