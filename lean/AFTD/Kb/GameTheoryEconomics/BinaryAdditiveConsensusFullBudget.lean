import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeableOfEnvyFree
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable

/-!
# binary_additive_consensus_full_budget

Topic: fair_division   Node: 4e874acf3154

Provenance: original. Related work: OP-4563. Obstruction to the stronger simultaneous comparisons in monotone_consensus_exp_bound and sparse_fractional_consensus_rounding. Compare arXiv:2502.10516 and arXiv:2504.18489 on consensus division and multicolor discrepancy. The focus is the exact deletion threshold for sparse instances with a perfectly envy-free assignment.

For each positive integer k and prime p larger than k, set n equal to p to the power k+1 and m equal to nk. There are n additive valuations on m goods, with each item valued at zero or one, admitting a complete envy-free and envy-freeable allocation in which every agent receives value k. Yet for every partition of the goods into n labeled bundles there exist an agent and two bundles such that the first is strictly preferred to the second even after any deletion of fewer than k goods from the first.
-/

set_option maxHeartbeats 1600000
namespace PlaneRows
open Finset
variable {k p : ℕ} [Fact p.Prime]
abbrev V (p k : ℕ) := Fin (k+1) → ZMod p

lemma plane {m : ℕ} (S : Finset (Fin m)) (hS : S.card = k)
    (y : Fin m → V p k) : ∃ x : V p k, x ≠ 0 ∧ ∀ g ∈ S, x ⬝ᵥ y g = 0 := by
  let d := fun (x : V p k) (g : ↥S) => x ⬝ᵥ y g.val
  have h : Fintype.card (↥S → ZMod p) < Fintype.card (V p k) := by
    simp only [V,Fintype.card_fun,Fintype.card_coe,hS,ZMod.card,Fintype.card_fin]
    exact pow_lt_pow_right₀ (Fact.out : Nat.Prime p).one_lt (Nat.lt_succ_self _)
  obtain ⟨u,v,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt d h
  refine ⟨u-v,sub_ne_zero.mpr ne,?_⟩
  intro g hg
  rw [sub_dotProduct,sub_eq_zero]
  exact congrFun eq ⟨g,hg⟩
lemma sparse (hk : 0 < k) (hp : k < p) (x : V p k) (hx : x ≠ 0) :
    (univ.filter (fun g : V p k × Fin k => x ⬝ᵥ g.1 = 0 ∨ g.1 = x)).card <
      Fintype.card (V p k) := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  let u : V p k := (x i)⁻¹ • (Pi.single i 1 : V p k)
  have hu : x ⬝ᵥ u = 1 := by
    unfold u
    rw [dotProduct_smul, dotProduct_single_one, smul_eq_mul, inv_mul_cancel₀ hi]
  let K := univ.filter (fun v : V p k => x ⬝ᵥ v = 0)
  let F : ↥K × ZMod p → V p k := fun z => z.1.val + z.2 • u
  have readF (z : ↥K × ZMod p) : x ⬝ᵥ F z = z.2 := by
    have hz : x ⬝ᵥ z.1.val = 0 := (mem_filter.mp z.1.property).2
    unfold F
    rw [dotProduct_add, dotProduct_smul, hz, hu, smul_eq_mul, mul_one, zero_add]
  have inj : Function.Injective F := by
    intro a b e
    have h : a.2 = b.2 := by rw [← readF a, ← readF b, e]
    refine Prod.ext (Subtype.ext ?_) h
    change a.1.val + a.2 • u = b.1.val + b.2 • u at e
    rw [h] at e
    exact add_right_cancel e
  have dim : Fintype.card (V p k) = p^k * p := by
    unfold V
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_succ]
  have hK : K.card ≤ p^k := by
    have h := Fintype.card_le_of_injective F inj
    rw [Fintype.card_prod, Fintype.card_coe, ZMod.card, dim] at h
    exact Nat.le_of_mul_le_mul_right h (hk.trans hp)
  have incl : univ.filter (fun g : V p k × Fin k => x ⬝ᵥ g.1 = 0 ∨ g.1 = x) ⊆
      (insert x K) ×ˢ (univ : Finset (Fin k)) := by
    intro g hg
    refine mem_product.mpr ⟨mem_insert.mpr ?_, mem_univ _⟩
    rcases (mem_filter.mp hg).2 with h | h
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩)
    · exact Or.inl h
  have big : k < p^k := hp.trans_le (le_self_pow₀ (show 1 ≤ p by omega) hk.ne')
  calc
    _ ≤ ((insert x K) ×ˢ (univ : Finset (Fin k))).card := card_le_card incl
    _ = (insert x K).card * k := by rw [card_product, card_univ, Fintype.card_fin]
    _ ≤ (p^k + 1) * k := Nat.mul_le_mul_right _ ((card_insert_le x K).trans
      (Nat.add_le_add_right hK 1))
    _ = p^k * k + k := by rw [add_mul, one_mul]
    _ < p^k * k + p^k := Nat.add_lt_add_left big _
    _ = p^k * (k + 1) := by rw [mul_add, mul_one]
    _ ≤ p^k * p := Nat.mul_le_mul_left _ hp
    _ = _ := dim.symm

end PlaneRows

open PlaneRows Finset

theorem binary_additive_consensus_full_budget {k p n m : ℕ} [Fact p.Prime]
    (hk : 0 < k) (hp : k < p) (hn : n = p^(k+1)) (hm : m = n*k) :
    ∃ w : Fin n → Fin m → ℝ, (∀ i g, w i g = 0 ∨ w i g = 1) ∧
      (∃ A : Fin m → Fin n, allocation_is_envy_freeable (fun i => additive_valuation (w i)) A ∧
        ∀ i j, additive_valuation (w i) (allocation_bundle A j) ≤
          additive_valuation (w i) (allocation_bundle A i) ∧
          additive_valuation (w i) (allocation_bundle A i) = k) ∧
      ∀ A : Fin m → Fin n, ∃ i a b, ∀ R ⊆ allocation_bundle A a, R.card < k →
        additive_valuation (w i) (allocation_bundle A b) <
          additive_valuation (w i) (allocation_bundle A a \ R) := by
  classical
  have size : Fintype.card (V p k) = n := by
    simp [PlaneRows.V,ZMod.card,hn]
  let r : Fin n ≃ V p k := Fintype.equivOfCardEq (by simpa using size.symm)
  let e : Fin m ≃ V p k × Fin k := Fintype.equivOfCardEq (by simp [size,hm])
  let likes := fun i g => r i ⬝ᵥ (e g).1 = 0 ∨ (e g).1 = r i
  let w := fun i g => if likes i g then (1:ℝ) else 0
  have nn (i g) : 0 ≤ w i g := by unfold w; split <;> norm_num
  have unit (i g) (h : likes i g) : w i g = 1 := if_pos h
  refine ⟨w,fun i g => by unfold w; split <;> simp,?_,?_⟩
  · let A := fun g => r.symm (e g).1
    have own (i g) : g ∈ allocation_bundle A i ↔ (e g).1 = r i := by
      simp [allocation_bundle,A,Equiv.symm_apply_eq]
    have count (i) : (allocation_bundle A i).card = k := by
      let f : Fin k → Fin m := fun j => e.symm (r i,j)
      have fi : Function.Injective f := fun _ _ h => congrArg Prod.snd (e.symm.injective h)
      have eq : allocation_bundle A i = univ.image f := by
        ext g
        rw [own,mem_image]
        constructor
        · intro h
          exact ⟨(e g).2,mem_univ _,by simp [f,← h]⟩
        rintro ⟨j,_,rfl⟩
        simp [f]
      rw [eq,card_image_of_injective _ fi,card_univ,Fintype.card_fin]
    have exactv (i) : additive_valuation (w i) (allocation_bundle A i) = k := by
      unfold additive_valuation
      rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (fun g hg => unit i g (.inr ((own i g).mp hg)))]
      simp [count]
    have fair (i j) : additive_valuation (w i) (allocation_bundle A j) ≤
        additive_valuation (w i) (allocation_bundle A i) := by
      rw [exactv]
      calc
        _ ≤ ∑ _g ∈ allocation_bundle A j, (1:ℝ) :=
          sum_le_sum (fun g _ => by unfold w; split <;> norm_num)
        _ = _ := by simp [count]
    exact ⟨A,allocation_is_envy_freeable_of_envy_free _ _ fair,fun i j => ⟨fair i j,exactv i⟩⟩
  intro A
  have pos : 0 < n := hn.symm ▸ pow_pos (show 0 < p from hk.trans hp) _
  have nz : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,pos⟩,mem_univ _⟩
  obtain ⟨a,_,big⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s:=univ) (f:=A) (n:=k) (fun g _ => mem_univ _) nz (by simp [hm])
  change k ≤ (allocation_bundle A a).card at big
  obtain ⟨S,sub,card⟩ := exists_subset_card_eq big
  obtain ⟨x,hx,dot⟩ := PlaneRows.plane (p:=p) S card (fun g => (e g).1)
  obtain ⟨i,rfl⟩ := r.surjective x
  let U := univ.filter (likes i)
  have few : U.card < n := by
    let T := univ.filter fun g : V p k × Fin k => r i ⬝ᵥ g.1 = 0 ∨ g.1 = r i
    have incl : U.image e ⊆ T := by
      intro t ht
      obtain ⟨g,hg,rfl⟩ := mem_image.mp ht
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hg).2⟩
    have le := card_le_card incl
    rw [card_image_of_injective _ e.injective] at le
    exact le.trans_lt ((PlaneRows.sparse hk hp (r i) hx).trans_eq size)
  have missing : ∃ b : Fin n, b ∉ U.image A := by
    by_contra! h
    have le := (card_le_card (show univ ⊆ U.image A from fun b _ => h b)).trans card_image_le
    rw [card_univ,Fintype.card_fin] at le
    exact few.not_ge le
  obtain ⟨b,hb⟩ := missing
  have none : additive_valuation (w i) (allocation_bundle A b) = 0 := by
    apply sum_eq_zero
    intro g hg
    exact if_neg (fun h => hb (mem_image.mpr
      ⟨g,mem_filter.mpr ⟨mem_univ _,h⟩,(mem_filter.mp hg).2⟩))
  refine ⟨i,a,b,?_⟩
  intro R _ er
  have miss : ¬ S ⊆ R := fun l => er.not_ge (card ▸ card_le_card l)
  obtain ⟨g,hg,ng⟩ := not_subset.mp miss
  have good := unit i g (Or.inl (dot g hg))
  rw [none]
  exact lt_of_lt_of_le (show 0 < w i g by rw [good]; norm_num)
    (single_le_sum (f:=w i) (fun j _ => nn i j) (mem_sdiff.mpr ⟨sub hg,ng⟩))
