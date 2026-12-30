import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubsidyTwoLossExtension
import AFTD.Kb.GameTheoryEconomics.SubsidyTwoTokenExtension
import AFTD.Kb.GameTheoryEconomics.SubsidyIffDuplicateWelfare
import AFTD.Kb.GameTheoryEconomics.IsEnvyFreeWithSubsidy
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# monotone_goods_one_dollar_subsidy_two_low_menus

Topic: fair_division   Node: 57ea159a5fb6

Provenance: original. Related work: OP-4525, IN-3421. Two short positions in the monotone goods subsidy problem, arXiv:2612.40813 §6. See state/campaigns/subsidy3421/BOX.md. Uses the two-slot assignment exchange from the earlier two-good extension.

For n≥2 agents and arbitrary real valuations on sets of m goods, let H,X,Y be three real value matrices indexed by label then agent. Each X(a,i) and Y(a,i) is at least H(a,i)−1 and at most every H(b,i). For each ordered pair of distinct labels x,y, form M by setting M(x,i)=X(x,i), M(y,i)=Y(y,i) and M(a,i)=H(a,i) for all other labels a and all agents i. Assume for each such pair that there exist a permutation π maximizing the total sum of M(π(i),i), a complete allocation of the goods and nonnegative real numbers t(j) satisfying all of the following. Each agent i values agent j's bundle at most M(π(j),i)−t(j), with equality for i=j. For each j either t(j)=0 or some agent i values j's bundle at least M(π(i),i). Then a complete allocation exists with envy-free subsidies in [0,1].
-/

open Finset Function TokenAssign
set_option maxHeartbeats 1500000

namespace SubsidyLowMenu

lemma initial {n : ℕ} (M : Fin n → Fin n → ℝ)
    (hM : ∀ i a b, M a i ≤ M b i + 1) :
    ∃ (π : Equiv.Perm (Fin n)) (p : Fin n → ℝ), (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
      ∀ i j, M (π j) i + p j ≤ M (π i) i + p i := by
  classical
  apply (subsidy_iff_duplicate_welfare (fun i j => M j i) 1).2
  intro a b f hf
  by_cases ab : a = b
  · subst b
    have bf := eq_perm f (fun r => add_right_cancel (hf r))
    exact ⟨Equiv.ofBijective f bf, by change _ ≤ (∑ i, M (f i) i) + 1; linarith⟩
  have ex : ∃ i, f i = b := by
    by_contra! he
    have t := hf (fun i => if i = b then 1 else 0)
    simp [ab,he] at t
    norm_num at t
  obtain ⟨i,hi⟩ := ex
  have bij : Bijective (update f i a) := by
    apply eq_perm
    intro r
    have z := edit_general (fun _ => r) f i a
    rw [hi] at z
    linarith only [z,hf r]
  refine ⟨Equiv.ofBijective _ bij,?_⟩
  change _ ≤ (∑ j, M (update f i a j) j) + 1
  have z := edit_general (fun u v => M v u) f i a
  linarith only [z,hM i (f i) a]

end SubsidyLowMenu

theorem monotone_goods_one_dollar_subsidy_two_low_menus {n m : ℕ} (hn : 2 ≤ n)
    (v : Fin n → Finset (Fin m) → ℝ)
    (H X Y : Fin n → Fin n → ℝ)
    (hX : ∀ i a b, H a i - 1 ≤ X a i ∧ X a i ≤ H b i)
    (hY : ∀ i a b, H a i - 1 ≤ Y a i ∧ Y a i ≤ H b i)
    (hreal : ∀ x y : Fin n, x ≠ y → ∃ π : Equiv.Perm (Fin n),
      let M := Function.update (Function.update H x (X x)) y (Y y)
      (∀ τ : Equiv.Perm (Fin n), (∑ i, M (τ i) i) ≤ ∑ i, M (π i) i) ∧
      ∃ (σ : Fin m → Fin n) (t : Fin n → ℝ), (∀ j, 0 ≤ t j) ∧
        (∀ i, v i (bundle_of σ i) + t i = M (π i) i) ∧
        (∀ i j, v i (bundle_of σ j) + t j ≤ M (π j) i) ∧
        ∀ j, t j = 0 ∨ ∃ i, M (π i) i ≤ v i (bundle_of σ j)) :
    ∃ (σ : Fin m → Fin n) (p : Fin n → ℝ),
      is_envy_free_with_subsidy v σ p ∧ ∀ i, p i ≤ 1 := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hs (i a b) : H a i ≤ H b i + 1 := by
    linarith only [(hX i a b).1,(hX i a b).2]
  obtain ⟨ρ,q,hq,he⟩ := SubsidyLowMenu.initial H hs
  obtain ⟨z,_,hz⟩ := exists_max_image univ q univ_nonempty
  let u := fun i => H (ρ i) i + q i - q z
  let δ := fun j => q z - q j
  let V := fun j i => H (ρ j) i - u i
  let A := fun j i => X (ρ j) i - u i
  let B := fun j i => Y (ρ j) i - u i
  have dp (j) : 0 ≤ δ j ∧ δ j ≤ 1 :=
    ⟨sub_nonneg.mpr (hz j (mem_univ _)), by unfold δ; linarith only [(hq z).2,(hq j).1]⟩
  have ub (j i) : V j i ≤ δ j := by
    unfold V u δ
    linarith only [he i j]
  have diag (j) : V j j = δ j := by unfold V u δ; ring
  have ax (j i) : V j i - 1 ≤ A j i ∧ A j i ≤ 0 := by
    unfold V A u
    constructor
    · linarith only [(hX i (ρ j) (ρ z)).1]
    · linarith only [(hX i (ρ j) (ρ z)).2,he i z]
  have ay (j i) : V j i - 1 ≤ B j i ∧ B j i ≤ 0 := by
    unfold V B u
    constructor
    · linarith only [(hY i (ρ j) (ρ z)).1]
    · linarith only [(hY i (ρ j) (ρ z)).2,he i z]
  obtain ⟨x,y,xy,π,p,hp,good⟩ := subsidy_two_loss_extension hn V A B δ dp ub diag ax ay
  let M := update (update H (ρ x) (X (ρ x))) (ρ y) (Y (ρ y))
  let L := update (update V x (A x)) y (B y)
  let α := π.trans ρ
  have eq (j i) : L j i = M (ρ j) i - u i := by
    by_cases jy : j = y
    · simp [L,M,jy,B]
    by_cases jx : j = x
    · simp [L,M,jx,xy,A]
    simp [L,M,jx,jy,V]
  have ef (i j) : M (α j) i + p j ≤ M (α i) i + p i := by
    have g : L (π j) i + p j ≤ L (π i) i + p i := good i j
    rw [eq,eq] at g
    change M (ρ (π j)) i + p j ≤ M (ρ (π i)) i + p i
    linarith only [g]
  obtain ⟨γ,maximal,σ,t,nt,own,other,safe⟩ := hreal (ρ x) (ρ y) (ρ.injective.ne xy)
  let β := γ.trans α.symm
  have hi (i) : M (γ i) i + p (β i) ≤ M (α i) i + p i := by
    simpa [β] using ef i (β i)
  have se : (∑ i, (M (γ i) i + p (β i))) = ∑ i, (M (α i) i + p i) := by
    apply le_antisymm (sum_le_sum (fun i _ => hi i))
    rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp β p]
    exact add_le_add (maximal α) le_rfl
  have eg (i j) : M (γ j) i + p (β j) ≤ M (γ i) i + p (β i) := by
    rw [(sum_eq_sum_iff_of_le (s := univ) (fun r _ => hi r)).mp se i (mem_univ i)]
    simpa [β] using ef i (β j)
  refine ⟨σ,fun j => p (β j) + t j,⟨fun i => add_nonneg (hp (β i)).1 (nt i),?_⟩,?_⟩
  · intro i j
    change v i (bundle_of σ j) + (p (β j) + t j) ≤ v i (bundle_of σ i) + (p (β i) + t i)
    linarith only [own i,other i j,eg i j]
  · intro j
    change p (β j) + t j ≤ 1
    rcases safe j with z | ⟨i,le⟩
    · exact (add_le_of_nonpos_right z.le).trans (hp (β j)).2
    linarith only [other i j,eg i j,le,(hp (β i)).2]
