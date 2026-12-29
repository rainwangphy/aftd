import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubsidyReserveMatrix
import AFTD.Kb.GameTheoryEconomics.SubsidyOfFixedRowDeletions
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsEnvyFreeWithSubsidy
import AFTD.Kb.GameTheoryEconomics.SubsidyPlacementLines

/-!
# monotone_goods_one_dollar_subsidy_marked_labels

Topic: fair_division   Node: 9da42ca86f0f

Provenance: original. Related work: OP-4525, IN-3336. Section 6 of arXiv:2612.40813 asks for envy-free payments up to one. Extends the single-label transfer route in monotone_goods_one_dollar_subsidy_switch_family by recoloring assignments with a duplicated column. Numerical comparisons in 90761, 90763 and the separating instance in 90768 and 90779. See state/campaigns/subsidy3336/MARKS.md.

For real valuations on bundles of any finite set of goods fix an exceptional agent z, a nonempty family of complete allocations, a set H of marked labels and a real offset for each allocation. Ignore z in all tests. Whenever someone values label b more than one above a, require a to be marked and b unmarked. In that case require another allocation in the family with unchanged scores off a,b, and bounds M,C. New b may exceed old a by at most M for any one agent. For any two distinct agents the sum of their respective scores on new a and new b may exceed the sum of their scores on two copies of old a by at most C. Require M plus (the number of marked labels minus one) times C plus the change in offset to be at most the number of marked labels. Then a complete allocation with envy-eliminating subsidies in [0,1] exists for everyone including z.
-/

set_option maxHeartbeats 2000000
open Finset SubsidyPlacement SubsidyReserve
namespace SubsidySeveral
variable {n : ℕ}

noncomputable def raw (z : Fin n) (X : Fin n → Fin n → ℝ) (d : Fin n → Fin n) :=
  ∑ i, if i = z then 0 else X i (d i)

def dup (a b : Fin n) (π : P n) (i : Fin n) := if π i = b then a else π i

noncomputable def diff (z a : Fin n) (X Y : Fin n → Fin n → ℝ) (π : P n)
    (j : Fin n) : ℝ :=
  if π.symm j = z then 0 else Y (π.symm j) j - X (π.symm j) a

lemma edit (z a b : Fin n) (hab : a ≠ b)
    (X Y : Fin n → Fin n → ℝ) (π : P n)
    (keep : ∀ i, i ≠ z → ∀ j, j ≠ a → j ≠ b → Y i j = X i j) :
    score z Y π = raw z X (dup a b π) + diff z a X Y π a + diff z a X Y π b := by
  let f := diff z a X Y π
  let g := fun j => (if j = a then f a else 0) + (if j = b then f b else 0)
  have s : (∑ i, g (π i)) = f a + f b := by
    rw [Equiv.sum_comp π g]
    simp [g,sum_add_distrib]
  rw [add_assoc,← s,score,raw,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have e : f (π i) = if i = z then 0 else Y i (π i) - X i a := by simp [f,diff]
  by_cases h : π i = a
  · rw [h] at e
    simp only [dup,g,h,if_true,if_neg hab,e,add_zero]
    split <;> ring
  by_cases k : π i = b
  · rw [k] at e
    simp only [dup,g,k,if_true,if_neg (Ne.symm hab),e,zero_add]
    split <;> ring
  by_cases hi : i = z
  · subst i
    simp [g,h,k]
  simp [dup,g,h,k,hi,keep i hi _ h k]

lemma move (z a b : Fin n) (hab : a ≠ b)
    (X Y : Fin n → Fin n → ℝ) (M C : ℝ)
    (keep : ∀ i, i ≠ z → ∀ j, j ≠ a → j ≠ b → Y i j = X i j)
    (one : ∀ i, i ≠ z → Y i b ≤ X i a + M)
    (two : ∀ i j, i ≠ z → j ≠ z → i ≠ j → Y i a + Y j b ≤ X i a + X j a + C) :
    W z Y a ≤ W z X b + M ∧
      ∀ k, k ≠ a → k ≠ b → W z Y k + W z X a ≤ W z X k + W z X b + C := by
  classical
  constructor
  · obtain ⟨π,hπ,ht⟩ := attains z Y a
    have hb : π.symm b ≠ z := fun e => hab (by rw [← hπ,← e,π.apply_symm_apply])
    have ha : π.symm a = z := by rw [← hπ,π.symm_apply_apply]
    have hr : raw z X (dup a b π) = score z X (π.trans (Equiv.swap a b)) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i = z
      · simp [hi]
      have ni : π i ≠ a := by rw [← hπ]; exact π.injective.ne hi
      by_cases bi : π i = b
      · simp [dup,bi]
      simp [dup,bi,Equiv.swap_apply_of_ne_of_ne ni bi]
    rw [← ht,edit z a b hab X Y π keep,hr,diff,diff,if_pos ha,if_neg hb]
    have hu := upper z X b (π.trans (Equiv.swap a b)) (by simp [hπ])
    linarith only [one _ hb,hu]
  · intro k ka kb
    obtain ⟨π,hπ,ht⟩ := attains z Y k
    obtain ⟨ρ,hρ,hs⟩ := attains z X a
    have hb : π.symm b ≠ z := fun e => kb (by rw [← hπ,← e,π.apply_symm_apply])
    have ha : π.symm a ≠ z := fun e => ka (by rw [← hπ,← e,π.apply_symm_apply])
    let d := dup a b π
    have bal (r : Fin n → ℝ) : (∑ i, r (d i)) + r b = (∑ i, r i) + r a := by
      have iden (i : Fin n) : r (d i) = r (π i) + (if π i = b then r a - r b else 0) := by
        by_cases h : π i = b <;> simp [d,dup,h]
      simp only [iden,sum_add_distrib]
      rw [Equiv.sum_comp π r,Equiv.sum_comp π (fun j => if j = b then r a - r b else 0)]
      simp
      ring
    obtain ⟨τ,ψ,hτ,hψ,he⟩ := SubsidyOmit.color d (Function.update ρ z b) z
      (SubsidyOmit.balance d b a z ρ hρ bal)
    have u := upper z X k τ (by simp [hτ,d,dup,hπ,kb])
    have v := upper z X b ψ (by simp [hψ])
    have e : raw z X d + score z X ρ = score z X τ + score z X ψ := by
      have eq := he (fun i j => if i = z then 0 else X i j)
      have ok : raw z X (Function.update ρ z b) = score z X ρ := by
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : i = z <;> simp [hi]
      rw [← ok]
      exact eq.symm
    rw [← ht,← hs,edit z a b hab X Y π keep,diff,diff,if_neg ha,if_neg hb]
    unfold d at e
    linarith only [u,v,e,two _ _ ha hb (π.symm.injective.ne hab)]

lemma total (H : Finset (Fin n)) (F G : Fin n → ℝ) (a b : Fin n)
    (ha : a ∈ H) (hb : b ∉ H) (M C P Q : ℝ)
    (one : G a ≤ F b + M)
    (two : ∀ k, k ≠ a → k ≠ b → G k + F a ≤ F k + F b + C)
    (cost : M + ((H.card : ℝ) - 1) * C + Q ≤ H.card + P)
    (opt : (∑ k ∈ H, F k) + P ≤ (∑ k ∈ H, G k) + Q) :
    F a ≤ F b + 1 := by
  by_contra! h
  have k : (∑ j ∈ H.erase a, G j) ≤ ∑ j ∈ H.erase a, (F j + (F b - F a + C)) := by
    refine sum_le_sum fun j hj => ?_
    obtain ⟨ja,hj⟩ := mem_erase.mp hj
    have jb : j ≠ b := fun e => hb (e ▸ hj)
    linarith only [two j ja jb]
  have pos : 0 < H.card := card_pos.mpr ⟨a,ha⟩
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_erase_of_mem ha,
    Nat.cast_sub pos,Nat.cast_one] at k
  rw [← sum_erase_add H F ha,← sum_erase_add H G ha] at opt
  have v := mul_lt_mul_of_pos_left h (show (0:ℝ) < H.card by exact_mod_cast pos)
  linarith only [v,k,opt,cost,one]

end SubsidySeveral

theorem monotone_goods_one_dollar_subsidy_marked_labels {m n : ℕ}
    (v : Fin n → Finset (Fin m) → ℝ) (z : Fin n)
    (S : Finset (Fin m → Fin n)) (hne : S.Nonempty)
    (H : Finset (Fin n)) (φ : (Fin m → Fin n) → ℝ)
    (step : ∀ σ ∈ S, ∀ a b, (∃ i, i ≠ z ∧ v i (bundle_of σ a) + 1 < v i (bundle_of σ b)) →
      a ∈ H ∧ b ∉ H ∧ ∃ τ ∈ S, ∃ M C : ℝ,
        (∀ i, i ≠ z → ∀ j, j ≠ a → j ≠ b → v i (bundle_of τ j) = v i (bundle_of σ j)) ∧
        (∀ i, i ≠ z → v i (bundle_of τ b) ≤ v i (bundle_of σ a) + M) ∧
        (∀ i j, i ≠ z → j ≠ z → i ≠ j →
          v i (bundle_of τ a) + v j (bundle_of τ b) ≤
          v i (bundle_of σ a) + v j (bundle_of σ a) + C) ∧
        M + ((H.card : ℝ) - 1) * C + φ τ ≤ H.card + φ σ) :
    ∃ (τ : Fin m → Fin n) (p : Fin n → ℝ), is_envy_free_with_subsidy v τ p ∧ ∀ i, p i ≤ 1 := by
  classical
  let X := fun (σ : Fin m → Fin n) (i a : Fin n) => v i (bundle_of σ a)
  let F := fun σ => W z (X σ)
  obtain ⟨σ,hσ,low⟩ := exists_min_image S (fun σ => (∑ a ∈ H, F σ a) + φ σ) hne
  refine subsidy_of_fixed_row_deletions v σ z 1 ?_
  intro a b π hπ
  obtain ⟨ρ,hρ,hr⟩ := attains z (X σ) b
  refine ⟨ρ,hρ, (upper z (X σ) a π hπ).trans ?_⟩
  change W z (X σ) a ≤ score z (X σ) ρ + 1
  rw [hr]
  by_cases h : ∃ i, i ≠ z ∧ v i (bundle_of σ a) + 1 < v i (bundle_of σ b)
  · obtain ⟨ha,hb,τ,hτ,M,C,hk,ho,ht,hc⟩ := step σ hσ a b h
    have hab : a ≠ b := fun e => hb (e ▸ ha)
    obtain ⟨one,two⟩ := SubsidySeveral.move z a b hab (X σ) (X τ) M C hk ho ht
    exact SubsidySeveral.total H (F σ) (F τ) a b ha hb M C (φ σ) (φ τ)
      one two hc (low τ hτ)
  · exact changeOmission z (X σ) a b (fun i hi => le_of_not_gt (fun ht => h ⟨i,hi,ht⟩))
