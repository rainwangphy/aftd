import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourSwapReserve
import AFTD.Kb.GameTheoryEconomics.Ef1FourLayerCriterion

/-!
# ef1_four_balanced_threshold

Topic: fair_division   Node: ec582504c42d

Provenance: original. Related work: OP-4560, Section 6 of https://hexagonmath.org/2612.03439v2. Balancedness can obstruct ordinary EF1 even in additive mixed instances as observed on p. 2 of https://arxiv.org/pdf/2612.29275. See also https://cdn.aaai.org/ojs/3995/3995-13-7054-1-10-20190704.pdf on the secretive version with monotone goods.

Fix k at least 1 and m = 4k+1. For four agents with arbitrary real set valuations, indifference of agents 2 and 3 among all k-item sets guarantees a complete EF1 allocation with sizes k+1, k, k, k in some order. Here EF1 permits one deletion in total from either bundle per comparison. This count of indifferent agents is sharp. There is a single valuation w taking values in {0,1,2} such that with one zero valuation and three copies of w no balanced EF1 allocation exists. For the same w even the three known valuations w, w, zero admit no balanced partition in which every reserved slot leaves a matching of the three observers to the other slots with EF1 against all four.
-/

namespace EfFlip
open EfBalanced Finset

def Fair {m : ℕ} (k : ℕ) (v : Fin 4 → Finset (Fin m) → ℝ) :=
  ∃ B : Slots m, Split B ∧ EvenSlots k B ∧ ∀ i : Fin 4, Fits (v i) B i

lemma apply_ready {m k : ℕ} (v : Fin 4 → Finset (Fin m) → ℝ)
    (h : Robust k (fun i => v i.succ)) : Fair k v := by
  obtain ⟨B,hs,he,hB⟩ := h
  obtain ⟨s,_,ht⟩ := exists_max_image (univ : Finset (Fin 4)) (fun i => v 0 (B i))
    ⟨0,mem_univ _⟩
  obtain ⟨a,ha,hne,hacc⟩ := hB s
  let e : Fin 4 → Fin 4 := Fin.cons s a
  have hi : Function.Injective e := by
    intro i j eq
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · exact (hne _ eq.symm).elim
    · exact (hne _ eq).elim
    · exact congrArg Fin.succ (ha eq)
  have onto := Finite.injective_iff_surjective.mp hi
  refine ⟨B ∘ e,?_,?_,?_⟩
  · intro g
    obtain ⟨p,hp,_⟩ := hs g
    obtain ⟨i,rfl⟩ := onto p
    exact ⟨i,hp,fun _ hj => hi ((hs g).unique hj hp)⟩
  · obtain ⟨p,hp,hq⟩ := he
    obtain ⟨i,rfl⟩ := onto p
    exact ⟨i,hp,fun j h => hq _ (fun he => h (hi he))⟩
  intro i j
  cases i using Fin.cases with
  | zero => exact Or.inl (ht (e j) (mem_univ _))
  | succ i => exact hacc i (e j)
end EfFlip

namespace EfFlip
open EfBalanced Finset
variable {m k : ℕ}

noncomputable def trilean {m : ℕ} (k : ℕ) (x y : Fin m) (A : Finset (Fin m)) : ℝ :=
  if A.card + 1 = k then 1
  else if (A.card = k ∧ (x ∈ A ∨ y ∈ A)) ∨ (A.card = k+1 ∧ x ∈ A ∧ y ∈ A) then 2
  else 0

lemma trilean_range (k : ℕ) (x y : Fin m) (A : Finset (Fin m)) :
    trilean k x y A = 0 ∨ trilean k x y A = 1 ∨ trilean k x y A = 2 := by
  unfold trilean
  split_ifs <;> simp

lemma marked_drop {x y : Fin m} (hxy : x ≠ y) {A : Finset (Fin m)}
    (h : (A.card = k ∧ (x ∈ A ∨ y ∈ A)) ∨ (A.card = k+1 ∧ x ∈ A ∧ y ∈ A)) :
    trilean k x y A = 2 ∧ ∀ g ∈ A, 0 < trilean k x y (A.erase g) := by
  have hn : A.card + 1 ≠ k := by rcases h with h|h <;> omega
  refine ⟨by rw [trilean,if_neg hn,if_pos h],fun g hg => ?_⟩
  have hc := card_erase_add_one hg
  rcases h with ⟨hs,_⟩|⟨hs,hx,hy⟩
  · rw [trilean,if_pos (hc.trans hs)]
    norm_num
  have hsize : (A.erase g).card = k := by omega
  have hp : x ∈ A.erase g ∨ y ∈ A.erase g := by
    by_cases he : x = g
    · exact Or.inr (mem_erase.mpr ⟨he ▸ hxy.symm,hy⟩)
    exact Or.inl (mem_erase.mpr ⟨he,hx⟩)
  have hn' : (A.erase g).card + 1 ≠ k := by omega
  have ht : ((A.erase g).card = k ∧ (x ∈ A.erase g ∨ y ∈ A.erase g)) ∨
      ((A.erase g).card = k+1 ∧ x ∈ A.erase g ∧ y ∈ A.erase g) := Or.inl ⟨hsize,hp⟩
  rw [trilean,if_neg hn',if_pos ht]
  norm_num

lemma mark_required {m k : ℕ} (x y : Fin m) (hxy : x ≠ y)
    (B : Slots m) (hs : Split B) (he : EvenSlots k B) (i : Fin 4)
    (hi : Fits (trilean k x y) B i) : x ∈ B i ∨ y ∈ B i := by
  obtain ⟨p,hp,hsmall⟩ := he
  have target : ∃ j, ((B j).card = k ∧ (x ∈ B j ∨ y ∈ B j)) ∨
      ((B j).card = k+1 ∧ x ∈ B j ∧ y ∈ B j) := by
    obtain ⟨q,hx,_⟩ := hs x
    obtain ⟨r,hy,_⟩ := hs y
    by_cases hq : q = p
    · by_cases hr : r = p
      · exact ⟨p,Or.inr ⟨hp,hq ▸ hx,hr ▸ hy⟩⟩
      exact ⟨r,Or.inl ⟨hsmall r hr,Or.inr hy⟩⟩
    exact ⟨q,Or.inl ⟨hsmall q hq,Or.inl hx⟩⟩
  obtain ⟨j,hj⟩ := target
  obtain ⟨ht,hd⟩ := marked_drop hxy hj
  by_contra h
  obtain ⟨hx,hy⟩ := not_or.mp h
  have hn : (B i).card + 1 ≠ k := by
    by_cases he : i = p
    · rw [he,hp]; omega
    rw [hsmall i he]; omega
  have hz : trilean k x y (B i) = 0 := by simp [trilean,hn,hx,hy]
  have hij : i ≠ j := by
    intro he
    rw [he,ht] at hz
    norm_num at hz
  have hs' := disj hs hij
  rcases hi j with hle|⟨g,hg,hle⟩
  · rw [ht,hz] at hle
    norm_num at hle
  rcases mem_union.mp hg with hg|hg
  · rw [erase_eq_of_notMem (disjoint_left.mp hs' hg),ht] at hle
    have hx' : x ∉ (B i).erase g := fun e => hx (mem_of_mem_erase e)
    have hy' : y ∉ (B i).erase g := fun e => hy (mem_of_mem_erase e)
    have hcap : trilean k x y ((B i).erase g) ≤ 1 := by
      simp only [trilean,hx',hy',false_or,or_false,false_and,and_false,if_false] <;>
        split_ifs <;> norm_num
    linarith only [hcap,hle]
  rw [erase_eq_of_notMem (disjoint_right.mp hs' hg),hz] at hle
  exact (hd g hg).not_ge hle

theorem bad_three {m k : ℕ} (x y : Fin m) (hxy : x ≠ y) :
    ∀ B : Slots m, Split B → EvenSlots k B →
      ∀ a : Fin 3 → Fin 4, Function.Injective a → (∀ i, Fits (trilean k x y) B (a i)) → False := by
  intro B hs he a ha hf
  obtain ⟨p,hp,_⟩ := hs x
  obtain ⟨q,hq,_⟩ := hs y
  have hsub : univ.image a ⊆ {p,q} := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    rcases mark_required x y hxy B hs he _ (hf i) with h|h
    · exact mem_insert.mpr (Or.inl ((hs x).unique h hp))
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr ((hs y).unique h hq)))
  have hc := (card_le_card hsub).trans (card_insert_le p {q})
  rw [card_image_of_injective _ ha,card_univ,Fintype.card_fin,card_singleton] at hc
  omega

end EfFlip

open EfBalanced EfFlip in
theorem ef1_four_balanced_threshold {m k : ℕ} (hm : m = 4*k+1) (hk : 0 < k) :
    (∀ v : Fin 4 → Finset (Fin m) → ℝ,
      (∀ i : Fin 3, i ≠ 0 → ∃ u : ℝ, ∀ D : Finset (Fin m), D.card = k → v i.succ D = u) →
      Fair k v) ∧
    (∃ w : Finset (Fin m) → ℝ, (∀ D, w D = 0 ∨ w D = 1 ∨ w D = 2) ∧
      ¬ Fair k ![fun _ => 0,w,w,w] ∧
      ¬ Robust k ![w,w,fun _ => 0]) := by
  refine ⟨fun v hv => apply_ready v (ef1_four_swap_reserve hm _ hv),?_⟩
  let x : Fin m := ⟨0,by omega⟩
  let y : Fin m := ⟨1,by omega⟩
  have hxy : x ≠ y := by
    intro he
    have h : (0 : ℕ) = 1 := congrArg Fin.val he
    omega
  refine ⟨trilean k x y,trilean_range k x y,?_,?_⟩
  · rintro ⟨B,hs,he,hf⟩
    apply bad_three x y hxy B hs he Fin.succ (Fin.succ_injective _)
    intro i
    fin_cases i
    · exact hf 1
    · exact hf 2
    · exact hf 3
  rintro ⟨B,hs,he,hr⟩
  obtain ⟨p,hp,_⟩ := hs x
  obtain ⟨a,ha,hne,hfit⟩ := hr p
  have need (i : Fin 3) (hi : Fits (trilean k x y) B (a i)) : y ∈ B (a i) :=
    (mark_required x y hxy B hs he _ hi).resolve_left (fun h => hne i ((hs x).unique h hp))
  exact (by decide : (0 : Fin 3) ≠ 1) (ha ((hs y).unique (need 0 (hfit 0)) (need 1 (hfit 1))))
