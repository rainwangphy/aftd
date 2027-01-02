import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# efx_paid_pairs_force_large_bundle

Topic: fair_division   Node: 0a126fc19992

Provenance: helper lemma. OP-7, IN-3999. Limit to extending the one-round route of efx_envy_free_pareto_round to arbitrary envy-free starts on OP-7. Compare imbalance for identical additive agents, DOI 10/gk46rq. This lemma addresses a start with strict preferences and n−1 spares.

For every n at least three, there exist n strictly positive additive rows on 3n−1 goods and a disjoint assignment of pairs in which each agent strictly prefers her own pair to every singleton and every other assigned pair. Every complete EFX allocation has some bundle of more than n goods.
-/

set_option maxHeartbeats 900000
namespace EfxPairCap
open Finset
variable {m n : ℕ} {u : Fin n → Fin m → ℝ} {L : Finset (Fin m)} {σ : Fin m → Fin n}

lemma total (σ : Fin m → Fin n) (L : Finset (Fin m)) :
    ∑ i, (bundle_of σ i ∩ L).card = L.card := by
  have eq (i) : bundle_of σ i ∩ L = L.filter (fun x => σ x = i) := by
    ext x
    simp [bundle_of,and_comm]
  simp_rw [eq]
  exact (card_eq_sum_card_fiberwise (f := σ) (t := univ) (s := L)
    (fun _ _ => mem_univ _)).symm

lemma upperVal
    (small : ∀ i g, g ∉ L → u i g ≤ 1) (cap : ∀ i g, u i g ≤ n + 3)
    (i : Fin n) (S : Finset (Fin m)) (len : S.card ≤ n) (few : (S ∩ L).card ≤ 1) :
    additive_valuation (u i) S < 2 * ((n:ℝ) + 2) := by
  have h : additive_valuation (u i) S ≤ ∑ g ∈ S, ((1:ℝ) + if g ∈ L then (n:ℝ) + 2 else 0) := by
    apply sum_le_sum
    intro g _
    by_cases e : g ∈ L
    · rw [if_pos e]
      linarith only [cap i g]
    simpa [e] using small i g e
  rw [sum_add_distrib,← sum_filter] at h
  have eq : S.filter (fun g => g ∈ L) = S ∩ L := by ext; simp
  rw [eq,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
  have a : (S.card:ℝ) ≤ (n:ℝ) := by exact_mod_cast len
  have b : ((S ∩ L).card:ℝ) ≤ 1 := by exact_mod_cast few
  nlinarith only [h,a,b,show (0:ℝ) ≤ n by positivity]

lemma lowerVal (lo : ∀ i g, 0 < u i g)
    (big : ∀ i g, g ∈ L → (n:ℝ) + 2 ≤ u i g)
    (i : Fin n) (S : Finset (Fin m)) (many : 2 ≤ (S ∩ L).card) :
    2 * ((n:ℝ) + 2) ≤ additive_valuation (u i) S := by
  have base : (2:ℝ) ≤ (S ∩ L).card := by exact_mod_cast many
  calc
    _ ≤ ((S ∩ L).card:ℝ) * (n + 2) := mul_le_mul_of_nonneg_right base (by positivity)
    _ = ∑ _g ∈ S ∩ L, ((n:ℝ) + 2) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ g ∈ S ∩ L, u i g := sum_le_sum (fun g hg => big i g (mem_inter.mp hg).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_left (fun g _ _ => (lo i g).le)

lemma mustGrow (hn : 2 ≤ n) (hm : m + 1 = 3*n) (hl : L.card + 1 = 2*n)
    (lo : ∀ i g, 0 < u i g) (small : ∀ i g, g ∉ L → u i g ≤ 1)
    (cap : ∀ i g, u i g ≤ n + 3) (big : ∀ i g, g ∈ L → (n:ℝ) + 2 ≤ u i g)
    (ef : is_efx_goods u σ) : ∃ i, n < (bundle_of σ i).card := by
  by_contra! short
  have low : ∃ i, (bundle_of σ i ∩ L).card ≤ 1 := by
    by_contra! h
    have t := sum_le_sum (s := univ) (fun i _ => show 2 ≤ (bundle_of σ i ∩ L).card from h i)
    rw [total,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at t
    omega
  obtain ⟨i,hi⟩ := low
  have limit := upperVal small cap i _ (short i) hi
  have bound (j) (many : 2 ≤ (bundle_of σ j ∩ L).card) : (bundle_of σ j).card ≤ 2 := by
    have ne : i ≠ j := by rintro rfl; omega
    obtain ⟨P,sub,sz⟩ := exists_subset_card_eq many
    have inc : P ⊆ bundle_of σ j := sub.trans inter_subset_left
    by_contra! large
    obtain ⟨x,xj,nx⟩ := exists_of_ssubset (show P ⊂ bundle_of σ j from
      ⟨inc,fun h => large.not_ge ((card_le_card h).trans sz.le)⟩)
    have ps := subset_erase.mpr ⟨inc,nx⟩
    have two := sz.ge.trans (card_le_card (subset_inter ps (sub.trans inter_subset_right)))
    exact limit.not_ge ((lowerVal lo big i _ two).trans (ef i j ne x xj))
  have per (j) : (bundle_of σ j).card + (n-2)*(bundle_of σ j ∩ L).card ≤ 2*n-2 := by
    by_cases e : 2 ≤ (bundle_of σ j ∩ L).card
    · have a := bound j e
      have b := (card_le_card (show bundle_of σ j ∩ L ⊆ bundle_of σ j from inter_subset_left)).trans a
      have := Nat.mul_le_mul_left (n-2) b
      omega
    have := Nat.mul_le_mul_left (n-2) (show (bundle_of σ j ∩ L).card ≤ 1 by omega)
    have := short j
    omega
  have sum := sum_le_sum (s := univ) (fun j _ => per j)
  have all : ∑ j, (bundle_of σ j).card = m := by simpa using total σ univ
  rw [sum_add_distrib,← mul_sum,total,all,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at sum
  have h1 : n-2+2=n := by omega
  have h2 : 2*n-2+2=2*n := by omega
  nlinarith [congrArg (fun r => r * L.card) h1,congrArg (fun r => n * r) h2,
    congrArg (fun r => n * r) hl]


end EfxPairCap
open EfxPairCap Finset

theorem efx_paid_pairs_force_large_bundle (n : ℕ) (hn : 3 ≤ n) :
    ∃ (u : Fin n → Fin (3*n-1) → ℝ) (X : Fin n → Finset (Fin (3*n-1))),
      (∀ i g, 0 < u i g ∧ u i g < additive_valuation (u i) (X i)) ∧
      is_partial_allocation X ∧ (∀ i, (X i).card = 2) ∧
      (∀ i j, i ≠ j → additive_valuation (u i) (X j) < additive_valuation (u i) (X i)) ∧
      ∀ σ, is_efx_goods u σ → ∃ i, n < (bundle_of σ i).card := by
  let a : Fin n → Fin (3*n-1) := fun i => ⟨i.val,by omega⟩
  let b : Fin n → Fin (3*n-1) := fun i => ⟨n+i.val,by omega⟩
  have inj : Function.Injective a := fun i j e => Fin.ext (congrArg (@Fin.val (3*n-1)) e)
  have inj' : Function.Injective b := by
    intro i j e
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  have ne (i j) : a i ≠ b j := by
    intro e
    have t : i.val = n+j.val := congrArg Fin.val e
    omega
  let L := univ \ univ.image a
  have size : L.card + 1 = 2*n := by
    unfold L
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ inj,
      card_univ,Fintype.card_fin,card_univ,Fintype.card_fin]
    omega
  have al (i) : a i ∉ L := fun h => (mem_sdiff.mp h).2 (mem_image_of_mem _ (mem_univ _))
  have bl (i) : b i ∈ L := by
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro h
    obtain ⟨j,_,e⟩ := mem_image.mp h
    exact ne j i e
  let u (i : Fin n) (g : Fin (3*n-1)) : ℝ :=
    if g ∈ L then (n:ℝ) + 2 + (if g = b i then 1 else 0) else 1
  let X (i) : Finset (Fin (3*n-1)) := {a i,b i}
  have lo (i g) : 0 < u i g := by unfold u; split_ifs <;> positivity
  have sn (i g) (h : g ∉ L) : u i g ≤ 1 := by simp [u,h]
  have cap (i g) : u i g ≤ (n:ℝ)+3 := by
    unfold u
    split_ifs <;> linarith [show (0:ℝ) ≤ n by positivity]
  have big (i g) (h : g ∈ L) : (n:ℝ)+2 ≤ u i g := by
    unfold u
    rw [if_pos h]
    split <;> linarith
  have own (i j) : additive_valuation (u i) (X j) =
      1 + ((n:ℝ)+2+(if b j = b i then 1 else 0)) := by
    simp only [additive_valuation,X,sum_pair (ne j j)]
    simp only [u,if_neg (al j),if_pos (bl j)]
  refine ⟨u,X,fun i g => ⟨lo i g,?_⟩,?_,?_,?_,fun σ e =>
    mustGrow (by omega) (by omega) size lo sn cap big e⟩
  · rw [own,if_pos rfl]
    linarith [cap i g]
  · intro i j ij
    simp [X,ne j i, (ne i j).symm,inj.ne ij.symm,inj'.ne ij.symm]
  · intro i
    simp [X,ne i i]
  · intro i j ij
    rw [own,own,if_neg (inj'.ne ij.symm),if_pos rfl]
    linarith
