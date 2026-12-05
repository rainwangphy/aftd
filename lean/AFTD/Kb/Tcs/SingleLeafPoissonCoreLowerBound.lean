import AFTD.Prelude
import AFTD.Kb.Tcs.PoissonLeafCoreObjective
import AFTD.Kb.Tcs.SingleLeafOneRepresentativeWeight
import AFTD.Kb.Tcs.FiniteMarkingSingleLeafAverage
import AFTD.Kb.Tcs.HittingWeightAdjoinLe
import AFTD.Kb.Tcs.HittingWeightAdjoinUnconditionalGe
import AFTD.Kb.Tcs.HittingWeightEmpty
import AFTD.Kb.Tcs.MinimalHittingSets
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.HittingWeight
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.G

/-!
# single_leaf_poisson_core_lower_bound

Topic: combinatorics   Node: 9e56481c03de

Provenance: original. Related work: Proposed bounded-core reduction for the arbitrary deficits in arXiv:2612.00371v1, Conjecture 8.2, generalizing the leaf formula in the proof of Theorem 7.11.

Let V be any finite ground type with decidable equality, s a positive integer, F a finite set of subsets of V each of size at most s, and B a subset of size exactly s. Let d be the number of elements of B in the union of the sets in F. The minimal-transversal weight at parameter s of F with B adjoined is at least poisson_leaf_core_objective(s,F,B) minus (d/s)²/2. This includes empty F, short rows, and B already in F.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

namespace TransversalLeaf
open Finset
open scoped Classical
theorem adjoin_short {α : Type*} [DecidableEq α]
    (s : ℕ) (hs : 1 ≤ s)
    (A : Finset (Finset α))
    (D : Finset α) (hD : D.card ≤ s) :
    hitting_weight s (insert D A) ≤ hitting_weight s A := by
  have hs0_le : (0 : ℝ) ≤ (s : ℝ) := by positivity
  have hs0_lt : (0 : ℝ) < (s : ℝ) := by positivity
  have hs0_ne : (s : ℝ) ≠ 0 := ne_of_gt hs0_lt
  let w : Finset α → ℝ := fun T => (s : ℝ) ^ (- (T.card : ℤ))
  have hw_nonneg : ∀ T, 0 ≤ w T := fun T => zpow_nonneg hs0_le (- (T.card : ℤ))
  let M := minimal_hitting_sets (insert D A)
  let H := minimal_hitting_sets A
  let M1 := M.filter (fun T => T ∈ H)
  let M2 := M.filter (fun T => T ∉ H)
  let H1 := H.filter (fun T => (T ∩ D).Nonempty)
  let H0 := H.filter (fun T => ¬ (T ∩ D).Nonempty)
  have hM_split : hitting_weight s (insert D A) = (∑ T ∈ M1, w T) + (∑ T ∈ M2, w T) := by
    dsimp [hitting_weight, M, M1, M2]
    exact (sum_filter_add_sum_filter_not (minimal_hitting_sets (insert D A)) (fun T => T ∈ H) w).symm
  have hH_split : hitting_weight s A = (∑ T ∈ H1, w T) + (∑ T ∈ H0, w T) := by
    dsimp [hitting_weight, H, H1, H0]
    exact (sum_filter_add_sum_filter_not (minimal_hitting_sets A) (fun T => (T ∩ D).Nonempty) w).symm
  have hM1_sub : M1 ⊆ H1 := by
    intro T hT
    rw [mem_filter] at hT ⊢
    refine ⟨hT.2, ?_⟩
    rcases hitting_weight_adjoin_le_cases hT.1 with ⟨_, hTD⟩ | ⟨h_not, _⟩
    · exact hTD
    · exact (h_not hT.2).elim
  have hM1_le : (∑ T ∈ M1, w T) ≤ (∑ T ∈ H1, w T) :=
    sum_le_sum_of_subset_of_nonneg hM1_sub (fun T _ _ => hw_nonneg T)
  have hH0_disj : ∀ Q ∈ H0, Q ∩ D = ∅ := by
    intro Q hQ
    rw [mem_filter] at hQ
    exact not_nonempty_iff_eq_empty.mp hQ.2
  let f : Finset α × α → Finset α := fun p => insert p.2 p.1
  have hM2_sub : M2 ⊆ (H0 ×ˢ D).image f := by
    intro T hT
    rw [mem_filter] at hT
    rcases hitting_weight_adjoin_le_cases hT.1 with ⟨h_in, _⟩ | ⟨_, Q, hQ_mhs, hQ_disj, c, hcD, rfl, hcQ⟩
    · exact (hT.2 h_in).elim
    · rw [mem_image]
      refine ⟨(Q, c), ?_, rfl⟩
      rw [mem_product]
      refine ⟨?_, hcD⟩
      rw [mem_filter]
      refine ⟨hQ_mhs, ?_⟩
      exact not_nonempty_iff_eq_empty.mpr hQ_disj
  have h_inj : Set.InjOn f (↑(H0 ×ˢ D) : Set (Finset α × α)) :=
    hitting_weight_adjoin_le_inj hH0_disj
  have hM2_le_image : (∑ T ∈ M2, w T) ≤ ∑ T ∈ (H0 ×ˢ D).image f, w T :=
    sum_le_sum_of_subset_of_nonneg hM2_sub (fun T _ _ => hw_nonneg T)
  have h_image_eq : (∑ T ∈ (H0 ×ˢ D).image f, w T) = ∑ p ∈ H0 ×ˢ D, w (f p) :=
    sum_image h_inj
  have h_card_eq : ∀ p ∈ H0 ×ˢ D, (f p).card = p.1.card + 1 := by
    intro p hp
    rw [mem_product] at hp
    have h_disj := hH0_disj p.1 hp.1
    have hp2_not : p.2 ∉ p.1 := by
      intro hc
      have : p.2 ∈ p.1 ∩ D := mem_inter.mpr ⟨hc, hp.2⟩
      rw [h_disj] at this
      exact notMem_empty p.2 this
    dsimp [f]
    exact card_insert_of_notMem hp2_not
  have h_w_eq : ∀ p ∈ H0 ×ˢ D, w (f p) = (s : ℝ) ^ (- (p.1.card : ℤ)) * (s : ℝ)⁻¹ := by
    intro p hp
    dsimp [w]
    rw [h_card_eq p hp]
    push_cast
    have : -((p.1.card : ℤ) + 1) = (- (p.1.card : ℤ)) + (-1) := by omega
    rw [this, zpow_add₀ hs0_ne, zpow_neg_one]
  have h_sum_prod_eq : (∑ p ∈ H0 ×ˢ D, w (f p)) = ∑ p ∈ H0 ×ˢ D, (s : ℝ) ^ (- (p.1.card : ℤ)) * (s : ℝ)⁻¹ :=
    sum_congr rfl h_w_eq
  have h_prod_factor : (∑ p ∈ H0 ×ˢ D, (s : ℝ) ^ (- (p.1.card : ℤ)) * (s : ℝ)⁻¹) =
      (D.card : ℝ) * (s : ℝ)⁻¹ * ∑ Q ∈ H0, (s : ℝ) ^ (- (Q.card : ℤ)) := by
    rw [sum_product]
    have h1 : ∀ Q ∈ H0, ∑ c ∈ D, (s : ℝ) ^ (- (Q.card : ℤ)) * (s : ℝ)⁻¹ =
        ((s : ℝ) ^ (- (Q.card : ℤ))) * ((D.card : ℝ) * (s : ℝ)⁻¹) := by
      intro Q _
      rw [sum_const, nsmul_eq_mul]
      rw [mul_comm (D.card : ℝ)]
      rw [mul_assoc]
      rw [mul_comm (s : ℝ)⁻¹]
    rw [sum_congr rfl h1]
    rw [← sum_mul]
    rw [mul_comm]
  have h_factor_le : (D.card : ℝ) * (s : ℝ)⁻¹ ≤ 1 := by
    rw [mul_comm, ← div_eq_inv_mul]
    exact div_le_one_of_le₀ (Nat.cast_le.mpr hD) hs0_le
  have h_H0_sum_nonneg : 0 ≤ ∑ Q ∈ H0, (s : ℝ) ^ (- (Q.card : ℤ)) :=
    sum_nonneg (fun Q _ => hw_nonneg Q)
  have hM2_le : (∑ T ∈ M2, w T) ≤ ∑ Q ∈ H0, w Q := by
    calc (∑ T ∈ M2, w T)
      _ ≤ ∑ T ∈ (H0 ×ˢ D).image f, w T := hM2_le_image
      _ = ∑ p ∈ H0 ×ˢ D, w (f p) := h_image_eq
      _ = ∑ p ∈ H0 ×ˢ D, (s : ℝ) ^ (- (p.1.card : ℤ)) * (s : ℝ)⁻¹ := h_sum_prod_eq
      _ = (D.card : ℝ) * (s : ℝ)⁻¹ * ∑ Q ∈ H0, (s : ℝ) ^ (- (Q.card : ℤ)) := h_prod_factor
      _ ≤ 1 * ∑ Q ∈ H0, (s : ℝ) ^ (- (Q.card : ℤ)) := mul_le_mul_of_nonneg_right h_factor_le h_H0_sum_nonneg
      _ = ∑ Q ∈ H0, w Q := by dsimp [w]; rw [one_mul]
  rw [hM_split, hH_split]
  exact add_le_add hM1_le hM2_le

end TransversalLeaf

namespace TransversalLeaf
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem to_hitting (s : ℕ) (F : Finset (Finset V)) :
    uniform_minimal_transversal_weight s F=hitting_weight s F := by
  have he : mins F=minimal_hitting_sets F := by
    ext T
    rw [is_min]
    constructor
    · rintro ⟨hh,hm⟩
      obtain ⟨Q,hQ,hsub⟩ := hitting_weight_adjoin_le_exists_subset hh
      have eq : Q=T := by
        by_contra hn
        exact hm _ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hn⟩) (hitting_weight_adjoin_unconditional_ge_aux2 hQ)
      exact eq ▸ hQ
    · intro hm
      refine ⟨hitting_weight_adjoin_unconditional_ge_aux2 hm,?_⟩
      intro U hU hu
      exact hU.ne (hitting_weight_adjoin_unconditional_ge_aux5 hm hU.le hu)
  rw [weight_eq_mins, he]
  simp [hitting_weight,one_div]

theorem removed_rows (s : ℕ) (hs : 0< s) {F G : Finset (Finset V)} (hsub : F⊆G) (hsize : ∀ E∈G, E.card≤ s) :
    uniform_minimal_transversal_weight s G ≤ uniform_minimal_transversal_weight s F := by
  rw [to_hitting,to_hitting]
  have aux (L : Finset (Finset V)) (hl : ∀ E∈L,E.card≤ s) : hitting_weight s (L∪F)≤ hitting_weight s F := by
    induction L using Finset.induction_on with
    | empty => simp
    | @insert D L hD ih =>
      rw [insert_union]
      exact (adjoin_short s hs _ D (hl _ (by simp))).trans (ih (fun E he => hl E (mem_insert_of_mem he)))
  simpa [union_eq_left.mpr hsub] using aux G hsize

theorem bounded_weight (s : ℕ) (hs : 0< s) (F : Finset (Finset V)) (hsize : ∀ E∈F,E.card≤ s) :
    0≤ uniform_minimal_transversal_weight s F ∧ uniform_minimal_transversal_weight s F≤ 1 := by
  refine ⟨?_,?_⟩
  · rw [weight_eq_mins]
    exact sum_nonneg (fun _ _ => by positivity)
  · have h := removed_rows s hs (empty_subset F) hsize
    simpa only [to_hitting, hitting_weight_empty] using h

theorem poisson_lower (s : ℕ) (hs : 0< s) (F : Finset (Finset V)) (B : Finset V)
    (hb : B.card=s) (hF : ∀ E∈F,E.card≤ s) :
    let K := visible F B
    let a := (K.card:ℝ)/s
    marking s K (value s F B) - a^2/2 ≤ uniform_minimal_transversal_weight s (insert B F) := by
  let K := visible F B
  let g := value s F B
  have hK : K⊆B := inter_subset_left
  have hsize (Q : Finset V) : ∀ R ∈ residual F B Q, R.card≤ s := by
    rintro R hR
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hR
    exact (card_le_card sdiff_subset).trans (hF _ (mem_filter.mp hd).1)
  have ranged (Q : Finset V) (_ : Q⊆K) : 0≤ g Q ∧ g Q≤ 1 := bounded_weight s hs _ (hsize Q)
  have hmono (c : V) (_ : c∈K) : g ∅≤ g {c} := by
    apply removed_rows s hs _ (hsize ∅)
    rintro R hR
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hR
    exact mem_image_of_mem _ (mem_filter.mpr ⟨(mem_filter.mp hD).1,disjoint_bot_right⟩)
  have outside_const (c : V) (hc : c ∈ B\K) : g {c}=g ∅ := by
    have hn : c∉F.biUnion id := fun h => (mem_sdiff.mp hc).2 (mem_inter.mpr ⟨(mem_sdiff.mp hc).1,h⟩)
    have hf : F.filter (fun E => Disjoint E {c})=F := by
      apply filter_true_of_mem
      intro E hE
      exact disjoint_singleton_right.mpr (fun he => hn (mem_biUnion.mpr ⟨E,hE,he⟩))
    dsimp only [g,value,residual]
    rw [hf]
    simp
  have part := Finset.sum_sdiff hK (f:=fun c => g {c})
  have he : ∑ c ∈ B\K, g {c} = (((B\K).card:ℝ)*g ∅) := by
    rw [sum_congr rfl outside_const,sum_const,nsmul_eq_mul]
  rw [he,card_sdiff_of_subset hK,hb,Nat.cast_sub ((card_le_card hK).trans_eq hb)] at part
  have hx := finite_leaf_average s hs K ((card_le_card hK).trans_eq hb) g ranged hmono
  have hy := one_representative s hs F B hb
  have hs' : (s:ℝ) ≠0 := by exact_mod_cast hs.ne'
  have he' : (1-(K.card:ℝ)/s)*g ∅+(∑ c∈K,g {c})/s = (∑ c∈B,g {c})/s := by
    rw [←part]
    field_simp <;> ring
  exact hx.trans (he'.le.trans hy)

end TransversalLeaf
open Finset TransversalLeaf

theorem single_leaf_poisson_core_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    (s : ℕ) (hs : 0 < s) (F : Finset (Finset V)) (B : Finset V)
    (hb : B.card = s) (hF : ∀ E ∈ F, E.card ≤ s) :
    poisson_leaf_core_objective s F B - ((((B ∩ F.biUnion id).card : ℝ) / s) ^ 2) / 2 ≤
      uniform_minimal_transversal_weight s (insert B F) := by exact TransversalLeaf.poisson_lower s hs F B hb hF
