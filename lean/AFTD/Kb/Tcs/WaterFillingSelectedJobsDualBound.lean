import AFTD.Prelude
import AFTD.Kb.Tcs.WaterFillingG
import AFTD.Kb.Tcs.KthLargest
import AFTD.Kb.Tcs.G

/-!
# water_filling_selected_jobs_dual_bound

Topic: approximation   Node: bd3a42b07a35

Provenance: helper lemma. Prefix comparison for OP-2336, arXiv:2611.30731 Sections 2 and 3.

For any nonnegative processing times on at least one machine and any set of at most m selected jobs, the water-filling quadratic dual at any nonnegative level bounds g from below even if only those jobs contribute their positive-part corrections.
-/

open Finset
open scoped BigOperators Pointwise
private theorem water_filling_selected_jobs_dual_bound_sorted_coordinates {n : ℕ} (p : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), Antitone (p ∘ σ) ∧
      ∀ k : ℕ, kth_largest p k = if h : k < n then p (σ ⟨k,h⟩) else 0 := by
  let σ := Tuple.sort (fun j => OrderDual.toDual (p j))
  have hσ : Antitone (p ∘ σ) := Tuple.monotone_sort (fun j => OrderDual.toDual (p j))
  refine ⟨σ,hσ,?_⟩
  have he : ((List.ofFn p).mergeSort (· ≥ ·)) = List.ofFn (p ∘ σ) :=
    ((List.mergeSort_perm _ _).trans (σ.ofFn_comp_perm p).symm).eq_of_pairwise'
        (List.pairwise_mergeSort' (· ≥ ·) _) hσ.sortedGE_ofFn.pairwise
  intro k
  by_cases h : k < n <;> simp [kth_largest,he,List.getD_eq_getElem?_getD,List.getElem?_ofFn,h]
private theorem water_filling_selected_jobs_dual_bound_feasible_loads {m n : ℕ} (hm : 1 ≤ m) (p : Fin n → ℝ)
    (hp : ∀ j, 0 ≤ p j) :
    ∃ L : Fin m → ℝ, (∑ i, L i = ∑ j, p j) ∧ ∀ i : Fin m, kth_largest p i.val ≤ L i := by
  obtain ⟨σ,_,hs⟩ := water_filling_selected_jobs_dual_bound_sorted_coordinates p
  have hk (k : ℕ) : 0 ≤ kth_largest p k := by rw [hs]; split <;> simp_all
  have hsum : ∑ k ∈ range n, kth_largest p k = ∑ j, p j := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [hs, dif_pos (Fin.isLt _)] using Equiv.sum_comp σ p
  have htop : (∑ i : Fin m, kth_largest p i.val) ≤ ∑ j, p j := by
    rw [Fin.sum_univ_eq_sum_range, ← hsum]
    rcases le_total m n with h|h
    · exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => hk i)
    · apply le_of_eq
      symm
      apply sum_subset (range_mono h)
      intro i _ hin
      rw [hs, dif_neg (fun he => hin (mem_range.mpr he))]
  let t := ((∑ j,p j) - ∑ i : Fin m, kth_largest p i.val)/(m:ℝ)
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr htop) hm'.le
  refine ⟨fun i => kth_largest p i.val + t, ?_, fun i => le_add_of_nonneg_right ht⟩
  rw [sum_add_distrib]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,t]
  field_simp
  ring
private theorem water_filling_selected_jobs_dual_bound_order_emb_index {a b : ℕ} (e : Fin a ↪o Fin b) (i : Fin a) :
    i.val ≤ (e i).val := by
  have h := card_le_card_of_injOn (s := Iio i) (t := Iio (e i)) e
      (fun j hj => mem_Iio.mpr (e.strictMono (mem_Iio.mp hj))) e.injective.injOn
  simpa using h
private theorem water_filling_selected_jobs_dual_bound_selected_correction {m n : ℕ} (p : Fin n → ℝ) (J : Finset (Fin n))
    (hJ : J.card ≤ m) (v : ℝ) :
    (∑ j ∈ J, (max (p j-v) 0)^2) ≤
      ∑ i : Fin m, (max (kth_largest p i.val-v) 0)^2 := by
  classical
  obtain ⟨σ,hs,hk⟩ := water_filling_selected_jobs_dual_bound_sorted_coordinates p
  let A := J.map σ.symm.toEmbedding
  let e := A.orderEmbOfFin rfl
  let f := fun j : Fin n => (max (p (σ j)-v) 0)^2
  have hA : A.card ≤ m := by simpa [A] using hJ
  let g := fun i : Fin m => (max (kth_largest p i.val-v) 0)^2
  let cast : Fin A.card ↪ Fin m := Fin.castLEEmb hA
  calc
    _ = ∑ j ∈ A, f j := by simp [A,f,sum_map]
    _ = ∑ j : Fin A.card, f (e j) := by
      calc
        _ = ∑ j ∈ univ.map (A.orderEmbOfFin (k := A.card) rfl).toEmbedding, f j := by
          rw [map_orderEmbOfFin_univ]
        _ = _ := by rw [sum_map]; rfl
    _ ≤ ∑ j : Fin A.card, g (cast j) := by
      apply sum_le_sum
      intro j _
      have hi := water_filling_selected_jobs_dual_bound_order_emb_index e j
      have hj : j.val < n := lt_of_le_of_lt hi (e j).isLt
      have hp := hs (show (⟨j.val,hj⟩ : Fin n) ≤ e j from hi)
      change (max (p (σ (e j))-v) 0)^2 ≤ (max (kth_largest p j.val-v) 0)^2
      rw [hk, dif_pos hj]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right _ (sub_le_sub_right hp v)) 2
    _ = ∑ i ∈ univ.map cast, g i := by simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => sq_nonneg _)

theorem water_filling_selected_jobs_dual_bound (m n : ℕ) (hm : 1 ≤ m)
    (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (J : Finset (Fin n)) (hJ : J.card ≤ m)
    (v : ℝ) (hv : 0 ≤ v) :
    2*v*(∑ j, p j) - (m : ℝ)*v^2 + (∑ j ∈ J, (max (p j-v) 0)^2) ≤
      water_filling_g m p := by
  obtain ⟨l,h₁,h₂⟩ := water_filling_selected_jobs_dual_bound_feasible_loads hm p hp
  unfold water_filling_g
  apply le_csInf
  · exact ⟨_, l, h₁,h₂,rfl⟩
  rintro _ ⟨L,hL,hK,rfl⟩
  have loc (i : Fin m) : 2*v*L i-v^2 + (max (kth_largest p i.val-v) 0)^2 ≤ (L i)^2 := by
    by_cases h : kth_largest p i.val ≤ v
    · rw [max_eq_right (by linarith)]
      nlinarith [sq_nonneg (L i-v)]
    · rw [max_eq_left (by linarith)]
      have := hK i
      nlinarith [mul_nonneg (show 0 ≤ L i-kth_largest p i.val by linarith)
                    (show 0 ≤ L i+kth_largest p i.val-2*v by linarith)]
  have hsum := sum_le_sum (s := univ) (fun i _ => loc i)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,hL] at hsum
  linarith only [hsum,water_filling_selected_jobs_dual_bound_selected_correction (m := m) p J hJ v]
