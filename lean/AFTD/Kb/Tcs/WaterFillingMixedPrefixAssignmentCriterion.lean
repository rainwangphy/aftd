import AFTD.Prelude
import AFTD.Kb.Tcs.IdenticalParallelMachinesOpt
import AFTD.Kb.Tcs.WaterFillingLpOpt
import AFTD.Kb.Tcs.WaterFillingG
import AFTD.Kb.Tcs.KthLargest
import AFTD.Kb.Tcs.ParallelAssignmentSquaredLoadIdentity
import AFTD.Kb.Tcs.AbelSumPrefixLe
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.C

/-!
# water_filling_mixed_prefix_assignment_criterion

Topic: approximation   Node: e357967dfe5d

Provenance: helper lemma. Prefix comparison for OP-2336, arXiv:2611.30731 Sections 2 and 3.

If every ordered list of positive processing times admits two assignments whose fixed convex mixture of prefix costs satisfies the water-filling bound with factor c at every prefix, then c bounds the relaxation gap for every positive weight vector.
-/

open Finset
open scoped BigOperators Pointwise
private theorem water_filling_mixed_prefix_assignment_criterion_perm_kth {n : ℕ} (p : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    kth_largest (p ∘ σ) k = kth_largest p k := by
  unfold kth_largest
  congr 1
  exact ((List.mergeSort_perm _ _).trans ((σ.ofFn_comp_perm p).trans (List.mergeSort_perm _ _).symm)).eq_of_pairwise'
    (List.pairwise_mergeSort' (· ≥ ·) _) (List.pairwise_mergeSort' (· ≥ ·) _)
private theorem water_filling_mixed_prefix_assignment_criterion_perm_g {n : ℕ} (m : ℕ) (p : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    water_filling_g m (p ∘ σ) = water_filling_g m p := by
  unfold water_filling_g
  simp only [water_filling_mixed_prefix_assignment_criterion_perm_kth, Function.comp_apply, Equiv.sum_comp σ p]
private theorem water_filling_mixed_prefix_assignment_criterion_sched_cost_le {m n : ℕ} (p w : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hw : ∀ j, 0 ≤ w j) (σ : Equiv.Perm (Fin n)) (M : Fin n → Fin m) :
    identical_parallel_machines_opt m n p w ≤
      ∑ j : Fin n, w (σ j)*((∑ k ∈ Iio j with M k=M j,p (σ k))+p (σ j)) := by
  classical
  let S := fun j => ∑ k ∈ Iio j with M k=M j,p (σ k)
  have hs (j) : 0 ≤ S j := sum_nonneg (fun k _ => hp _)
  have hd (j k : Fin n) (hjk : j < k) (hm : M j = M k) : S j + p (σ j) ≤ S k := by
    have hsub : insert j ((Iio j).filter (fun i => M i=M j)) ⊆ (Iio k).filter (fun i => M i=M k) := by
      intro i hi
      rcases mem_insert.mp hi with h|h
      · subst i; exact mem_filter.mpr ⟨mem_Iio.mpr hjk,hm⟩
      · obtain ⟨h₁,h₂⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨mem_Iio.mpr ((mem_Iio.mp h₁).trans hjk),h₂.trans hm⟩
    have h := sum_le_sum_of_subset_of_nonneg (f := fun i => p (σ i)) hsub (fun i _ _ => hp _)
    simpa [S,sum_insert,add_comm] using h
  unfold identical_parallel_machines_opt
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨_,s,h,_,rfl⟩; exact sum_nonneg (fun j _ => mul_nonneg (hw _) (add_nonneg (h _) (hp _)))⟩
  · refine ⟨M ∘ σ.symm, S ∘ σ.symm, fun j => hs _, ?_, ?_⟩
    · intro j k hjk hm
      have hne : σ.symm j ≠ σ.symm k := fun h => hjk (σ.symm.injective h)
      rcases lt_or_gt_of_ne hne with h|h
      · exact Or.inl (by simpa using hd _ _ h hm)
      · exact Or.inr (by simpa using hd _ _ h hm.symm)
    · simpa only [Function.comp_apply] using
        (Equiv.sum_comp σ (fun j => w j*(S (σ.symm j)+p j))) |> fun h => (by simpa using h)
private theorem water_filling_mixed_prefix_assignment_criterion_prefix_cost {n m : ℕ} (p : Fin n → ℝ) (M : Fin n → Fin m) (k : Fin n) :
    2*(∑ j ∈ Iic k, p j*((∑ i ∈ Iio j with M i=M j, p i)+p j)) =
      (∑ j ∈ Iic k, (p j)^2) + ∑ b : Fin m, (∑ i ∈ Iic k, if M i=b then p i else 0)^2 := by
  have eq (j : Fin n) (hj : j ∈ Iic k) :
      (Iic k).filter (fun i => i < j ∧ M i=M j) = (Iio j).filter (fun i => M i=M j) := by
    ext i
    simp only [mem_filter,mem_Iic,mem_Iio]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨(le_of_lt h.1).trans (mem_Iic.mp hj),h⟩
  rw [parallel_assignment_squared_load_identity]
  have he := sum_congr (s₁ := Iic k) rfl
      (fun j hj => congrArg (fun U : Finset (Fin n) => p j*(∑ i ∈ U,p i)) (eq j hj))
  rw [he]
  simp_rw [mul_add, ← sq, sum_add_distrib]
  ring
private theorem water_filling_mixed_prefix_assignment_criterion_sorted_coordinates {n : ℕ} (p : Fin n → ℝ) :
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
private theorem water_filling_mixed_prefix_assignment_criterion_zero_g (m n : ℕ) : water_filling_g m (fun _ : Fin n => 0) ≤ 0 := by
  have hzero (i : ℕ) : kth_largest (fun _ : Fin n => (0:ℝ)) i = 0 := by
    obtain ⟨_, _, hh⟩ := water_filling_mixed_prefix_assignment_criterion_sorted_coordinates (fun _ : Fin n => (0:ℝ))
    simpa using hh i
  unfold water_filling_g
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨L, _, _, rfl⟩; positivity⟩
  · exact ⟨fun _ => 0, by simp, by simp [hzero], by simp⟩
private theorem water_filling_mixed_prefix_assignment_criterion_constant_feasible (m n : ℕ) (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) :
    ∃ C : Fin n → ℝ, ∀ S : Finset (Fin n),
      (1/2:ℝ)*(∑ j ∈ S, (p j)^2) +
        (1/2:ℝ)*water_filling_g m (fun j => if j ∈ S then p j else 0) ≤ ∑ j ∈ S, p j*C j := by
  classical
  let f := fun S : Finset (Fin n) => (1/2:ℝ)*(∑ j ∈ S, (p j)^2) +
        (1/2:ℝ)*water_filling_g m (fun j => if j ∈ S then p j else 0)
  let t := fun S : Finset (Fin n) => ∑ j ∈ S,p j
  let c := ∑ S : Finset (Fin n), |f S|/t S
  refine ⟨fun _ => c, ?_⟩
  intro S
  rw [← sum_mul]
  by_cases h : S.Nonempty
  · have ht : 0 < t S := sum_pos (fun j _ => hp j) h
    have hb : |f S|/t S ≤ c := single_le_sum
      (f := fun R : Finset (Fin n) => |f R|/t R)
      (fun R _ => div_nonneg (abs_nonneg _) (sum_nonneg (fun j _ => (hp _).le))) (mem_univ S)
    change f S ≤ t S*c
    linarith [(div_le_iff₀ ht).mp hb,le_abs_self (f S)]
  · obtain rfl := not_nonempty_iff_eq_empty.mp h
    simp only [sum_empty,notMem_empty,if_false,mul_zero,zero_add,zero_mul]
    linarith [water_filling_mixed_prefix_assignment_criterion_zero_g m n]

theorem water_filling_mixed_prefix_assignment_criterion (c t : ℝ) (hc : 0 ≤ c) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : ∀ (m n : ℕ) (_ : 1 ≤ m) (p : Fin n → ℝ) (_ : ∀ j, 0 < p j),
      ∃ A B : Fin n → Fin m, ∀ k : Fin n,
        let S := Finset.Iic k
        let Q := ∑ j ∈ S, (p j)^2
        let E := fun (M : Fin n → Fin m) => ∑ i : Fin m, (∑ j ∈ S, if M j = i then p j else 0)^2
        Q + (1-t)*E A + t*E B ≤ c*(Q + water_filling_g m (fun j => if j ∈ S then p j else 0))) :
    ∀ (m n : ℕ) (_ : 1 ≤ m) (p w : Fin n → ℝ) (_ : ∀ j, 0 < p j) (_ : ∀ j, 0 < w j),
      identical_parallel_machines_opt m n p w ≤ c * water_filling_lp_opt m n p w := by
  classical
  intro m n hm p w hp hw
  let σ := Tuple.sort (fun j => OrderDual.toDual (w j/p j))
  have hσ : Antitone ((fun j => w j/p j) ∘ σ) := Tuple.monotone_sort (fun j => OrderDual.toDual (w j/p j))
  have hord (a b : Fin n) (hab : a ≤ b) : w (σ b)*p (σ a) ≤ w (σ a)*p (σ b) :=
    (div_le_div_iff₀ (hp _) (hp _)).mp (hσ hab)
  let u := p ∘ σ
  obtain ⟨A,B,hab⟩ := h m n hm u (fun j => hp _)
  let F := fun (M : Fin n → Fin m) (j : Fin n) => (∑ i ∈ Iio j with M i=M j,u i) + u j
  let V := fun j => (1-t)*F A (σ.symm j)+t*F B (σ.symm j)
  let ok := fun (C : Fin n → ℝ) => ∀ S : Finset (Fin n),
      (1/2:ℝ)*(∑ j ∈ S, (p j)^2) + (1/2:ℝ)*water_filling_g m (fun j => if j ∈ S then p j else 0) ≤
        ∑ j ∈ S, p j*C j
  let costs := {s : ℝ | ∃ C : Fin n → ℝ, ok C ∧ s = ∑ j, w j*C j}
  have hne : costs.Nonempty := by
    obtain ⟨C,hC⟩ := water_filling_mixed_prefix_assignment_criterion_constant_feasible m n p hp
    exact ⟨_,C,hC,rfl⟩
  have hopt (C : Fin n → ℝ) (hC : ok C) : identical_parallel_machines_opt m n p w ≤ c*∑ j,w j*C j := by
    have hpre (k : Fin n) : (∑ j, if j ≤ k then p (σ j)*V (σ j) else 0) ≤
        c*(∑ j, if j ≤ k then p (σ j)*C (σ j) else 0) := by
      let S := Iic k
      let U := S.map σ.toEmbedding
      let E := fun (M : Fin n → Fin m) => ∑ i, (∑ j ∈ S, if M j=i then u j else 0)^2
      let Q := ∑ j ∈ S, (u j)^2
      let v := fun j => if j ∈ U then p j else 0
      have hmasks : (fun j => if j ∈ S then u j else 0) = v ∘ σ := by
        funext j
        simp [S,U,v,u]
      have ha : Q+(1-t)*E A+t*E B ≤ c*(Q+water_filling_g m v) := by
        have hh := hab k
        change Q+(1-t)*E A+t*E B ≤ c*(Q+water_filling_g m (fun j => if j ∈ S then u j else 0)) at hh
        simpa only [hmasks,water_filling_mixed_prefix_assignment_criterion_perm_g] using hh
      have hC' := hC U
      change _ + (1/2:ℝ)*water_filling_g m v ≤ _ at hC'
      simp only [U,sum_map,Equiv.coe_toEmbedding] at hC'
      change (1/2:ℝ)*Q + (1/2:ℝ)*water_filling_g m v ≤ ∑ j ∈ S,u j*C (σ j) at hC'
      have ha1 : 2*(∑ j ∈ S,u j*F A j) = Q+E A := water_filling_mixed_prefix_assignment_criterion_prefix_cost u A k
      have hb1 : 2*(∑ j ∈ S,u j*F B j) = Q+E B := water_filling_mixed_prefix_assignment_criterion_prefix_cost u B k
      have hmix : (∑ j, if j ≤ k then p (σ j)*V (σ j) else 0) =
          (1-t)*(∑ j ∈ S,u j*F A j)+t*(∑ j ∈ S,u j*F B j) := by
        rw [← sum_filter]
        have hs : univ.filter (fun j : Fin n => j ≤ k) = S := by ext j; simp [S]
        rw [hs,mul_sum,mul_sum,← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        simp [V,u]
        ring
      rw [hmix,← sum_filter]
      have hs : univ.filter (fun j : Fin n => j ≤ k) = S := by ext j; simp [S]
      rw [hs]
      change _ ≤ c*(∑ j ∈ S,u j*C (σ j))
      nlinarith only [mul_le_mul_of_nonneg_left hC' hc,ha,
        congrArg (fun z : ℝ => (1-t)*z) ha1,congrArg (fun z : ℝ => t*z) hb1]
    have habel := abel_sum_prefix_le p w hp hw σ hord V C c hc hpre
    have ha := water_filling_mixed_prefix_assignment_criterion_sched_cost_le p w (fun j => (hp j).le) (fun j => (hw j).le) σ A
    have hb := water_filling_mixed_prefix_assignment_criterion_sched_cost_le p w (fun j => (hp j).le) (fun j => (hw j).le) σ B
    change _ ≤ ∑ j, w (σ j)*F A j at ha
    change _ ≤ ∑ j, w (σ j)*F B j at hb
    have heq : ∑ j, w j*V j = (1-t)*(∑ j, w (σ j)*F A j)+t*(∑ j, w (σ j)*F B j) := by
      rw [← Equiv.sum_comp σ (fun j => w j*V j),mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      simp [V]
      ring
    rw [heq] at habel
    linarith only [habel,mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht'),mul_le_mul_of_nonneg_left hb ht]
  have hid : water_filling_lp_opt m n p w = sInf costs := by
    unfold water_filling_lp_opt costs ok water_filling_g
    simp only [sum_ite_mem,univ_inter]
  rw [hid]
  rcases eq_or_lt_of_le hc with hc'|hc'
  · obtain ⟨_,C,hC,rfl⟩ := hne
    simpa [← hc'] using hopt C hC
  · rw [mul_comm c,← div_le_iff₀ hc']
    apply le_csInf hne
    rintro _ ⟨C,hC,rfl⟩
    exact (div_le_iff₀ hc').mpr (by simpa [mul_comm c] using hopt C hC)
