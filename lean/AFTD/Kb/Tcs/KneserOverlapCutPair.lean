import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# kneser_overlap_cut_pair

Topic: combinatorics   Node: d773dc2adf9c

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

Two complementary red pivots see tail ranks j ≤ h with j+h+s=N and multiplicities R ≤ T. The old fees a,c are in {0,1,2} with a+c ≥ 2. Over N equally likely outcomes the new fees x,y have the stated caps and first moment bounds. For an old unit fee at most the corresponding rank many outcomes may increase it. Assuming the two additional support conditions when required, the sum of the smaller of the two new weighted fees is at most R(N−j)a + T(N−h)c.
-/

open Finset in
theorem kneser_overlap_cut_pair {N s j h R T : ℕ} (bal : j+h+s=N)
    (le : j ≤ h) (size : R ≤ T)
    (a c : ℕ) (x y : ℕ → ℕ) (ac : 2 ≤ a+c) (ca : a ≤ 2) (cc : c ≤ 2)
    (cap : ∀ i ∈ range N, x i ≤ 2 ∧ y i ≤ 2)
    (xx : (∑ i ∈ range N, x i) ≤ N*a+j*(2-a))
    (yy : (∑ i ∈ range N, y i) ≤ N*c+h*(2-c))
    (x1 : a = 1 → ((range N).filter fun i => 1 < x i).card ≤ j)
    (y1 : c = 1 → ((range N).filter fun i => 1 < y i).card ≤ h)
    (zero : c = 0 → s < h → R*(N-j) < T*h → ((range N).filter fun i => 0 < y i).card ≤ h)
    (ones : a = 1 → c = 1 → s < j → ∀ i ∈ range N, x i ≤ 1 ∨ y i ≤ 1) :
    (∑ i ∈ range N, min (R*x i) (T*y i)) ≤ R*((N-j)*a) + T*((N-h)*c) := by
  let L (i) := min (R*x i) (T*y i)
  have left : (∑ i ∈ range N, L i) ≤ R*(N*a+j*(2-a)) := by
    apply le_trans (sum_le_sum fun i _ => min_le_left _ _)
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ xx
  have right (i) (hi : i ∈ range N) : L i ≤ 2*R :=
    (min_le_left _ _).trans ((Nat.mul_le_mul_left R (cap i hi).1).trans_eq (mul_comm _ _))
  have bound (E : Finset ℕ) (d u v : ℕ) (sm : E.card ≤ d) (ru : u ≤ v)
      (off : ∀ i ∈ range N, i ∉ E → L i ≤ u) (onE : ∀ i ∈ range N, i ∈ E → L i ≤ v) :
      (∑ i ∈ range N, L i) + d*u ≤ N*u + d*v := by
    have w : (∑ i ∈ range N, L i) ≤ ∑ i ∈ range N, (u + if i ∈ E then v-u else 0) := by
      refine sum_le_sum fun i hi => ?_
      by_cases e : i ∈ E
      · rw [if_pos e,Nat.add_sub_of_le ru]
        exact onE i hi e
      · rw [if_neg e,add_zero]
        exact off i hi e
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,← sum_filter,sum_const,
      smul_eq_mul] at w
    have sub : ((range N).filter (fun i => i ∈ E)) ⊆ E := fun _ v => (mem_filter.mp v).2
    have t := Nat.mul_le_mul_right (v-u) ((card_le_card sub).trans sm)
    have eq : d*(v-u) + d*u = d*v := by rw [← Nat.mul_add, Nat.sub_add_cancel ru]
    omega
  change (∑ i ∈ range N, L i) ≤ _
  have nj : N-j = h+s := by omega
  have nh : N-h = j+s := by omega
  rw [nj,nh]
  by_cases c2 : c = 2
  · subst c
    have big := Nat.mul_le_mul_right ((j+s)*2) size
    have ord := Nat.mul_le_mul_left (2*R) (show j ≤ j+s by omega)
    have use : N*a+j*(2-a) = (h+s)*a+2*j := by
      rw [← bal,Nat.mul_sub]
      have := Nat.sub_add_cancel (Nat.mul_le_mul_left j ca)
      nlinarith
    rw [use] at left
    nlinarith only [big,left,ord]
  by_cases c0 : c = 0
  · subst c
    have a2 : a = 2 := by omega
    subst a
    by_cases bonus : T*h ≤ R*(N-j)
    · have z : (∑ i ∈ range N, L i) ≤ T*(h*2) := by
        apply le_trans (sum_le_sum fun i _ => min_le_right _ _)
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ (by simpa using yy)
      rw [nj] at bonus
      nlinarith only [z,bonus]
    let E := (range N).filter fun i => 0 < y i
    have cnt : E.card ≤ h+s := by
      by_cases l : s < h
      · exact (zero rfl l (lt_of_not_ge bonus)).trans (by omega)
      have low : E.card ≤ ∑ i ∈ range N, y i := by
        have low₁ : (∑ _i ∈ E, (1:ℕ)) ≤ ∑ i ∈ E, y i :=
          sum_le_sum fun _ m => (mem_filter.mp m).2
        rw [sum_const,smul_eq_mul,mul_one] at low₁
        exact low₁.trans (sum_le_sum_of_subset (filter_subset _ _))
      simp only [mul_zero,zero_add,Nat.sub_zero] at yy
      omega
    have z := bound E (h+s) 0 (2*R) cnt (Nat.zero_le _) (by
      intro i hi ei
      have e : y i = 0 := by
        by_contra g
        exact ei (mem_filter.mpr ⟨hi,Nat.pos_of_ne_zero g⟩)
      simp [L,e]) (fun i hi _ => right i hi)
    nlinarith only [z]
  have c1 : c = 1 := by omega
  subst c
  by_cases a2 : a = 2
  · subst a
    by_cases rt : 2*R ≤ T
    · have h1 := Nat.mul_le_mul_right j rt
      have h2 := Nat.mul_le_mul_left T (show j ≤ j+s by omega)
      rw [← bal] at left ⊢
      norm_num at left
      nlinarith only [left,h1,h2]
    have u := bound _ h T (2*R) (y1 rfl) (le_of_not_ge rt) (by
      intro i hi ei
      have hy : y i ≤ 1 := le_of_not_gt fun w => ei (mem_filter.mpr ⟨hi,w⟩)
      exact (min_le_right _ _).trans (by simpa using Nat.mul_le_mul_left T hy))
      (fun i hi _ => right i hi)
    rw [← bal] at u ⊢
    nlinarith only [u,Nat.zero_le (R*s)]
  have a1 : a = 1 := by omega
  subst a
  by_cases js : s < j
  · have u := bound _ j R T (x1 rfl) size (by
      intro i hi ei
      have hx : x i ≤ 1 := le_of_not_gt fun w => ei (mem_filter.mpr ⟨hi,w⟩)
      exact (min_le_left _ _).trans (by simpa using Nat.mul_le_mul_left R hx)) (by
      intro i hi ei
      have hy := (ones rfl rfl js i hi).resolve_left (not_le.mpr (mem_filter.mp ei).2)
      exact (min_le_right _ _).trans (by simpa using Nat.mul_le_mul_left T hy))
    rw [← bal] at u ⊢
    nlinarith only [u,Nat.zero_le (T*s)]
  · have h1 := Nat.mul_le_mul_right (j+s) size
    have h2 := Nat.mul_le_mul_left R (show j ≤ s by omega)
    rw [← bal] at left ⊢
    norm_num at left
    nlinarith only [left,h1,h2]
