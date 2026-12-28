import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainDenseRoute
import AFTD.Kb.Tcs.BalancedChainMixtureLaw
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# balanced_chain_path_width

Topic: combinatorics   Node: e4190d0bfa37

Provenance: original. Related work: Step toward balanced_chain_quadratic, OP-4444, the size gap in §7 of arXiv:2612.39219. Study the central even states on all balanced chains using biased independent signs.

Fix C>0. There are positive constants D,M such that for every sufficiently large even n and every family F of at most C n² subsets of n sites, at least (4/3)^n/(D n) balanced signings have the following property. Across all saturated chains from empty to full in F with discrepancy at most one for that signing, at most M n distinct states occur at even sizes in [n/4,3n/4]. The count is zero if no chain serves that signing.
-/

open Finset in
set_option maxHeartbeats 2400000 in
theorem balanced_chain_thick_core {d C K S : ℕ} (hd : 0 < d)
    (start : 1000000000000 ≤ S) (limit : 1024*C*K*1000000000000^104 < S)
    (F : Finset (Finset (Fin (2*d)))) (size : F.card ≤ C*(2*d)^2)
    (μ : Finset (Fin (2*d)) → ℝ) (pos : ∀ Z, 0 ≤ μ Z) (one : (∑ Z, μ Z) = 1)
    (supp : ∀ Z, 0 < μ Z → Z.card = d)
    (law : ∀ s : ℕ, 0 < s →
          ∀ A : Fin 8 → Finset (Fin (2*d)), Monotone A →
          (∀ j, A j ∈ F ∧ (A j).card % 2 = 0 ∧
            2*d ≤ s*(A j).card ∧ 2*d ≤ s*(2*d-(A j).card) ∧
            (2*d)^2 ≤ s^16 * (F.filter (fun B =>
              1000000000*s*((B \ A j).card + (A j \ B).card) ≤ 2*d)).card) →
          (∀ j k, j < k → 2*d ≤ s*((A k).card - (A j).card)) →
          ((2*d : ℕ) : ℝ)^8 *
            (∑ Z ∈ univ.filter (fun Z : Finset (Fin (2*d)) =>
              ∀ j, 2*(A j ∩ Z).card = (A j).card), μ Z) ≤ (K : ℝ) * (s : ℝ)^96) :
    ∃ (G T : Finset (Finset (Fin (2*d)))), G ⊆ F ∧
      (∀ A ∈ G, (2*d)^2 ≤ S^16 * (F.filter (fun B =>
        1000000000*S*((B \ A).card + (A \ B).card) ≤ 2*d)).card) ∧
      1 ≤ 2*(∑ Z ∈ T, μ Z) ∧
      ∀ Z ∈ T, Z.card = d ∧
          ∀ A : Fin (2*d+1) → Finset (Fin (2*d)), Monotone A →
            (∀ i, A i ∈ F ∧ (A i).card = i.val ∧
              i.val ≤ 2 * (A i ∩ Z).card + 1 ∧
              2 * (A i ∩ Z).card ≤ i.val + 1) → ∀ i, A i ∈ G := by
  classical
  let thick (A : Finset (Fin (2*d))) := (2*d)^2 ≤ S^16 * (F.filter (fun B =>
        1000000000*S*((B \ A).card + (A \ B).card) ≤ 2*d)).card
  let G := F.filter thick
  let good (Z : Finset (Fin (2*d))) := Z.card = d ∧
      ∀ A : Fin (2*d+1) → Finset (Fin (2*d)), Monotone A →
            (∀ i, A i ∈ F ∧ (A i).card = i.val ∧
              i.val ≤ 2 * (A i ∩ Z).card + 1 ∧
              2 * (A i ∩ Z).card ≤ i.val + 1) → ∀ i, A i ∈ G
  let T := univ.filter good
  refine ⟨G, T, filter_subset _ _, fun _ h => (mem_filter.mp h).2, ?_,
    fun _ h => (mem_filter.mp h).2⟩
  by_contra! small
  let ν (Z : Finset (Fin (2*d))) := if Z ∈ T then (0 : ℝ) else μ Z
  have npos (Z) : 0 ≤ ν Z := by
    unfold ν
    split
    · exact le_rfl
    · exact pos Z
  have nle (Z) : ν Z ≤ μ Z := by
    unfold ν
    split
    · exact pos Z
    · exact le_rfl
  have total : (∑ Z ∈ T, μ Z) + (∑ Z, ν Z) = 1 := by
    have eq : (∑ Z ∈ T, μ Z) = ∑ Z, if Z ∈ T then μ Z else 0 := by
      have eqT : (univ.filter fun Z => Z ∈ T) = T := by ext Z; simp
      rw [← sum_filter, eqT]
    rw [eq, ← sum_add_distrib, ← one]
    apply sum_congr rfl
    intro Z _
    unfold ν
    split <;> simp
  have mass : 1 ≤ 2 * (∑ Z, ν Z) := by linarith only [total, small]
  obtain ⟨Z, hz, dense⟩ := balanced_chain_dense_route (n := 2*d) (by omega)
    start limit F size ν npos mass (by
      intro s hs A ha hm hg
      refine le_trans ?_ (law s hs A ha hm hg)
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => nle z) (by positivity))
  have zcard := supp Z (lt_of_lt_of_le hz (nle Z))
  have zT : Z ∈ T := by
    refine mem_filter.mpr ⟨mem_univ _, zcard, ?_⟩
    intro A ha hA i
    exact mem_filter.mpr ⟨(hA i).1, dense A ha hA i S le_rfl⟩
  simp [ν, zT] at hz

open Finset in
set_option maxHeartbeats 2000000 in
theorem balanced_chain_active_cost {n C K S : ℕ} (np : 0 < n) (start : 4 ≤ S)
    (F G H : Finset (Finset (Fin n))) (size : F.card ≤ C*n^2) (sub : G ⊆ F)
    (thick : ∀ A ∈ G, n^2 ≤ S^16 * (F.filter (fun B =>
        1000000000*S*((B \ A).card + (A \ B).card) ≤ n)).card)
    (μ : Finset (Fin n) → ℝ) (nn : ∀ Z, 0 ≤ μ Z)
    (law : ∀ A : Fin 1 → Finset (Fin n), Monotone A →
          (∀ j, A j ∈ F ∧ (A j).card % 2 = 0 ∧
            n ≤ S*(A j).card ∧ n ≤ S*(n-(A j).card) ∧
            n^2 ≤ S^16 * (F.filter (fun B =>
              1000000000*S*((B \ A j).card + (A j \ B).card) ≤ n)).card) →
          (∀ j k, j < k → n ≤ S*((A k).card - (A j).card)) →
          (n : ℝ)^1 *
            (∑ Z ∈ univ.filter (fun Z : Finset (Fin n) =>
              ∀ j, 2*(A j ∩ Z).card = (A j).card), μ Z) ≤ (K : ℝ) * (S : ℝ)^96) :
    (∑ Z ∈ H, ((G.filter (fun A => A.card % 2 = 0 ∧ n ≤ 4*A.card ∧
        n ≤ 4*(n-A.card) ∧ 2*(A ∩ Z).card = A.card)).card : ℝ) * μ Z) ≤
      ((C*K*S^96:ℕ):ℝ)*n := by
  classical
  let P (A Z : Finset (Fin n)) := A.card % 2 = 0 ∧ n ≤ 4*A.card ∧
        n ≤ 4*(n-A.card) ∧ 2*(A ∩ Z).card = A.card
  have single (A : Finset (Fin n)) (ha : A ∈ G) :
      (n:ℝ) * (∑ Z ∈ H, if P A Z then μ Z else 0) ≤ (K:ℝ)*S^96 := by
    rw [← sum_filter]
    by_cases act : ∃ Z, P A Z
    · obtain ⟨Z,ev,l,r,_⟩ := act
      have test := law (fun _ => A) monotone_const (fun _ =>
        ⟨sub ha,ev,l.trans (Nat.mul_le_mul_right _ start),
          r.trans (Nat.mul_le_mul_right _ start),thick A ha⟩)
        (by intro i j ij; omega)
      rw [pow_one] at test
      refine le_trans (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg ?_ (fun Z _ _ => nn Z)) (by positivity)) test
      exact fun Z hZ => mem_filter.mpr ⟨mem_univ _,fun _ => (mem_filter.mp hZ).2.2.2.2⟩
    · have empty : H.filter (P A) = ∅ := eq_empty_of_forall_notMem fun Z hz =>
        act ⟨Z,(mem_filter.mp hz).2⟩
      rw [empty,sum_empty,mul_zero]
      positivity
  have size' : (G.card:ℝ) ≤ C*(n:ℝ)^2 := by exact_mod_cast (card_le_card sub).trans size
  have np' : 0 < (n:ℝ) := by exact_mod_cast np
  apply le_of_mul_le_mul_left _ np'
  calc
    _ = (n:ℝ) * (∑ Z ∈ H, ∑ A ∈ G, if P A Z then μ Z else 0) := by
      congr 1
      refine sum_congr rfl ?_
      intro Z _
      rw [← sum_filter,sum_const,nsmul_eq_mul]
    _ = ∑ A ∈ G, (n:ℝ) * (∑ Z ∈ H, if P A Z then μ Z else 0) := by
      rw [sum_comm,mul_sum]
    _ ≤ ∑ _A ∈ G, (K:ℝ)*S^96 := sum_le_sum single
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      refine le_trans (mul_le_mul_of_nonneg_right size' (by positivity)) (le_of_eq ?_)
      push_cast
      ring

open Finset in
set_option maxHeartbeats 1400000 in
theorem balanced_chain_extract_product {α β γ : Type} [Fintype β] [Fintype γ]
    {B L n : ℕ} (bp : 0 < B) (lp : 0 < L) (np : 0 < n)
    (E : Finset α) (H T : Finset γ) (sub : T ⊆ H) (q : α → β → γ → ℝ)
    (pos : ∀ x ∈ E, ∀ k Z, 0 ≤ q x k Z)
    (μ : γ → ℝ) (t : ℝ) (tp : 0 < t) (sz : (E.card:ℝ) ≤ L*t)
    (bs : Fintype.card β ≤ n)
    (rep : ∀ Z ∈ H, μ Z * t = ∑ x ∈ E, ∑ k, q x k Z)
    (total : (∑ Z ∈ H, μ Z) = 1) (target : 1 ≤ 2*(∑ Z ∈ T, μ Z))
    (w : γ → ℝ) (wn : ∀ Z, 0 ≤ w Z)
    (cost : (∑ Z ∈ H, w Z * μ Z) ≤ (B:ℝ)*n) :
    ∃ x ∈ E, ∃ k, 1 ≤ (16:ℝ)*L*n*(∑ Z ∈ H, q x k Z) ∧
      (∑ Z ∈ H, q x k Z) ≤ 4*(∑ Z ∈ T, q x k Z) ∧
      (∑ Z ∈ H, w Z * q x k Z) ≤ (16:ℝ)*B*n*(∑ Z ∈ H, q x k Z) := by
  classical
  let M (x : α) (k : β) := ∑ Z ∈ H, q x k Z
  let G (x : α) (k : β) := ∑ Z ∈ T, q x k Z
  let C (x : α) (k : β) := ∑ Z ∈ H, w Z * q x k Z
  let U := (16:ℝ)*L*n
  let D := (16:ℝ)*B*n
  have up : 0 < U := by unfold U; positivity
  have dp : 0 < D := by unfold D; positivity
  have integrate (S : Finset γ) (hs : S ⊆ H) (f : γ → ℝ) :
      (∑ x ∈ E, ∑ k, ∑ Z ∈ S, f Z * q x k Z) = (∑ Z ∈ S, f Z * μ Z) * t := by
    calc
      _ = ∑ x ∈ E, ∑ Z ∈ S, ∑ k, f Z * q x k Z :=
        sum_congr rfl fun _ _ => sum_comm
      _ = ∑ Z ∈ S, ∑ x ∈ E, ∑ k, f Z * q x k Z := sum_comm
      _ = _ := by
        rw [sum_mul]
        refine sum_congr rfl ?_
        intro Z hz
        rw [mul_assoc,rep Z (hs hz),mul_sum]
        exact sum_congr rfl fun _ _ => (mul_sum ..).symm
  have hm : (∑ x ∈ E, ∑ k, M x k) = t := by
    simpa only [M,one_mul,total] using integrate H (Subset.refl H) (fun _ => 1)
  have hg : (∑ x ∈ E, ∑ k, G x k) = (∑ Z ∈ T, μ Z)*t := by
    simpa only [G,one_mul] using integrate T sub (fun _ => 1)
  have hc : (∑ x ∈ E, ∑ k, C x k) = (∑ Z ∈ H, w Z * μ Z)*t :=
    integrate H (Subset.refl H) w
  have paid : (∑ x ∈ E, ∑ k, C x k / D) ≤ t/16 := by
    simp_rw [← sum_div]
    rw [hc]
    apply (div_le_iff₀ dp).mpr
    exact (mul_le_mul_of_nonneg_right cost tp.le).trans_eq (by unfold D; ring)
  have fixed : (∑ _x ∈ E, ∑ _k : β, 1/U) ≤ t/16 := by
    simp only [sum_const,card_univ,nsmul_eq_mul]
    rw [← mul_assoc,← mul_div_assoc,mul_one]
    apply (div_le_iff₀ up).mpr
    have nb : (Fintype.card β:ℝ) ≤ n := by exact_mod_cast bs
    exact (mul_le_mul sz nb (by positivity) (by positivity)).trans_eq (by unfold U; ring)
  have quarter : (∑ x ∈ E, ∑ k, M x k / 4) = t/4 := by
    simp_rw [← sum_div]
    rw [hm]
  have point : ∃ x ∈ E, ∃ k, M x k / 4 + C x k / D + 1/U < G x k := by
    by_contra! h
    have allle : (∑ x ∈ E, ∑ k, G x k) ≤
        ∑ x ∈ E, ∑ k, (M x k / 4 + C x k / D + 1/U) :=
      sum_le_sum fun x hx => sum_le_sum fun k _ => h x hx k
    simp only [sum_add_distrib] at allle
    rw [hg,quarter] at allle
    linarith only [allle,paid,fixed,tp,mul_le_mul_of_nonneg_right target tp.le]
  obtain ⟨x,hx,k,h⟩ := point
  have le : G x k ≤ M x k :=
    sum_le_sum_of_subset_of_nonneg sub (fun Z _ _ => pos x hx k Z)
  have mn : 0 ≤ M x k := sum_nonneg fun Z _ => pos x hx k Z
  have cn : 0 ≤ C x k / D :=
    div_nonneg (sum_nonneg fun Z _ => mul_nonneg (wn Z) (pos x hx k Z)) dp.le
  have un : 0 ≤ 1/U := by positivity
  refine ⟨x,hx,k,?_,?_,?_⟩
  · change 1 ≤ U * M x k
    rw [mul_comm U]
    exact (div_le_iff₀ up).mp (by linarith only [h,le,mn,cn])
  · change M x k ≤ 4 * G x k
    linarith only [h,cn,un]
  · change C x k ≤ D * M x k
    rw [mul_comm D]
    exact (div_le_iff₀ dp).mp (by linarith only [h,le,mn,un])

open Finset in
set_option maxHeartbeats 3500000 in
theorem balanced_chain_sparse_product (C : ℕ) (cp : 0 < C) :
    ∃ D B N : ℕ, 0 < D ∧ 0 < B ∧ ∀ d ≥ N, 0 < d →
      ∀ F : Finset (Finset (Fin (2*d))), F.card ≤ C*(2*d)^2 →
      ∃ (G T : Finset (Finset (Fin (2*d)))) (p : Fin (2*d) → ℝ),
        G ⊆ F ∧ (∀ i, 1/4 ≤ p i ∧ p i ≤ 3/4) ∧
        (∀ Z ∈ T, Z.card = d ∧
          ∀ A : Fin (2*d+1) → Finset (Fin (2*d)), Monotone A →
            (∀ i, A i ∈ F ∧ (A i).card = i.val ∧
              i.val ≤ 2 * (A i ∩ Z).card + 1 ∧
              2 * (A i ∩ Z).card ≤ i.val + 1) → ∀ i, A i ∈ G) ∧
        let H := univ.filter (fun Z : Finset (Fin (2*d)) => Z.card = d)
        let m := fun Z : Finset (Fin (2*d)) => ∏ i, if i ∈ Z then p i else 1 - p i
        let u := ∑ Z ∈ H, m Z
        1 ≤ (D:ℝ)*(2*d:ℕ)*u ∧ u ≤ 4*(∑ Z ∈ T, m Z) ∧
        (∑ Z ∈ H, ((G.filter (fun A => A.card % 2 = 0 ∧ 2*d ≤ 4*A.card ∧
          2*d ≤ 4*(2*d-A.card) ∧ 2*(A ∩ Z).card = A.card)).card : ℝ) * m Z) ≤
          (B:ℝ)*(2*d:ℕ)*u := by
  classical
  obtain ⟨K,L,N,kp,lp,law⟩ := balanced_chain_mixture_law C 0
  let S := 1000000000000 + 1024*C*K*1000000000000^104
  have s1 : 1000000000000 ≤ S := Nat.le_add_right _ _
  have s2 : 1024*C*K*1000000000000^104 < S := Nat.lt_add_of_pos_left (by decide)
  have sp : 0 < S := by omega
  let B := C*K*S^96
  have bp : 0 < B := by unfold B; positivity
  refine ⟨16*L,16*B,N,by positivity,by positivity,?_⟩
  intro d dn hd F size
  let n := 2*d
  have np : 0 < n := by unfold n; omega
  let H := univ.filter (fun Z : Finset (Fin n) => Z.card = d)
  obtain ⟨Y,_,hy⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
    (show d ≤ _ by rw [card_univ,Fintype.card_fin]; unfold n; omega)
  obtain ⟨μ,nn,one,supp,mix,test⟩ := law d dn hd F size Y hy
  obtain ⟨G,T,sub,thick,target,paths⟩ := balanced_chain_thick_core hd s1 s2 F size
    μ nn one (fun Z hz => (supp Z hz).1)
    (fun s hs => test s hs 8 (by decide) le_rfl)
  have ts : T ⊆ H := fun Z hz => mem_filter.mpr ⟨mem_univ _,(paths Z hz).1⟩
  have hs : (∑ Z ∈ H, μ Z) = 1 := by
    refine Eq.trans (sum_subset (subset_univ _) ?_) one
    intro Z _ hZ
    exact le_antisymm (le_of_not_gt fun hz =>
      hZ (mem_filter.mpr ⟨mem_univ _,(supp Z hz).1⟩)) (nn Z)
  let w (Z : Finset (Fin n)) : ℝ := (G.filter (fun A => A.card % 2 = 0 ∧ n ≤ 4*A.card ∧
          n ≤ 4*(n-A.card) ∧ 2*(A ∩ Z).card = A.card)).card
  have cost : (∑ Z ∈ H, w Z * μ Z) ≤ (B:ℝ)*n := balanced_chain_active_cost np
    (show 4 ≤ S by omega) F G H size sub thick μ nn (test S sp 1 le_rfl (by decide))
  obtain ⟨α,E,p,t,tp,sz,prob,rep⟩ := mix rfl
  let q (x : α) (k : Fin (n/32+1)) (Z : Finset (Fin n)) :=
    ∏ i, if i ∈ Z then p x k i else 1 - p x k i
  have pos : ∀ x ∈ E, ∀ k Z, 0 ≤ q x k Z := by
    intro x hx k Z
    refine prod_nonneg ?_
    intro i _
    have hi := prob x hx k i
    split <;> linarith
  obtain ⟨x,hx,k,lb,good,small⟩ := balanced_chain_extract_product bp lp np E H T ts q pos μ t tp sz
    (by rw [Fintype.card_fin]; omega) (fun Z hz => rep Z (mem_filter.mp hz).2)
    hs target w (by intro Z; unfold w; positivity) cost
  refine ⟨G,T,p x k,sub,prob x hx k,paths,?_,good,?_⟩
  · rw [Nat.cast_mul (16:ℕ),Nat.cast_ofNat]
    exact lb
  · rw [Nat.cast_mul (16:ℕ),Nat.cast_ofNat]
    exact small

open Finset in
set_option maxHeartbeats 1900000 in
theorem balanced_chain_mass_cutoff {α : Type} [DecidableEq α]
    (H T : Finset α) (sub : T ⊆ H) (m : α → ℝ) (mn : ∀ Z, 0 ≤ m Z)
    (w : α → ℕ) (M : ℕ) (mp : 0 < M)
    (good : (∑ Z ∈ H, m Z) ≤ 4*(∑ Z ∈ T, m Z))
    (cost : (∑ Z ∈ H, (w Z:ℝ) * m Z) ≤ (M:ℝ)*(∑ Z ∈ H, m Z)) :
    (∑ Z ∈ H, m Z) ≤ 8*(∑ Z ∈ T.filter (fun Z => w Z ≤ 8*M), m Z) := by
  let U := T.filter (fun Z => ¬w Z ≤ 8*M)
  have bound : 8*(∑ Z ∈ U, m Z) ≤ ∑ Z ∈ H, m Z := by
    apply le_of_mul_le_mul_left _ (show 0 < (M : ℝ) by exact_mod_cast mp)
    rw [← mul_assoc, mul_sum]
    refine le_trans (sum_le_sum ?_) (le_trans
      (sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans sub)
        (fun i _ _ => mul_nonneg (by positivity) (mn i))) cost)
    intro Z hz
    apply mul_le_mul_of_nonneg_right _ (mn Z)
    rw [mul_comm]
    exact_mod_cast (le_of_not_ge (mem_filter.mp hz).2)
  have part : (∑ Z ∈ T.filter (fun Z => w Z ≤ 8*M), m Z) + (∑ Z ∈ U, m Z) =
      ∑ Z ∈ T, m Z := sum_filter_add_sum_filter_not _ _ _
  linarith only [good,bound,part]

open Finset in
set_option maxHeartbeats 3000000 in
theorem balanced_chain_path_width (C : ℕ) (cp : 0 < C) :
    ∃ D M N : ℕ, 0 < D ∧ 0 < M ∧ ∀ d ≥ N, 0 < d →
      ∀ F : Finset (Finset (Fin (2*d))), F.card ≤ C*(2*d)^2 →
      ∃ T : Finset (Finset (Fin (2*d))), 4^(2*d) ≤ D*(2*d)*3^(2*d)*T.card ∧
        ∀ Z ∈ T, Z.card = d ∧
          ∃ V : Finset (Finset (Fin (2*d))), V ⊆ F ∧ V.card ≤ M*(2*d) ∧
            ∀ A : Fin (2*d+1) → Finset (Fin (2*d)), Monotone A →
            (∀ i, A i ∈ F ∧ (A i).card = i.val ∧
              i.val ≤ 2 * (A i ∩ Z).card + 1 ∧
              2 * (A i ∩ Z).card ≤ i.val + 1) →
              ∀ i, i.val % 2 = 0 → 2*d ≤ 4*i.val → 2*d ≤ 4*(2*d-i.val) → A i ∈ V := by
  classical
  obtain ⟨D,B,N,dp,bp,law⟩ := balanced_chain_sparse_product C cp
  refine ⟨8*D,8*B,N,by positivity,by positivity,?_⟩
  intro d dn hd F size
  obtain ⟨G,T,p,sub,prob,cover,lb,good,small⟩ := law d dn hd F size
  let n := 2*d
  have np : 0 < n := by unfold n; omega
  let H := univ.filter (fun Z : Finset (Fin n) => Z.card = d)
  let m (Z : Finset (Fin n)) := ∏ i, if i ∈ Z then p i else 1-p i
  let V (Z : Finset (Fin n)) := G.filter (fun A => A.card % 2 = 0 ∧ n ≤ 4*A.card ∧
          n ≤ 4*(n-A.card) ∧ 2*(A ∩ Z).card = A.card)
  let U := T.filter (fun Z => (V Z).card ≤ 8*(B*n))
  have point (Z : Finset (Fin n)) (i : Fin n) :
      0 ≤ (if i ∈ Z then p i else 1-p i) ∧ (if i ∈ Z then p i else 1-p i) ≤ 3/4 := by
    split <;> constructor <;> linarith only [(prob i).1,(prob i).2]
  have mn (Z) : 0 ≤ m Z := prod_nonneg (fun i _ => (point Z i).1)
  have ts : T ⊆ H := fun Z hz => mem_filter.mpr ⟨mem_univ _,(cover Z hz).1⟩
  have ub (Z) : m Z ≤ (3/4:ℝ)^n := by
    apply le_trans (prod_le_prod (fun i _ => (point Z i).1) (fun i _ => (point Z i).2))
    rw [prod_const,card_univ,Fintype.card_fin]
  have large : (∑ Z ∈ H, m Z) ≤ 8*(∑ Z ∈ U, m Z) :=
    balanced_chain_mass_cutoff H T ts m mn (fun Z => (V Z).card) (B*n)
      (by positivity) good (by rw [Nat.cast_mul]; exact small)
  refine ⟨U,?_,?_⟩
  · have sz : (∑ Z ∈ U, m Z) ≤ U.card * (3/4:ℝ)^n := by
      simpa only [sum_const,nsmul_eq_mul] using
        sum_le_sum (s := U) (f := m) (g := fun _ => (3/4:ℝ)^n) (fun Z _ => ub Z)
    have e : 1 ≤ (D:ℝ)*n*(8*(U.card*(3/4:ℝ)^n)) :=
      le_trans lb (mul_le_mul_of_nonneg_left (large.trans
        (mul_le_mul_of_nonneg_left sz (by norm_num))) (by positivity))
    rw [div_pow] at e
    have f : (4:ℝ)^n ≤ 8*D*n*3^n*U.card := by
      calc
        _ = 1*(4:ℝ)^n := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right e (by positivity)
        _ = _ := by field_simp
    exact_mod_cast f
  intro Z hz
  obtain ⟨ht,hc⟩ := mem_filter.mp hz
  refine ⟨(cover Z ht).1,V Z,(filter_subset _ _).trans sub,?_,?_⟩
  · rw [mul_assoc]; exact hc
  intro A mono path i hi lo up
  refine mem_filter.mpr ⟨(cover Z ht).2 A mono path i,?_⟩
  obtain ⟨_,eq,left,right⟩ := path i
  rw [eq]
  exact ⟨hi,lo,up,by omega⟩
