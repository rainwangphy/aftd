import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainRankBlocks
import AFTD.Kb.Tcs.BalancedChainBlockMotion
import AFTD.Kb.Tcs.BalancedChainBlockMass
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# balanced_chain_grid_test

Topic: combinatorics   Node: 794958c333ce

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the size gap in §7 of arXiv:2612.39219. Part of the construction of the probability measure in balanced_chain_eight_rank_law.

On n positive even sites take h≤8 nested even sets with gaps at least n/s in size including both endpoints, with s a positive integer. Each set is approximated within 2n/(10^9 s) sites by a subset attached to a coordinate of a finite product grid Ω. Each designated coordinate has at least n/(D s^12) levels spaced by at least 2s/n. For grid points retained in E and agreeing off these coordinates, assume the change of base probabilities equals the sum of coefficient changes through each site except on at most 2n/(10^9 s) sites, with magnitude everywhere bounded by the magnitude of that sum. For each retained point and each integer 0≤k≤⌊n/32⌋, shift every base probability by 8k/n−1/8, obtaining site probabilities in [1/4,3/4]. For an event requiring exactly half the sites and bisection of all h sets, n^h times the sum of its product probabilities over these points and shifts is at most (D s^12)^h |Ω| 2048^(h+1).
-/

open Finset in
set_option maxHeartbeats 1800000 in
theorem balanced_chain_average_fibers {ι : Type} [Fintype ι] [DecidableEq ι]
    {h n L : ℕ} (u : ι → ℕ) (f : Fin h → ι) (inj : Function.Injective f)
    (big : ∀ j, n ≤ L*(u (f j)+1))
    (E : Finset ((i : ι) → Fin (u i+1))) (g : ((i : ι) → Fin (u i+1)) → ℝ)
    (nn : ∀ y ∈ E, 0 ≤ g y)
    (M : ℝ) (bound : ∀ x : (i : ι) → Fin (u i+1),
      (∑ y ∈ E.filter (fun y => ∀ i, i ∉ univ.image f → y i = x i), g y) ≤ M) :
    (n:ℝ)^h * (∑ y ∈ E, g y) ≤
      (L:ℝ)^h * (Fintype.card ((i : ι) → Fin (u i+1)) * M) := by
  classical
  let J := univ.image f
  let X := (i : ι) → Fin (u i+1)
  let R (y x : X) := ∀ i, i ∉ J → y i = x i
  have cnt (y : X) : n^h ≤ L^h * (univ.filter (R y)).card := by
    let t (i : ι) : Finset (Fin (u i+1)) := if i ∈ J then univ else {y i}
    have eq : univ.filter (R y) = Fintype.piFinset t := by
      ext x
      change (x ∈ univ.filter (R y)) ↔ ((x : (i : ι) → Fin (u i+1)) ∈ Fintype.piFinset t)
      rw [Fintype.mem_piFinset]
      simp only [mem_filter,mem_univ,true_and,R]
      constructor
      · intro h i
        by_cases hi : i ∈ J
        · simp [t,hi]
        simp [t,hi,h i hi]
      · intro h i hi
        have := h i
        simpa [t,hi,eq_comm] using this
    have sz : J.card = h := by simp [J,card_image_of_injective _ inj]
    have prod : (univ.filter (R y)).card = ∏ i ∈ J, (u i+1) := by
      rw [eq,Fintype.card_piFinset]
      have eqt (i : ι) : (t i).card = if i ∈ J then (u i+1) else 1 := by
        by_cases hi : i ∈ J <;> simp [t,hi]
      simp_rw [eqt]
      rw [← prod_filter]
      simp
    rw [prod,← sz,← prod_const,← prod_const,← prod_mul_distrib]
    apply prod_le_prod' 
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    apply big
  have step : ∑ y ∈ E, ((univ.filter (R y)).card:ℝ) * g y ≤ Fintype.card X * M := by
    calc
      _ = ∑ y ∈ E, ∑ x : X, if R y x then g y else 0 := by
        refine sum_congr rfl ?_
        intro y _
        rw [← sum_filter,sum_const,nsmul_eq_mul]
      _ = ∑ x : X, ∑ y ∈ E, if R y x then g y else 0 := sum_comm
      _ ≤ ∑ _x : X, M := by
        refine sum_le_sum ?_
        intro x _
        rw [← sum_filter]
        exact bound x
      _ = _ := by simp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left step (by positivity : (0:ℝ) ≤ L^h))
  rw [mul_sum,mul_sum]
  refine sum_le_sum ?_
  intro y hy
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast cnt y) (nn y hy)

open Finset in
set_option maxHeartbeats 1100000 in
theorem balanced_chain_separate_indices {n h s : ℕ} (np : 0<n) {ι : Type}
    (A : Fin h → Finset (Fin n)) (f : Fin h → ι) (W : ι → Finset (Fin n))
    (gap : ∀ j k, j < k → n ≤ s*((A k).card - (A j).card))
    (near : ∀ j, 1000000000*s*(univ.filter (fun i =>
      ¬ (i ∈ A j ↔ i ∈ W (f j)))).card ≤ 2*n) :
    Function.Injective f := by
  let U (j) := univ.filter (fun i => ¬ (i ∈ A j ↔ i ∈ W (f j)))
  have step (j k : Fin h) (jk : j < k) (eq : f j = f k) : False := by
    have sub : A k ⊆ A j ∪ (U j ∪ U k) := by
      intro i hi
      simp only [mem_union,U,mem_filter,mem_univ,eq]
      tauto
    have size := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    have diff : (A k).card - (A j).card ≤ (U j).card + (U k).card := by omega
    have b := Nat.mul_le_mul_left (1000000000*s) diff
    rw [Nat.mul_add] at b
    have c := b.trans (Nat.add_le_add (near j) (near k))
    have l := Nat.mul_le_mul_left 1000000000 (gap j k jk)
    rw [← Nat.mul_assoc] at l
    omega
  intro j k eq
  rcases lt_trichotomy j k with e|e|e
  · exact (step j k e eq).elim
  · exact e
  · exact (step k j e eq.symm).elim

open Finset in
theorem balanced_chain_intercept_step {n : ℕ} (np : 0 < n)
    (i j : Fin (n/32+1)) (ne : i ≠ j) :
    (8:ℝ) ≤ n * |(8*(i.val:ℝ)/n - 1/8) - (8*(j.val:ℝ)/n - 1/8)| := by
  have hn : (0:ℝ) < n := by exact_mod_cast np
  rw [← abs_of_pos hn,← abs_mul,abs_of_pos hn]
  have eq : (n:ℝ)*((8*(i.val:ℝ)/n - 1/8) - (8*(j.val:ℝ)/n - 1/8)) =
      8*i.val - 8*j.val := by field_simp; ring
  rw [eq]
  have ve : i.val ≠ j.val := fun h => ne (Fin.ext h)
  rcases lt_or_gt_of_ne ve with h|h
  · have : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
    exact le_trans (by linarith) (neg_le_abs _)
  have : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast h
  exact le_trans (by linarith) (le_abs_self _)

open Finset in
theorem balanced_chain_restrict_sum {ι : Type} [Fintype ι] [DecidableEq ι] {h : ℕ}
    (f : Fin h → ι) (inj : Function.Injective f) (g : ι → ℝ)
    (off : ∀ i, i ∉ univ.image f → g i = 0) :
    ∑ i, g i = ∑ j, g (f j) := by
  rw [← sum_subset (subset_univ (univ.image f)) (fun i _ hi => off i hi),
    sum_image inj.injOn]

open Finset in
set_option maxHeartbeats 3700000 in
theorem balanced_chain_grid_test {ι : Type} [Fintype ι] [DecidableEq ι]
    {n s h D : ℕ} (np : 0 < n) (ev : n % 2 = 0) (sp : 0 < s) (hh : h ≤ 8)
    (A : Fin h → Finset (Fin n)) (mono : Monotone A)
    (side : ∀ j, (A j).card % 2 = 0 ∧ n ≤ s*(A j).card ∧ n ≤ s*(n-(A j).card))
    (gap : ∀ j k, j < k → n ≤ s*((A k).card - (A j).card))
    (W : ι → Finset (Fin n)) (f : Fin h → ι)
    (near : ∀ j, 1000000000*s*(univ.filter (fun i =>
      ¬ (i ∈ A j ↔ i ∈ W (f j)))).card ≤ 2*n)
    (u : ι → ℕ) (v : (i : ι) → Fin (u i+1) → ℝ)
    (big : ∀ j, n ≤ D*s^12*(u (f j)+1))
    (grid : ∀ k i j, i ≠ j → (2:ℝ)*s ≤ n*|v (f k) i - v (f k) j|)
    (E : Finset ((i : ι) → Fin (u i+1)))
    (b : ((i : ι) → Fin (u i+1)) → Fin n → ℝ)
    (clip : ∀ x ∈ E, ∀ y ∈ E, (∀ i, i ∉ univ.image f → x i = y i) →
      (∀ i, |b x i - b y i| ≤ |∑ j : ι, if i ∈ W j then v j (x j) - v j (y j) else 0|) ∧
      1000000000*s*(univ.filter (fun i =>
        b x i - b y i ≠ ∑ j : ι, if i ∈ W j then v j (x j) - v j (y j) else 0)).card ≤ 2*n)
    (p : ((i : ι) → Fin (u i+1)) → Fin (n/32+1) → Fin n → ℝ)
    (bounds : ∀ x ∈ E, ∀ k i, 1/4 ≤ p x k i ∧ p x k i ≤ 3/4)
    (formula : ∀ x k i, p x k i = b x i + (8*(k.val:ℝ)/n - 1/8))
    (T : Finset (Finset (Fin n))) (target : ∀ Z ∈ T,
      2*Z.card = n ∧ ∀ k, 2*(A k ∩ Z).card = (A k).card) :
    (n:ℝ)^h * (∑ x ∈ E, ∑ k, ∑ Z ∈ T, ∏ i, if i ∈ Z then p x k i else 1-p x k i) ≤
      ((D*s^12 : ℕ):ℝ)^h * (Fintype.card ((i : ι) → Fin (u i+1)) * (2048:ℝ)^(h+1)) := by
  classical
  have inj := balanced_chain_separate_indices np A f W gap near
  obtain ⟨B,m,dis,cov,sz,rank,ok⟩ := balanced_chain_rank_blocks np ev A mono side gap sp
  have total : ∑ j, 2*m j = n := by
    calc
      _ = ∑ j, (B j).card := sum_congr rfl fun j _ => (sz j).1.symm
      _ = (univ.biUnion B).card := (card_biUnion dis).symm
      _ = n := by rw [cov,card_univ,Fintype.card_fin]
  refine balanced_chain_average_fibers u f inj big E
    (fun x => ∑ k, ∑ Z ∈ T, ∏ i, if i ∈ Z then p x k i else 1-p x k i)
    ?nn ((2048:ℝ)^(h+1)) ?main
  case main =>
    intro x
    let H := E.filter (fun y => ∀ i, i ∉ univ.image f → y i = x i)
    let G := H ×ˢ (univ : Finset (Fin (n/32+1)))
    let P (z : ((i : ι) → Fin (u i+1)) × Fin (n/32+1)) := p z.1 z.2
    rw [← sum_product']
    refine balanced_chain_block_mass G B m dis cov (fun j => (sz j).1)
      (fun j => (sz j).2.1) T (fun Z hZ => ok Z (target Z hZ).1 (target Z hZ).2)
      P (fun z hz => bounds _ (mem_filter.mp (mem_product.mp hz).1).1 _) ?_
    rintro ⟨y,k⟩ hy ⟨z,l⟩ hz ne
    obtain ⟨ey,ye⟩ := mem_filter.mp (mem_product.mp hy).1
    obtain ⟨ez,ze⟩ := mem_filter.mp (mem_product.mp hz).1
    have off (i) (hi : i ∉ univ.image f) : y i = z i := (ye i hi).trans (ze i hi).symm
    obtain ⟨bd,err⟩ := clip y ey z ez off
    let w (j : Fin h) := v (f j) (y (f j)) - v (f j) (z (f j))
    let c := (8*(k.val:ℝ)/n - 1/8) - (8*(l.val:ℝ)/n - 1/8)
    have jump (j : Fin h) (jne : w j ≠ 0) : (2:ℝ)*s ≤ n*|w j| := by
      apply grid j
      intro eq
      simp [w,eq] at jne
    have change : (8:ℝ) ≤ n*|c| ∨ ∃ j, w j ≠ 0 := by
      by_cases e : k = l
      · right
        by_contra! same
        apply ne
        refine Prod.ext (funext fun i => ?_) e
        by_cases hi : i ∈ univ.image f
        · obtain ⟨j,_,rfl⟩ := mem_image.mp hi
          by_contra hne
          have g := grid j _ _ hne
          change (2:ℝ)*s ≤ n*|w j| at g
          rw [same j,abs_zero,mul_zero] at g
          have hs : (0:ℝ) < s := by exact_mod_cast sp
          linarith
        exact off i hi
      exact Or.inl (balanced_chain_intercept_step np k l e)
    have simpP (i) : P (y,k) i - P (z,l) i - c = b y i - b z i := by
      dsimp only [P,c]
      rw [formula,formula]
      ring
    have simpW (i) : (∑ j : ι, if i ∈ W j then v j (y j) - v j (z j) else 0) =
        ∑ j, if i ∈ W (f j) then w j else 0 := by
      apply balanced_chain_restrict_sum f inj
      intro j hj
      simp [off j hj]
    refine balanced_chain_block_motion np sp hh B m total (fun j => (sz j).2.2)
      A (fun j => W (f j)) rank near c w jump change (P (y,k)) (P (z,l)) ?_ ?_
    · intro i
      rw [simpP,← simpW]
      exact bd i
    simp_rw [simpP,← simpW]
    exact err
  case nn =>
    intro y hy
    refine sum_nonneg (fun k _ => sum_nonneg (fun Z _ => prod_nonneg (fun i _ => ?_)))
    have := bounds y hy k i
    split <;> linarith
