import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindContentionGuarantee
import AFTD.Kb.Tcs.PriorBlindActiveCluster
import AFTD.Kb.Tcs.PriorBlindPoissonSubmeanBound
import AFTD.Kb.Tcs.PoissonScaledFactorialConvolution
import AFTD.Kb.Tcs.UniformCapacityFractionalMarginalRealization
import AFTD.Kb.Tcs.PriorBlindPoissonLosses

/-!
# prior_blind_poisson_selector_guarantee

Topic: online_algorithms   Node: a61f54ffedde

Provenance: helper lemma. OP-3532, finite selector direction of prior_blind_exact_poisson_minimax_and_first_plateau_lattice_splitting.

For positive order t and natural capacity k, any upper bound b for the finite Poisson losses supplies a single offline selector for each marginal vector guaranteeing 1 minus b for every matching activation law.
-/

open Finset
set_option maxHeartbeats 2000000
noncomputable section
private theorem pb_split {n t : ℕ} (p : Fin n → Fin (t+1) → ℝ)
    (hp : ∀ i, ∑ u, p i u = 1) (i : Fin n)
    (f : Fin (t+1) → ℝ) (g : (Fin n → Fin (t+1)) → ℝ)
    (hg : ∀ w u, g (Function.update w i u) = g w) :
    (∑ w : Fin n → Fin (t+1), (∏ l, p l (w l)) * (f (w i) * g w)) =
      (∑ u, p i u * f u) * ∑ w : Fin n → Fin (t+1), (∏ l, p l (w l)) * g w := by
  let A := (Fin n → Fin (t+1)) × Fin (t+1)
  let sw : A → A := fun z => (Function.update z.1 i z.2,z.1 i)
  have hi : Function.Involutive sw := by
    rintro ⟨w,u⟩
    simp [sw]
  let e : A ≃ A := ⟨sw,sw,hi,hi⟩
  let W (w : Fin n → Fin (t+1)) := ∏ l, p l (w l)
  have id (w : Fin n → Fin (t+1)) (u : Fin (t+1)) :
      W (Function.update w i u) * p i (w i) = W w * p i u := by
    have h : (∏ l ∈ univ.erase i, p l (Function.update w i u l)) =
        ∏ l ∈ univ.erase i, p l (w l) := by
      refine prod_congr rfl fun l hl => ?_
      rw [Function.update_of_ne (mem_erase.mp hl).1]
    dsimp [W]
    rw [← prod_erase_mul _ _ (mem_univ i), h, Function.update_self,
      ← prod_erase_mul univ (fun l => p l (w l)) (mem_univ i)]
    ring
  let G (z : A) := W z.1 * (f (z.1 i) * g z.1) * p i z.2
  calc
    _ = ∑ z : A, G z := by
      rw [Fintype.sum_prod_type]
      simp only [G, ← mul_sum, hp, mul_one,W]
    _ = ∑ z : A, (p i z.2 * f z.2) * (W z.1 * g z.1) := by
      rw [← e.sum_comp G]
      refine sum_congr rfl fun ⟨w,u⟩ _ => ?_
      change W (Function.update w i u) * (f (Function.update w i u i) * g (Function.update w i u)) *
        p i (w i) = p i u * f u * (W w * g w)
      rw [Function.update_self,hg]
      linear_combination f u * g w * id w u
    _ = _ := by rw [Fintype.sum_prod_type,mul_sum]; simp only [sum_mul,W]

private def pb_total {n t : ℕ} (s : Finset (Fin n)) (w : Fin n → Fin (t+1)) :=
  ∑ l ∈ s, (w l).val

private def pb_mom {n t : ℕ} (p : Fin n → Fin (t+1) → ℝ) (s : Finset (Fin n)) (r : ℕ) :=
  ∑ w : Fin n → Fin (t+1), (∏ l, p l (w l)) * ((pb_total s w).choose r:ℝ)

private theorem pb_slice {n t : ℕ} (p : Fin n → Fin (t+1) → ℝ)
    (hp : ∀ i, ∑ u, p i u = 1) (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s)
    (f : Fin (t+1) → ℝ) (a : Fin (t+1) → ℕ) (r : ℕ) :
    (∑ w : Fin n → Fin (t+1), (∏ l, p l (w l)) *
      (f (w i) * ((a (w i) + pb_total s w).choose r : ℝ))) =
      ∑ j ∈ range (r+1), (∑ u, p i u * (f u * ((a u).choose j : ℝ))) *
        pb_mom p s (r-j) := by
  simp only [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Nat.cast_sum,Nat.cast_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [← mul_assoc]
  have h := pb_split p hp i (fun u => f u * ((a u).choose j:ℝ))
    (fun w => ((pb_total s w).choose (r-j):ℝ)) (by
      intro w u
      have eq : pb_total s (Function.update w i u) = pb_total s w := by
        refine sum_congr rfl fun l hl => ?_
        rw [Function.update_of_ne (show l ≠ i from fun e => hi (e ▸ hl))]
      simp only [eq])
  simpa only [pb_mom,← mul_assoc] using h

private def pb_row {n t : ℕ} (p : Fin n → Fin (t+1) → ℝ) (R : Finset (Fin n))
    (i : Fin n) (u : Fin (t+1)) : ℝ :=
  if i ∈ R then p i u else if u=0 then 1 else 0

private theorem pb_norm {n t : ℕ} (p : Fin n → Fin (t+1) → ℝ)
    (hp : ∀ i, ∑ u, p i u = 1) (R : Finset (Fin n)) (i : Fin n) :
    ∑ u, pb_row p R i u = 1 := by
  by_cases h : i ∈ R <;> simp [pb_row,h,hp]

private theorem pb_prob {n t : ℕ} (p : Fin n → Fin (t+1) → ℝ)
    (hp : ∀ i, ∑ u, p i u = 1) (R : Finset (Fin n)) :
    ∑ w : Fin n → Fin (t+1), (∏ l, pb_row p R l (w l)) = 1 := by
  rw [← Fintype.prod_sum (pb_row p R)]
  simp [pb_norm p hp]
private theorem pb_joint {n t : ℕ} (p : Fin n → Fin (t+1) → ℝ)
    (hp : ∀ i, ∑ u, p i u = 1) (x : Fin n → ℝ)
    (hm : ∀ i (j : ℕ), 0 < j → j ≤ t →
        x i * (∑ a, p i a * (a.val.choose j:ℝ)) = x i^j / j.factorial)
    (μ : Finset (Fin n) → ℝ)
    (hμ : ∀ J : Finset (Fin n), J.card ≤ max 1 t →
        (∑ R ∈ univ.filter (fun R => J ⊆ R), μ R) = ∏ j ∈ J, x j)
    (s J : Finset (Fin n)) (r : ℕ) (hd : Disjoint s J) (hr : r + J.card ≤ t) :
    ∑ R ∈ univ.filter (fun R => J ⊆ R), μ R * pb_mom (pb_row p R) s r =
      (∏ l ∈ J, x l) * ((∑ i ∈ s, x i)^r / r.factorial) := by
  induction s using Finset.induction_on generalizing J r with
  | empty =>
    cases r with
    | zero =>
      simpa [pb_mom,pb_total,pb_prob p hp] using hμ J (by omega)
    | succ r => simp [pb_mom,pb_total]
  | @insert i s hi ih =>
    have hd' := disjoint_insert_left.mp hd
    have dj : Disjoint s (insert i J) := disjoint_insert_right.mpr ⟨hi,hd'.2⟩
    have splitR (R : Finset (Fin n)) :
        pb_mom (pb_row p R) (insert i s) r =
          ∑ j ∈ range (r+1), (∑ u, pb_row p R i u * (u.val.choose j:ℝ)) *
            pb_mom (pb_row p R) s (r-j) := by
      simpa only [pb_mom,pb_total,sum_insert hi,one_mul] using
        pb_slice (pb_row p R) (pb_norm p hp R) s i hi (fun _ => 1) Fin.val r
    simp_rw [splitR, mul_sum]
    rw [sum_comm, sum_insert hi, ← poisson_scaled_factorial_convolution, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have jle : j ≤ r := by simpa using hj
    by_cases jz : j=0
    · subst j
      simpa only [Nat.choose_zero_right,Nat.cast_one,mul_one,pb_norm p hp,one_mul,
        Nat.sub_zero,pow_zero,Nat.factorial_zero,div_one] using ih J r hd'.2 hr
    have ij : i ∉ J := hd'.1
    have h := ih (insert i J) (r-j) dj (by rw [card_insert_of_notMem ij]; omega)
    rw [prod_insert ij] at h
    let A := ∑ u, p i u * (u.val.choose j:ℝ)
    have row (R) : (∑ u, pb_row p R i u * (u.val.choose j:ℝ)) =
        if i ∈ R then A else 0 := by
      by_cases H : i ∈ R
      · simp [pb_row,H,A]
      · simp [pb_row,H,ite_mul,Nat.choose_eq_zero_of_lt (show 0 < j by omega)]
    calc
      _ = A * (∑ R ∈ univ.filter (fun R => insert i J ⊆ R),
            μ R * pb_mom (pb_row p R) s (r-j)) := by
        rw [sum_filter, sum_filter, mul_sum]
        refine sum_congr rfl fun R _ => ?_
        simp only [row,insert_subset_iff]
        by_cases H : i ∈ R <;> by_cases K : J ⊆ R <;> simp [H,K] <;> ring
      _ = _ := by
        rw [h,← hm i j (by omega) (by omega)]
        dsimp [A]
        ring
private theorem pb_marked {n t : ℕ} (p : Fin n → Fin (t+1) → ℝ)
    (hp : ∀ i, ∑ u, p i u = 1) (x : Fin n → ℝ)
    (hm : ∀ i (j : ℕ), 0 < j → j ≤ t →
        x i * (∑ a, p i a * (a.val.choose j:ℝ)) = x i^j / j.factorial)
    (μ : Finset (Fin n) → ℝ)
    (hμ : ∀ J : Finset (Fin n), J.card ≤ max 1 t →
        (∑ R ∈ univ.filter (fun R => J ⊆ R), μ R) = ∏ j ∈ J, x j)
    (i : Fin n) (r : ℕ) (hr : r < t) :
    ∑ R, μ R * ∑ w : Fin n → Fin (t+1), (∏ l, pb_row p R l (w l)) *
        ((w i).val * (((pb_total univ w - 1).choose r):ℝ)) =
      x i * ((∑ j, x j)^r / r.factorial) := by
  let s := (univ : Finset (Fin n)).erase i
  let B (u : Fin (t+1)) (j : ℕ) : ℝ := (u:ℕ) * (((u.val-1).choose j):ℝ)
  have bs (u : Fin (t+1)) (j : ℕ) : B u j = ((u.val.choose (j+1)):ℝ) * ((j:ℝ)+1) := by
    dsimp [B]
    cases hu : u.val with
    | zero => simp
    | succ l =>
      rw [Nat.succ_sub_one]
      exact_mod_cast Nat.add_one_mul_choose_eq l j
  have bm (j : ℕ) (hj : j ≤ r) : x i * (∑ u, p i u * B u j) =
      x i * (x i ^ j / j.factorial) := by
    simp_rw [bs, ← mul_assoc, ← sum_mul]
    rw [← mul_assoc, hm i (j+1) (by omega) (by omega), Nat.factorial_succ,pow_succ]
    push_cast
    field_simp
  have splitR (R : Finset (Fin n)) :
      (∑ w : Fin n → Fin (t+1), (∏ l, pb_row p R l (w l)) *
        ((w i).val * (((pb_total univ w - 1).choose r):ℝ))) =
        ∑ j ∈ range (r+1), (∑ u, pb_row p R i u * B u j) *
          pb_mom (pb_row p R) s (r-j) := by
    unfold B
    rw [← pb_slice (pb_row p R) (pb_norm p hp R) s i (by simp [s])
      (fun u => (u.val:ℝ)) (fun u => u.val-1) r]
    refine sum_congr rfl fun w _ => ?_
    by_cases h : (w i).val = 0
    · simp [h]
    have eq : pb_total univ w - 1 = (w i).val - 1 + pb_total s w := by
      have e : pb_total s w + (w i).val = pb_total univ w :=
        sum_erase_add _ (fun l => (w l).val) (mem_univ i)
      omega
    rw [eq]
  have eq : (∑ j, x j) = x i + ∑ j ∈ s, x j := by
    rw [add_comm]; exact (sum_erase_add _ x (mem_univ i)).symm
  simp_rw [splitR, mul_sum]
  rw [sum_comm,eq,← poisson_scaled_factorial_convolution,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have jle : j ≤ r := by simpa using hj
  have h := pb_joint p hp x hm μ hμ s {i} (r-j) (by simp [s]) (by rw [card_singleton]; omega)
  rw [prod_singleton] at h
  calc
    _ = (∑ u, p i u * B u j) * (∑ R ∈ univ.filter (fun R : Finset (Fin n) => ({i}:Finset _) ⊆ R),
        μ R * pb_mom (pb_row p R) s (r-j)) := by
      rw [sum_filter, mul_sum]
      refine sum_congr rfl fun R _ => ?_
      by_cases hi : i ∈ R
      · simp only [singleton_subset_iff, hi, if_true, show pb_row p R i = p i by ext; simp [pb_row,hi]]
        ring
      · simp [pb_row,hi,ite_mul,B]
    _ = _ := by
      rw [h, ← mul_assoc, mul_comm _ (x i),bm j jle]
      ring

end

theorem prior_blind_poisson_selector_guarantee (t k : ℕ) (ht : 1 ≤ t) (b : ℝ)
    (hb : b ∈ upperBounds (prior_blind_poisson_losses t k)) :
    prior_blind_contention_guarantee t k (1-b) := by
  classical
  intro n _ x hx hs
  choose p pn hp mean hm using fun i => prior_blind_active_cluster t (x i) ht (hx i)
  let Ω := Fin n → Fin (t+1)
  let P (R : Finset (Fin n)) (w : Ω) := ∏ l, pb_row p R l (w l)
  let H (w : Ω) := pb_total univ w
  let f (w : Ω) := min 1 ((k:ℝ)/(H w:ℝ))
  let z (R : Finset (Fin n)) (i : Fin n) := ∑ w : Ω, P R w * ((w i).val * f w)
  have pp (R w) : 0 ≤ P R w := by
    refine prod_nonneg fun l _ => ?_
    unfold pb_row
    split
    · apply pn
    · split <;> norm_num
  have fi (w) : f w ∈ Set.Icc 0 1 :=
    ⟨le_min zero_le_one (by positivity),min_le_left _ _⟩
  have ub (R i) : z R i ≤ if i ∈ R then 1 else 0 := by
    have avg : (∑ w : Ω, P R w * ((w i).val:ℝ)) = if i ∈ R then 1 else 0 := by
      have h := pb_split (pb_row p R) (pb_norm p hp R) i (fun u => (u.val:ℝ))
        (fun _ => 1) (by simp)
      simp only [mul_one,pb_prob p hp] at h
      refine h.trans ?_
      by_cases hi : i ∈ R <;> simp [pb_row,hi,mean,ite_mul]
    refine le_trans ?_ avg.le
    exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (by positivity) (fi w).2) (pp R w)
  have zp (R i) : 0 ≤ z R i := sum_nonneg fun w _ =>
    mul_nonneg (pp R w) (mul_nonneg (by positivity) (fi w).1)
  have cap (R) : ∑ i, z R i ≤ k := by
    dsimp only [z]
    rw [sum_comm]
    calc
      _ ≤ ∑ w : Ω, P R w * (k:ℝ) := by
        refine sum_le_sum fun w _ => ?_
        rw [← mul_sum,← sum_mul]
        refine mul_le_mul_of_nonneg_left ?_ (pp R w)
        have eq : (∑ i, ((w i).val:ℝ)) = (H w:ℝ) := by simp [H,pb_total]
        rw [eq]
        by_cases hz : H w = 0
        · simp [hz]
        have ph : 0 < (H w:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
        exact le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) ph.le)
          (by rw [mul_div_cancel₀ _ ph.ne'])
      _ = _ := by rw [← sum_mul, show ∑ w, P R w = 1 from pb_prob p hp R, one_mul]
  choose σ sn ss valid marg using fun R => uniform_capacity_fractional_marginal_realization
    (k:=k) R (z R) (fun i => ⟨zp R i,(ub R i).trans (by split <;> norm_num)⟩)
    (cap R) (fun i hi => le_antisymm ((ub R i).trans (by simp [hi])) (zp R i))
  refine ⟨σ,sn,ss,valid,?_⟩
  intro μ hμ _ ind i hi
  let a (u : Finset (Fin n) × Ω) := H u.2 - 1
  let W (u : Finset (Fin n) × Ω) := μ u.1 * (P u.1 u.2 * (u.2 i).val)
  have wp (u) : 0 ≤ W u := mul_nonneg (hμ _) (mul_nonneg (pp _ _) (by positivity))
  have mom (r : ℕ) (hr : r < t) :
      ∑ u, W u * ((a u).choose r:ℝ) = x i * ((∑ j, x j)^r / r.factorial) := by
    rw [Fintype.sum_prod_type]
    simp only [W,a,mul_assoc,← mul_sum]
    exact pb_marked p hp x hm μ ind i r hr
  have low := prior_blind_poisson_submean_bound t k ht b hb a W wp (x i) _ hi hs mom
  rw [mul_comm]
  refine low.trans ?_
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun R _ => le_of_eq ?_
  rw [marg R i]
  dsimp only [z]
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  dsimp only [W,a,f]
  by_cases hz : (w i).val = 0
  · simp [hz]
  have pos : 1 ≤ H w := (show 1 ≤ (w i).val from Nat.pos_of_ne_zero hz).trans
    (single_le_sum (f:=fun l => (w l).val) (fun _ _ => Nat.zero_le _) (mem_univ i))
  rw [Nat.cast_sub pos, Nat.cast_one, sub_add_cancel]
  ring
