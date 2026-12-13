import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindActiveCluster
import AFTD.Kb.Tcs.PoissonScaledFactorialConvolution
import AFTD.Kb.Tcs.PriorBlindPoissonLosses

/-!
# prior_blind_poisson_submean_bound

Topic: online_algorithms   Node: 982dee5f1826

Provenance: helper lemma. OP-3532, finite selector direction of prior_blind_exact_poisson_minimax_and_first_plateau_lattice_splitting.

Let b be an upper bound for the finite Poisson losses of positive order t and capacity k. A finite weighted law of positive mass M, allowing zero weights, with the binomial moments through order t minus one of M times Poisson(K) for K at most k, has total weighted acceptance min(1,k/(h+1)) at least M times (1-b).
-/

open Finset
set_option maxHeartbeats 2000000
private theorem pb_convolve {A B : Type} [Fintype A] [Fintype B]
    (w : A → ℝ) (v : B → ℝ) (a : A → ℕ) (b : B → ℕ) (r : ℕ) :
    (∑ u : A × B, (w u.1 * v u.2) * (((a u.1 + b u.2).choose r):ℝ)) =
    ∑ j ∈ range (r+1), (∑ i, w i * ((a i).choose j:ℝ)) *
      (∑ i, v i * ((b i).choose (r-j):ℝ)) := by
  simp only [Fintype.sum_prod_type,Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Nat.cast_sum,Nat.cast_mul,mul_sum]
  simp_rw [show ∀ i, (∑ l, ∑ j ∈ range (r+1), w i * v l * (((a i).choose j:ℝ) * ((b l).choose (r-j):ℝ))) =
    ∑ j ∈ range (r+1), ∑ l, w i * v l * (((a i).choose j:ℝ) * ((b l).choose (r-j):ℝ)) from fun _ => sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  ring

open scoped Classical in
private theorem pb_restrict {I : Type} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (M : ℝ) (f : I → ℝ) :
    let e := (Fintype.equivFin {i // 0 < w i}).symm
    ∑ j, (w (e j).val / M) * f (e j).val = (∑ i, w i * f i) / M := by
  classical
  intro e
  have he : (∑ i : {i // 0 < w i}, w i.val * f i.val) = ∑ i, w i * f i := by
    rw [← sum_subtype (univ.filter (fun i => 0 < w i)) (show ∀ x, x ∈ univ.filter (fun i => 0 < w i) ↔ 0 < w x from fun x => by simp) (fun i => w i * f i)]
    refine sum_subset (filter_subset _ _) fun i _ hi => ?_
    simp at hi
    rw [le_antisymm hi (hw i),zero_mul]
  rw [← he,← e.sum_comp (fun i => w i.val * f i.val),sum_div]
  apply sum_congr rfl
  intro i _
  ring

theorem prior_blind_poisson_submean_bound (t k : ℕ) (ht : 1 ≤ t) (b : ℝ)
    (hb : b ∈ upperBounds (prior_blind_poisson_losses t k))
    {I : Type} [Fintype I] (a : I → ℕ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (M K : ℝ) (hM : 0 < M) (hK : K ≤ k)
    (hm : ∀ r : ℕ, r < t → ∑ i, w i * ((a i).choose r : ℝ) = M * (K^r/r.factorial)) :
    M * (1-b) ≤ ∑ i, w i * min 1 ((k:ℝ)/(a i+1)) := by
  classical
  obtain ⟨d,hd⟩ := exists_nat_ge ((k:ℝ)-K)
  induction d generalizing I K with
  | zero =>
    have eq : K = k := by simp at hd; linarith
    subst K
    let P := {i // 0 < w i}
    let e := (Fintype.equivFin P).symm
    let L (i : I) := max 0 ((a i:ℝ)+1-k)/((a i:ℝ)+1)
    have h : (∑ i, w i * L i) / M ∈ prior_blind_poisson_losses t k := by
      refine ⟨Fintype.card P,fun j => a (e j).val,fun j => w (e j).val / M,
        fun j => div_pos (e j).property hM,?_,(pb_restrict w hw M L).symm⟩
      intro r
      refine (pb_restrict w hw M (fun i => ((a i).choose r.val : ℝ))).trans ?_
      rw [hm r.val r.isLt, mul_div_cancel_left₀ _ hM.ne']
    have cap := (div_le_iff₀ hM).mp (hb h)
    have tot : ∑ i, w i = M := by simpa using hm 0 (by omega)
    have total : (∑ i, w i * L i) + (∑ i, w i * min 1 ((k:ℝ)/(a i+1))) = M := by
      rw [←sum_add_distrib]
      refine Eq.trans (sum_congr rfl fun i _ => ?_) tot
      rw [←mul_add]
      have hp : 0 < (a i:ℝ)+1 := by positivity
      have one : L i + min 1 ((k:ℝ)/(a i+1)) = 1 := by
        unfold L
        rcases le_total ((a i:ℝ)+1) (k:ℝ) with hi|hi
        · rw [max_eq_left (sub_nonpos.mpr hi),zero_div,zero_add,min_eq_left ((le_div_iff₀ hp).mpr (by simpa))]
        · rw [max_eq_right (sub_nonneg.mpr hi),min_eq_right ((div_le_iff₀ hp).mpr (by simpa)),
            ← add_div, sub_add_cancel, div_self hp.ne']
      rw [one,mul_one]
    linarith
  | succ d ih =>
    let x := min 1 ((k:ℝ)-K)
    have hx : x ∈ Set.Icc 0 1 := ⟨le_min zero_le_one (by linarith),min_le_left _ _⟩
    have lo : (k:ℝ)-(x+K) ≤ d := by
      push_cast at hd
      dsimp [x]
      rcases le_total (1:ℝ) (k-K) with h|h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith [Nat.cast_nonneg (α:=ℝ) d]
    have hi : x+K ≤ k := by have h := min_le_right (1:ℝ) ((k:ℝ)-K); dsimp [x]; linarith
    obtain ⟨v,vp,vs,_,vm⟩ := prior_blind_active_cluster t x ht hx
    let q (u : Fin (t+1)) := x*v u + if u=0 then 1-x else 0
    have qp (u) : 0 ≤ q u := by
      apply add_nonneg (mul_nonneg hx.1 (vp _))
      split
      · exact sub_nonneg.mpr hx.2
      · exact le_rfl
    have qs : ∑ u, q u = 1 := by simp [q,sum_add_distrib,← mul_sum,vs]
    have qm (j : ℕ) (hj : j < t) : ∑ u, q u * (u.val.choose j:ℝ) = x^j/j.factorial := by
      by_cases jz : j=0
      · subst j; simpa using qs
      simp only [q,add_mul,sum_add_distrib, mul_assoc, ← mul_sum]
      rw [vm j (by omega) (by omega)]
      simp [ite_mul,Nat.choose_eq_zero_of_lt (show 0 < j by omega)]
    let a' (u : Fin (t+1) × I) := u.1.val + a u.2
    let w' (u : Fin (t+1) × I) := q u.1 * w u.2
    have mm (r : ℕ) (hr : r < t) :
        ∑ i, w' i * ((a' i).choose r : ℝ) = M * ((x+K)^r/r.factorial) := by
      dsimp [w',a']
      rw [pb_convolve q w Fin.val a r, ← poisson_scaled_factorial_convolution, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      simp only [mem_range] at hj
      rw [qm j (by omega),hm (r-j) (by omega)]
      ring
    refine (ih a' w' (fun u => mul_nonneg (qp _) (hw _)) _ hi mm lo).trans ?_
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ u, q u * ∑ i, w i * min 1 ((k:ℝ)/(a i+1)) := by
        refine sum_le_sum fun u _ => ?_
        rw [mul_sum]
        refine sum_le_sum fun i _ => ?_
        dsimp [w',a']
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (min_le_min_left _ (div_le_div_of_nonneg_left
          (by positivity) (by positivity) (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) u.val])))
          (mul_nonneg (qp _) (hw _))
      _ = _ := by rw [← sum_mul,qs,one_mul]
