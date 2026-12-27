import AFTD.Prelude
import AFTD.Kb.Tcs.PrefixTwoSparseIffEqualTransfers
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# prefix_two_sparse_from_mass_tests

Topic: combinatorics   Node: a7f8a848e493

Provenance: helper lemma. OP-4561, IN-3025. Helper for prefix_beck_fiala_sparsity_two, extending the nested guard reduction to arbitrary hub and leaf radii. Compare arXiv:2202.02217, Definition 19 and Theorem 20. Based on the earlier campaign scratch draft Mass3025.lean.

Let C be nonnegative, B ≤ C and L real. Suppose every finite star word with equal transfer sizes in [0,1/2] admits signed positions bounded in absolute value by B at the hub and L on the leaves, with free initial positions. Suppose for arbitrarily large numbers K of leaves there is such a word for which every trajectory in these bounds has the absolute value of the sum of the starting positions at most C. Then the normalized sparsity-two prefix discrepancy has a universal constant bound.
-/

open Finset
set_option maxHeartbeats 1400000

private def bfmTest (B L C : ℝ) (K m : ℕ) (e : ℕ → ℕ) (w : ℕ → ℝ) (k : ℕ) :=
  ∀ (x : ℕ → ℝ) (y : ℕ → ℕ → ℝ),
    (∀ t < m, |x (t+1)-x t| = w t) →
    (∀ t < m, ∀ i < K, y i (t+1)-y i t = if e t = i then x t - x (t+1) else 0) →
    (∀ t ≤ m, |x t| ≤ B) → (∀ i < K, ∀ t ≤ m, |y i t| ≤ L) →
    |x 0 + ∑ i ∈ range k, y i 0| ≤ C

private lemma bfmChain (B L C : ℝ) (hB : B ≤ C)
    (g : ∀ N : ℕ, ∃ (K m : ℕ) (e : ℕ → ℕ) (w : ℕ → ℝ), N < K ∧
      (∀ t < m, e t < K ∧ 0 ≤ w t ∧ w t ≤ 1/2) ∧ bfmTest B L C K m e w K)
    (k : ℕ) :
    ∃ (K m : ℕ) (p f e : ℕ → ℕ) (w : ℕ → ℝ),
      (∀ t < m, e t < K ∧ 0 ≤ w t ∧ w t ≤ 1/2) ∧
      (∀ i < k, p i < K) ∧ (∀ j ≤ k, f j ≤ K) ∧
      (∀ i < k, ∀ j ≤ k, p i < f j ↔ j ≤ i) ∧
      ∀ j ≤ k, bfmTest B L C K m e w (f j) := by
  induction k with
  | zero =>
    refine ⟨0,0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,
      by simp,by simp,by simp,by simp,?_⟩
    intro j _ x y _ _ hx _
    simpa using (hx 0 le_rfl).trans hB
  | succ k ih =>
    obtain ⟨D,r,p,f,a,b,hab,hp,hf,hpf,htest⟩ := ih
    obtain ⟨K,m,e,w,hD,hew,hh⟩ := g D
    let E (t : ℕ) := if t < r then a t else e (t-r)
    let W (t : ℕ) := if t < r then b t else w (t-r)
    let P (i : ℕ) := if i = 0 then D else p (i-1)
    let F (j : ℕ) := if j = 0 then K else f (j-1)
    have hP (i : ℕ) (hi : i < k+1) : P i < K := by
      unfold P; split
      · exact hD
      · exact (hp _ (by omega)).trans hD
    refine ⟨K,r+m,P,F,E,W,?_,hP,?_,?_,?_⟩
    · intro t ht
      unfold E W
      split
      · rename_i h
        exact ⟨(hab t h).1.trans hD,(hab t h).2⟩
      · exact hew _ (by omega)
    · intro j hj
      unfold F; split
      · exact le_rfl
      · exact (hf _ (by omega)).trans hD.le
    · intro i hi j hj
      by_cases h : j = 0
      · simp [F,h,hP i hi]
      have h1 := hf (j-1) (by omega)
      simp only [F,if_neg h,P]
      split
      · omega
      · rw [hpf (i-1) (by omega) (j-1) (by omega)]; omega
    · intro j hj x y hx hy hx' hy'
      have xa (t : ℕ) (ht : t < r) (i : ℕ) (hi : i < K) :
          y i (t+1) - y i t = if a t = i then x t - x (t+1) else 0 := by
        simpa [E,ht] using hy t (by omega) i hi
      by_cases h : j = 0
      · have ht : |x r + ∑ i ∈ range K, y i r| ≤ C := by
          have hw := hh (fun t => x (r+t)) (fun i t => y i (r+t))
            (fun t ht => by
              rw [← Nat.add_assoc,hx _ (by omega)]
              simp [W,show ¬ r+t < r by omega])
            (fun t ht i hi => by
              rw [← Nat.add_assoc]
              simpa [E,show ¬ r+t < r by omega] using hy (r+t) (by omega) i hi)
            (fun t ht => hx' _ (by omega)) (fun i hi t ht => hy' i hi _ (by omega))
          simpa using hw
        have same (t : ℕ) (htr : t ≤ r) :
            x t + ∑ i ∈ range K, y i t = x 0 + ∑ i ∈ range K, y i 0 := by
          induction t with
          | zero => rfl
          | succ t hprev =>
            have heq : (∑ i ∈ range K, (y i (t+1)-y i t)) = x t - x (t+1) := by
              have hm := (hab t htr).1.trans hD
              rw [sum_eq_single_of_mem (a t) (mem_range.mpr hm)]
              · rw [xa t htr _ hm,if_pos rfl]
              · intro i hi hn; rw [xa t htr _ (mem_range.mp hi),if_neg hn.symm]
            rw [sum_sub_distrib] at heq
            linarith only [heq,hprev (by omega)]
        rw [same r le_rfl] at ht
        simpa [F,h] using ht
      · rw [show F j = f (j-1) from if_neg h]
        exact htest (j-1) (by omega) x y
          (fun t ht => by simpa [W,ht] using hx t (by omega))
          (fun t ht i hi => xa t ht i (by omega))
          (fun t ht => hx' t (by omega)) (fun i hi t ht => hy' i (by omega) t (by omega))
private lemma bfmTwoCuts (B L C : ℝ) (_hc : 0 ≤ C) (hB : B ≤ C)
    (h : ∀ (K n : ℕ) (e : ℕ → ℕ) (w : ℕ → ℝ),
      (∀ t < n, e t < K ∧ 0 ≤ w t ∧ w t ≤ 1/2) →
      ∃ (s x : ℕ → ℝ) (y : ℕ → ℕ → ℝ),
        (∀ t < n, (s t = 1 ∨ s t = -1) ∧ x (t+1) - x t = s t * w t ∧
          ∀ i < K, y i (t+1) - y i t = if e t = i then x t - x (t+1) else 0) ∧
        (∀ t ≤ n, |x t| ≤ B) ∧ (∀ i < K, ∀ t ≤ n, |y i t| ≤ L))
    (g : ∀ N : ℕ, ∃ (K m : ℕ) (e : ℕ → ℕ) (w : ℕ → ℝ), N < K ∧
      (∀ t < m, e t < K ∧ 0 ≤ w t ∧ w t ≤ 1/2) ∧ bfmTest B L C K m e w K) :
    ∀ (n k : ℕ) (e : ℕ → ℕ) (w : ℕ → ℝ),
      (∀ t < n, e t < k ∧ 0 ≤ w t ∧ w t ≤ 1/2) →
      (∀ i < n, ∀ j < n, e i = e j → i = j) →
      ∃ s : ℕ → ℝ, (∀ t < n, s t = 1 ∨ s t = -1) ∧
        (∀ p ≤ n, |∑ t ∈ Finset.range p, s t * w t| ≤ 2*C) ∧
        ∀ j ≤ k, |∑ t ∈ Finset.range n, if e t < j then s t * w t else 0| ≤ 2*C := by
  intro n k e w he hei
  obtain ⟨K,m,p,F,f,v,hv,hp,hF,hpf,hf⟩ := bfmChain B L C hB g k
  let N := m+n+m
  let E := fun t : ℕ => if t < m then f (m-(t+1)) else
    if t < m+n then p (e (t-m)) else f (t-(m+n))
  let W := fun t : ℕ => if t < m then v (m-(t+1)) else
    if t < m+n then w (t-m) else v (t-(m+n))
  have hEW (t : ℕ) (ht : t < N) : E t < K ∧ 0 ≤ W t ∧ W t ≤ 1/2 := by
    unfold N at ht
    unfold E W
    split_ifs
    · exact hv _ (by omega)
    · obtain ⟨ha,hb⟩ := he (t-m) (by omega)
      exact ⟨hp _ ha,hb⟩
    · exact hv _ (by omega)
  obtain ⟨s,x,y,hstep,hx,hy⟩ := h K N E W hEW
  have hw (t : ℕ) (ht : t < N) : |x (t+1) - x t| = W t := by
    rw [(hstep t ht).2.1,abs_mul,abs_of_nonneg (hEW t ht).2.1]
    rcases (hstep t ht).1 with hs|hs <;> simp [hs]
  unfold N at *
  let Z := fun (j p : ℕ) => x p + ∑ i ∈ Finset.range (F j), y i p
  have hL (j : ℕ) (hj : j ≤ k) : |Z j m| ≤ C := by
    have hh := hf j hj (fun t => x (m-t)) (fun i t => y i (m-t))
      (by
        intro t ht
        have ha := hw (m-(t+1)) (by omega)
        rw [show m-(t+1)+1 = m-t by omega] at ha
        rw [abs_sub_comm,ha]
        simp [W, show m-(t+1) < m by omega,show m-(m-(t+1)+1) = t by omega])
      (by
        intro t ht i hi
        have ha := (hstep (m-(t+1)) (by omega)).2.2 i hi
        rw [show m-(t+1)+1 = m-t by omega] at ha
        simp only [E,if_pos (show m-(t+1) < m by omega),show m-(m-(t+1)+1) = t by omega] at ha
        split_ifs at ha ⊢ <;> linarith)
      (fun t ht => hx _ (by omega)) (fun i hi t ht => hy i hi _ (by omega))
    simp only [Nat.sub_zero] at hh
    exact hh
  have hR (j : ℕ) (hj : j ≤ k) : |Z j (m+n)| ≤ C := by
    have hh := hf j hj (fun t => x (m+n+t)) (fun i t => y i (m+n+t))
      (by
        intro t ht
        rw [← Nat.add_assoc,hw _ (by omega)]
        simp [W,show ¬m+n+t < m by omega,show ¬m+n+t < m+n by omega])
      (by
        intro t ht i hi
        have ha := (hstep (m+n+t) (by omega)).2.2 i hi
        rw [← Nat.add_assoc]
        simpa [E,show ¬m+n+t < m by omega,show ¬m+n+t < m+n by omega] using ha)
      (fun t ht => hx _ (by omega)) (fun i hi t ht => hy i hi _ (by omega))
    simp only [Nat.add_zero] at hh
    exact hh
  have hmid (t : ℕ) (ht : t < n) :
      E (m+t) = p (e t) ∧ W (m+t) = w t := by
    simp [E,W,show ¬m+t < m by omega,show m+t < m+n by omega]
  have hdx (t : ℕ) (ht : t < n) : x (m+t+1) - x (m+t) = s (m+t) * w t := by
    rw [(hstep (m+t) (by omega)).2.1,(hmid t ht).2]
  have hdz (t : ℕ) (ht : t < n) (j : ℕ) (hj : j ≤ k) :
      Z j (m+t+1) - Z j (m+t) = if e t < j then s (m+t) * w t else 0 := by
    have he' := (he t ht).1
    have hh : (∑ i ∈ range (F j), (y i (m+t+1) - y i (m+t))) =
        if j ≤ e t then x (m+t) - x (m+t+1) else 0 := by
      calc
        _ = ∑ i ∈ range (F j), if p (e t) = i then x (m+t) - x (m+t+1) else 0 := by
          refine sum_congr rfl fun i hi => ?_
          have hi' := (mem_range.mp hi).trans_le (hF j hj)
          rw [(hstep (m+t) (by omega)).2.2 i hi',(hmid t ht).1]
        _ = _ := by simp only [sum_ite_eq,mem_range,hpf (e t) he' j hj]
    rw [sum_sub_distrib] at hh
    unfold Z
    split_ifs at hh ⊢ <;> first | omega | linarith [hdx t ht]
  refine ⟨fun t => s (m+t),fun t ht => (hstep _ (by omega)).1,?_,?_⟩
  · intro p hp
    have heq : (∑ t ∈ Finset.range p, s (m+t) * w t) = x (m+p) - x m := by
      induction p with
      | zero => simp
      | succ p ih =>
        rw [Finset.sum_range_succ, ih (by omega), ← Nat.add_assoc]
        linarith [hdx p hp]
    rw [heq]
    exact (abs_sub _ _).trans ((add_le_add (hx _ (by omega)) (hx _ (by omega))).trans (by linarith))
  intro j hj
  have heq (p : ℕ) (hp : p ≤ n) :
      (∑ t ∈ Finset.range p, if e t < j then s (m+t) * w t else 0) = Z j (m+p) - Z j m := by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [Finset.sum_range_succ,ih (by omega),← Nat.add_assoc]
      linarith [hdz p hp j hj]
  rw [heq n le_rfl]
  exact (abs_sub _ _).trans ((add_le_add (hR j hj) (hL j hj)).trans (by linarith))



private theorem bfmTwoOrderedSums (C : ℝ)
    (h : ∀ (n k : ℕ) (e : ℕ → ℕ) (w : ℕ → ℝ),
      (∀ t < n, e t < k ∧ 0 ≤ w t ∧ w t ≤ 1/2) →
      (∀ i < n, ∀ j < n, e i = e j → i = j) →
      ∃ s : ℕ → ℝ, (∀ t < n, s t = 1 ∨ s t = -1) ∧
        (∀ p ≤ n, |∑ t ∈ Finset.range p, s t * w t| ≤ 2*C) ∧
        ∀ j ≤ k, |∑ t ∈ Finset.range n, if e t < j then s t * w t else 0| ≤ 2*C) :
    ∀ (n : ℕ) (a b : Fin n → ℕ) (w : Fin n → ℝ),
      (∀ t, 0 ≤ w t ∧ w t ≤ 1) →
      ∃ s : Fin n → ℝ, (∀ t, s t = 1 ∨ s t = -1) ∧
        ∀ j : ℕ, |∑ t : Fin n, if a t < j then s t * w t else 0| ≤ 4*C ∧
          |∑ t : Fin n, if b t < j then s t * w t else 0| ≤ 4*C := by
  classical
  intro n a b w hw
  let π := Tuple.sort a
  let code (i : Fin n) := b i * (n+1) + i.val
  have cuts (i : Fin n) (j : ℕ) : code i < j * (n+1) ↔ b i < j := by
    unfold code
    constructor
    · intro lt
      by_contra! ge
      have := Nat.mul_le_mul_right (n+1) ge
      omega
    · intro lt
      have cmp := Nat.mul_le_mul_right (n+1) (show b i + 1 ≤ j from lt)
      rw [Nat.succ_mul] at cmp
      omega
  have inject : Function.Injective code := by
    intro i j eq
    have bi : b i = b j := by
      by_contra ne
      rcases lt_or_gt_of_ne ne with lt | gt
      · have cmp := (cuts i (b j)).mpr lt
        rw [eq] at cmp
        exact (lt_irrefl _) ((cuts j (b j)).mp cmp)
      · have cmp := (cuts j (b i)).mpr gt
        rw [← eq] at cmp
        exact (lt_irrefl _) ((cuts i (b i)).mp cmp)
    unfold code at eq
    rw [bi] at eq
    exact Fin.ext (Nat.add_left_cancel eq)
  let k := Finset.univ.sup code + 1
  have bk (i : Fin n) : code i < k :=
    Nat.lt_succ_of_le (Finset.le_sup (f := code) (Finset.mem_univ i))
  let e : ℕ → ℕ := fun i => if hi : i < n then code (π ⟨i,hi⟩) else 0
  let v : ℕ → ℝ := fun i => if hi : i < n then w (π ⟨i,hi⟩) / 2 else 0
  have he (i : Fin n) : e i.val = code (π i) := by simp [e]
  have hv (i : Fin n) : v i.val = w (π i) / 2 := by simp [v]
  have valid (i : ℕ) (hi : i < n) : e i < k ∧ 0 ≤ v i ∧ v i ≤ 1/2 := by
    dsimp only [e,v]
    rw [dif_pos hi, dif_pos hi]
    obtain ⟨hl,hu⟩ := hw (π ⟨i,hi⟩)
    exact ⟨bk _, by linarith, by linarith⟩
  have distinct (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) (eq : e i = e j) : i = j := by
    have ec : code (π ⟨i,hi⟩) = code (π ⟨j,hj⟩) :=
      (he ⟨i,hi⟩).symm.trans (eq.trans (he ⟨j,hj⟩))
    exact congrArg Fin.val (π.injective (inject ec))
  obtain ⟨r,hr,time,labels⟩ := h n k e v valid distinct
  let s : Fin n → ℝ := fun t => r (π.symm t).val
  -- Transfer either sorted sum back through the same permutation and scaling.
  have transfer (x : Fin n → ℕ) (j : ℕ) (g : ℕ → ℕ) (m : ℕ)
      (cut : ∀ i : Fin n, x (π i) < j ↔ g i.val < m)
      (bound : |∑ t ∈ Finset.range n, if g t < m then r t * v t else 0| ≤ 2*C) :
      |∑ t : Fin n, if x t < j then s t * w t else 0| ≤ 4*C := by
    have eq : (∑ t : Fin n, if x t < j then s t * w t else 0) =
        2 * ∑ t ∈ Finset.range n, if g t < m then r t * v t else 0 := by
      rw [← Equiv.sum_comp π (fun t => if x t < j then s t * w t else 0),
        ← Fin.sum_univ_eq_sum_range (fun t => if g t < m then r t * v t else 0) n,
        Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      simp only [s, Equiv.symm_apply_apply, hv, cut]
      split <;> ring
    rw [eq, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [bound]
  refine ⟨s,fun i => hr _ (π.symm i).isLt,?_⟩
  intro j
  constructor
  · let p := (Finset.univ.filter (fun i : Fin n => a (π i) < j)).card
    have hp : p ≤ n := by
      exact (Finset.card_filter_le _ _).trans (by simp)
    apply transfer a j id p
    · intro i
      exact (Tuple.lt_card_lt_iff_apply_lt_of_monotone
        (j := i) (a := j) (Tuple.monotone_sort a)).symm
    · have eq : (Finset.range n).filter (fun t => id t < p) = Finset.range p := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, id_eq]
        omega
      rw [← Finset.sum_filter, eq]
      exact time p hp
  · refine transfer b j e (min (j*(n+1)) k) ?_ (labels _ (min_le_right _ _))
    intro i
    rw [he, lt_min_iff, cuts]
    exact ⟨fun hlt => ⟨hlt,bk _⟩, fun hlt => hlt.1⟩



open Finset

set_option maxHeartbeats 1200000

namespace PrefixMassOrder

private lemma endpoints {d : ℕ} (v : Fin d → ℝ)
    (hb : ∀ i, |v i| ≤ 1) (hp : ∀ i j, i ≠ j → v i * v j ≤ 0)
    (hs : ∑ i, v i = 0) :
    ∃ p q : ℕ, ∃ c : ℝ, (0 ≤ c ∧ c ≤ 1) ∧
      ∀ i : Fin d, v i = (if p = i.val then c else 0) -
        (if q = i.val then c else 0) := by
  by_cases hex : ∃ i, 0 < v i
  · obtain ⟨p, hpos⟩ := hex
    have hneg : ∃ i, v i < 0 := by
      by_contra! hn
      exact hpos.ne' ((sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp hs p (mem_univ p))
    obtain ⟨q, hneg⟩ := hneg
    have hpq : p ≠ q := by
      intro e
      rw [e] at hpos
      exact (not_lt_of_ge hpos.le) hneg
    have hrep (i : Fin d) :
        v i = (if p = i then v p else 0) + (if q = i then v q else 0) := by
      by_cases hpi : p = i
      · subst i
        simp [hpq.symm]
      by_cases hqi : q = i
      · subst i
        simp [hpq]
      rw [if_neg hpi, if_neg hqi, zero_add]
      rcases lt_trichotomy (v i) 0 with h | h | h
      · exact ((not_lt_of_ge (hp q i hqi)) (mul_pos_of_neg_of_neg hneg h)).elim
      · exact h
      · exact ((not_lt_of_ge (hp p i hpi)) (mul_pos hpos h)).elim
    have hsum : (∑ i, v i) = v p + v q := by
      calc
        _ = ∑ i : Fin d, ((if p = i then v p else 0) + (if q = i then v q else 0)) :=
          sum_congr rfl (fun i _ => hrep i)
        _ = _ := by simp [sum_add_distrib]
    have hq : v q = -v p := by linarith
    refine ⟨p.val, q.val, v p, ⟨hpos.le, (le_abs_self _).trans (hb p)⟩, ?_⟩
    intro i
    rw [hrep i, hq]
    simp only [Fin.val_inj]
    split_ifs <;> ring
  · push Not at hex
    refine ⟨0, 0, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    intro i
    rw [sub_self]
    exact (sum_eq_zero_iff_of_nonpos (fun j _ => hex j)).mp hs i (mem_univ i)

/-- In the order by endpoint followed by time, a time interval at one
endpoint is the difference of two initial segments. -/
private lemma block_interval (C : ℝ) {n : ℕ} (p : Fin n → ℕ) (x : Fin n → ℝ)
    (hb : ∀ j : ℕ, |∑ t : Fin n, if p t * (n+1) + t.val < j then x t else 0| ≤ 4*C)
    (l r i : ℕ) :
    |∑ t ∈ univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r),
      if p t = i then x t else 0| ≤ 8*C := by
  let F (j : ℕ) := ∑ t : Fin n, if p t * (n+1) + t.val < j then x t else 0
  let A := i * (n+1) + min r n
  let B := i * (n+1) + min (min l r) n
  have he : (∑ t ∈ univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r),
      if p t = i then x t else 0) = F A - F B := by
    unfold F A B
    rw [sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro t _
    have ht := t.isLt
    rcases lt_trichotomy (p t) i with h | h | h
    · have he : (p t + 1) * (n+1) ≤ i * (n+1) := Nat.mul_le_mul_right _ h
      rw [Nat.succ_mul] at he
      rw [if_neg h.ne, if_pos (by omega : p t * (n+1) + t.val < i * (n+1) + min r n),
        if_pos (by omega : p t * (n+1) + t.val < i * (n+1) + min (min l r) n)]
      simp
    · rw [h]
      split_ifs <;> first | omega | ring
    · have he : (i+1) * (n+1) ≤ p t * (n+1) := Nat.mul_le_mul_right _ h
      rw [Nat.succ_mul] at he
      rw [if_neg h.ne', if_neg (by omega : ¬p t * (n+1) + t.val < i * (n+1) + min r n),
        if_neg (by omega : ¬p t * (n+1) + t.val < i * (n+1) + min (min l r) n)]
      simp
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add (hb A) (hb B)).trans (by linarith))

end PrefixMassOrder

private theorem bfmFromOrderedSums (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ (n : ℕ) (a b : Fin n → ℕ) (w : Fin n → ℝ),
      (∀ t, 0 ≤ w t ∧ w t ≤ 1) →
      ∃ s : Fin n → ℝ, (∀ t, s t = 1 ∨ s t = -1) ∧
        ∀ j : ℕ, |∑ t : Fin n, if a t < j then s t * w t else 0| ≤ 4*C ∧
          |∑ t : Fin n, if b t < j then s t * w t else 0| ≤ 4*C) :
    ∃ C : ℝ, ∀ (d n : ℕ) (v : Fin n → Fin d → ℝ),
      (∀ t, ∑ i, |v t i| ≤ 1) →
      (∀ t, (Finset.univ.filter (fun i => v t i ≠ 0)).card ≤ 2) →
      ∃ ε : Fin n → ℝ, (∀ t, ε t = 1 ∨ ε t = -1) ∧
        ∀ (k : Fin n) (i : Fin d),
          |∑ t ∈ Finset.univ.filter (fun t => t ≤ k), ε t * v t i| ≤ C := by
  classical
  apply prefix_two_sparse_iff_equal_transfers.mpr
  refine ⟨16*C, by positivity, ?_⟩
  intro d n v hb hp hz
  choose p q w hw using fun t => PrefixMassOrder.endpoints (v t) (hb t) (hp t) (hz t)
  obtain ⟨s, hs, hsum⟩ := h n (fun t => p t * (n+1) + t.val)
    (fun t => q t * (n+1) + t.val) w (fun t => (hw t).1)
  refine ⟨s, hs, ?_⟩
  intro l r i
  let x (t : Fin n) := s t * w t
  let I := univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r)
  have hpos := PrefixMassOrder.block_interval C p x (fun j => (hsum j).1) l r i.val
  have hneg := PrefixMassOrder.block_interval C q x (fun j => (hsum j).2) l r i.val
  have he : (∑ t ∈ I, s t * v t i) =
      (∑ t ∈ I, if p t = i.val then x t else 0) -
      (∑ t ∈ I, if q t = i.val then x t else 0) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro t _
    rw [(hw t).2 i]
    unfold x
    split_ifs <;> ring
  rw [he]
  exact (le_abs_self _).trans ((abs_sub _ _).trans
    ((add_le_add hpos hneg).trans (by linarith)))

theorem prefix_two_sparse_from_mass_tests
    (B L C : ℝ) (hc : 0 ≤ C) (hB : B ≤ C)
    (h : ∀ (K n : ℕ) (e : ℕ → ℕ) (w : ℕ → ℝ),
      (∀ t < n, e t < K ∧ 0 ≤ w t ∧ w t ≤ 1/2) →
      ∃ (s x : ℕ → ℝ) (y : ℕ → ℕ → ℝ),
        (∀ t < n, (s t = 1 ∨ s t = -1) ∧ x (t+1) - x t = s t * w t ∧
          ∀ i < K, y i (t+1) - y i t = if e t = i then x t - x (t+1) else 0) ∧
        (∀ t ≤ n, |x t| ≤ B) ∧ (∀ i < K, ∀ t ≤ n, |y i t| ≤ L))
    (g : ∀ N : ℕ, ∃ (K m : ℕ) (e : ℕ → ℕ) (w : ℕ → ℝ), N < K ∧
      (∀ t < m, e t < K ∧ 0 ≤ w t ∧ w t ≤ 1/2) ∧
      ∀ (x : ℕ → ℝ) (y : ℕ → ℕ → ℝ),
        (∀ t < m, |x (t+1)-x t| = w t) →
        (∀ t < m, ∀ i < K, y i (t+1)-y i t = if e t = i then x t - x (t+1) else 0) →
        (∀ t ≤ m, |x t| ≤ B) → (∀ i < K, ∀ t ≤ m, |y i t| ≤ L) →
        |x 0 + ∑ i ∈ Finset.range K, y i 0| ≤ C) :
    ∃ M : ℝ, ∀ (d n : ℕ) (v : Fin n → Fin d → ℝ),
      (∀ t, ∑ i, |v t i| ≤ 1) →
      (∀ t, (Finset.univ.filter (fun i => v t i ≠ 0)).card ≤ 2) →
      ∃ ε : Fin n → ℝ, (∀ t, ε t = 1 ∨ ε t = -1) ∧
        ∀ (k : Fin n) (i : Fin d),
          |∑ t ∈ Finset.univ.filter (fun t => t ≤ k), ε t * v t i| ≤ M := by
  exact bfmFromOrderedSums C hc (bfmTwoOrderedSums C (bfmTwoCuts B L C hc hB h g))
