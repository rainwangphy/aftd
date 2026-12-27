import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsChronologicalPacking
import AFTD.Kb.GameTheoryEconomics.MmsRepeatedBidPacking
import AFTD.Kb.GameTheoryEconomics.MmsShareBlocks
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.MmsBoxEscape
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsQuadraticClassPacking
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# subadditive_half_mms_four_log_benchmark

Topic: fair_division   Node: d28861d4b883

Provenance: original. Related work: OP-4106, IN-3057. See state/campaigns/subadditive_one_quarter_mms/limits.md, experiment 84546. Uses mms_chronological_packing and the independent bids of mms_repeated_bid_packing. For the mirroring comparison see arXiv:2612.31277 §3.1.

Let n be positive and m, d, k be natural numbers with n ≤ 4^k and d ≥ 4n+2k+2. For n agents with real-valued monotone subadditive valuations on subsets of m indivisible goods, each assigning zero to the empty set, there exists a complete allocation in which every agent obtains value at least half of their own d-way maximin share.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 3500
namespace MmsPairs
open Finset MmsRetryBox MmsBack MmsBids MmsRepeat
open scoped Classical
noncomputable section

lemma central (n : ℕ) : (3*n+1) * n.centralBinom^2 ≤ (4^n)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply le_of_mul_le_mul_left _ (show 0 < (n+1)^2 by positivity)
    calc
      _ = (3*(n+1)+1)*((n+1)*Nat.centralBinom (n+1))^2 := by ring
      _ = (3*(n+1)+1)*(2*(2*n+1)*n.centralBinom)^2 := by rw [Nat.succ_mul_centralBinom_succ]
      _ ≤ (n+1)^2 * 16 * ((3*n+1)*n.centralBinom^2) := by
        nlinarith only [Nat.zero_le (n*n.centralBinom^2)]
      _ ≤ (n+1)^2 * 16 * (4^n)^2 := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ (4:ℕ) n]; ring

lemma shifted (n k : ℕ) (hn : 0 < n) :
    2 * (n+(n+k)-1).choose (n+k) ≤ 2^k * n.centralBinom := by
  induction k with
  | zero =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_zero,one_mul,Nat.centralBinom_eq_two_mul_choose, Nat.add_zero,
      show 2*(m+1) = (m+1+(m+1)-1)+1 by omega,Nat.choose_succ_succ]
    have eq := Nat.choose_symm (show m ≤ m+1+(m+1)-1 by omega)
    rw [show m+1+(m+1)-1-m = m+1 by omega] at eq
    rw [← eq]
    exact le_of_eq (two_mul ((m+1+(m+1)-1).choose (m+1)))
  | succ k ih =>
    let a := n+(n+k)-1
    have step : (a+1).choose (n+k+1) ≤ 2*a.choose (n+k) := by
      refine le_of_mul_le_mul_right ?_ (show 0 < n+k+1 by omega)
      rw [← Nat.add_one_mul_choose_eq]
      calc
        _ ≤ (2*(n+k+1))*a.choose (n+k) := Nat.mul_le_mul_right _ (by unfold a; omega)
        _ = _ := by ring
    rw [show n+(n+(k+1))-1=a+1 by unfold a; omega,← Nat.add_assoc n k 1,pow_succ]
    change 2*a.choose (n+k) ≤ _ at ih
    nlinarith only [step,ih]

lemma number {n k : ℕ} (hn : 0 < n) (hk : n ≤ 4^k) (lk : k < n) :
    (n+(n+k)-1).choose (n+k) * (4*n+2*k+2) < 2*4^(n+k) := by
  have big : 9*n < 4*(3*n+1) := by omega
  have sq : (3*n)^2 < 4*4^k*(3*n+1) := calc
    _ = n*(9*n) := by ring
    _ < n*(4*(3*n+1)) := Nat.mul_lt_mul_of_pos_left big hn
    _ ≤ 4^k*(4*(3*n+1)) := Nat.mul_le_mul_right _ hk
    _ = _ := by ring
  have core : (3*n) * (2^k * n.centralBinom) < 2*4^(n+k) := by
    have f : ((3*n) * (2^k * n.centralBinom))^2 < (2*4^(n+k))^2 := calc
      _ = (3*n)^2 * (4^k * n.centralBinom^2) := by
        rw [mul_pow, mul_pow (2^k) n.centralBinom,← pow_mul, mul_comm k 2,pow_mul]; norm_num
      _ < 4*4^k*(3*n+1) * (4^k*n.centralBinom^2) :=
        Nat.mul_lt_mul_of_pos_right sq (by have := Nat.centralBinom_pos n; positivity)
      _ = (4*(4^k)^2) * ((3*n+1) * n.centralBinom^2) := by ring
      _ ≤ (4*(4^k)^2) * (4^n)^2 := Nat.mul_le_mul_left _ (central n)
      _ = _ := by rw [pow_add]; ring
    exact lt_of_not_ge fun h => f.not_ge (Nat.pow_le_pow_left h 2)
  calc
    _ ≤ (n+(n+k)-1).choose (n+k) * (3*n*2) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = (3*n)*(2*(n+(n+k)-1).choose (n+k)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (shifted n k hn)
    _ < _ := core

lemma reduce (n : ℕ) (hn : 0 < n) : n ≤ 4^(n-1) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_sub_one]
  clear hn
  induction u with
  | zero => decide
  | succ u ih => rw [pow_succ]; omega

lemma gap {n k d : ℕ} (hn : 0 < n) (hk : n ≤ 4^k) (hd : 4*n+2*k+2 ≤ d) :
    ∃ T : ℕ, 2*((T:ℝ)+n)/d + (∑ c ∈ (univ.filter fun c : State n T => numUsed c = T),
      (1/4:ℝ)^numUsed c) < 1 := by
  let u := min k (n-1)
  have hu : n ≤ 4^u := by
    unfold u
    rcases min_choice k (n-1) with h|h
    · rw [h]
      exact hk
    · rw [h]
      exact reduce n hn
  have a := number hn hu (by unfold u; omega)
  let T := n+u
  have s : (∑ c ∈ (univ.filter fun c : State n T => numUsed c = T),
      (1/4:ℝ)^numUsed c) ≤ ((n+T-1).choose T : ℝ)*(1/4:ℝ)^T := by
    calc
      _ = (∑ c ∈ (univ.filter fun c : State n T => numUsed c = T),
          (1/2:ℝ)^numUsed c) * (1/2:ℝ)^T := by
        rw [sum_mul]
        refine sum_congr rfl fun c hc => ?_
        rw [(mem_filter.mp hc).2,← mul_pow]
        norm_num
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_right stars (show 0 ≤ (1/2:ℝ)^T by positivity)).trans ?_
        rw [mul_assoc,← mul_pow]
        norm_num
  have ar : ((n+T-1).choose T : ℝ) * (4*n+2*u+2) < 2*4^T := by exact_mod_cast a
  have q : 2*((T:ℝ)+n)/d ≤ 2*((T:ℝ)+n)/(4*n+2*u+2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast (show 4*n+2*u+2 ≤ d by unfold u; omega))
  refine ⟨T,(add_le_add q s).trans_lt ?_⟩
  rw [one_div,inv_pow,← div_eq_mul_inv]
  have tr : (T:ℝ) = n + (u:ℝ) := by simp [T]
  field_simp
  rw [tr]
  linarith only [ar]

variable {n T m L : ℕ} {X : Type} [Fintype X] [DecidableEq X]

lemma batch_history (p : Fin n → X → ℝ) (p0 : ∀ i a, 0 ≤ p i a)
    (pn : ∀ i, ∑ a, p i a = 1)
    {W : Fin n → Finset (Fin m) → Prop} (mono : ∀ i S T, S ⊆ T → W i S → W i T)
    (b : Fin n → X → Fin m → Fin (L+2))
    (hm : ∀ i y, ∑ a, p i a * miss (W i) (b i a) y ≤ 1/4)
    (c : State n T) :
    massOf (fun u : Cell n T => p u.1) (fun x =>
      spent b x c ≤ L ∧ History (fun i y => ¬ W i (share (actual b y) i)) x c) ≤
      (1/4:ℝ)^numUsed c := by
  let B (i : Fin n) (y : Fin n → X) := ¬ W i (share (actual b y) i)
  let D (R : Finset (Cell n T)) (x : Cell n T → X) (s : Cell n T) :=
    univ.filter fun a : X => s ∉ used c ∨ ∃ y, B s.1 y ∧ a = y s.1 ∧
      ∀ j, j ≠ s.1 → ∃ u ∈ seen c, u ∉ R ∧ u.1 = j ∧ x u = y j
  let q (s : Cell n T) := if s ∈ used c then (1/4:ℝ) else 1
  have eq : (∏ s, q s) = (1/4:ℝ)^numUsed c := by
    unfold q
    rw [← prod_filter,show (univ.filter fun s => s ∈ used c) = used c by ext; simp,
      prod_const,usedCard]
  rw [← eq]
  refine all_cells _ (fun s => p0 s.1) _ q (fun s => by unfold q; split <;> norm_num) D ?_ ?_ ?_
  · intro R S a x sub same i _ v hv
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases (mem_filter.mp hv).2 with ni|⟨y,hy,ey,h⟩
    · exact .inl ni
    refine .inr ⟨y,hy,ey,fun j ji => ?_⟩
    obtain ⟨u,hu,nu,uj,au⟩ := h j ji
    exact ⟨u,hu,fun h => nu (sub h),uj,(same u nu).trans au⟩
  · intro R x hx i _
    by_cases ui : i ∈ used c
    swap
    · simp [q,D,ui,pn]
    obtain ⟨y,cy,dom⟩ := ceiling b x c hx.1
    rw [show q i = 1/4 from if_pos ui]
    refine le_trans ?_ (hm i.1 y)
    unfold D
    rw [sum_filter]
    refine sum_le_sum fun a _ => ?_
    split
    · rename_i h
      obtain ⟨z,hz,rfl,sel⟩ := h.resolve_left (not_not.mpr ui)
      have no : ¬ W i.1 (univ.filter fun e => (cap y e : ℕ) < b i.1 (z i.1) e) := by
        apply mt (mono i.1 _ _ ?_) hz
        intro e he
        have he' := (mem_filter.mp he).2
        rw [cy] at he'
        refine mem_filter.mpr ⟨mem_univ _,fun j ji => ?_⟩
        obtain ⟨u,hu,_,rfl,zu⟩ := sel j ji
        apply Fin.lt_def.mpr
        unfold actual
        rw [← zu]
        exact (dom u hu e).trans_lt he'
      simp [miss,ind_true no]
    · exact mul_nonneg (p0 _ _) (ind_nonneg _)
  · intro R ne x hx
    by_cases rs : R ⊆ used c
    · obtain ⟨s,hs,rest⟩ := hx.2 R rs ne
      exact ⟨s,hs,mem_filter.mpr ⟨mem_univ _,.inr rest⟩⟩
    obtain ⟨s,hs,ns⟩ := not_subset.mp rs
    exact ⟨s,hs,mem_filter.mpr ⟨mem_univ _,.inl ns⟩⟩

lemma pack {d : ℕ} (_hn : 0 < n) (hd : 0 < d) (T : ℕ)
    (gap : 2*((T:ℝ)+n)/d + (∑ c ∈ (univ.filter fun c : State n T => numUsed c = T),
      (1/4:ℝ)^numUsed c) < 1)
    {W : Fin n → Finset (Fin m) → Prop} {C : Fin n → Fin d → Finset (Fin m)}
    (mono : ∀ i S U, S ⊆ U → W i S → W i U) (h : mms_cut_blocks W C) :
    ∃ S : Fin n → Finset (Fin m), (∀ i, W i (S i)) ∧ Pairwise fun i j => Disjoint (S i) (S j) := by
  classical
  let M := (Fintype.card (Fin m) : ℝ)
  let z := ∑ c ∈ (univ.filter fun c : State n T => numUsed c = T), (1/4:ℝ)^numUsed c
  have dr : 0 < (d:ℝ) := by exact_mod_cast hd
  obtain ⟨L,large⟩ := exists_nat_gt ((2*((T:ℝ)+n)*M/d)/(1-(2*((T:ℝ)+n)/d + z)))
  rw [div_lt_iff₀ (sub_pos.mpr gap)] at large
  choose q q0 qn qc qm using fun i => strategy L hd (mono i) (h i).1 (h i).2
  let X := Fin 2 → Draw (Fin m) d L
  let b (i : Fin n) := fun z : X => MmsRepeat.join (offer (C i)) z
  let p (i : Fin n) (z : X) := ∏ t, q i (z t)
  have p0 (i : Fin n) (z : X) : 0 ≤ p i z := prod_nonneg fun _ _ => q0 i _
  have pn (i : Fin n) : ∑ z, p i z = 1 := mass (fun _ : Fin 2 => q i) (fun _ => qn i)
  have cheap (i) : ∑ z, p i z * cost (b i z) ≤ 2*((M+L)/d) := by
    simpa only [Nat.cast_ofNat] using repeat_cost (k:=2) (q i) (q0 i) (qn i) _ _ (qc i)
  have hm (i y) : ∑ z, p i z * miss (W i) (b i z) y ≤ 1/4 := by
    have v := repeat_miss (k:=2) (mono i) (q i) (q0 i) _ _ (qm i y)
    rw [show (1/2:ℝ)^2 = 1/4 by norm_num] at v
    exact v
  let B (i) (y : Fin n → X) := ¬ W i (share (actual b y) i)
  by_contra no
  have bad (y : Fin n → X) : ∃ i, B i y := by
    by_contra! all
    apply no
    refine ⟨share (actual b y),fun i => Classical.byContradiction (all i), fun i j ne => ?_⟩
    refine disjoint_left.mpr fun e hi hj => ?_
    exact (not_lt.mpr ((mem_filter.mp hi).2 j ne.symm).le) ((mem_filter.mp hj).2 i ne)
  obtain ⟨f,ad,ok⟩ := path (T:=T) B bad T le_rfl
  let P := fun u : Cell n T => p u.1
  let w := fun x : Cell n T → X => ∏ u, P u (x u)
  have w0 (x) : 0 ≤ w x := prod_nonneg fun _ _ => p0 _ _
  have w1 : ∑ x, w x = 1 := mass P (fun _ => pn _)
  have price : ∑ x, w x * spent b x (f x) ≤ 2*((T:ℝ)+n) * ((M+L)/d) := by
    rw [mul_comm 2 ((T:ℝ)+n),mul_assoc,← Nat.cast_add]
    exact expense P (fun _ => p0 _) (fun _ => pn _) (fun u v => cost (b u.1 v)) _
      (fun _ => cheap _) (fun x => seen (f x)) (fun x y he => congrArg seen (ad x y he))
      (T+n) (fun x => (seenCard _).trans (by rw [(ok x).1]))
  let A := univ.filter fun c : State n T => numUsed c = T
  let E (c : State n T) (x : Cell n T → X) := spent b x c ≤ L ∧ History B x c
  have total : ∑ x, w x * ∑ c ∈ A, ind (E c x) ≤ z := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_le_sum fun c _ => batch_history p p0 pn mono b hm c
  have cover (x) : (L:ℝ) ≤ spent b x (f x) + (∑ c ∈ A, ind (E c x)) * L := by
    by_cases sm : spent b x (f x) ≤ L
    · have good : E (f x) x := ⟨sm,(ok x).2⟩
      have low : 1 ≤ ∑ c ∈ A, ind (E c x) :=
        (ind_true good).symm.le.trans (single_le_sum (f:=fun c => ind (E c x))
          (fun _ _ => ind_nonneg _) (mem_filter.mpr ⟨mem_univ _,(ok x).1⟩))
      exact le_add_of_nonneg_of_le (sum_nonneg fun _ _ => cost_nonneg _)
        (le_mul_of_one_le_left (Nat.cast_nonneg _) low)
    exact le_add_of_le_of_nonneg (le_of_not_ge sm)
      (mul_nonneg (sum_nonneg fun _ _ => ind_nonneg _) (Nat.cast_nonneg _))
  have high := sum_le_sum (s:=univ) fun x _ => mul_le_mul_of_nonneg_left (cover x) (w0 x)
  simp only [mul_add,← mul_assoc,sum_add_distrib,← sum_mul] at high
  have norm : (∑ x : Cell n T → X, w x) * (L:ℝ) = L := by rw [w1,one_mul]
  rw [norm] at high
  have gt := high.trans (add_le_add price (mul_le_mul_of_nonneg_right total (Nat.cast_nonneg L)))
  change 2*((T:ℝ)+n)*M/d < L*(1-(2*((T:ℝ)+n)/d+z)) at large
  simp only [div_eq_mul_inv] at gt large
  linarith only [gt,large]

end
end MmsPairs

theorem subadditive_half_mms_four_log_benchmark (n m d k : ℕ) (hn : 0 < n)
    (hk : n ≤ 4^k) (hd : 4*n+2*k+2 ≤ d)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T) :
    ∃ σ : Fin m → Fin n, ∀ i, (1 / 2 : ℝ) * maximin_share (v i) d ≤ v i (bundle_of σ i) := by
  classical
  obtain ⟨C, hc⟩ := mms_share_blocks (d := d) (by omega) v (fun i => (hv i).2.2)
  obtain ⟨T,gap⟩ := MmsPairs.gap hn hk hd
  obtain ⟨S,ok,sep⟩ := MmsPairs.pack (C:=C)
    (W:=fun i S => (1/2:ℝ) * maximin_share (v i) d ≤ v i S) hn (by omega) T gap
    (fun i A B ab h => le_trans h ((hv i).2.1.2 A B ab)) hc
  let assign (e : Fin m) := if h : ∃ i, e ∈ S i then h.choose else (⟨0,hn⟩ : Fin n)
  refine ⟨assign,fun i => (ok i).trans ((hv i).2.1.2 _ _ ?_)⟩
  intro e he
  have ex : ∃ j, e ∈ S j := ⟨i,he⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  simp only [assign,dif_pos ex]
  exact Classical.byContradiction fun ne => Finset.disjoint_left.mp (sep ne) ex.choose_spec he
