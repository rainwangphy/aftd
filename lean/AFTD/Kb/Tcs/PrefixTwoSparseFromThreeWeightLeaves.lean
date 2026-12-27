import AFTD.Prelude
import AFTD.Kb.Tcs.PrefixTwoSparseThreeWeightWave
import AFTD.Kb.Tcs.PrefixTwoSparseIffEqualTransfers
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# prefix_two_sparse_from_three_weight_leaves

Topic: combinatorics   Node: 6910268059d5

Provenance: original. Related work: OP-4561, IN-2963. Source https://www.cs.toronto.edu/~nisarg/papers/prefix-beck-fiala.pdf §6. Compare https://arxiv.org/pdf/2202.02217 §5, Theorems 18 and 20, relating two problems to a robust game strategy. Here an offline star condition forces both. The nested tests use the projection in prefix_two_sparse_star_interval_lower and the scalar case a=b of prefix_two_sparse_three_weight_wave.

Assume the following for every real δ in (0,1/4]. In any star word of length n with k leaves numbered from 0 to k−1, each time t<n has a label e(t) and a weight w(t) in [0,1/2]. On each leaf at most one time can have weight outside {1/2,1/2−δ}. Suppose every such word admits signs s(t) in {−1,1} and real trajectories for the center and all k leaves, with freely chosen starting values, that stay in [−1,1] from time 0 through time n. At step t the center increases by s(t)w(t), leaf e(t) decreases by that amount, and the other leaves are unchanged. Then there exists an absolute real C such that for all natural d,n and any sequence of n vectors in real d-space of ℓ₁ norm at most 1 with at most two nonzero coordinates per vector, one can sign the vectors by ±1 so that the absolute value of every signed prefix sum in each coordinate is at most C.
-/

set_option maxHeartbeats 2000000

private theorem pbNestedTests (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (k : ℕ) :
    ∃ (n : ℕ) (e : ℕ → ℕ) (w : ℕ → ℝ),
      (∀ t < n, e t < k ∧ (w t = 1/2 ∨ w t = 1/2 - δ)) ∧
      ∀ (B : ℝ) (x : ℕ → ℝ) (y : ℕ → ℕ → ℝ),
        (∀ t < n, |x (t+1) - x t| = w t) →
        (∀ t < n, ∀ i < k, y i (t+1) - y i t = if e t = i then x t - x (t+1) else 0) →
        (∀ t ≤ n, |x t| ≤ B) → (∀ i < k, ∀ t ≤ n, |y i t| ≤ 1) →
        ∀ j ≤ k, |x 0 + ∑ i ∈ Finset.range k, if j ≤ i then y i 0 else 0| ≤ B + k * δ := by
  have hg (g : ℝ) (hg : 0 < g) (p q : ℕ) (hp : δ = p*g) (_ : δ = q*g) : g ≤ δ := by
    have hp' : 0 < p := by
      by_contra! hh
      rw [show p = 0 by omega,Nat.cast_zero,zero_mul] at hp
      linarith
    calc
      _ = 1*g := by ring
      _ ≤ (p:ℝ)*g := mul_le_mul_of_nonneg_right (by exact_mod_cast hp') hg.le
      _ = _ := hp.symm
  obtain ⟨m,u,hu,hr⟩ := prefix_two_sparse_three_weight_wave δ δ δ hδ le_rfl hδ' hδ hg
  simp only [or_self] at hu
  induction k with
  | zero =>
    refine ⟨0,fun _ => 0,fun _ => 0,by simp,?_⟩
    intro B x y _ _ hx _ j hj
    simpa using hx 0 le_rfl
  | succ k ih =>
    obtain ⟨n,e,w,he,ih⟩ := ih
    let L := m+1
    have hl : 0 < L := by unfold L; omega
    let N := (n+1)*L
    let E := fun t : ℕ => if t%L = m ∧ t/L < n then e (t/L) else k
    let W := fun t : ℕ => if t%L = m ∧ t/L < n then w (t/L)
        else if t%L < m then u (t%L) else 1/2
    refine ⟨N,E,W,?_,?_⟩
    · intro t ht
      dsimp [E,W]
      split
      · rename_i h
        exact ⟨Nat.lt_succ_of_lt (he _ h.2).1, (he _ h.2).2⟩
      · rcases lt_or_ge (t%L) m with hj|hj
        · exact ⟨Nat.lt_succ_self _,by simpa only [if_pos hj] using hu _ hj⟩
        exact ⟨Nat.lt_succ_self _,by simp [not_lt.mpr hj]⟩
    intro B x y hx hy hxb hyb
    have hle (p : ℕ) (hp : p ≤ n) : p*L+m < N := by
      have h1 := Nat.mul_le_mul_right L hp
      unfold N
      rw [Nat.succ_mul n L]
      unfold L at *
      omega
    have had (p j : ℕ) (hj : j ≤ m) :
        (p*L+j)%L = j ∧ (p*L+j)/L = p := by
      have hj' : j < L := by unfold L; omega
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj',
        Nat.add_mul_div_right _ _ hl, Nat.div_eq_of_lt hj',zero_add]
      exact ⟨rfl,rfl⟩
    have hin (p : ℕ) (hp : p ≤ n) (j : ℕ) (hj : j < m) :
        E (p*L+j) = k ∧ W (p*L+j) = u j := by
      simp [E,W,(had p j hj.le).1,ne_of_lt hj,hj]
    have hkeep (p : ℕ) (hp : p ≤ n) (j : ℕ) (hj : j ≤ m) (i : ℕ) (hi : i < k+1) :
        y i (p*L+j) - y i (p*L) =
          if k = i then x (p*L) - x (p*L+j) else 0 := by
      induction j with
      | zero => simp
      | succ j ih =>
        have h0 := ih (by omega)
        have h1 := hy (p*L+j) (by have := hle p hp; omega) i hi
        rw [(hin p hp j hj).1] at h1
        rw [← Nat.add_assoc]
        split_ifs at * <;> linarith
    let X := fun p => x (p*L) + y (k) (p*L)
    let Y := fun (i p : ℕ) => y i (p*L)
    have hend (p : ℕ) (hp : p < n) :
        X (p+1) - X p = x (p*L+m+1) - x (p*L+m) ∧
        ∀ i < k, Y i (p+1) - Y i p = if e p = i then X p - X (p+1) else 0 := by
      have hp' := (he p hp).1
      have he' : E (p*L+m) = e p := by
        simp [E,(had p (m) le_rfl).1, (had p (m) le_rfl).2,hp]
      have eq : (p+1)*L = p*L+m+1 := by rw [Nat.succ_mul]; unfold L; omega
      have eqx : X (p+1) - X p = x (p*L+m+1) - x (p*L+m) := by
        have h1 := hkeep p hp.le (m) le_rfl k (by omega)
        have h2 := hy _ (hle p hp.le) k (by omega)
        rw [he',if_neg (show e p ≠ k by omega)] at h2
        rw [if_pos rfl] at h1
        dsimp [X]
        rw [eq]
        linarith
      refine ⟨eqx,fun i hi => ?_⟩
      dsimp [Y]
      rw [eq]
      have h1 := hkeep p hp.le m le_rfl i (by omega)
      have h2 := hy _ (hle p hp.le) i (by omega)
      rw [he'] at h2
      rw [if_neg (show k ≠ i by omega)] at h1
      split_ifs at h2 ⊢ <;> linarith
    have hx' (p : ℕ) (hp : p < n) : |X (p+1) - X p| = w p := by
      rw [(hend p hp).1, hx _ (hle p hp.le)]
      simp [W,(had p (m) le_rfl).1, (had p (m) le_rfl).2,hp]
    have hxb' (p : ℕ) (hp : p ≤ n) : |X p| ≤ B+δ := by
      obtain ⟨a,ha,b,hb,hg⟩ := hr (fun j => x (p*L+j)) (by
        intro j hj
        rw [← Nat.add_assoc,hx _ (by have := hle p hp; omega)]
        exact (hin p hp j hj).2)
      have hpa := hkeep p hp a ha k (by omega)
      have hpb := hkeep p hp b hb k (by omega)
      rw [if_pos rfl] at hpa hpb
      have h0 := hle p hp
      dsimp [X] at *
      rw [abs_le]
      constructor
      · linarith [(abs_le.mp (hxb (p*L+a) (by omega))).1,
          (abs_le.mp (hyb k (by omega) (p*L+b) (by omega))).1]
      · linarith [(abs_le.mp (hxb (p*L+b) (by omega))).2,
          (abs_le.mp (hyb k (by omega) (p*L+a) (by omega))).2]
    intro j hj
    rw [Finset.sum_range_succ,Nat.cast_succ]
    by_cases hj' : j ≤ k
    · rw [if_pos hj']
      have ih' := ih (B+δ) X Y hx' (fun p hp => (hend p hp).2) hxb'
        (fun i hi p hp => hyb i (by omega) (p*L) (by have := hle p hp; omega)) j hj'
      simp only [X,Y,zero_mul] at ih'
      rw [show B+((k:ℝ)+1)*δ = B+δ+k*δ by ring,
        show x 0 + ((∑ i ∈ Finset.range k, if j ≤ i then y i 0 else 0) + y k 0) =
          x 0 + y k 0 + (∑ i ∈ Finset.range k, if j ≤ i then y i 0 else 0) by ring]
      exact ih'
    · have hs : (∑ i ∈ Finset.range k, if j ≤ i then y i 0 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have := Finset.mem_range.mp hi
        rw [if_neg (by omega)]
      rw [if_neg hj',hs,add_zero,add_zero]
      exact (hxb 0 (Nat.zero_le _)).trans (le_add_of_nonneg_right (by positivity))


private theorem pbTwoCuts
    (h : ∀ (δ : ℝ), 0 < δ → δ ≤ 1/4 → ∀ (k n : ℕ) (e : ℕ → ℕ) (w : ℕ → ℝ),
      (∀ t < n, e t < k ∧ 0 ≤ w t ∧ w t ≤ 1/2) →
      (∀ t < n, ∀ u < n, e t = e u →
        w t ≠ 1/2 → w t ≠ 1/2 - δ → w u ≠ 1/2 → w u ≠ 1/2 - δ → t = u) →
      ∃ (s x : ℕ → ℝ) (y : ℕ → ℕ → ℝ),
        (∀ t < n, (s t = 1 ∨ s t = -1) ∧ x (t+1) - x t = s t * w t ∧
          ∀ i < k, y i (t+1) - y i t = if e t = i then x t - x (t+1) else 0) ∧
        (∀ t ≤ n, |x t| ≤ 1) ∧ (∀ i < k, ∀ t ≤ n, |y i t| ≤ 1)) :
    ∀ (n k : ℕ) (e : ℕ → ℕ) (w : ℕ → ℝ),
      (∀ t < n, e t < k ∧ 0 ≤ w t ∧ w t ≤ 1/2) →
      (∀ i < n, ∀ j < n, e i = e j → i = j) →
      ∃ s : ℕ → ℝ, (∀ t < n, s t = 1 ∨ s t = -1) ∧
        (∀ p ≤ n, |∑ t ∈ Finset.range p, s t * w t| ≤ 4) ∧
        ∀ j ≤ k, |∑ t ∈ Finset.range n, if e t < j then s t * w t else 0| ≤ 4 := by
  intro n k e w he hei
  let δ := 1/((k:ℝ)+4)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1/4 := by
    exact one_div_le_one_div_of_le (by norm_num) (by simp)
  have hkδ : (k:ℝ)*δ ≤ 1 := by
    unfold δ
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨m,f,v,hv,hf⟩ := pbNestedTests δ hδ hδ' k
  let N := m+n+m
  let E := fun t : ℕ => if t < m then f (m-(t+1)) else
    if t < m+n then e (t-m) else f (t-(m+n))
  let W := fun t : ℕ => if t < m then v (m-(t+1)) else
    if t < m+n then w (t-m) else v (t-(m+n))
  have htst (t : ℕ) (ht : t < m) : f t < k ∧ 0 ≤ v t ∧ v t ≤ 1/2 := by
    refine ⟨(hv _ ht).1,?_⟩
    rcases (hv _ ht).2 with h'|h' <;> constructor <;> linarith
  have hEW (t : ℕ) (ht : t < N) : E t < k ∧ 0 ≤ W t ∧ W t ≤ 1/2 := by
    unfold N at ht
    unfold E W
    split_ifs
    · exact htst _ (by omega)
    · exact he _ (by omega)
    · exact htst _ (by omega)
  have mid (t : ℕ) (ht : t < N) (h1 : W t ≠ 1/2) (h2 : W t ≠ 1/2 - δ) :
      m ≤ t ∧ t < m+n ∧ E t = e (t-m) := by
    unfold N at ht
    by_cases htm : t < m
    · simp only [W, if_pos htm] at h1 h2
      exact ((hv (m-(t+1)) (by omega)).2.elim h1 h2).elim
    by_cases htn : t < m+n
    · exact ⟨by omega,htn,by simp [E,htm,htn]⟩
    simp only [W, if_neg htm, if_neg htn] at h1 h2
    exact ((hv (t-(m+n)) (by omega)).2.elim h1 h2).elim
  obtain ⟨s,x,y,hstep,hx,hy⟩ := h δ hδ hδ' k N E W hEW (by
    intro t ht u hu hE ha hb hc hd
    obtain ⟨ht0,ht1,ht2⟩ := mid t ht ha hb
    obtain ⟨hu0,hu1,hu2⟩ := mid u hu hc hd
    rw [ht2,hu2] at hE
    have := hei (t-m) (by omega) (u-m) (by omega) hE
    omega)
  have hw (t : ℕ) (ht : t < N) : |x (t+1) - x t| = W t := by
    rw [(hstep t ht).2.1,abs_mul,abs_of_nonneg (hEW t ht).2.1]
    rcases (hstep t ht).1 with hs|hs <;> simp [hs]
  unfold N at *
  let Z := fun (j p : ℕ) => x p + ∑ i ∈ Finset.range k, if j ≤ i then y i p else 0
  have hL (j : ℕ) (hj : j ≤ k) : |Z j m| ≤ 2 := by
    have hh := hf 1 (fun t => x (m-t)) (fun i t => y i (m-t))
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
      (fun t ht => hx _ (by omega)) (fun i hi t ht => hy i hi _ (by omega)) j hj
    simp only [Nat.sub_zero] at hh
    exact hh.trans (by linarith)
  have hR (j : ℕ) (hj : j ≤ k) : |Z j (m+n)| ≤ 2 := by
    have hh := hf 1 (fun t => x (m+n+t)) (fun i t => y i (m+n+t))
      (by
        intro t ht
        rw [← Nat.add_assoc,hw _ (by omega)]
        simp [W,show ¬m+n+t < m by omega,show ¬m+n+t < m+n by omega])
      (by
        intro t ht i hi
        have ha := (hstep (m+n+t) (by omega)).2.2 i hi
        rw [← Nat.add_assoc]
        simpa [E,show ¬m+n+t < m by omega,show ¬m+n+t < m+n by omega] using ha)
      (fun t ht => hx _ (by omega)) (fun i hi t ht => hy i hi _ (by omega)) j hj
    simp only [Nat.add_zero] at hh
    exact hh.trans (by linarith)
  have hmid (t : ℕ) (ht : t < n) :
      E (m+t) = e t ∧ W (m+t) = w t := by
    simp [E,W,show ¬m+t < m by omega,show m+t < m+n by omega]
  have hdx (t : ℕ) (ht : t < n) : x (m+t+1) - x (m+t) = s (m+t) * w t := by
    rw [(hstep (m+t) (by omega)).2.1,(hmid t ht).2]
  have hdz (t : ℕ) (ht : t < n) (j : ℕ) :
      Z j (m+t+1) - Z j (m+t) = if e t < j then s (m+t) * w t else 0 := by
    have hh : (∑ i ∈ Finset.range k, ((if j ≤ i then y i (m+t+1) else 0) -
          (if j ≤ i then y i (m+t) else 0))) =
        if j ≤ e t then x (m+t) - x (m+t+1) else 0 := by
      rw [Finset.sum_eq_single_of_mem (e t) (Finset.mem_range.mpr (he t ht).1)]
      · have hi := (hstep (m+t) (by omega)).2.2 (e t) (he t ht).1
        rw [(hmid t ht).1,if_pos rfl] at hi
        split <;> simp [hi]
      · intro i hi hn
        have hi' := (hstep (m+t) (by omega)).2.2 i (Finset.mem_range.mp hi)
        rw [(hmid t ht).1,if_neg hn.symm] at hi'
        split <;> simp [hi']
    rw [Finset.sum_sub_distrib] at hh
    unfold Z
    rcases lt_or_ge (e t) j with hlt|hle
    · rw [if_neg (not_le.mpr hlt)] at hh
      rw [if_pos hlt]
      linarith [hdx t ht]
    rw [if_pos hle] at hh
    rw [if_neg (not_lt.mpr hle)]
    linarith
  refine ⟨fun t => s (m+t),fun t ht => (hstep _ (by omega)).1,?_,?_⟩
  · intro p hp
    have heq : (∑ t ∈ Finset.range p, s (m+t) * w t) = x (m+p) - x m := by
      induction p with
      | zero => simp
      | succ p ih =>
        rw [Finset.sum_range_succ, ih (by omega), ← Nat.add_assoc]
        linarith [hdx p hp]
    rw [heq]
    exact (abs_sub _ _).trans ((add_le_add (hx _ (by omega)) (hx _ (by omega))).trans (by norm_num))
  intro j hj
  have heq (p : ℕ) (hp : p ≤ n) :
      (∑ t ∈ Finset.range p, if e t < j then s (m+t) * w t else 0) = Z j (m+p) - Z j m := by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [Finset.sum_range_succ,ih (by omega),← Nat.add_assoc]
      linarith [hdz p hp j]
  rw [heq n le_rfl]
  exact (abs_sub _ _).trans ((add_le_add (hR j hj) (hL j hj)).trans (by norm_num))



private theorem pbTwoOrderedSums
    (h : ∀ (n k : ℕ) (e : ℕ → ℕ) (w : ℕ → ℝ),
      (∀ t < n, e t < k ∧ 0 ≤ w t ∧ w t ≤ 1/2) →
      (∀ i < n, ∀ j < n, e i = e j → i = j) →
      ∃ s : ℕ → ℝ, (∀ t < n, s t = 1 ∨ s t = -1) ∧
        (∀ p ≤ n, |∑ t ∈ Finset.range p, s t * w t| ≤ 4) ∧
        ∀ j ≤ k, |∑ t ∈ Finset.range n, if e t < j then s t * w t else 0| ≤ 4) :
    ∀ (n : ℕ) (a b : Fin n → ℕ) (w : Fin n → ℝ),
      (∀ t, 0 ≤ w t ∧ w t ≤ 1) →
      ∃ s : Fin n → ℝ, (∀ t, s t = 1 ∨ s t = -1) ∧
        ∀ j : ℕ, |∑ t : Fin n, if a t < j then s t * w t else 0| ≤ 8 ∧
          |∑ t : Fin n, if b t < j then s t * w t else 0| ≤ 8 := by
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
      (bound : |∑ t ∈ Finset.range n, if g t < m then r t * v t else 0| ≤ 4) :
      |∑ t : Fin n, if x t < j then s t * w t else 0| ≤ 8 := by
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

namespace PrefixTwoOrder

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
private lemma block_interval {n : ℕ} (p : Fin n → ℕ) (x : Fin n → ℝ)
    (hb : ∀ j : ℕ, |∑ t : Fin n, if p t * (n+1) + t.val < j then x t else 0| ≤ 8)
    (l r i : ℕ) :
    |∑ t ∈ univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r),
      if p t = i then x t else 0| ≤ 16 := by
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
  exact (abs_sub _ _).trans ((add_le_add (hb A) (hb B)).trans (by norm_num))

end PrefixTwoOrder

private theorem pbFromOrderedSums
    (h : ∀ (n : ℕ) (a b : Fin n → ℕ) (w : Fin n → ℝ),
      (∀ t, 0 ≤ w t ∧ w t ≤ 1) →
      ∃ s : Fin n → ℝ, (∀ t, s t = 1 ∨ s t = -1) ∧
        ∀ j : ℕ, |∑ t : Fin n, if a t < j then s t * w t else 0| ≤ 8 ∧
          |∑ t : Fin n, if b t < j then s t * w t else 0| ≤ 8) :
    ∃ C : ℝ, ∀ (d n : ℕ) (v : Fin n → Fin d → ℝ),
      (∀ t, ∑ i, |v t i| ≤ 1) →
      (∀ t, (Finset.univ.filter (fun i => v t i ≠ 0)).card ≤ 2) →
      ∃ ε : Fin n → ℝ, (∀ t, ε t = 1 ∨ ε t = -1) ∧
        ∀ (k : Fin n) (i : Fin d),
          |∑ t ∈ Finset.univ.filter (fun t => t ≤ k), ε t * v t i| ≤ C := by
  classical
  apply prefix_two_sparse_iff_equal_transfers.mpr
  refine ⟨32, by norm_num, ?_⟩
  intro d n v hb hp hz
  choose p q w hw using fun t => PrefixTwoOrder.endpoints (v t) (hb t) (hp t) (hz t)
  obtain ⟨s, hs, hsum⟩ := h n (fun t => p t * (n+1) + t.val)
    (fun t => q t * (n+1) + t.val) w (fun t => (hw t).1)
  refine ⟨s, hs, ?_⟩
  intro l r i
  let x (t : Fin n) := s t * w t
  let I := univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r)
  have hpos := PrefixTwoOrder.block_interval p x (fun j => (hsum j).1) l r i.val
  have hneg := PrefixTwoOrder.block_interval q x (fun j => (hsum j).2) l r i.val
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
    ((add_le_add hpos hneg).trans (by norm_num)))

theorem prefix_two_sparse_from_three_weight_leaves
    (h : ∀ (δ : ℝ), 0 < δ → δ ≤ 1/4 → ∀ (k n : ℕ) (e : ℕ → ℕ) (w : ℕ → ℝ),
      (∀ t < n, e t < k ∧ 0 ≤ w t ∧ w t ≤ 1/2) →
      (∀ t < n, ∀ u < n, e t = e u →
        w t ≠ 1/2 → w t ≠ 1/2 - δ → w u ≠ 1/2 → w u ≠ 1/2 - δ → t = u) →
      ∃ (s x : ℕ → ℝ) (y : ℕ → ℕ → ℝ),
        (∀ t < n, (s t = 1 ∨ s t = -1) ∧ x (t+1) - x t = s t * w t ∧
          ∀ i < k, y i (t+1) - y i t = if e t = i then x t - x (t+1) else 0) ∧
        (∀ t ≤ n, |x t| ≤ 1) ∧ (∀ i < k, ∀ t ≤ n, |y i t| ≤ 1)) :
    ∃ C : ℝ, ∀ (d n : ℕ) (v : Fin n → Fin d → ℝ),
      (∀ t, ∑ i, |v t i| ≤ 1) →
      (∀ t, (Finset.univ.filter (fun i => v t i ≠ 0)).card ≤ 2) →
      ∃ ε : Fin n → ℝ, (∀ t, ε t = 1 ∨ ε t = -1) ∧
        ∀ (k : Fin n) (i : Fin d),
          |∑ t ∈ Finset.univ.filter (fun t => t ≤ k), ε t * v t i| ≤ C := by
  exact pbFromOrderedSums (pbTwoOrderedSums (pbTwoCuts h))
