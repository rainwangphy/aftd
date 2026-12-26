import AFTD.Prelude
import AFTD.Kb.Tcs.PrefixTwoSparseBalancedRepetition

/-!
# prefix_two_sparse_star_initial_mass

Topic: combinatorics   Node: b896bcd13284

Provenance: original. Related work: OP-4561, one-sided scheduling interval parameter from arXiv:2202.02217 section 4. The conversion for repeated balanced words and the total initial load criterion on stars are derived here. The gap insertion uses the nesting idea of https://www.cs.toronto.edu/~nisarg/papers/prefix-beck-fiala.pdf Lemma 1.

For every real G ≥ 0 the following two universal statements are equivalent. First, for all natural k,n, leaf labels e(t) ≤ k and real weights w(t) in [0,1/2] for t < n, there are signs s(t) in {−1,1} at those times such that on every nonempty interval [p,q) with natural endpoints p < q ≤ n the sum of s(t)w(t) is at most G and the sum of −s(t)w(t) restricted to each leaf i ≤ k is at most G. Second, for all natural k,n, leaf labels e(t) < k and real weights w(t) in [0,1/2] for t < n, there are signs s(t) in {−1,1} for t < n and real center and k leaf loads in [0,G] for each integer time 0 through n. Their total at time 0 is at most kG/2. At each t < n the center increases by s(t)w(t), leaf e(t) decreases by that amount, and all other leaves stay unchanged. All sequences are indexed by natural numbers, with conditions restricted to the specified indices.
-/

private theorem pb_mass_min_time (x : ℕ → ℕ → ℝ) :
    ∃ μ : ℕ → ℕ → ℕ, ∀ i t, μ i t ≤ t ∧ ∀ a ≤ t, x i (μ i t) ≤ x i a := by
  have h (i t : ℕ) : ∃ p ≤ t, ∀ a ≤ t, x i p ≤ x i a := by
    obtain ⟨p,hp,he⟩ := Finset.exists_min_image (Finset.range (t+1)) (x i)
      ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    exact ⟨p,Nat.le_of_lt_succ (Finset.mem_range.mp hp),
      fun a ha => he a (Finset.mem_range.mpr (Nat.lt_succ_of_le ha))⟩
  choose μ hμ using h
  exact ⟨μ,hμ⟩



private theorem pb_barrier (k n : ℕ) (e : ℕ → ℕ) (w : ℕ → ℝ) (G : ℝ)
    (bad : ∀ (s x : ℕ → ℝ) (y : ℕ → ℕ → ℝ),
      (∀ t < n, (s t = 1 ∨ s t = -1) ∧ x (t+1)-x t = s t*w t ∧
        ∀ i < k, y i (t+1)-y i t = if e t = i then -(s t*w t) else 0) →
      (∀ t ≤ n, (0 ≤ x t ∧ x t ≤ G) ∧ ∀ i < k, 0 ≤ y i t ∧ y i t ≤ G) →
      k*G/2 < x 0 + ∑ i ∈ Finset.range k, y i 0) :
    ∃ a : ℝ, k*G/2 < a ∧ ∀ (s x : ℕ → ℝ) (y : ℕ → ℕ → ℝ),
      (∀ t < n, (s t = 1 ∨ s t = -1) ∧ x (t+1)-x t = s t*w t ∧
        ∀ i < k, y i (t+1)-y i t = if e t = i then -(s t*w t) else 0) →
      (∀ t ≤ n, (0 ≤ x t ∧ x t ≤ G) ∧ ∀ i < k, 0 ≤ y i t ∧ y i t ≤ G) →
      a ≤ x 0 + ∑ i ∈ Finset.range k, y i 0 := by
  classical
  let P := fun (b : Fin n → Bool) (s x : ℕ → ℝ) (y : ℕ → ℕ → ℝ) =>
    (∀ t < n, (s t = 1 ∨ s t = -1) ∧ x (t+1)-x t = s t*w t ∧
      ∀ i < k, y i (t+1)-y i t = if e t = i then -(s t*w t) else 0) ∧
    (∀ t ≤ n, (0 ≤ x t ∧ x t ≤ G) ∧ ∀ i < k, 0 ≤ y i t ∧ y i t ≤ G) ∧
    (∀ t : Fin n, decide (s t.val = 1) = b t)
  have each (b : Fin n → Bool) : ∃ a : ℝ, k*G/2 < a ∧
      ∀ s x y, P b s x y → a ≤ x 0 + ∑ i ∈ Finset.range k, y i 0 := by
    by_cases h : ∃ s x y, P b s x y
    · obtain ⟨s,x,y,hstep,hbox,hs⟩ := h
      obtain ⟨p,hp⟩ := pb_mass_min_time (fun _ => x)
      obtain ⟨q,hq⟩ := pb_mass_min_time y
      let X := fun t => x t - x (p 0 n)
      let Y := fun i t => y i t - y i (q i n)
      refine ⟨X 0 + ∑ i ∈ Finset.range k, Y i 0, bad s X Y ?_ ?_,?_⟩
      · intro t ht
        refine ⟨(hstep t ht).1,?_,?_⟩
        · dsimp [X]
          linarith [(hstep t ht).2.1]
        · intro i hi
          dsimp [Y]
          linarith [(hstep t ht).2.2 i hi]
      · intro t ht
        refine ⟨⟨sub_nonneg.mpr ((hp 0 n).2 t ht),?_⟩,fun i hi =>
          ⟨sub_nonneg.mpr ((hq i n).2 t ht),?_⟩⟩
        · dsimp [X]
          linarith [(hbox t ht).1.2,(hbox _ (hp 0 n).1).1.1]
        · dsimp [Y]
          linarith [((hbox t ht).2 i hi).2,((hbox _ (hq i n).1).2 i hi).1]
      rintro s' x' y' ⟨hstep',hbox',hs'⟩
      have ss (t : ℕ) (ht : t < n) : s t = s' t := by
        have ht' := (hs ⟨t,ht⟩).trans (hs' ⟨t,ht⟩).symm
        change decide (s t = 1) = decide (s' t = 1) at ht'
        rcases (hstep t ht).1 with h1|h1 <;>
          rcases (hstep' t ht).1 with h2|h2 <;> rw [h1,h2] at ht' ⊢ <;> first | rfl | norm_num at ht'
      have aux (t : ℕ) (ht : t ≤ n) :
          x t - x 0 = x' t - x' 0 ∧ ∀ i < k, y i t - y i 0 = y' i t - y' i 0 := by
        induction t with
        | zero => simp
        | succ t ih =>
          have hx := hstep t ht
          rw [ss t ht] at hx
          have hh := hstep' t ht
          have h0 := ih (by omega)
          constructor
          · linarith [hx.2.1,hh.2.1,h0.1]
          intro i hi
          linarith [hx.2.2 i hi,hh.2.2 i hi,h0.2 i hi]
      apply add_le_add
      · dsimp [X]
        linarith [(aux _ (hp 0 n).1).1,(hbox' _ (hp 0 n).1).1.1]
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      dsimp [Y]
      linarith [(aux _ (hq i n).1).2 i hi',((hbox' _ (hq i n).1).2 i hi').1]
    · exact ⟨k*G/2+1,by linarith,fun s x y hp => (h ⟨s,x,y,hp⟩).elim⟩
  choose a ha hb using each
  obtain ⟨b,_,hm⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  refine ⟨a b,ha b,fun s x y hstep hbox => ?_⟩
  let c := fun t : Fin n => decide (s t.val = 1)
  exact (hm c (Finset.mem_univ c)).trans (hb c s x y ⟨hstep,hbox,fun _ => rfl⟩)

theorem prefix_two_sparse_star_initial_mass (G : ℝ) (hG : 0 ≤ G) :
    (∀ (k n : ℕ) (e : ℕ → ℕ) (w : ℕ → ℝ),
      (∀ t < n, e t ≤ k ∧ 0 ≤ w t ∧ w t ≤ 1/2) →
      ∃ s : ℕ → ℝ, (∀ t < n, s t = 1 ∨ s t = -1) ∧
        ∀ p q : ℕ, p < q → q ≤ n →
          (∑ t ∈ Finset.Ico p q, s t * w t) ≤ G ∧
          ∀ i ≤ k, (∑ t ∈ Finset.Ico p q, if e t = i then -(s t * w t) else 0) ≤ G) ↔
    (∀ (k n : ℕ) (e : ℕ → ℕ) (w : ℕ → ℝ),
      (∀ t < n, e t < k ∧ 0 ≤ w t ∧ w t ≤ 1/2) →
      ∃ (s x : ℕ → ℝ) (y : ℕ → ℕ → ℝ),
        (∀ t < n, (s t = 1 ∨ s t = -1) ∧ x (t+1)-x t = s t*w t ∧
          ∀ i < k, y i (t+1)-y i t = if e t = i then -(s t*w t) else 0) ∧
        (∀ t ≤ n, (0 ≤ x t ∧ x t ≤ G) ∧ ∀ i < k, 0 ≤ y i t ∧ y i t ≤ G) ∧
        x 0 + ∑ i ∈ Finset.range k, y i 0 ≤ k*G/2) := by
  classical
  constructor
  swap
  · intro h k n e w he
    obtain ⟨s,x,y,hstep,hbox,_⟩ := h (k+1) n e w
      (fun t ht => ⟨Nat.lt_succ_of_le (he _ ht).1,(he _ ht).2⟩)
    refine ⟨s,fun t ht => (hstep t ht).1,?_⟩
    intro p q hpq hq
    have ps (v z : ℕ → ℝ) (hh : ∀ t < n, z (t+1) - z t = v t)
        (hf : ∀ t ≤ n, 0 ≤ z t ∧ z t ≤ G) :
        (∑ t ∈ Finset.Ico p q, v t) ≤ G := by
      have heq : (∑ t ∈ Finset.Ico p q, v t) =
          ∑ t ∈ Finset.Ico p q, (z (t+1) - z t) := by
        exact Finset.sum_congr rfl fun t ht =>
          (hh t ((Finset.mem_Ico.mp ht).2.trans_le hq)).symm
      rw [heq,Finset.sum_Ico_eq_sub _ hpq.le, Finset.sum_range_sub,Finset.sum_range_sub]
      linarith [(hf q hq).2,(hf p (hpq.le.trans hq)).1]
    refine ⟨ps _ x (fun t ht => (hstep t ht).2.1) (fun t ht => (hbox t ht).1),?_⟩
    intro i hi
    exact ps _ (y i) (fun t ht => (hstep t ht).2.2 i (Nat.lt_succ_of_le hi))
      (fun t ht => (hbox t ht).2 i (Nat.lt_succ_of_le hi))
  intro h
  let Good := fun b : ℝ => ∀ (k n : ℕ) (e : ℕ → ℕ) (w : ℕ → ℝ),
      (∀ t < n, e t < k ∧ 0 ≤ w t ∧ w t ≤ 1/2) →
      ∃ (s x : ℕ → ℝ) (y : ℕ → ℕ → ℝ),
        (∀ t < n, (s t = 1 ∨ s t = -1) ∧ x (t+1)-x t = s t*w t ∧
          ∀ i < k, y i (t+1)-y i t = if e t = i then -(s t*w t) else 0) ∧
        (∀ t ≤ n, (0 ≤ x t ∧ x t ≤ b) ∧ ∀ i < k, 0 ≤ y i t ∧ y i t ≤ G)
  have base : Good G := by
    intro k n e w he
    let v := fun t i => if i = k then w t else if e t = i then -w t else 0
    have hz (t : ℕ) (ht : t < n) : ∑ i ∈ Finset.range (k+1), v t i = 0 := by
      rw [Finset.sum_range_succ]
      have ha : (∑ i ∈ Finset.range k, v t i) =
          ∑ i ∈ Finset.range k, if e t = i then -w t else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [v, if_neg (ne_of_lt (Finset.mem_range.mp hi))]
      rw [ha]
      simp [v,(he t ht).1]
    have rep (m : ℕ) : ∃ s : ℕ → ℝ, (∀ t < m*n, s t = 1 ∨ s t = -1) ∧
        ∀ i < k+1, ∀ p q : ℕ, p < q → q ≤ m*n →
          (∑ t ∈ Finset.Ico p q, s t * v (t % n) i) ≤ G := by
      have hw (t : ℕ) (ht : t < m*n) :
          e (t%n) ≤ k ∧ 0 ≤ w (t%n) ∧ w (t%n) ≤ 1/2 := by
        have hn : 0 < n := by by_contra! hh; simp [show n = 0 by omega] at ht
        have h1 := he _ (Nat.mod_lt t hn)
        exact ⟨h1.1.le,h1.2⟩
      obtain ⟨s,hs,hg⟩ := h k (m*n) (fun t => e (t%n)) (fun t => w (t%n)) hw
      refine ⟨s,hs,?_⟩
      intro i hi p q hpq hq
      by_cases h1 : i = k
      · subst i
        simpa [v] using (hg p q hpq hq).1
      have ha := (hg p q hpq hq).2 i (by omega)
      simpa [v,h1,mul_ite] using ha
    obtain ⟨s,hs,z,hz',hzs⟩ := prefix_two_sparse_balanced_repetition (k+1) n v G hG hz rep
    refine ⟨s,z k,z,?_,fun t ht =>
      ⟨hz' k (by omega) t ht,fun i hi => hz' i (by omega) t ht⟩⟩
    intro t ht
    refine ⟨hs t ht,by simpa [v] using hzs k (by omega) t ht,?_⟩
    intro i hi
    simpa [v,ne_of_lt hi,mul_ite] using hzs i (by omega) t ht
  intro k n e w he
  by_contra no
  have bad (s x : ℕ → ℝ) (y : ℕ → ℕ → ℝ)
      (hstep : ∀ t < n, (s t = 1 ∨ s t = -1) ∧ x (t+1)-x t = s t*w t ∧
        ∀ i < k, y i (t+1)-y i t = if e t = i then -(s t*w t) else 0)
      (hbox : ∀ t ≤ n, (0 ≤ x t ∧ x t ≤ G) ∧ ∀ i < k, 0 ≤ y i t ∧ y i t ≤ G) :
      k*G/2 < x 0 + ∑ i ∈ Finset.range k, y i 0 :=
    lt_of_not_ge fun hn => no ⟨s,x,y,hstep,hbox,hn⟩
  obtain ⟨a,ha,hbar⟩ := pb_barrier k n e w G bad

  have shrink (b : ℝ) (hb : b ≤ G) (hg : Good b) : Good (b-(2*a-k*G)) := by
    intro l r f u hf
    let L := n+1
    have hl : 0 < L := Nat.zero_lt_succ _
    let N := r*L+n
    let E := fun t : ℕ => if t%L = n then f (t/L) + k else e (t%L)
    let W := fun t : ℕ => if t%L = n then u (t/L) else w (t%L)
    have hbig (t : ℕ) (ht : t < N) : E t < l+k ∧ 0 ≤ W t ∧ W t ≤ 1/2 := by
      dsimp only [E,W]
      have hlt : t%L < n+1 := Nat.mod_lt _ hl
      split
      · rename_i htn
        have hr : t/L < r := by
          by_contra! hc
          have hh := Nat.mul_le_mul_left L hc
          have h0 := Nat.mod_add_div t L
          unfold N at ht
          rw [Nat.mul_comm r L] at ht
          omega
        exact ⟨Nat.add_lt_add_right (hf _ hr).1 _,(hf _ hr).2⟩
      · rename_i htn
        have hh := he (t%L) (by omega)
        exact ⟨by have := hh.1; omega,hh.2⟩
    obtain ⟨s,x,y,hstep,hbox⟩ := hg (l+k) N E W hbig
    let X := fun p => x (p*L) + (∑ i ∈ Finset.range k, y i (p*L)) - a
    let Y := fun i p => y (i+k) (p*L)
    let S := fun p => s (p*L+n)
    have hlen (p : ℕ) (hp : p ≤ r) : p*L+n ≤ N := Nat.add_le_add_right
      (Nat.mul_le_mul_right L hp) n
    have inner (p j : ℕ) (hj : j < n) :
        E (p*L+j) = e j ∧ W (p*L+j) = w j := by
      have hj' : j < L := Nat.lt_succ_of_lt hj
      have hm : (p*L+j)%L = j := by
        rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hj']
      simp [E,W,hm,ne_of_lt hj]
    refine ⟨S,X,Y,?_,?_⟩
    · intro p hp
      have hout : p*L+n < N := Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hp hl) n
      have hm : (p*L+n)%L = n := by
        rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (show n < L by omega)]
      have hd : (p*L+n)/L = p := by
        rw [Nat.add_comm,Nat.add_mul_div_right _ _ hl,Nat.div_eq_of_lt (show n < L by omega),zero_add]
      have hh := hstep _ hout
      have hhE : E (p*L+n) = f p+k := by simp [E,hm,hd]
      have hhW : W (p*L+n) = u p := by simp [W,hm,hd]
      rw [hhE,hhW] at hh
      have const (j : ℕ) (hj : j ≤ n) :
          x (p*L+j) + (∑ i ∈ Finset.range k, y i (p*L+j)) =
            x (p*L) + (∑ i ∈ Finset.range k, y i (p*L)) ∧
          ∀ i < l, y (i+k) (p*L+j) = y (i+k) (p*L) := by
        induction j with
        | zero => simp
        | succ j ih =>
          have hi := ih (by omega)
          have hv := hstep (p*L+j) (by omega)
          rw [(inner p j hj).1] at hv
          have hsum : (∑ i ∈ Finset.range k, y i (p*L+j+1)) -
              (∑ i ∈ Finset.range k, y i (p*L+j)) =
              -(s (p*L+j)*W (p*L+j)) := by
            rw [← Finset.sum_sub_distrib]
            calc
              _ = ∑ i ∈ Finset.range k, if e j = i then -(s (p*L+j)*W (p*L+j)) else 0 :=
                Finset.sum_congr rfl fun i hi' => hv.2.2 i (by have := Finset.mem_range.mp hi'; omega)
              _ = _ := by simp [(he j hj).1]
          rw [← Nat.add_assoc]
          constructor
          · linarith [hi.1,hv.2.1]
          intro i hii
          have hh' := hv.2.2 (i+k) (by omega)
          rw [if_neg (show e j ≠ i+k by have := (he j hj).1; omega)] at hh'
          linarith [hi.2 i hii]
      have htail : (∑ i ∈ Finset.range k, y i (p*L+n+1)) =
          ∑ i ∈ Finset.range k, y i (p*L+n) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hh' := hh.2.2 i (by omega)
        rw [if_neg (show f p+k ≠ i by omega)] at hh'
        exact sub_eq_zero.mp hh'
      have hp' : (p+1)*L = p*L+n+1 := by rw [Nat.succ_mul]; unfold L; omega
      refine ⟨hh.1,?_,?_⟩
      · dsimp only [X,S]
        rw [hp',htail]
        linarith [(const n le_rfl).1,hh.2.1]
      intro i hi
      dsimp only [Y,S]
      rw [hp',← (const n le_rfl).2 i hi]
      simpa using hh.2.2 (i+k) (by omega)
    · intro p hp
      have hlen' := hlen p hp
      have h0 := hbox (p*L) (by omega)
      refine ⟨?_,fun i hi => h0.2 (i+k) (by omega)⟩
      let s' := fun j => s (p*L+j)
      let x' := fun j => x (p*L+j)
      let y' := fun i j => y i (p*L+j)
      have sm (j : ℕ) (hj : j < n) : (s' j = 1 ∨ s' j = -1) ∧
          x' (j+1) - x' j = s' j * w j ∧
          ∀ i < k, y' i (j+1) - y' i j = if e j = i then -(s' j * w j) else 0 := by
        have hh := hstep (p*L+j) (by omega)
        rw [(inner p j hj).1,(inner p j hj).2] at hh
        dsimp only [s',x',y']
        rw [← Nat.add_assoc]
        exact ⟨hh.1,hh.2.1,fun i hi => hh.2.2 i (by omega)⟩
      have bx (j : ℕ) (hj : j ≤ n) :
          (0 ≤ x' j ∧ x' j ≤ b) ∧ ∀ i < k, 0 ≤ y' i j ∧ y' i j ≤ G := by
        have hh := hbox (p*L+j) (by omega)
        exact ⟨hh.1,fun i hi => hh.2 i (by omega)⟩
      have hlow := hbar s' x' y' sm (fun j hj =>
        ⟨⟨(bx j hj).1.1,(bx j hj).1.2.trans hb⟩,(bx j hj).2⟩)
      have hhigh : a ≤ (b-x' 0) + ∑ i ∈ Finset.range k, (G-y' i 0) := by
        refine hbar (fun j => -s' j) (fun j => b-x' j) (fun i j => G-y' i j) ?_ ?_
        · intro j hj
          have h1 := sm j hj
          refine ⟨?_,?_,?_⟩
          · rcases h1.1 with h'|h' <;> simp [h']
          · linarith [h1.2.1]
          intro i hi
          have hy := h1.2.2 i hi
          split_ifs at hy ⊢ <;> linarith
        · intro j hj
          have hh := bx j hj
          refine ⟨⟨by linarith [hh.1.2],by linarith [hh.1.1]⟩,?_⟩
          intro i hi
          constructor <;> linarith [(hh.2 i hi).1,(hh.2 i hi).2]
      rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hhigh
      simp only [x',y',Nat.add_zero] at hhigh hlow
      dsimp only [X]
      constructor <;> linarith
  have hpos : 0 < 2*a-k*G := by linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (G/(2*a-k*G))
  have iter (t : ℕ) : Good (G - t*(2*a-k*G)) := by
    induction t with
    | zero => simpa using base
    | succ t ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← sub_sub]
      exact shrink _ (sub_le_self _ (mul_nonneg (Nat.cast_nonneg t) hpos.le)) ih
  obtain ⟨s,x,y,_,hb⟩ := iter m 0 0 (fun _ => 0) (fun _ => 0) (fun t ht => (Nat.not_lt_zero _ ht).elim)
  linarith [(hb 0 le_rfl).1.1,(hb 0 le_rfl).1.2,(div_lt_iff₀ hpos).mp hm]
