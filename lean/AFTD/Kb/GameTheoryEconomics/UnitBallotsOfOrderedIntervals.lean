import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BordaScore
import AFTD.Kb.GameTheoryEconomics.UnitBallotsOfTransferKeys
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# unit_ballots_of_ordered_intervals

Topic: social_choice   Node: 71d10b2dcc1b

Provenance: helper lemma. OP-3476, arXiv:2612.15764 §10, Conjecture 1, https://arxiv.org/pdf/2612.15764#page=17. Sufficient condition using the transfer keys from the one-sided deviation result. Rows and columns are two disjoint groups of candidates.

Let d be a vector of natural numbers indexed by Fin n. Let A and B inject Fin k and Fin m into Fin n with disjoint images. Two nondecreasing natural sequences s,t on Fin k with s ≤ t specify cells (i,j) for j in Fin m and s(i) ≤ j < t(i). In every such cell require A(i) < B(j). At A(i), d equals the index plus the number of cells in row i. At B(j) the score d plus the number of cells in column j equals the index. Elsewhere d equals the index. Then there are three linear ballots given by permutations of the n candidates, with smaller rank preferred, such that for each ordered pair of distinct candidates some ballot prefers the first to the second, and the sum over ballots of the number ranked below x is n minus one plus d(x) for every x.
-/

private theorem unit_interval_key {n k m : ℕ} (A : Fin k ↪ Fin n) (B : Fin m ↪ Fin n)
    (hAB : ∀ i j, A i ≠ B j) (s : Fin k → ℕ) (hs : Monotone s) :
    ∃ F : Fin n → ℤ, Function.Injective F ∧ StrictMono (F ∘ A) ∧ StrictMono (F ∘ B) ∧
      (∀ i j, F (B j) < F (A i) ↔ j.val < s i) ∧
      (∀ x, x ∉ Set.range A → x ∉ Set.range B → F x = -(x.val:ℤ)-1) ∧
      (∀ i, 0 ≤ F (A i)) ∧ (∀ j, 0 ≤ F (B j)) := by
  classical
  let a (i : Fin k) : ℤ := (s i : ℤ) * (k+1) + i.val + 1
  let b (j : Fin m) : ℤ := ((j.val : ℤ)+1) * (k+1)
  have existsF : ∀ x : Fin n, ∃ y : ℤ,
      (∀ i, A i = x → y = a i) ∧ (∀ j, B j = x → y = b j) ∧
      (x ∉ Set.range A → x ∉ Set.range B → y = -(x.val:ℤ)-1) := by
    intro x
    by_cases hx : x ∈ Set.range A
    · obtain ⟨i,rfl⟩ := hx
      exact ⟨a i, fun l e => congrArg a (A.injective e.symm),
        fun j e => (hAB i j e.symm).elim,fun h => (h ⟨i,rfl⟩).elim⟩
    by_cases hy : x ∈ Set.range B
    · obtain ⟨j,rfl⟩ := hy
      exact ⟨b j, fun i e => (hAB i j e).elim,
        fun l e => congrArg b (B.injective e.symm),fun _ h => (h ⟨j,rfl⟩).elim⟩
    exact ⟨_,fun i e => (hx ⟨i,e⟩).elim,fun j e => (hy ⟨j,e⟩).elim,fun _ _ => rfl⟩
  choose F hF using existsF
  have ha (i) : F (A i) = a i := (hF _).1 i rfl
  have hb (j) : F (B j) = b j := (hF _).2.1 j rfl
  have hz (x) := (hF x).2.2
  have h₁ : StrictMono (F ∘ A) := by
    intro i l il
    simp only [Function.comp_apply,ha,a]
    have := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (hs il.le))
      (show (0 : ℤ) ≤ k+1 by omega)
    omega
  have h₂ : StrictMono (F ∘ B) := by
    intro j l jl
    simp only [Function.comp_apply,hb,b]
    exact mul_lt_mul_of_pos_right (by omega) (by omega)
  have h₃ (i j) : (F (B j) < F (A i) ↔ j.val < s i) ∧ F (A i) ≠ F (B j) := by
    rw [ha,hb]
    dsimp [a,b]
    by_cases e : j.val < s i
    · have := mul_le_mul_of_nonneg_right (show (j.val : ℤ)+1 ≤ s i by omega)
        (show (0 : ℤ) ≤ k+1 by omega)
      omega
    · have := mul_le_mul_of_nonneg_right (show (s i : ℤ) ≤ j.val by omega)
        (show (0 : ℤ) ≤ k+1 by omega)
      rw [add_mul,one_mul]
      omega
  have pa (i) : 0 ≤ F (A i) := by rw [ha]; unfold a; positivity
  have pb (j) : 0 ≤ F (B j) := by rw [hb]; unfold b; positivity
  refine ⟨F,?_,h₁,h₂,fun i j => (h₃ i j).1,hz,pa,pb⟩
  intro x y e
  by_cases hx : x ∈ Set.range A
  · obtain ⟨i,rfl⟩ := hx
    by_cases hy : y ∈ Set.range A
    · obtain ⟨l,rfl⟩ := hy
      exact congrArg A (h₁.injective e)
    by_cases hy' : y ∈ Set.range B
    · obtain ⟨j,rfl⟩ := hy'
      exact ((h₃ i j).2 e).elim
    have := pa i
    rw [hz y hy hy'] at e
    omega
  by_cases hx' : x ∈ Set.range B
  · obtain ⟨j,rfl⟩ := hx'
    by_cases hy : y ∈ Set.range A
    · obtain ⟨i,rfl⟩ := hy
      exact ((h₃ i j).2 e.symm).elim
    by_cases hy' : y ∈ Set.range B
    · obtain ⟨l,rfl⟩ := hy'
      exact congrArg B (h₂.injective e)
    have := pb j
    rw [hz y hy hy'] at e
    omega
  rw [hz x hx hx'] at e
  by_cases hy : y ∈ Set.range A
  · obtain ⟨i,rfl⟩ := hy
    have := pa i
    omega
  by_cases hy' : y ∈ Set.range B
  · obtain ⟨j,rfl⟩ := hy'
    have := pb j
    omega
  rw [hz y hy hy'] at e
  omega

private theorem unit_interval_count {n k : ℕ} (A : Fin k ↪ Fin n)
    (p : Fin n → Prop) [DecidablePred p] (q : Fin k → Prop) [DecidablePred q]
    (hm : ∀ i, p (A i) ↔ q i) (hc : ∀ x, p x → x ∈ Set.range A) :
    (∑ x, if p x then (1:ℤ) else 0) = (Finset.univ.filter q).card := by
  rw [← Finset.sum_boole]
  symm
  apply Fintype.sum_of_injective A A.injective
  · exact fun i hi => if_neg (fun pi => hi (hc _ pi))
  · intro i
    simp [hm]

theorem unit_ballots_of_ordered_intervals (n k m : ℕ) (d : Fin n → ℕ)
    (A : Fin k ↪ Fin n) (B : Fin m ↪ Fin n) (hAB : ∀ i j, A i ≠ B j)
    (s t : Fin k → ℕ) (hs : Monotone s) (ht : Monotone t) (hst : ∀ i, s i ≤ t i)
    (ho : ∀ i j, s i ≤ (j : Fin m).val → j.val < t i → A i < B j)
    (ha : ∀ i, d (A i) = (A i).val +
        (Finset.univ.filter fun j : Fin m => s i ≤ j.val ∧ j.val < t i).card)
    (hb : ∀ j, d (B j) +
        (Finset.univ.filter fun i : Fin k => s i ≤ (j : Fin m).val ∧ j.val < t i).card = (B j).val)
    (hz : ∀ x, x ∉ Set.range A → x ∉ Set.range B → d x = x.val) :
    ∃ P : Fin 3 → Equiv.Perm (Fin n),
      (∀ x y : Fin n, x ≠ y → ∃ v : Fin 3, P v x < P v y) ∧
      ∀ x : Fin n, borda_score 3 n P x = n - 1 + d x := by
  classical
  obtain ⟨l,il,la,lb,lc,lz,lp,lq⟩ := unit_interval_key A B hAB t ht
  obtain ⟨h,ih,ha',hb',hc,hhz,hp,hq⟩ := unit_interval_key A B hAB s hs
  have c (i j) : h (A i) < h (B j) ↔ s i ≤ j.val := by
    have := hc i j
    have := ih.ne (hAB i j)
    omega
  have e (i j) : l (B j) < l (A i) ∧ h (A i) < h (B j) ↔ s i ≤ j.val ∧ j.val < t i :=
    by rw [lc,c,and_comm]
  have matchAB (x y) (u : l y < l x) (v : h x < h y) :
      x ∈ Set.range A ∧ y ∈ Set.range B := by
    by_cases xa : x ∈ Set.range A
    · obtain ⟨i,rfl⟩ := xa
      refine ⟨⟨i,rfl⟩,?_⟩
      by_cases ya : y ∈ Set.range A
      · obtain ⟨r,rfl⟩ := ya
        exact ((la.lt_iff_lt.mp u).asymm (ha'.lt_iff_lt.mp v)).elim
      by_contra yb
      rw [hhz _ ya yb] at v
      have := hp i
      omega
    by_cases xb : x ∈ Set.range B
    · obtain ⟨j,rfl⟩ := xb
      by_cases ya : y ∈ Set.range A
      · obtain ⟨i,rfl⟩ := ya
        have := (hc i j).mp v
        exact (u.asymm ((lc i j).mpr (by have := hst i; omega))).elim
      by_cases yb : y ∈ Set.range B
      · obtain ⟨r,rfl⟩ := yb
        exact ((lb.lt_iff_lt.mp u).asymm (hb'.lt_iff_lt.mp v)).elim
      rw [hhz _ ya yb] at v
      have := hq j
      omega
    rw [lz _ xa xb] at u
    by_cases ya : y ∈ Set.range A
    · obtain ⟨i,rfl⟩ := ya
      have := lp i
      omega
    by_cases yb : y ∈ Set.range B
    · obtain ⟨j,rfl⟩ := yb
      have := lq j
      omega
    rw [lz _ ya yb] at u
    rw [hhz _ xa xb,hhz _ ya yb] at v
    omega
  have out (x) (hx : x ∉ Set.range A) (y) : ¬ (l y < l x ∧ h x < h y) :=
    fun p => hx (matchAB x y p.1 p.2).1
  have inc (x) (hx : x ∉ Set.range B) (y) : ¬ (l x < l y ∧ h y < h x) :=
    fun p => hx (matchAB y x p.1 p.2).2
  apply unit_ballots_of_transfer_keys n d l h il ih
  · intro x y u v
    obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := matchAB x y u v
    exact (e i j).mp ⟨u,v⟩ |>.elim (ho i j)
  intro x
  rw [Finset.sum_sub_distrib]
  by_cases xa : x ∈ Set.range A
  · obtain ⟨i,rfl⟩ := xa
    have nb : A i ∉ Set.range B := by rintro ⟨j,p⟩; exact hAB i j p.symm
    rw [unit_interval_count B (fun y => l y < l (A i) ∧ h (A i) < h y)
      (fun j => s i ≤ j.val ∧ j.val < t i) (e i) (fun _ r => (matchAB _ _ r.1 r.2).2)]
    simp [inc _ nb,ha]
  by_cases xb : x ∈ Set.range B
  · obtain ⟨j,rfl⟩ := xb
    rw [unit_interval_count A (fun y => l (B j) < l y ∧ h y < h (B j))
      (fun i => s i ≤ j.val ∧ j.val < t i) (fun i => e i j) (fun _ r => (matchAB _ _ r.1 r.2).1)]
    simp only [out _ xa,if_false,Finset.sum_const_zero]
    have := hb j
    omega
  simp [inc _ xb,out _ xa,hz x xa xb]
