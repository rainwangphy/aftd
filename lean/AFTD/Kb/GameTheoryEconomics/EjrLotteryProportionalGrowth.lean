import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MinimaxMinimax

/-!
# ejr_lottery_proportional_growth

Topic: social_choice   Node: 4612e314f600

Provenance: original. Related work: OP-22, IN-3380. A randomized relaxation of the question in arXiv:2007.01795 §7.1 Q2. Compare the fixed-size definitions of fractional AJR and AJR+ in arXiv:2608.01830 pp. 6–8 and the one-outcome average fair share condition discussed there, as well as proportional rankings in arXiv:1612.01434. This is one distribution for the entire ranking. It implies no ex-post guarantee on any sampled permutation. Uses the ordered-field minimax theorem already in the knowledge base.

For any approval profile with n positive voters and m candidates there are nonnegative rational weights on all permutations assigning ranks to candidates, summing to one. For every k ≤ m, j ≤ k, and voter set G, suppose some candidate approved by every member of G has rank at least k in at least one positive-weight permutation. Let U(t) be the weighted expectation of the sum over G of the number of approved candidates with rank below t. Then n U(k) is at least n U(j) plus (k−j) times the square of the size of G.
-/

namespace EJRMix
open Finset
noncomputable section
variable {n m : ℕ}

private def val (A : Fin n → Finset (Fin m)) (G : Finset (Fin n)) (a : Fin m) : ℚ :=
  ∑ i ∈ G, if a ∈ A i then (1 : ℚ) else 0



private lemma ratesDual {J : Type} [Fintype J] [Nonempty J]
    (A : Fin n → Finset (Fin m)) (hn : 0 < n) (S : Finset (Fin m))
    (G : J → Finset (Fin n)) (common : ∀ j, ∃ a ∈ S, ∀ i ∈ G j, a ∈ A i)
    (y : J → ℚ) (hy : ∀ j, 0 ≤ y j) (v : ℚ)
    (upper : ∀ a ∈ S, (∑ j, ((n:ℚ) * val A (G j) a - ((G j).card:ℚ)^2) * y j) ≤ v) :
    0 ≤ v := by
  classical
  let X (i : Fin n) := ∑ j, if i ∈ G j then y j else 0
  let T := ∑ j, ((G j).card:ℚ)^2 * y j
  have nn (i : Fin n) (j : J) : (0:ℚ) ≤ if i ∈ G j then y j else 0 := by
    split
    · exact hy j
    · exact le_rfl
  have xn (i : Fin n) : 0 ≤ X i := sum_nonneg fun j _ => nn i j
  have exch (f : Fin n → ℚ) :
      (∑ i, f i * X i) = ∑ j, (∑ i ∈ G j, f i) * y j := by
    simp only [X, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← sum_filter, sum_mul]
    simp
  have row (j : J) : (n:ℚ) * (∑ i ∈ G j, X i) ≤ v + T := by
    obtain ⟨a,ha,hg⟩ := common j
    let f (i : Fin n) := if a ∈ A i then (1:ℚ) else 0
    have small : (∑ i ∈ G j, X i) ≤ ∑ i, f i * X i := by
      calc
        _ = ∑ i ∈ G j, f i * X i := sum_congr rfl fun i hi => by simp [f, hg i hi]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
          mul_nonneg (by unfold f; split <;> norm_num) (xn i)
    apply (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α := ℚ) n)).trans
    rw [exch]
    apply sub_le_iff_le_add.mp
    change (n:ℚ) * (∑ k, val A (G k) a * y k) - T ≤ v
    simpa only [T, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum] using upper a ha
  have pos : 0 ≤ v + T := by
    let j : J := Classical.arbitrary J
    exact le_trans (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun i _ => xn i)) (row j)
  have cost (j : J) :
      (n:ℚ) * (((G j).card:ℚ)^2 * y j) ≤ (v + T) * ((∑ i ∈ G j, (X i)⁻¹) * y j) := by
    rcases (hy j).eq_or_lt with hz | hz
    · simp [← hz]
    have xp (i : Fin n) (hi : i ∈ G j) : 0 < X i := by
      apply lt_of_lt_of_le hz
      have h := single_le_sum (f := fun k => if i ∈ G k then y k else 0)
        (fun k _ => nn i k) (mem_univ j)
      simpa only [X, if_pos hi] using h
    have sq : ((G j).card:ℚ)^2 ≤ (∑ i ∈ G j, X i) * (∑ i ∈ G j, (X i)⁻¹) := by
      have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (G j)
        (r := fun _ => (1:ℚ)) (f := X) (g := fun i => (X i)⁻¹)
        (fun i _ => xn i) (fun i _ => inv_nonneg.mpr (xn i))
        (fun i hi => by simp [(xp i hi).ne'])
      simpa only [sum_const, nsmul_eq_mul, mul_one] using h
    calc
      _ ≤ (n:ℚ) * (((∑ i ∈ G j, X i) * (∑ i ∈ G j, (X i)⁻¹)) * y j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sq (hy j)) (Nat.cast_nonneg _)
      _ = ((n:ℚ) * (∑ i ∈ G j, X i)) * ((∑ i ∈ G j, (X i)⁻¹) * y j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (row j)
        (mul_nonneg (sum_nonneg fun i _ => inv_nonneg.mpr (xn i)) (hy j))
  have budget : (∑ j, (∑ i ∈ G j, (X i)⁻¹) * y j) ≤ (n:ℚ) := by
    rw [← exch (fun i => (X i)⁻¹)]
    calc
      _ ≤ ∑ _i : Fin n, (1:ℚ) := by
        apply sum_le_sum
        intro i _
        by_cases h : X i = 0 <;> simp [h]
      _ = _ := by simp
  have total : (n:ℚ) * T ≤ (v + T) * (n:ℚ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left budget pos)
    unfold T
    rw [mul_sum, mul_sum]
    exact sum_le_sum fun j _ => cost j
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℚ) < n)
  linarith only [total]

private lemma rates (A : Fin n → Finset (Fin m)) (hn : 0 < n)
    (S : Finset (Fin m)) (ne : S.Nonempty) :
    ∃ p : Fin m → ℚ, (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1 ∧ (∀ a ∉ S, p a = 0) ∧
      ∀ G : Finset (Fin n), (∃ a ∈ S, ∀ i ∈ G, a ∈ A i) →
        (G.card:ℚ)^2 ≤ (n:ℚ) * ∑ a, p a * val A G a := by
  classical
  obtain ⟨b,hb⟩ := ne
  let J := {G : Finset (Fin n) // ∃ a ∈ S, ∀ i ∈ G, a ∈ A i}
  let : Nonempty ↥S := ⟨⟨b,hb⟩⟩
  let : Nonempty J := ⟨⟨∅,b,hb,by simp⟩⟩
  let M (a : ↥S) (j : J) := (n:ℚ) * val A j.1 a.1 - (j.1.card:ℚ)^2
  obtain ⟨x,y,v,hx,sx,hy,_,lower,upper⟩ := Minimax.minimax M
  have vn : 0 ≤ v := ratesDual A hn S (fun j : J => j.1) (fun j => j.2)
    y hy v (fun a ha => upper ⟨a,ha⟩)
  let p (a : Fin m) := ∑ c : ↥S, if c.1 = a then x c else 0
  have trans (f : Fin m → ℚ) :
      (∑ a, p a * f a) = ∑ c : ↥S, x c * f c.1 := by
    simp only [p, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simp
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro a
    apply sum_nonneg
    intro c _
    split
    · exact hx c
    · exact le_rfl
  · simpa only [mul_one, sx] using trans (fun _ => 1)
  · intro a ha
    unfold p
    apply sum_eq_zero
    intro c _
    exact if_neg (show c.1 ≠ a from fun e => ha (e ▸ c.2))
  intro G hg
  rw [trans (val A G)]
  have h := vn.trans (lower ⟨G,hg⟩)
  change 0 ≤ ∑ a : ↥S, x a * ((n:ℚ) * val A G a.1 - (G.card:ℚ)^2) at h
  have he (a : ↥S) : x a * ((n:ℚ) * val A G a.1 - (G.card:ℚ)^2) =
      (n:ℚ) * (x a * val A G a.1) - x a * (G.card:ℚ)^2 := by ring
  simp only [he, sum_sub_distrib, ← mul_sum, ← sum_mul, sx, one_mul] at h
  exact sub_nonneg.mp h

private def active (x : Fin m → ℚ) := univ.filter (fun a => x a < 1)

private def gain (A : Fin n → Finset (Fin m)) (x y : Fin m → ℚ) (d : ℚ) :=
  ∀ G : Finset (Fin n), (∃ a, y a < 1 ∧ ∀ i ∈ G, a ∈ A i) →
    (n:ℚ)*(∑ a, x a * val A G a) + d*(G.card:ℚ)^2 ≤ (n:ℚ)*(∑ a, y a * val A G a)

private lemma tick (A : Fin n → Finset (Fin m)) (hn : 0 < n) (x : Fin m → ℚ)
    (bound : ∀ a, x a ≤ 1) (d : ℚ) (hd : 0 < d) (space : (∑ a, x a) + d ≤ m) :
    ∃ z : Fin m → ℚ, ∃ e : ℚ, x ≤ z ∧ (∀ a, z a ≤ 1) ∧
      (∑ a, z a) = (∑ a, x a) + e ∧ 0 < e ∧ e ≤ d ∧
      (e = d ∨ (active z).card < (active x).card) ∧ gain A x z e := by
  have ne : (active x).Nonempty := by
    by_contra miss
    have full : ∀ a, x a = 1 := by
      intro a
      exact le_antisymm (bound a) (not_lt.mp (fun lt => miss ⟨a,mem_filter.mpr ⟨mem_univ _,lt⟩⟩))
    have : (∑ a, x a) = (m:ℚ) := by simp [full]
    linarith
  obtain ⟨p,nn,total,off,g⟩ := rates A hn (active x) ne
  let T := univ.filter fun a => 0 < p a
  have pne : T.Nonempty := by
    by_contra h
    have eq : ∀ a, p a = 0 := by
      intro a
      exact le_antisymm (not_lt.mp fun l => h ⟨a,mem_filter.mpr ⟨mem_univ _,l⟩⟩) (nn a)
    simp [eq] at total
  let r := fun a => (1-x a)/p a
  obtain ⟨b,hb,minb⟩ := exists_min_image T r pne
  have bp := (mem_filter.mp hb).2
  have xb : x b < 1 := (mem_filter.mp
    (show b ∈ active x from Classical.byContradiction fun h => bp.ne' (off b h))).2
  let e := min d (r b)
  let z := fun a => x a + e*p a
  have ep : 0 < e := lt_min hd (div_pos (sub_pos.mpr xb) bp)
  have le : x ≤ z := fun a => le_add_of_nonneg_right (mul_nonneg ep.le (nn a))
  have cost : (∑ a, z a) = (∑ a, x a) + e := by simp only [z,sum_add_distrib,← mul_sum,total,mul_one]
  refine ⟨z,e,le,?_,cost,ep,min_le_left ..,?_,?_⟩
  · intro a
    rcases (nn a).eq_or_lt with h|h
    · simpa only [z,← h,mul_zero,add_zero] using bound a
    have rle : e ≤ r a := (min_le_right ..).trans (minb a (mem_filter.mpr ⟨mem_univ _,h⟩))
    dsimp only [z]
    linarith only [(le_div_iff₀ h).mp rle]
  · rcases le_total d (r b) with h|h
    · exact Or.inl (min_eq_left h)
    have top : z b = 1 := by
      dsimp only [z,e]
      rw [min_eq_right h]
      unfold r
      rw [div_mul_cancel₀ _ bp.ne']
      ring
    right
    apply card_lt_card
    refine ⟨?_,fun rev => ?_⟩
    · intro a ha
      exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (le a) (mem_filter.mp ha).2⟩
    have hb' : b ∈ active z := rev (mem_filter.mpr ⟨mem_univ _,xb⟩)
    exact top.not_lt (mem_filter.mp hb').2
  · rintro G ⟨a,lt,all⟩
    have ok := g G ⟨a,mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (le a) lt⟩,all⟩
    simp only [z,add_mul,mul_assoc e,sum_add_distrib,← mul_sum univ _ e]
    linarith only [mul_le_mul_of_nonneg_left ok ep.le]

private lemma interval (A : Fin n → Finset (Fin m)) (hn : 0 < n) (x : Fin m → ℚ)
    (bound : ∀ a, x a ≤ 1) (d : ℚ) (hd : 0 < d) (space : (∑ a, x a) + d ≤ m) :
    ∃ z : Fin m → ℚ, x ≤ z ∧ (∀ a, z a ≤ 1) ∧
      (∑ a, z a) = (∑ a, x a) + d ∧ gain A x z d := by
  induction size : (active x).card using Nat.strong_induction_on generalizing x d with
  | h k ih =>
    obtain ⟨z,e,xz,zb,sz,ep,ed,term,g⟩ := tick A hn x bound d hd space
    rcases ed.eq_or_lt with rfl|hlt
    · exact ⟨z,xz,zb,sz,g⟩
    have less := (term.resolve_left hlt.ne).trans_eq size
    obtain ⟨u,zu,ub,su,gu⟩ := ih _ less z zb (d-e) (sub_pos.mpr hlt)
      (by linarith only [sz,space]) rfl
    refine ⟨u,xz.trans zu,ub,by linarith only [su,sz],?_⟩
    rintro G ⟨a,h,ok⟩
    linarith only [g G ⟨a,lt_of_le_of_lt (zu a) h,ok⟩,gu G ⟨a,h,ok⟩]

private lemma path (A : Fin n → Finset (Fin m)) (hn : 0 < n) (l : ℕ) (hl : l ≤ m) :
    ∃ x : ℕ → Fin m → ℚ, (∀ a, x 0 a = 0) ∧
      (∀ k, k < l → ∀ a, x k a ≤ x (k+1) a) ∧
      (∀ k, k ≤ l → (∑ a, x k a) = k) ∧ (∀ a, x l a ≤ 1) ∧
      ∀ k ≤ l, ∀ j ≤ k, gain A (x j) (x k) ((k:ℚ)-j) := by
  induction l with
  | zero =>
    refine ⟨fun _ _ => 0,fun a => rfl,by intros; omega,?_,by simp,?_⟩
    · intro k hk
      simp [show k = 0 by omega]
    intro k hk j hj
    simp [gain,show k = 0 by omega,show j = 0 by omega]
  | succ l ih =>
    obtain ⟨x,st,mn,sz,bd,g⟩ := ih (by omega)
    obtain ⟨z,lz,zb,cost,gz⟩ := interval A hn (x l) bd 1 zero_lt_one
      (by rw [sz _ le_rfl]; exact_mod_cast hl)
    let y := fun k => if k = l+1 then z else x k
    have top : y (l+1) = z := if_pos rfl
    have low (k) (hk : k ≤ l) : y k = x k := if_neg (by omega)
    refine ⟨y,by rw [low _ (Nat.zero_le _)]; exact st,?_,?_,by rw [top]; exact zb,?_⟩
    · intro k hk
      rw [low _ (by omega)]
      rcases eq_or_ne k l with rfl|ne
      · rw [top]; exact lz
      rw [low _ (by omega)]
      exact mn k (by omega)
    · intro k hk
      rcases hk.eq_or_lt with rfl|lt
      · rw [top,cost,sz _ le_rfl,Nat.cast_succ]
      rw [low _ (by omega)]
      exact sz _ (by omega)
    intro k hk j hj
    rcases hk.eq_or_lt with rfl|lt
    · rw [top]
      rcases hj.eq_or_lt with rfl|lt
      · rw [top]; simp [gain]
      have jl : j ≤ l := by omega
      rw [low _ jl,Nat.cast_succ]
      rintro G ⟨a,h,ok⟩
      linarith only [g l le_rfl j jl G ⟨a,lt_of_le_of_lt (lz a) h,ok⟩,
        gz G ⟨a,h,ok⟩]
    have kl : k ≤ l := by omega
    rw [low _ kl,low _ (hj.trans kl)]
    exact g k kl j hj



private lemma lottery (A : Fin n → Finset (Fin m)) (x : ℕ → Fin m → ℚ)
    (start : ∀ a, x 0 a = 0) (mono : ∀ j, j < m → ∀ a, x j a ≤ x (j+1) a)
    (sz : ∀ j, j ≤ m → (∑ a, x j a) = j) (top : ∀ a, x m a = 1) :
    ∃ w : Equiv.Perm (Fin m) → ℚ, (∀ σ, 0 ≤ w σ) ∧ (∑ σ, w σ) = 1 ∧
      (∀ k ≤ m, ∀ a, (∑ σ, w σ * (if (σ a).val < k then (1 : ℚ) else 0)) = x k a) ∧
      ∀ k ≤ m, ∀ G : Finset (Fin n),
        (∑ σ, w σ * ∑ i ∈ G, ((A i ∩ (univ.filter fun c => (σ c).val < k)).card : ℚ)) =
          ∑ a, x k a * val A G a := by
  let M : Matrix (Fin m) (Fin m) ℚ :=
    Matrix.of fun a j => x (j.val + 1) a - x j.val a
  have hM : M ∈ doublyStochastic ℚ (Fin m) := by
    refine mem_doublyStochastic_iff_sum.mpr ⟨fun a j => sub_nonneg.mpr (mono j.val j.isLt a), ?_, ?_⟩
    · intro a
      change (∑ j : Fin m, (x (j.val + 1) a - x j.val a)) = 1
      rw [Fin.sum_univ_eq_sum_range (fun j => x (j+1) a - x j a) m,
        sum_range_sub (fun j => x j a) m, top, start, sub_zero]
    · intro j
      change (∑ a, (x (j.val + 1) a - x j.val a)) = 1
      rw [sum_sub_distrib, sz (j.val + 1) j.isLt, sz j.val j.isLt.le, Nat.cast_add, Nat.cast_one]
      ring
  obtain ⟨w, hw, hw1, he⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  have cell (a : Fin m) (j : ℕ) (hj : j < m) :
      (∑ σ, w σ * (if (σ a).val = j then (1 : ℚ) else 0)) = x (j+1) a - x j a := by
    have h := congrArg (fun T : Matrix (Fin m) (Fin m) ℚ => T a ⟨j, hj⟩) he
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Fin.ext_iff,
      M, Matrix.of_apply] using h
  have marg : ∀ k ≤ m, ∀ a, (∑ σ, w σ * (if (σ a).val < k then (1 : ℚ) else 0)) = x k a := by
    intro k hk a
    induction k with
    | zero => simp [start]
    | succ k ih =>
      have step (σ : Equiv.Perm (Fin m)) :
          (if (σ a).val < k.succ then (1 : ℚ) else 0) =
            (if (σ a).val < k then 1 else 0) + (if (σ a).val = k then 1 else 0) := by
        split_ifs <;> norm_num <;> omega
      simp_rw [step, mul_add]
      rw [sum_add_distrib, ih (Nat.le_of_succ_le hk), cell a k hk,
        add_comm (x k a), sub_add_cancel]
  refine ⟨w, hw, hw1, marg, ?_⟩
  intro k hk G
  have count (σ : Equiv.Perm (Fin m)) (i : Fin n) :
      ((A i ∩ (univ.filter fun c => (σ c).val < k)).card : ℚ) =
        ∑ a, (if (σ a).val < k then (1 : ℚ) else 0) * (if a ∈ A i then 1 else 0) := by
    rw [show A i ∩ (univ.filter fun c => (σ c).val < k) =
        univ.filter (fun c => c ∈ A i ∧ (σ c).val < k) by ext c; simp, natCast_card_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ A i <;> simp [ha]
  have groupCount (σ : Equiv.Perm (Fin m)) :
      (∑ i ∈ G, ((A i ∩ (univ.filter fun c => (σ c).val < k)).card : ℚ)) =
        ∑ a, (if (σ a).val < k then (1 : ℚ) else 0) * val A G a := by
    simp_rw [count, val, mul_sum]
    rw [sum_comm]
  simp_rw [groupCount, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_mul, marg k hk a]


end
end EJRMix

open Finset

theorem ejr_lottery_proportional_growth {n m : ℕ} (A : Fin n → Finset (Fin m)) (hn : 0 < n) :
    ∃ w : Equiv.Perm (Fin m) → ℚ, (∀ σ, 0 ≤ w σ) ∧ (∑ σ, w σ) = 1 ∧
      ∀ k ≤ m, ∀ j ≤ k, ∀ G : Finset (Fin n),
        (∃ a, (∀ i ∈ G, a ∈ A i) ∧ ∃ σ, 0 < w σ ∧ k ≤ (σ a).val) →
        let U : ℕ → ℚ := fun t => ∑ σ, w σ * ∑ i ∈ G,
          (((A i ∩ (Finset.univ.filter fun a => (σ a).val < t)).card) : ℚ)
        (n:ℚ) * U j + ((k:ℚ) - j) * (G.card:ℚ)^2 ≤ (n:ℚ) * U k := by
  obtain ⟨x,start,mono,sz,bd,g⟩ := EJRMix.path A hn m le_rfl
  have full (a) : x m a = 1 := by
    by_contra ne
    have lt := Finset.sum_lt_sum (s:=Finset.univ) (f:=x m) (g:=fun _ => 1)
      (fun b _ => bd b) ⟨a,mem_univ _,(bd a).lt_of_ne ne⟩
    simpa [sz _ le_rfl] using lt
  obtain ⟨w,nn,total,marg,grp⟩ := EJRMix.lottery A x start mono sz full
  refine ⟨w,nn,total,?_⟩
  rintro k hk j hj G ⟨a,com,σ,pos,miss⟩
  have lt : x k a < 1 := by
    rw [← total, ← marg k hk a]
    apply sum_lt_sum
    · intro τ _
      split
      · simp
      simpa using nn τ
    refine ⟨σ,mem_univ _,?_⟩
    simpa only [if_neg (not_lt.mpr miss),mul_zero] using pos
  dsimp only
  rw [grp j (hj.trans hk),grp k hk]
  exact g k hk j hj G ⟨a,lt,com⟩
