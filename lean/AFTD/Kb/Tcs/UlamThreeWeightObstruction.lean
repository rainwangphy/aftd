import AFTD.Prelude
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_three_weight_obstruction

Topic: combinatorics   Node: 338b12a89946

Provenance: original. Related work: IN-3880, OP-4544. Related work arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. The earlier signed estimate ulam_three_kernel_gap has a different hypothesis and a ratio close to six. See state/campaigns/ulam_three_anticode/harmonic.md.

Let n be a natural number at least 2^1536. Let K be any real matrix indexed by permutations of n labels. Suppose every entry is nonnegative, the quadratic form on real vectors is nonnegative, and the entry for two distinct permutations is zero whenever they have a common subsequence of length at least three. Then 101 times the sum of all entries of K is at most 301 times the sum of the diagonal entries. Symmetry and constant row sums are not assumed.
-/

namespace UHarm
open UBound Finset
noncomputable section
def H (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, 1/(k:ℝ)
variable {n : ℕ}
def X (p : Word n) (i : Fin n) : ℝ := ((pos p i:ℝ)+1/2)/(n:ℝ) - 1/2
def phi (p q : Word n) (i : Fin n) : ℝ := 1 - (X p i - X q i)^2/4
def psi (p q : Word n) (i : Fin n) : ℝ := (X p i - X q i) - 7*(X p i - X q i)^3/48
def gap (p : Word n) (i j : Fin n) : ℝ :=
  if i = j then 1 else |(pos p j:ℝ) - pos p i|
def cost (p q : Word n) (i j : Fin n) : ℝ := 2 / (gap p i j + gap q i j)

lemma phi_le (p q : Word n) (i : Fin n) : phi p q i ≤ 1 := by
  unfold phi
  exact sub_le_self _ (by positivity)

lemma xb (p q : Word n) (i : Fin n) :
    -1 ≤ X p i - X q i ∧ X p i - X q i ≤ 1 := by
  have h : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  have a : (pos p i:ℝ) < n := by exact_mod_cast (show pos p i < n from (p.symm i).isLt)
  have b : (pos q i:ℝ) < n := by exact_mod_cast (show pos q i < n from (q.symm i).isLt)
  unfold X
  constructor <;> field_simp <;> linarith [Nat.cast_nonneg (α:=ℝ) (pos p i),
    Nat.cast_nonneg (α:=ℝ) (pos q i)]

lemma ps (x : ℝ) (h : -1 ≤ x) (g : x ≤ 1) : x - 7*x^3/48 ≤ (41:ℝ)/48 := by
  have t : 0 ≤ 41 - 7*x - 7*x^2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr g) t]

lemma psi_lo (p q : Word n) (i : Fin n) : -(41:ℝ)/48 ≤ psi p q i := by
  obtain ⟨h,g⟩ := xb p q i
  have b := ps (-(X p i - X q i)) (by linarith) (by linarith)
  unfold psi
  linarith

lemma psi_hi (p q : Word n) (i : Fin n) : psi p q i ≤ (41:ℝ)/48 :=
  ps _ (xb p q i).1 (xb p q i).2

lemma gap_pos (p : Word n) (i j : Fin n) : 0 < gap p i j := by
  unfold gap
  split
  · norm_num
  rename_i ne
  refine abs_pos.mpr (sub_ne_zero.mpr ?_)
  exact_mod_cast mt (pos_inj p) (Ne.symm ne)

lemma cost_pos (p q : Word n) (i j : Fin n) : 0 < cost p q i j :=
  div_pos (by norm_num) (add_pos (gap_pos p i j) (gap_pos q i j))


lemma gap_lt {p : Word n} {i j : Fin n} (h : pos p i < pos p j) :
    gap p i j = (pos p j:ℝ) - pos p i := by
  have ne : i ≠ j := fun e => h.ne (congrArg (pos p) e)
  unfold gap
  rw [if_neg ne,abs_of_pos (sub_pos.mpr (by exact_mod_cast h))]

lemma gap_symm (p : Word n) (i j : Fin n) : gap p i j = gap p j i := by
  by_cases e : i = j
  · rw [e]
  unfold gap
  rw [if_neg e,if_neg (Ne.symm e),abs_sub_comm]

lemma sec_bound (x y : ℝ) (xl : -1 ≤ x) (xu : x ≤ 1) (yl : -1 ≤ y) (yu : y ≤ 1) :
    (((1-x^2/4)+(1-y^2/4))/2)^2 ≤ 1 - 7*(x^2+x*y+y^2)/48 := by
  have tx : 0 ≤ x^2*(1-x^2) := mul_nonneg (sq_nonneg _) (by nlinarith)
  have ty : 0 ≤ y^2*(1-y^2) := mul_nonneg (sq_nonneg _) (by nlinarith)
  linarith [sq_nonneg (x-y), sq_nonneg (x^2-y^2)]

lemma tang (d A B k : ℝ) (dp : 0 < d) (ab : A^2 ≤ B) :
    8*k*A - d*B ≤ 8*k^2*(2/d) := by
  rw [← mul_div_assoc,le_div_iff₀ dp]
  linarith [mul_le_mul_of_nonneg_left ab (sq_nonneg d),sq_nonneg (4*k-d*A)]


lemma step (p q : Word n) (i j : Fin n) (k : ℕ) (hp : pos p i < pos p j)
    (hq : pos q j < pos q i) :
    4 * (k:ℝ) * (phi p q i + phi p q j) - (n:ℝ) * (psi p q j - psi p q i)
      ≤ 8 * (k:ℝ)^2 * cost p q i j := by
  let d := gap p i j + gap q i j
  let x := X p i - X q i
  let y := X p j - X q j
  have dp := add_pos (gap_pos p i j) (gap_pos q i j)
  have eq : d = n * (y-x) := by
    have h : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
    unfold d
    rw [gap_lt hp,gap_symm q,gap_lt hq]
    unfold y x X
    field_simp
    ring
  have sec := sec_bound x y (xb p q i).1 (xb p q i).2 (xb p q j).1 (xb p q j).2
  have t := tang d _ _ k dp sec
  refine le_trans (le_of_eq ?_) t
  change 4 * (k:ℝ) * ((1-x^2/4) + (1-y^2/4)) - (n:ℝ)*((y - 7*y^3/48) - (x-7*x^3/48)) = _
  rw [eq]
  ring

lemma cauchy {α : Type} [Fintype α] (K : α → α → ℝ)
    (psd : ∀ v : α → ℝ, 0 ≤ ∑ i, ∑ j, K i j * v i * v j)
    (r f : α → ℝ) (rp : ∀ i, 0 < r i) :
    0 ≤ ∑ i, ∑ j, K i j * (f i * f j * (2 / (r i + r j))) := by
  classical
  have aux : ∀ s : Finset α, ∀ g : α → ℝ, (∀ i, i ∉ s → g i = 0) →
      0 ≤ ∑ i, ∑ j, K i j * (g i * g j * (2 / (r i + r j))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro g hg
      have h0 : ∀ i, g i = 0 := fun i => hg i (by simp)
      simp [h0]
    | @insert a s _ ih =>
      intro g hg
      let u : α → ℝ := fun i => g i / (r i + r a)
      let v : α → ℝ := fun i => g i * (r i - r a) / (r i + r a)
      have hv : ∀ i, i ∉ s → v i = 0 := by
        intro i hi
        by_cases e : i = a
        · subst i
          simp [v]
        · have hgi := hg i (by simp [e, hi])
          simp [v, hgi]
      have hp : 0 ≤ 4 * r a := mul_nonneg (by norm_num) (rp a).le
      refine le_of_le_of_eq (add_nonneg (mul_nonneg hp (psd u)) (ih v hv)) ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro j _
      have hi := rp i
      have hj := rp j
      have ha := rp a
      dsimp [u, v]
      field_simp
      ring
  exact aux univ f (by simp)

lemma harmonic_big {n : ℕ} (hn : 2^1536 ≤ n) : (768 : ℝ) ≤ H n := by
  have step (m : ℕ) (hm : 0 < m) : H m + 1/2 ≤ H (2*m) := by
    have hu : Icc 1 m ∪ Ioc m (2*m) = Icc 1 (2*m) := by
      ext k
      simp only [mem_union, mem_Icc, mem_Ioc]
      omega
    have hd : Disjoint (Icc 1 m) (Ioc m (2*m)) := by
      refine Finset.disjoint_left.mpr ?_
      intro k h₁ h₂
      exact (not_lt_of_ge (mem_Icc.mp h₁).2) (mem_Ioc.mp h₂).1
    have he : H (2*m) = H m + ∑ k ∈ Ioc m (2*m), 1 / (k : ℝ) := by
      unfold H
      rw [← hu, Finset.sum_union hd]
    rw [he]
    refine add_le_add le_rfl ?_
    calc
      (1 : ℝ) / 2 = ∑ _k ∈ Ioc m (2*m), 1 / (2 * (m : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, show 2*m-m = m by omega]
        have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
        field_simp
      _ ≤ ∑ k ∈ Ioc m (2*m), 1 / (k : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro k hk
        obtain ⟨hk₁, hk₂⟩ := mem_Ioc.mp hk
        exact div_le_div_of_nonneg_left zero_le_one
          (by exact_mod_cast (lt_trans hm hk₁)) (by exact_mod_cast hk₂)
  have hpow : ∀ k : ℕ, (k : ℝ) / 2 ≤ H (2^k) := by
    intro k
    induction k with
    | zero => norm_num [H]
    | succ k ih =>
      rw [Nat.cast_succ, add_div, pow_succ, Nat.mul_comm (2^k) 2]
      exact le_trans (add_le_add ih le_rfl) (step (2^k) (by positivity))
  calc
    (768 : ℝ) = ((1536 : ℕ) : ℝ) / 2 := by norm_num
    _ ≤ H (2^1536) := hpow 1536
    _ ≤ H n := by
      unfold H
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => by positivity)
      intro k hk
      exact mem_Icc.mpr ⟨(mem_Icc.mp hk).1, le_trans (mem_Icc.mp hk).2 hn⟩
private lemma harm_no_three {p q : Word n} (bad : ulam_lcs n p q < 3)
    {i j k : Fin n} (a : pos p i < pos p j) (b : pos p j < pos p k)
    (c : pos q i < pos q j) (d : pos q j < pos q k) : False := by
  classical
  let W : Pool n := {i, j, k}
  have wc : W.card = 3 := by
    have ij : i ≠ j := fun e => a.ne (congrArg (pos p) e)
    have jk : j ≠ k := fun e => b.ne (congrArg (pos p) e)
    have ik : i ≠ k := fun e => (a.trans b).ne (congrArg (pos p) e)
    simp [W, ij, ik, jk]
  have hw : ∀ x ∈ W, ∀ y ∈ W, p.symm x < p.symm y ↔ q.symm x < q.symm y := by
    intro x hx y hy
    change pos p x < pos p y ↔ pos q x < pos q y
    simp only [W, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> omega
  apply bad.not_ge
  rw [← wc]
  exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ W, hw⟩)

lemma coloring (p q : Word n) (h : ulam_lcs n p q < 3) :
    ∃ S : Pool n, (∀ i ∈ S, ∀ j ∈ S, pos p i < pos p j → pos q j < pos q i) ∧
      (∀ i ∈ univ \ S, ∀ j ∈ univ \ S, pos p i < pos p j → pos q j < pos q i) := by
  classical
  let S : Pool n := univ.filter (fun j => ¬∃ i, pos p i < pos p j ∧ pos q i < pos q j)
  have rev {i j : Fin n} (a : pos p i < pos p j) (b : ¬ pos q i < pos q j) :
      pos q j < pos q i := by
    refine lt_of_le_of_ne (le_of_not_gt b) ?_
    intro e
    exact a.ne (congrArg (pos p) (pos_inj q e).symm)
  refine ⟨S, ?_, ?_⟩
  · intro i _ j hj a
    exact rev a (fun b => (mem_filter.mp hj).2 ⟨i, a, b⟩)
  · intro i hi j _ a
    have pred : ∃ k, pos p k < pos p i ∧ pos q k < pos q i := by
      by_contra hn
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, hn⟩)
    obtain ⟨k, kp, kq⟩ := pred
    exact rev a (fun b => harm_no_three h kp a kq b)

private lemma harm_succ_card {p q : Word n} (bad : ulam_lcs n p q < 3)
    {i j : Fin n} (a : pos p i < pos p j) (b : pos q i < pos q j) :
    (univ.filter (fun k => pos p i < pos p k ∧ pos q i < pos q k)).card ≤
      pos p j - pos p i + (pos q j - pos q i) := by
  classical
  let U : Pool n := univ.filter (fun k => pos p i < pos p k ∧ pos q i < pos q k)
  let f := fun k => pos p k ≤ pos p j
  have inj (r : Word n) : Function.Injective (pos r) := fun _ _ e => pos_inj r e
  have h₁ : (U.filter f).card ≤ (Ioc (pos p i) (pos p j)).card := by
    refine card_le_card_of_injOn (pos p) ?_ (inj p).injOn
    intro k hk
    obtain ⟨hu, hu'⟩ := mem_filter.mp hk
    exact mem_Ioc.mpr ⟨(mem_filter.mp hu).2.1, hu'⟩
  have h₂ : (U.filter (fun k => ¬f k)).card ≤ (Ioc (pos q i) (pos q j)).card := by
    refine card_le_card_of_injOn (pos q) ?_ (inj q).injOn
    intro k hk
    obtain ⟨hu, hu'⟩ := mem_filter.mp hk
    refine mem_Ioc.mpr ⟨(mem_filter.mp hu).2.2, le_of_not_gt ?_⟩
    intro hh
    exact harm_no_three bad a (lt_of_not_ge hu') b hh
  rw [Nat.card_Ioc] at h₁ h₂
  change U.card ≤ _
  rw [← card_filter_add_card_filter_not (s := U) f]
  exact Nat.add_le_add h₁ h₂

lemma asc_cost (p q : Word n) (h : ulam_lcs n p q < 3) :
    (∑ i, ∑ j, if pos p i < pos p j ∧ pos q i < pos q j then cost p q i j else 0) ≤ 2 * (n:ℝ) := by
  classical
  calc
    _ ≤ ∑ _i : Fin n, (2:ℝ) := by
      refine sum_le_sum ?_
      intro i _
      rw [← sum_filter]
      let U : Pool n := univ.filter (fun j => pos p i < pos p j ∧ pos q i < pos q j)
      change (∑ j ∈ U, cost p q i j) ≤ 2
      by_cases hu : U.Nonempty
      · have hp : (0:ℝ) < U.card := by exact_mod_cast card_pos.mpr hu
        calc
          _ ≤ ∑ _j ∈ U, (2:ℝ) / U.card := by
            refine sum_le_sum ?_
            intro j hj
            obtain ⟨a,b⟩ := (mem_filter.mp hj).2
            unfold cost
            refine div_le_div_of_nonneg_left (by norm_num) hp ?_
            rw [gap_lt a, gap_lt b]
            have hb : (U.card : ℝ) ≤ ((pos p j - pos p i : ℕ) : ℝ) +
                ((pos q j - pos q i : ℕ) : ℝ) := by
              exact_mod_cast harm_succ_card h a b
            rwa [Nat.cast_sub a.le, Nat.cast_sub b.le] at hb
          _ = 2 := by
            rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hp.ne']
      · rw [not_nonempty_iff_eq_empty.mp hu, sum_empty]
        norm_num
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

private lemma chain_offsets (S : Pool n) (p : Word n) :
    ∃ g : Fin n × Fin n → ℕ,
      let D := (S ×ˢ S).filter fun z => pos p z.1 < pos p z.2
      (∀ z ∈ D, g z ∈ Icc 1 n) ∧
      ∀ k : ℕ, 0 < k →
        let Z := D.filter fun z => g z = k
        Set.InjOn Prod.fst (↑Z : Set (Fin n × Fin n)) ∧
        Set.InjOn Prod.snd (↑Z : Set (Fin n × Fin n)) ∧ S.card ≤ Z.card + k := by
  classical
  let r := rk p S
  have lt_card (i) (hi : i ∈ S) : r i < S.card := by
    unfold r rk
    apply card_lt_card
    exact (ssubset_iff_of_subset (filter_subset (fun j => pos p j < pos p i) S)).mpr ⟨i, hi, by simp⟩
  have inj : Set.InjOn r (↑S : Set (Fin n)) := by
    intro i hi j hj h
    rcases lt_trichotomy (pos p i) (pos p j) with l|e|l
    · exact (((rk_lt hi hj).mpr l).ne h).elim
    · exact pos_inj p e
    · exact (((rk_lt hj hi).mpr l).ne h.symm).elim
  have full : S.image r = range S.card := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (lt_card i hi)
    · rw [card_range, card_image_of_injOn inj]
  let g := fun z : Fin n × Fin n => r z.2 - r z.1
  let D := (S ×ˢ S).filter fun z => pos p z.1 < pos p z.2
  have data (z) (hz : z ∈ D) : z.1 ∈ S ∧ z.2 ∈ S ∧ r z.1 < r z.2 := by
    obtain ⟨hs,lt⟩ := mem_filter.mp hz
    obtain ⟨a,b⟩ := mem_product.mp hs
    exact ⟨a,b,(rk_lt a b).mpr lt⟩
  refine ⟨g, ?_, ?_⟩
  · intro z hz
    obtain ⟨_,b,lt⟩ := data z hz
    have bound := lt_card _ b
    have cap : S.card ≤ n := by simpa using card_le_card (subset_univ S)
    apply mem_Icc.mpr
    unfold g
    omega
  intro k hk
  let Z := D.filter fun z => g z = k
  have active (z) (hz : z ∈ Z) : z.1 ∈ S ∧ z.2 ∈ S ∧ r z.1 + k = r z.2 := by
    obtain ⟨h,e⟩ := mem_filter.mp hz
    obtain ⟨a,b,l⟩ := data z h
    unfold g at e
    exact ⟨a,b,by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy he
    obtain ⟨a,b,e⟩ := active x hx
    obtain ⟨c,d,f⟩ := active y hy
    exact Prod.ext he (inj b d (e.symm.trans ((congrArg (fun i => r i + k) he).trans f)))
  · intro x hx y hy he
    obtain ⟨a,b,e⟩ := active x hx
    obtain ⟨c,d,f⟩ := active y hy
    exact Prod.ext (inj a c (Nat.add_right_cancel (e.trans ((congrArg r he).trans f.symm)))) he
  have sub : range (S.card-k) ⊆ Z.image (fun z => r z.1) := by
    intro m hm
    have ml := mem_range.mp hm
    obtain ⟨i,hi,ei⟩ := mem_image.mp (show m ∈ S.image r by
      rw [full]; exact mem_range.mpr (by omega))
    obtain ⟨j,hj,ej⟩ := mem_image.mp (show m+k ∈ S.image r by
      rw [full]; exact mem_range.mpr (by omega))
    have l : pos p i < pos p j := (rk_lt hi hj).mp (show r i < r j by omega)
    refine mem_image.mpr ⟨(i,j), mem_filter.mpr ⟨?_, ?_⟩, ei⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩, l⟩
    · change r j - r i = k
      omega
  have h := (card_le_card sub).trans card_image_le
  rw [card_range] at h
  change S.card ≤ Z.card + k
  omega

private lemma chain_endpoint (S : Pool n) (p q : Word n) (k : ℕ)
    (Z : Finset (Fin n × Fin n)) (f : Fin n × Fin n → Fin n)
    (inj : Set.InjOn f (↑Z : Set (Fin n × Fin n)))
    (sub : ∀ z ∈ Z, f z ∈ S) (sz : S.card ≤ Z.card + k) :
    (∑ i ∈ S, phi p q i) - k ≤ (∑ z ∈ Z, phi p q (f z)) ∧
    (∑ i ∈ S, psi p q i) - 41*(k:ℝ)/48 ≤ (∑ z ∈ Z, psi p q (f z)) ∧
    (∑ z ∈ Z, psi p q (f z)) ≤ (∑ i ∈ S, psi p q i) + 41*(k:ℝ)/48 := by
  have ss : Z.image f ⊆ S := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact sub z hz
  let B := S \ Z.image f
  have bc : (B.card:ℝ) ≤ k := by
    have : B.card ≤ k := by
      unfold B
      rw [card_sdiff_of_subset ss, card_image_of_injOn inj]
      omega
    exact_mod_cast this
  have eqn (u : Fin n → ℝ) : (∑ i ∈ B, u i) + (∑ z ∈ Z, u (f z)) = ∑ i ∈ S, u i := by
    rw [← sum_image (f := u) inj]
    exact sum_sdiff ss
  have b₁ := sum_le_sum (s := B) (fun i _ => phi_le p q i)
  have b₂ := sum_le_sum (s := B) (fun i _ => psi_lo p q i)
  have b₃ := sum_le_sum (s := B) (fun i _ => psi_hi p q i)
  simp only [sum_const, nsmul_eq_mul] at b₁ b₂ b₃
  refine ⟨?_, ?_, ?_⟩
  · linarith only [eqn (phi p q), bc, b₁]
  · linarith only [eqn (psi p q), bc, b₃]
  · linarith only [eqn (psi p q), bc, b₂]

private lemma chain_arithmetic {k m u a b v c d t : ℝ}
    (hk : 0 < k) (hm : 0 ≤ m)
    (ha : u-k ≤ a) (hb : u-k ≤ b)
    (hc : v-41*k/48 ≤ c) (hd : d ≤ v+41*k/48)
    (hs : 4*k*(a+b)-m*(d-c) ≤ 8*k^2*t) :
    1/k * (u - 41*m/192) - 1 ≤ t := by
  apply (mul_le_mul_iff_right₀ (show 0 < 8*k^2 by positivity)).mp
  calc
    _ = 4*k*((u-k)+(u-k)) - m*((v+41*k/48)-(v-41*k/48)) := by
      field_simp
      ring
    _ ≤ 4*k*(a+b) - m*(d-c) := sub_le_sub
      (mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity))
      (mul_le_mul_of_nonneg_left (sub_le_sub hd hc) hm)
    _ ≤ _ := hs

lemma chain_cost {n : ℕ} (S : Pool n) (p q : Word n) (hn : 0 < n)
    (desc : ∀ i ∈ S, ∀ j ∈ S, pos p i < pos p j → pos q j < pos q i) :
    H n * ((∑ i ∈ S, phi p q i) - 41 * (n:ℝ) / 192) - n ≤
      ∑ i ∈ S, ∑ j ∈ S, if pos p i < pos p j then cost p q i j else 0 := by
  classical
  let D := (S ×ˢ S).filter fun z => pos p z.1 < pos p z.2
  obtain ⟨g,into,props⟩ := chain_offsets S p
  let Z (k : ℕ) := D.filter fun z => g z = k
  let U := (∑ i ∈ S, phi p q i) - 41 * (n:ℝ) / 192
  have each (k : ℕ) (hk : k ∈ Icc 1 n) :
      1/(k:ℝ)*U - 1 ≤ ∑ z ∈ Z k, cost p q z.1 z.2 := by
    have kp : 0 < k := (mem_Icc.mp hk).1
    have kr : 0 < (k:ℝ) := by exact_mod_cast kp
    obtain ⟨fi,si,sz⟩ := props k kp
    have data (z) (hz : z ∈ Z k) : z.1 ∈ S ∧ z.2 ∈ S ∧ pos p z.1 < pos p z.2 := by
      obtain ⟨m,h⟩ := mem_filter.mp (mem_filter.mp hz).1
      exact ⟨(mem_product.mp m).1,(mem_product.mp m).2,h⟩
    obtain ⟨ha,hc,_⟩ := chain_endpoint S p q k (Z k) Prod.fst fi
      (fun z hz => (data z hz).1) sz
    obtain ⟨hb,_,hd⟩ := chain_endpoint S p q k (Z k) Prod.snd si
      (fun z hz => (data z hz).2.1) sz
    refine chain_arithmetic kr (show (0:ℝ) ≤ n from (Nat.cast_pos.mpr hn).le) ha hb hc hd ?_
    have bound := sum_le_sum (s := Z k) (fun z hz =>
      step p q z.1 z.2 k (data z hz).2.2
        (desc _ (data z hz).1 _ (data z hz).2.1 (data z hz).2.2))
    simp only [sum_sub_distrib, ← Finset.mul_sum, sum_add_distrib] at bound
    exact bound
  calc
    _ = ∑ k ∈ Icc 1 n, (1/(k:ℝ)*U - 1) := by
      rw [sum_sub_distrib, ← Finset.sum_mul, sum_const, Nat.card_Icc,
        nsmul_eq_mul, mul_one, Nat.add_sub_cancel]
      rfl
    _ ≤ ∑ k ∈ Icc 1 n, ∑ z ∈ Z k, cost p q z.1 z.2 := sum_le_sum each
    _ = ∑ z ∈ D, cost p q z.1 z.2 :=
      sum_fiberwise_of_maps_to (g := g) into (fun z => cost p q z.1 z.2)
    _ = _ := by
      unfold D
      rw [sum_filter, sum_product]

lemma moment (p : Word n) (hn : 0 < n) : ∑ i, (X p i)^2 ≤ (n:ℝ)/12 := by
  have hn' : 0 < (n:ℝ) := by positivity
  let f (j : ℕ) : ℝ := ((j:ℝ)-(n:ℝ)/2)^3/3/(n:ℝ)^2
  let v (j : ℕ) : ℝ := ((j:ℝ)+1/2)/(n:ℝ) - 1/2
  have each (j : ℕ) (hj : j ∈ range n) : (v j)^2 ≤ f (j+1) - f j := by
    unfold f v
    push_cast
    field_simp
    nlinarith
  have le := sum_le_sum each
  rw [sum_range_sub] at le
  have endp : f n - f 0 = n / (12:ℝ) := by
    unfold f
    push_cast
    field_simp
    ring
  rw [endp,← Fin.sum_univ_eq_sum_range] at le
  change (∑ i, (v (p.symm i).val)^2) ≤ _
  rw [Equiv.sum_comp p.symm (fun i => (v i.val)^2)]
  exact le

lemma phi_sum (p q : Word n) (hn : 0 < n) :
    (23:ℝ)*n/24 + (∑ i, X p i * X q i)/2 ≤ ∑ i, phi p q i := by
  have eq (i) : phi p q i = 1 - (X p i)^2/4 - (X q i)^2/4 + X p i * X q i/2 := by
    unfold phi
    ring
  simp only [eq,sum_add_distrib,sum_sub_distrib,← sum_div,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one]
  linarith [moment p hn,moment q hn]

def up (p q : Word n) (i j : Fin n) : ℝ :=
  if pos p i < pos p j ∧ pos q i < pos q j then cost p q i j else 0

def down (p q : Word n) (i j : Fin n) : ℝ :=
  if pos p i < pos p j ∧ pos q j < pos q i then cost p q i j else 0

def test (p q : Word n) : ℝ :=
  (∑ i, ∑ j, (up p q i j - down p q i j)) +
    H n / 2 * (∑ i, X p i * X q i)


lemma desc_bound (p q : Word n) (S : Pool n) (hn : 0 < n)
    (desc : ∀ i ∈ S, ∀ j ∈ S, pos p i < pos p j → pos q j < pos q i) :
    H n * ((∑ i ∈ S, phi p q i) - 41 * (n:ℝ) / 192) - n ≤
      ∑ i ∈ S, ∑ j, down p q i j := by
  apply (chain_cost S p q hn desc).trans
  apply sum_le_sum
  intro i hi
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (f := down p q i) (fun j _ _ => ?_))
  · apply sum_le_sum
    intro j hj
    by_cases l : pos p i < pos p j
    · simp [down,l,desc _ hi _ hj l]
    simp [down,l]
  unfold down
  split
  · exact (cost_pos _ _ _ _).le
  exact le_rfl

lemma off (p q : Word n) (hn : 0 < n) (big : (768:ℝ) ≤ H n)
    (h : ulam_lcs n p q < 3) :
    192 * test p q ≤ -101 * (n:ℝ) * H n := by
  obtain ⟨S,s,t⟩ := coloring p q h
  have d := add_le_add (desc_bound p q _ hn t) (desc_bound p q S hn s)
  have a : (∑ i, ∑ j, up p q i j) ≤ 2 * (n:ℝ) := asc_cost p q h
  have sub := subset_univ S
  rw [sum_sdiff sub] at d
  have r := mul_le_mul_of_nonneg_left (phi_sum p q hn) (show 0 ≤ H n by linarith)
  rw [← sum_sdiff sub (f := phi p q)] at r
  unfold test
  simp only [sum_sub_distrib]
  linarith [mul_le_mul_of_nonneg_left big (Nat.cast_nonneg (α:=ℝ) n)]


lemma diag_part (p : Word n) (i : Fin n) :
    (∑ j, (up p p i j - down p p i j)) ≤ H n := by
  let U := univ.filter fun j => pos p i < pos p j
  let d (j : Fin n) := pos p j - pos p i
  have image : U.image d ⊆ Icc 1 n := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    have l := (mem_filter.mp hj).2
    have t : pos p j < n := (p.symm j).isLt
    exact mem_Icc.mpr (by unfold d; omega)
  have inj : Set.InjOn d (U : Set (Fin n)) := by
    intro j hj k hk eq
    have x := (mem_filter.mp hj).2
    have y := (mem_filter.mp hk).2
    apply pos_inj p
    unfold d at eq
    omega
  calc
    _ = ∑ j ∈ U, (1:ℝ) / d j := by
      unfold U
      rw [sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases h : pos p i < pos p j
      · simp only [up,down,h,h.asymm,and_self,true_and,if_false,if_true,sub_zero,cost,gap_lt h]
        unfold d
        rw [Nat.cast_sub h.le]
        have l : (0:ℝ) < (pos p j:ℝ) - pos p i := sub_pos.mpr (by exact_mod_cast h)
        rw [← two_mul]
        field_simp
      simp [up,down,h]
    _ = ∑ k ∈ U.image d, (1:ℝ) / k := (sum_image (f := fun k : ℕ => (1 : ℝ) / k) inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg image (fun _ _ _ => by positivity)

lemma diag (p : Word n) (hn : 0 < n) (big : (768:ℝ) ≤ H n) :
    192 * test p p ≤ 200 * (n:ℝ) * H n := by
  have b := sum_le_sum (s := univ) (fun i _ => diag_part p i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at b
  unfold test
  simp only [← sq]
  linarith [mul_le_mul_of_nonneg_left (moment p hn) (show 0 ≤ H n by linarith)]


lemma swap4 {α β : Type} [Fintype α] [Fintype β] (f : α → α → β → β → ℝ) :
    (∑ i, ∑ j, ∑ p, ∑ q, f i j p q) = ∑ p, ∑ q, ∑ i, ∑ j, f i j p q := by
  have swap (i : α) : (∑ j, ∑ p, ∑ q, f i j p q) = ∑ p, ∑ q, ∑ j, f i j p q := by
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_comm)
  simp only [swap]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

def sg (p : Word n) (i j : Fin n) : ℝ :=
  if pos p i < pos p j then 1 else if pos p j < pos p i then -1 else 0

lemma prod_id (p q : Word n) (i j : Fin n) :
    sg p i j * sg q i j * cost p q i j =
      (up p q i j - down p q i j) + (up p q j i - down p q j i) := by
  have e : cost p q j i = cost p q i j := by unfold cost; rw [gap_symm p,gap_symm q]
  by_cases h : i = j
  · simp [h,sg,up,down]
  rcases lt_or_gt_of_ne (mt (pos_inj p) h) with a|a <;>
    rcases lt_or_gt_of_ne (mt (pos_inj q) h) with b|b <;>
    simp [sg,up,down,a,b,a.asymm,b.asymm,e]

lemma gram (K : Word n → Word n → ℝ)
    (psd : ∀ v : Word n → ℝ, 0 ≤ ∑ i, ∑ j, K i j * v i * v j) :
    0 ≤ ∑ p, ∑ q, K p q * test p q := by
  have ps (i j : Fin n) :
      0 ≤ ∑ p, ∑ q, K p q * (sg p i j * sg q i j * cost p q i j) :=
    cauchy K psd (fun p => gap p i j) (fun p => sg p i j) (fun p => gap_pos p i j)
  let G (p q : Word n) := ∑ i, ∑ j, (up p q i j - down p q i j)
  have part : 0 ≤ ∑ p, ∑ q, K p q * G p q := by
    have nonneg := sum_nonneg (s := univ) (fun i _ =>
      sum_nonneg (s := univ) (fun j _ => ps i j))
    have id (p q : Word n) :
        (∑ i, ∑ j, K p q * (sg p i j * sg q i j * cost p q i j)) = 2 * (K p q * G p q) := by
      simp only [prod_id, ← mul_sum,sum_add_distrib]
      rw [sum_comm (f := fun i j => up p q j i - down p q j i)]
      unfold G
      ring
    rw [swap4 (fun i j p q => K p q * (sg p i j * sg q i j * cost p q i j))] at nonneg
    simp only [id] at nonneg
    simp only [← mul_sum] at nonneg
    linarith
  have pos := sum_nonneg (s := (univ : Finset (Fin n))) (fun i _ => psd (fun p => X p i))
  have il (i : Fin n) : (∑ p, ∑ q, K p q * X p i * X q i) =
      ∑ p, ∑ q, K p q * (X p i * X q i) := by simp only [mul_assoc]
  simp only [il] at pos
  rw [sum_comm] at pos
  have lhs (p : Word n) : (∑ i, ∑ q, K p q * (X p i * X q i)) =
      ∑ q, K p q * (∑ i, X p i * X q i) := by rw [sum_comm]; simp only [mul_sum]
  simp only [lhs] at pos
  have hH : 0 ≤ H n := sum_nonneg (fun _ _ => by positivity)
  have more := mul_nonneg (show 0 ≤ H n / 2 by positivity) pos
  apply (add_nonneg part more).trans_eq
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  change K p q * G p q + _ = K p q * (G p q + _)
  ring

lemma final_bound (K : Word n → Word n → ℝ) (hn : 0 < n) (big : 768 ≤ H n)
    (nn : ∀ p q, 0 ≤ K p q)
    (zero : ∀ p q, p ≠ q → 3 ≤ ulam_lcs n p q → K p q = 0)
    (psd : ∀ v : Word n → ℝ, 0 ≤ ∑ i, ∑ j, K i j * v i * v j) :
    101 * (∑ p, ∑ q, K p q) ≤ 301 * (∑ p, K p p) := by
  let m := (n:ℝ) * H n
  have hm : 0 < m := mul_pos (Nat.cast_pos.mpr hn) (by linarith)
  have bound (p q : Word n) :
      192 * (K p q * test p q) ≤
        m * ((if p = q then 301 * K p p else 0) - 101 * K p q) := by
    by_cases e : p = q
    · subst q
      rw [if_pos rfl]
      have d := mul_le_mul_of_nonneg_left (diag p hn big) (nn p p)
      unfold m
      linarith
    rw [if_neg e]
    by_cases h : 3 ≤ ulam_lcs n p q
    · simp [zero p q e h]
    have d := mul_le_mul_of_nonneg_left (off p q hn big (lt_of_not_ge h)) (nn p q)
    unfold m
    linarith
  have lim := sum_le_sum (s := univ) (fun p _ => sum_le_sum (s := univ) (fun q _ => bound p q))
  simp only [← mul_sum,sum_sub_distrib, sum_ite_eq,mem_univ,if_true] at lim
  have val := gram K psd
  have ge := (mul_nonneg (by norm_num : (0:ℝ) ≤ 192) val).trans lim
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hm).mp ge)
end
end UHarm

theorem ulam_three_weight_obstruction (n : ℕ) (hn : 2^1536 ≤ n)
    (K : UBound.Word n → UBound.Word n → ℝ)
    (nn : ∀ p q, 0 ≤ K p q)
    (zero : ∀ p q, p ≠ q → 3 ≤ ulam_lcs n p q → K p q = 0)
    (psd : ∀ v : UBound.Word n → ℝ, 0 ≤ ∑ i, ∑ j, K i j * v i * v j) :
    101 * (∑ p, ∑ q, K p q) ≤ 301 * (∑ p, K p p) := by
  have h : 0 < n := (pow_pos (by decide : (0:ℕ) < 2) 1536).trans_le hn
  exact UHarm.final_bound K h (UHarm.harmonic_big hn) nn zero psd
