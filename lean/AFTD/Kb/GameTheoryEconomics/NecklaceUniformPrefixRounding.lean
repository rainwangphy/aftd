import AFTD.Prelude

/-!
# necklace_uniform_prefix_rounding

Topic: fair_division   Node: 7eec9bd736a7

Provenance: helper lemma. OP-3243, arXiv:2612.09956, Conjecture 1.2 and §6.2. Flow step for the two-level score. Compare Two-Way Rounding, DOI 10.1137/S0895480194264757, and the endpoint matching in AFTD OP-3190.

For any t by k matrix of nonnegative real numbers with integer column sums, there is a nonnegative integer matrix preserving those sums. Every entry changes by less than one. For every row and every inclusive initial segment of the columns, the sum changes by less than one minus the reciprocal of (k+2tk)(1+k+tk)+2.
-/

set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace NeckCirculation
open Finset
noncomputable section
variable {E V : Type} [Fintype E] [Fintype V]

/-- Tiny entries of a fractional assignment can be discarded before matching
if the total discarded weight is less than one. -/
lemma demand (a : E → V → ℝ) (q : V → ℕ)
    (ha : ∀ e v, 0 ≤ a e v) (row : ∀ e, ∑ v, a e v = 1)
    (col : ∀ v, ∑ e, a e v = q v)
    {ε : ℝ} (he : 0 ≤ ε)
    (hs : (Fintype.card E : ℝ) * Fintype.card V * ε < 1) :
    ∃ f : E → V, (∀ e, ε < a e (f e)) ∧
      ∀ p : V → ℝ, ∑ e, p (f e) = ∑ e, ∑ v, a e v * p v := by
  classical
  let B := Σ v, Fin (q v)
  let R (e : E) (b : B) := ε < a e b.1
  have total : Fintype.card E = Fintype.card B := by
    apply Nat.cast_injective (R := ℝ)
    calc
      _ = ∑ e, ∑ v, a e v := by simp [row]
      _ = _ := by rw [sum_comm]; simp [col, B, Fintype.card_sigma]
  have hall (S : Finset E) :
      S.card ≤ (univ.filter (fun b : B => ∃ e ∈ S, R e b)).card := by
    let P (v : V) := ∃ e ∈ S, ε < a e v
    have bound (v : V) : ∑ e ∈ S, a e v ≤
        (if P v then (q v : ℝ) else 0) + Fintype.card E * ε := by
      by_cases h : P v
      · rw [if_pos h, ← col]
        exact (sum_le_sum_of_subset_of_nonneg (subset_univ S)
          (fun e _ _ => ha e v)).trans (le_add_of_nonneg_right (by positivity))
      · rw [if_neg h, zero_add]
        calc
          _ ≤ ∑ _e ∈ S, ε := sum_le_sum fun e he' => le_of_not_gt fun h' =>
            h ⟨e, he', h'⟩
          _ = (S.card : ℝ) * ε := by simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ S) he
    let T := univ.filter (fun b : B => ∃ e ∈ S, R e b)
    have num : (T.card : ℝ) = ∑ v, if P v then (q v : ℝ) else 0 := by
      calc
        _ = ∑ b : B, if P b.1 then (1 : ℝ) else 0 := by
          rw [← sum_filter]; simp [T, P, R]
        _ = _ := by
          rw [Fintype.sum_sigma]
          refine sum_congr rfl fun v _ => ?_
          by_cases h : P v <;> simp [h]
    have lt : (S.card : ℝ) < (T.card : ℝ) + 1 := by
      calc
        _ = ∑ v, ∑ e ∈ S, a e v := by rw [sum_comm]; simp [row]
        _ ≤ ∑ v, ((if P v then (q v : ℝ) else 0) + Fintype.card E * ε) :=
          sum_le_sum fun v _ => bound v
        _ = (T.card : ℝ) + Fintype.card E * Fintype.card V * ε := by
          rw [num, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]; ring
        _ < _ := by linarith only [hs]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast lt)
  obtain ⟨g, inj, hg⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp hall
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,total⟩)
  refine ⟨fun i => (e i).1, hg, fun p => ?_⟩
  calc
    _ = ∑ b : B, p b.1 := Equiv.sum_comp e (fun b : B => p b.1)
    _ = _ := by
      symm
      rw [sum_comm, Fintype.sum_sigma]
      simp [← sum_mul, col]

def cost (s d : E → V) (x : E → ℝ) (p : V → ℝ) : ℝ :=
  ∑ e, (p (d e) - p (s e)) * x e

/-- Each edge chooses one of its two ends. Conservation makes the total
endpoint demands integral. Choosing only substantial shares keeps the
rounding error uniformly below one. -/
lemma orient (s d : E → V) (diff : ∀ e, d e ≠ s e)
    (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (bal : ∀ p, cost s d x p = 0) {ε : ℝ} (he : 0 ≤ ε)
    (hs : (Fintype.card E : ℝ) * Fintype.card V * ε < 1) :
    ∃ y : E → ℕ, (∀ e, |(y e : ℝ) - x e| < 1 - ε) ∧
      ∀ p, cost s d (fun e => y e) p = 0 := by
  classical
  let z (e : E) : ℝ := ⌊x e⌋₊
  let r (e : E) := x e - z e
  have hr (e) : 0 ≤ r e := sub_nonneg.mpr (Nat.floor_le (hx e))
  have hr' (e) : r e < 1 := by
    unfold r z
    linarith only [Nat.lt_floor_add_one (x e)]
  let a (e : E) (v : V) := (if d e = v then r e else 0) +
    (if s e = v then 1 - r e else 0)
  have ha (e v) : 0 ≤ a e v := by
    unfold a
    split_ifs <;> linarith only [hr e, hr' e]
  have row (e) : ∑ v, a e v = 1 := by simp [a, sum_add_distrib]
  have dot (e) (p : V → ℝ) : ∑ v, a e v * p v =
      p (s e) + (p (d e) - p (s e)) * r e := by
    simp [a, add_mul, ite_mul, sum_add_distrib]
    ring
  have integer (v : V) : ∃ q : ℕ, ∑ e, a e v = (q : ℝ) := by
    let P (w : V) : ℤ := if w = v then 1 else 0
    let p (w : V) : ℝ := P w
    let K : ℤ := ∑ e, (P (s e) - (P (d e) - P (s e)) * (⌊x e⌋₊ : ℤ))
    have eq : ∑ e, a e v = (K : ℝ) := by
      calc
        _ = ∑ e, ∑ w, a e w * p w := by simp [p, P, mul_ite]
        _ = (K : ℝ) + cost s d x p := by
          unfold K cost
          push_cast
          rw [← sum_add_distrib]
          refine sum_congr rfl fun e _ => ?_
          rw [dot]
          unfold p r z
          ring
        _ = _ := by rw [bal, add_zero]
    have hk : 0 ≤ K := by
      have nn : (0:ℝ) ≤ K := by rw [← eq]; exact sum_nonneg fun e _ => ha e v
      exact_mod_cast nn
    exact ⟨K.toNat, by rw [← Int.cast_natCast, Int.toNat_of_nonneg hk]; exact eq⟩
  choose q hq using integer
  obtain ⟨f,hf,eq⟩ := demand a q ha row hq he hs
  have chooseEnd (e) : f e = d e ∨ f e = s e := by
    by_contra! h
    have hh := hf e
    rw [show a e (f e) = 0 by simp [a, Ne.symm h.1, Ne.symm h.2]] at hh
    exact (not_lt_of_ge he) hh
  let u (e) : ℕ := if f e = d e then 1 else 0
  let y (e) := ⌊x e⌋₊ + u e
  refine ⟨y, ?_, ?_⟩
  · intro e
    have h := hf e
    have hh := hr' e
    have hn := hr e
    change |(y e : ℝ) - x e| < _
    rw [abs_lt]
    rcases chooseEnd e with hfd|hfs
    · simp [a,hfd,Ne.symm (diff e)] at h
      simp only [y,u,hfd,if_true,Nat.cast_add,Nat.cast_one]
      unfold r z at h hh hn
      constructor <;> linarith only [h,hh,hn]
    · simp [a,hfs,diff e] at h
      simp only [y,u,hfs,if_neg (Ne.symm (diff e)),add_zero]
      unfold r z at h hh hn
      constructor <;> linarith only [h,hh,hn]
  · intro p
    have edge (e) : (p (d e) - p (s e)) * (y e : ℝ) =
        (p (d e) - p (s e)) * x e + (p (f e) - ∑ w, a e w * p w) := by
      rw [dot]
      simp only [y,Nat.cast_add,r,z]
      rcases chooseEnd e with h|h
      · simp [u,h]; ring
      · simp [u,h,Ne.symm (diff e)]; ring
    unfold cost
    simp_rw [edge]
    rw [sum_add_distrib, sum_sub_distrib, eq, sub_self, add_zero]
    exact bal p

end
end NeckCirculation

namespace NeckCirculation
open Finset
noncomputable section

abbrev Vtx (t k : ℕ) := Option (Fin k ⊕ Fin t × Fin k)
abbrev Arc (t k : ℕ) := Fin k ⊕ (Fin t × Fin k) ⊕ (Fin t × Fin k)

variable {t k : ℕ}

def atRow (i : Fin t) (r : ℕ) : Vtx t k :=
  if h : r < k then some (.inr (i, ⟨r,h⟩)) else none

def tail : Arc t k → Vtx t k
  | .inl _ => none
  | .inr (.inl (_,c)) => some (.inl c)
  | .inr (.inr (i,c)) => atRow i c.val

def head : Arc t k → Vtx t k
  | .inl c => some (.inl c)
  | .inr (.inl (i,c)) => atRow i c.val
  | .inr (.inr (i,c)) => atRow i (c.val+1)

lemma diff (e : Arc t k) : head e ≠ tail e := by
  rcases e with c|⟨i,c⟩|⟨i,c⟩
  · simp [head,tail]
  · simp [head,tail,atRow,c.isLt]
  · simp [head,tail,atRow,c.isLt]
    intro h eq; have hh := congrArg Fin.val eq; simp at hh

def pref (x : Fin k → ℝ) (j : Fin k) : ℝ :=
  ∑ c, if c ≤ j then x c else 0

def pack (b : Fin k → ℝ) (x z : Fin t → Fin k → ℝ) : Arc t k → ℝ
  | .inl c => b c
  | .inr (.inl (i,c)) => x i c
  | .inr (.inr (i,c)) => z i c

lemma path (p : ℕ → ℝ) (c : Fin k) :
    (∑ j : Fin k, if c ≤ j then p (j.val+1) - p j.val else 0) =
    p k - p c.val := by
  change (∑ j : Fin k, if c.val ≤ j.val then p (j.val+1) - p j.val else 0) = _
  rw [Fin.sum_univ_eq_sum_range (fun r => if c.val ≤ r then p (r+1) - p r else 0),
    ← sum_filter]
  have h : (range k).filter (fun r => c.val ≤ r) = Ico c.val k := by
    ext; simp [and_comm]
  rw [h, sum_Ico_eq_sub _ c.isLt.le, sum_range_sub, sum_range_sub]
  ring

lemma terms (b : Fin k → ℝ) (x z : Fin t → Fin k → ℝ) (p : Vtx t k → ℝ) :
    cost tail head (pack b x z) p =
      (∑ c, (p (some (.inl c)) - p none) * b c) +
      ((∑ i, ∑ c : Fin k, (p (atRow i c.val) - p (some (.inl c))) * x i c) +
      ∑ i, ∑ c : Fin k, (p (atRow i (c.val+1)) - p (atRow i c.val)) * z i c) := by
  simp only [cost, Fintype.sum_sum_type, Fintype.sum_prod_type, tail, head, pack]

lemma balance (x : Fin t → Fin k → ℝ) (p : Vtx t k → ℝ) :
    cost tail head (pack (fun c => ∑ i, x i c) x (fun i => pref (x i))) p = 0 := by
  rw [terms]
  have chain (i : Fin t) :
      (∑ j : Fin k, (p (atRow i (j.val+1)) - p (atRow i j.val)) * pref (x i) j) =
      ∑ c, (p none - p (atRow i c.val)) * x i c := by
    simp only [pref, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro c _
    have h := path (fun r => p (atRow i r)) c
    simp only [show (atRow i k : Vtx t k) = none by simp [atRow]] at h
    rw [← h, sum_mul]
    simp [mul_ite, ite_mul]
  simp_rw [chain, mul_sum]
  rw [sum_comm, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_eq_zero
  intro i _
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_eq_zero
  intro c _
  ring

lemma read_col (y : Arc t k → ℝ) (bal : ∀ p, cost tail head y p = 0) (c : Fin k) :
    (∑ i, y (.inr (.inl (i,c)))) = y (.inl c) := by
  let p : Vtx t k → ℝ
    | some (.inl j) => if j = c then 1 else 0
    | _ => 0
  have row (i : Fin t) (r : ℕ) : p (atRow i r) = 0 := by
    unfold atRow; split <;> rfl
  have h := bal p
  simp only [cost, Fintype.sum_sum_type, Fintype.sum_prod_type, tail, head, row] at h
  simp [p, ite_mul, neg_mul, sum_neg_distrib] at h
  linarith only [h]

lemma read_row (y : Arc t k → ℝ) (bal : ∀ p, cost tail head y p = 0)
    (a : Fin t) (j : Fin k) :
    pref (fun c => y (.inr (.inl (a,c)))) j = y (.inr (.inr (a,j))) := by
  let p : Vtx t k → ℝ
    | some (.inr (i,c)) => if i = a ∧ c ≤ j then 1 else 0
    | _ => 0
  have row (i : Fin t) (r : ℕ) : p (atRow i r) =
      if i = a ∧ r ≤ j.val then 1 else 0 := by
    unfold atRow
    split
    · rfl
    · rw [if_neg (by omega)]
  have step (i : Fin t) (c : Fin k) :
      p (atRow i (c.val+1)) - p (atRow i c.val) =
      if i = a ∧ c = j then -1 else 0 := by
    rw [row, row]
    split_ifs <;> norm_num
    all_goals omega
  have h := bal p
  simp only [cost, Fintype.sum_sum_type, Fintype.sum_prod_type, tail, head] at h
  simp_rw [step, row] at h
  simp [p, ite_and, ite_mul, sum_ite_irrel] at h
  unfold pref
  linarith only [h]

end
end NeckCirculation

namespace NeckCirculation
open Finset
noncomputable section

/-- A uniform margin for all the rounding decisions in the network. -/
def margin (t k : ℕ) : ℝ :=
  1 / ((Fintype.card (Arc t k) : ℝ) * Fintype.card (Vtx t k) + 2)

lemma margin_pos (t k : ℕ) : 0 < margin t k := by unfold margin; positivity

lemma margin_small (t k : ℕ) : margin t k < 1 := by
  unfold margin
  rw [div_lt_iff₀ (by positivity)]
  linarith [show (0:ℝ) ≤ Fintype.card (Arc t k) * (Fintype.card (Vtx t k) : ℝ)
    by positivity]

lemma eq_int {a b : ℕ} (h : |(a : ℝ) - b| < 1) : a = b := by
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  have lt : (a : ℝ) < (b : ℝ) + 1 := by linarith
  have gt : (b : ℝ) < (a : ℝ) + 1 := by linarith
  exact le_antisymm (Nat.lt_succ_iff.mp (by exact_mod_cast lt))
    (Nat.lt_succ_iff.mp (by exact_mod_cast gt))

end
end NeckCirculation

open Finset NeckCirculation in
theorem necklace_uniform_prefix_rounding {t k : ℕ} (x : Fin t → Fin k → ℝ) (hx : ∀ i c, 0 ≤ x i c)
    (whole : ∀ c, ∃ q : ℕ, ∑ i, x i c = q) :
    ∃ a : Fin t → Fin k → ℕ,
      (∀ c, ∑ i, (a i c : ℝ) = ∑ i, x i c) ∧
      (∀ i c, |(a i c : ℝ) - x i c| < 1) ∧
      ∀ i j, |pref (fun c => (a i c : ℝ)) j - pref (x i) j| < 1 - margin t k := by
  let X := pack (fun c => ∑ i, x i c) x (fun i => pref (x i))
  have nn (e : Arc t k) : 0 ≤ X e := by
    rcases e with c|⟨i,c⟩|⟨i,c⟩
    · exact sum_nonneg fun i _ => hx i c
    · exact hx i c
    · change 0 ≤ ∑ j, if j ≤ c then x i j else 0
      exact sum_nonneg fun j _ => by split; exact hx i j; exact le_rfl
  have hs : (Fintype.card (Arc t k) : ℝ) * Fintype.card (Vtx t k) * margin t k < 1 := by
    unfold margin
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨y, near, bal⟩ := orient tail head diff X nn (balance x) (margin_pos t k).le hs
  have less (e) : |(y e : ℝ) - X e| < 1 := (near e).trans (sub_lt_self _ (margin_pos t k))
  refine ⟨fun i c => y (.inr (.inl (i,c))), ?_, fun i c => less (.inr (.inl (i,c))), ?_⟩
  · intro c
    rw [read_col _ bal c]
    obtain ⟨q,h⟩ := whole c
    have h' : |(y (.inl c) : ℝ) - ∑ i, x i c| < 1 := less (.inl c)
    rw [h] at h' ⊢
    rw [eq_int h']
  · intro i j
    rw [read_row _ bal i j]
    exact near (.inr (.inr (i,j)))
