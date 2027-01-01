import AFTD.Prelude
import AFTD.Kb.Tcs.UlamMarkedCoupling
import AFTD.Kb.Tcs.UlamAverageTransport
import AFTD.Kb.Tcs.UlamConditionedShifts
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ulam_stopped_transport

Topic: combinatorics   Node: 24e94a0bb201

Provenance: helper lemma. IN-3879, OP-4544. Dimension-free priority comparison for ulam_long_rows_anticode, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2.

For a nonempty set X of strings on a prime cyclic grid and an expansion factor L from one up to the reciprocal density, choose two independent uniform translations once per string. For every pair there is a transport with uniform input on X and each output atom of mass at most 1/(L times the size of X). The expected number of coordinates not translated by zero, one or either of the two translations, averaged also over translation pairs, is at most 1024(log L + 2).
-/

open Finset
open scoped Classical

theorem ulam_stopped_cost {n : ℕ} (z : Fin n → ℝ) (L : ℝ)
    (hz : ∀ i, 0 < z i) (hl : 1 ≤ L) :
    let active := univ.filter fun i : Fin n =>
      ∀ j : Fin n, j ≤ i → (∏ k ∈ univ.filter (fun k : Fin n => k < j), z k) < L
    (∑ i ∈ active, min (Real.log (z i)) 2) ≤ Real.log L + 2 := by
  intro active
  by_cases ha : active.Nonempty
  · obtain ⟨j, hj, last⟩ := active.exists_max_image (fun i => i) ha
    let B := univ.filter fun k : Fin n => k < j
    have before := (mem_filter.mp hj).2
    have decomp : active = insert j B := by
      ext i
      constructor
      · intro hi
        rcases (show i ≤ j from last i hi).eq_or_lt with eq | lt
        · exact mem_insert.mpr (Or.inl eq)
        · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, lt⟩))
      · intro hi
        rcases mem_insert.mp hi with rfl | hi
        · exact hj
        · have lt : i < j := (mem_filter.mp hi).2
          exact mem_filter.mpr ⟨mem_univ _, fun k hk => before k (hk.trans lt.le)⟩
    have absent : j ∉ B := by simp [B]
    have bound : (∏ i ∈ B, z i) < L := before j le_rfl
    have pos : 0 < ∏ i ∈ B, z i := prod_pos fun i _ => hz i
    have price : (∑ i ∈ B, min (Real.log (z i)) 2) ≤ Real.log L := by
      refine le_trans ?_ (Real.log_le_log pos bound.le)
      rw [Real.log_prod (s := B) (f := z) (fun i _ => (hz i).ne')]
      exact sum_le_sum fun i _ => min_le_left _ _
    rw [decomp, sum_insert absent, add_comm]
    exact add_le_add price (min_le_right _ _)
  · rw [not_nonempty_iff_eq_empty.mp ha, sum_empty]
    exact add_nonneg (Real.log_nonneg hl) (by norm_num)

open Finset
open scoped Classical

theorem ulam_stopped_gain {n : ℕ} (z : Fin n → ℝ) (L : ℝ)
    (hz : ∀ i, 0 < z i) (hl : 1 ≤ L) (tot : L ≤ ∏ i, z i) :
    let active := univ.filter fun i : Fin n =>
      ∀ j : Fin n, j ≤ i → (∏ k ∈ univ.filter (fun k : Fin n => k < j), z k) < L
    L ≤ ∏ i ∈ active, z i := by
  intro active
  let hit := univ.filter fun j : Fin n =>
    L ≤ ∏ k ∈ univ.filter (fun k : Fin n => k < j), z k
  by_cases hh : hit.Nonempty
  · obtain ⟨j, hj, firstHit⟩ := hit.exists_min_image (fun i => i) hh
    have bound : L ≤ ∏ k ∈ univ.filter (fun k : Fin n => k < j), z k :=
      (mem_filter.mp hj).2
    have eq : active = univ.filter (fun k : Fin n => k < j) := by
      ext i
      constructor
      · intro hi
        refine mem_filter.mpr ⟨mem_univ _, lt_of_not_ge fun ji => ?_⟩
        exact bound.not_gt ((mem_filter.mp hi).2 j ji)
      · intro hi
        have ij : i < j := (mem_filter.mp hi).2
        refine mem_filter.mpr ⟨mem_univ _, fun k ki => lt_of_not_ge fun large => ?_⟩
        have jk : j ≤ k := firstHit k (mem_filter.mpr ⟨mem_univ _, large⟩)
        exact ij.not_ge (jk.trans ki)
    rw [eq]
    exact bound
  · have eq : active = univ := by
      ext i
      refine ⟨fun _ => mem_univ _, fun hi => mem_filter.mpr ⟨hi, ?_⟩⟩
      intro j _
      exact lt_of_not_ge fun large => hh ⟨j, mem_filter.mpr ⟨mem_univ _, large⟩⟩
    rw [eq]
    exact tot

open Finset UPath USeq
open scoped Classical

section

variable {n N : ℕ} [NeZero N]

private lemma prefix_expectation_split
    {p : Fin (n+1) → Row (n+1) N → ZMod N → ℝ} (hp : Past p)
    (F : Row (n+1) N → ℝ) :
    (∑ x, wt p x * F x) = ∑ z, p 0 0 z *
        ∑ x, wt (UPath.drop p z) x * F (Fin.cons z x) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => ZMod N)),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  change (∑ x : Row n N, wt p (Fin.cons z x) * F (Fin.cons z x)) = _
  simp only [UPath.split hp, mul_assoc, mul_sum]

private lemma prefix_charge_at
    (p : Fin n → Row n N → ZMod N → ℝ) (hp : Past p) (pp : ∀ i x, Law (p i x))
    (a : Fin n → Row n N → ℝ) (ha : Past a)
    (g : Fin n → Row n N → ZMod N → ℝ) (hg : Past g)
    (bound : ∀ i x, a i x ≤ ∑ y, p i x y * g i x y) :
    ∀ i, (∑ x, wt p x * a i x) ≤ ∑ x, wt p x * g i x (x i) := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    intro i
    refine Fin.cases ?_ ?_ i
    · have norm : ∑ x, wt p x = 1 := by
        rw [UPath.total p hp (fun _ => 1) (fun j x => (pp j x).2), prod_const_one]
      have tail (z : ZMod N) : ∑ x, wt (UPath.drop p z) x = 1 := by
        rw [UPath.total _ (hp.drop z) (fun _ => 1)
          (fun j x => (pp j.succ (Fin.cons z x)).2), prod_const_one]
      calc
        _ = a 0 0 := by simp only [ha.zero, ← sum_mul, norm, one_mul]
        _ ≤ ∑ z, p 0 0 z * g 0 0 z := bound 0 0
        _ = _ := by
          rw [prefix_expectation_split hp (fun x => g 0 x (x 0))]
          refine sum_congr rfl fun z _ => ?_
          simp only [Fin.cons_zero, hg.zero, ← sum_mul, tail, one_mul]
    · intro j
      rw [prefix_expectation_split hp (fun x => a j.succ x),
        prefix_expectation_split hp (fun x => g j.succ x (x j.succ))]
      refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ ((pp 0 0).1 z)
      simpa only [UPath.drop, Fin.cons_succ] using
        ih (UPath.drop p z) (hp.drop z) (fun k x => pp k.succ (Fin.cons z x))
          (UPath.drop a z) (ha.drop z) (UPath.drop g z) (hg.drop z)
          (fun k x => bound k.succ (Fin.cons z x)) j

theorem ulam_prefix_charge
    (p : Fin n → Row n N → ZMod N → ℝ) (hp : Past p) (pp : ∀ i x, Law (p i x))
    (a : Fin n → Row n N → ℝ) (ha : Past a)
    (g : Fin n → Row n N → ZMod N → ℝ) (hg : Past g)
    (bound : ∀ i x, a i x ≤ ∑ y, p i x y * g i x y) :
    (∑ x, wt p x * ∑ i, a i x) ≤ ∑ x, wt p x * ∑ i, g i x (x i) := by
  calc
    _ = ∑ i, ∑ x, wt p x * a i x := by simp only [mul_sum]; exact sum_comm
    _ ≤ ∑ i, ∑ x, wt p x * g i x (x i) :=
      sum_le_sum fun i _ => prefix_charge_at p hp pp a ha g hg bound i
    _ = _ := by simp only [mul_sum]; exact sum_comm

end

open Finset UPath USeq
open scoped Classical

section
variable {n N : ℕ} [NeZero N]

private lemma path_load_pair_split
    {K : Fin (n+1) → Row (n+1) N → ZMod N → ZMod N → ℝ}
    (hk : Past K) (F : Row (n+1) N → Row (n+1) N → ℝ) :
    (∑ x : Row (n+1) N, ∑ y : Row (n+1) N, (∏ j, K j x (x j) (y j)) * F x y) =
      ∑ z, ∑ w, K 0 0 z w *
        ∑ x : Row n N, ∑ y : Row n N, (∏ j, UPath.drop K z j x (x j) (y j)) *
          F (Fin.cons z x) (Fin.cons w y) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => ZMod N)),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => ZMod N)),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  change (∑ y : Row n N, ∑ x : Row n N,
    (∏ j, K j (Fin.cons z x) ((Fin.cons z x : Row (n+1) N) j) ((Fin.cons w y : Row (n+1) N) j)) *
      F (Fin.cons z x) (Fin.cons w y)) = _
  rw [sum_comm]
  simp only [Fin.prod_univ_succ, hk.zero, Fin.cons_zero, Fin.cons_succ,
    UPath.drop, mul_assoc, mul_sum]

private lemma path_load_single_split
    {p : Fin (n+1) → Row (n+1) N → ZMod N → ℝ} (hp : Past p)
    (F : Row (n+1) N → ℝ) :
    (∑ x, wt p x * F x) = ∑ z, p 0 0 z *
        ∑ x, wt (UPath.drop p z) x * F (Fin.cons z x) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => ZMod N)),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  change (∑ x : Row n N, wt p (Fin.cons z x) * F (Fin.cons z x)) = _
  simp only [UPath.split hp, mul_assoc, mul_sum]

private lemma path_load_unit
    (K : Fin n → Row n N → ZMod N → ZMod N → ℝ)
    (p : Fin n → Row n N → ZMod N → ℝ) (hp : Past p) (pp : ∀ i x, Law (p i x))
    (row : ∀ i x a, ∑ b, K i x a b = p i x a) :
    (∑ x : Row n N, ∑ y : Row n N, ∏ j, K j x (x j) (y j)) = 1 := by
  calc
    _ = ∑ x, wt p x := by
      refine sum_congr rfl fun x _ => ?_
      exact UPath.total (fun j (_ : Row n N) => K j x (x j))
        (fun _ _ _ _ => rfl) (fun j => p j x (x j)) (fun j _ => row j x (x j))
    _ = 1 := by
      rw [UPath.total p hp (fun _ => 1) (fun j x => (pp j x).2), prod_const_one]

private lemma path_load_at
    (K : Fin n → Row n N → ZMod N → ZMod N → ℝ)
    (p : Fin n → Row n N → ZMod N → ℝ) (hp : Past p) (pp : ∀ i x, Law (p i x))
    (hk : Past K) (row : ∀ i x a, ∑ b, K i x a b = p i x a)
    (g : Fin n → ZMod N → ZMod N → ℝ) :
    ∀ i, (∑ x : Row n N, ∑ y : Row n N, (∏ j, K j x (x j) (y j)) * g i (x i) (y i)) =
      ∑ x : Row n N, wt p x * ∑ a, ∑ b, K i x a b * g i a b := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    intro i
    refine Fin.cases ?_ ?_ i
    · have norm : ∑ x, wt p x = 1 := by
        rw [UPath.total p hp (fun _ => 1) (fun j x => (pp j x).2), prod_const_one]
      have tail (z : ZMod N) :
          (∑ x : Row n N, ∑ y : Row n N, ∏ j, UPath.drop K z j x (x j) (y j)) = 1 :=
        path_load_unit (UPath.drop K z) (UPath.drop p z) (hp.drop z) (fun k x => pp k.succ (Fin.cons z x))
          (fun k x => row k.succ (Fin.cons z x))
      calc
        _ = ∑ a, ∑ b, K 0 0 a b * g 0 a b := by
          rw [path_load_pair_split hk (fun x y => g 0 (x 0) (y 0))]
          refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
          simp only [Fin.cons_zero, ← sum_mul, tail, one_mul]
        _ = _ := by simp only [hk.zero, ← sum_mul, norm, one_mul]
    · intro i
      rw [path_load_pair_split hk (fun x y => g i.succ (x i.succ) (y i.succ)),
        path_load_single_split hp (fun x => ∑ a, ∑ b, K i.succ x a b * g i.succ a b)]
      refine sum_congr rfl fun z _ => ?_
      have tail := ih (UPath.drop K z) (UPath.drop p z) (hp.drop z)
        (fun k x => pp k.succ (Fin.cons z x)) (hk.drop z)
        (fun k x => row k.succ (Fin.cons z x)) (fun k => g k.succ) i
      simp only [Fin.cons_succ]
      rw [← sum_mul, row, tail] <;> rfl

theorem ulam_path_load {n N : ℕ} [NeZero N]
    (K : Fin n → Row n N → ZMod N → ZMod N → ℝ)
    (p : Fin n → Row n N → ZMod N → ℝ) (hp : Past p) (pp : ∀ i x, Law (p i x))
    (hk : Past K) (row : ∀ i x a, ∑ b, K i x a b = p i x a)
    (g : Fin n → ZMod N → ZMod N → ℝ) :
    (∑ x : Row n N, ∑ y : Row n N, (∏ j, K j x (x j) (y j)) * ∑ i, g i (x i) (y i)) =
      ∑ x : Row n N, wt p x * ∑ i, ∑ a, ∑ b, K i x a b * g i a b := by
  calc
    _ = ∑ i, ∑ x : Row n N, ∑ y : Row n N,
        (∏ j, K j x (x j) (y j)) * g i (x i) (y i) := by
      rw [sum_comm (s := (univ : Finset (Fin n)))]
      refine sum_congr rfl fun x _ => ?_
      simp only [mul_sum]
      exact sum_comm
    _ = ∑ i, ∑ x : Row n N, wt p x * ∑ a, ∑ b, K i x a b * g i a b :=
      sum_congr rfl fun i _ => path_load_at K p hp pp hk row g i
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]

end

open Finset UPath
open scoped Classical

lemma UStop.kernel {N : ℕ} [Fact N.Prime] (p : ZMod N → ℝ) (pp : USeq.Law p)
    (active : Prop) :
    ∃ K : (ZMod N × ZMod N) → ZMod N → ZMod N → ℝ,
      (∀ s a b, 0 ≤ K s a b) ∧ (∀ s a, (∑ b, K s a b) = p a) ∧
      (active → ∀ s b, (∑ a, K s a b) = 1 / (N:ℝ)) ∧
      (¬active → ∀ s a b, K s a b = if a=b then p a else 0) ∧
      (∑ s, ∑ a, ∑ b, K s a b *
        (if b=a ∨ b=a+1 ∨ b=a+s.1 ∨ b=a+s.2 then 0 else 1)) ≤
        (N:ℝ)^2 * 1024 * (∑ a, p a * (if active then min (Real.log (N*p a)) 2 else 0)) := by
  by_cases h : active
  · have np : 0 < (N : ℝ) := by exact_mod_cast (Fact.out (p := N.Prime)).pos
    let z := fun a => (N : ℝ) * p a
    have zn (a) : 0 ≤ z a := mul_nonneg np.le (pp.1 a)
    have zt : (∑ a, z a) = (N : ℝ) := by
      unfold z
      rw [← mul_sum, pp.2, mul_one]
    obtain ⟨L, nn, row, col, loss⟩ := ulam_average_transport z zn zt
    refine ⟨fun s a b => L s a b / (N : ℝ),
      fun s a b => div_nonneg (nn s a b) np.le, ?_, ?_, fun nh => (nh h).elim, ?_⟩
    · intro s a
      rw [← sum_div, row]
      change (N : ℝ) * p a / N = p a
      rw [mul_comm, mul_div_assoc, div_self np.ne', mul_one]
    · intro _ s b
      rw [← sum_div, col]
    have scale : (∑ a, z a * min (Real.log (z a)) 2) =
        (N : ℝ) * ∑ a, p a * min (Real.log (N*p a)) 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun a _ => mul_assoc _ _ _
    calc
      _ = (∑ s : ZMod N × ZMod N, ∑ a : ZMod N, ∑ b : ZMod N,
            if b=a ∨ b=a+1 ∨ b=a+s.1 ∨ b=a+s.2 then 0 else L s a b) /
            (N : ℝ) := by
        simp only [sum_div, mul_ite, mul_zero, mul_one, ite_div, zero_div]
      _ ≤ (N : ℝ)^2 * (1024 * ∑ a, z a * min (Real.log (z a)) 2) / N :=
        div_le_div_of_nonneg_right loss np.le
      _ = _ := by
        simp only [scale, if_pos h]
        rw [div_eq_iff np.ne']
        ring
  · refine ⟨fun _ a b => if a=b then p a else 0, ?_, ?_, fun ha => (h ha).elim,
      fun _ _ _ _ => rfl, ?_⟩
    · intro s a b
      change 0 ≤ (if a=b then p a else 0)
      split
      · exact pp.1 a
      · exact le_rfl
    · intro s a
      simp
    have zero (s : ZMod N × ZMod N) (a b : ZMod N) :
        (if a=b then p a else 0) *
          (if b=a ∨ b=a+1 ∨ b=a+s.1 ∨ b=a+s.2 then 0 else 1) = 0 := by
      by_cases he : a = b
      · subst b
        simp
      · simp [he]
    simp only [zero, if_neg h, mul_zero, sum_const_zero, le_refl]

namespace UStop
open Finset UPath USeq
open scoped Classical
variable {n N : ℕ} [Fact N.Prime]

abbrev Pair (N : ℕ) := ZMod N × ZMod N
abbrev Path (n N : ℕ) := Fin n → Row n N → ZMod N → ℝ
abbrev Link (n N : ℕ) := Fin n → Row n N → ZMod N → ZMod N → ℝ

def Active (p : Path n N) (L : ℝ) (i : Fin n) (x : Row n N) : Prop :=
  ∀ j : Fin n, j ≤ i → (∏ k ∈ univ.filter (fun k : Fin n => k < j), N*p k x (x k)) < L

lemma filt (p : Path n N) (L : ℝ) (x : Row n N) :
    (univ.filter fun a => Active p L a x) =
    (univ.filter fun i : Fin n => ∀ j : Fin n, j ≤ i →
      (∏ k ∈ univ.filter (fun k : Fin n => k < j), N*p k x (x k)) < L) := by
  ext i
  exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
    fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩⟩

lemma ready (p : Path n N) (hp : Past p) (L : ℝ) : Past (Active p L) := by
  intro i x y h
  have e (j : Fin n) (ji : j ≤ i) :
      (∏ k ∈ univ.filter (fun k : Fin n => k < j), N*p k x (x k)) =
      (∏ k ∈ univ.filter (fun k : Fin n => k < j), N*p k y (y k)) := by
    refine prod_congr rfl fun k hk => ?_
    have ki := lt_of_lt_of_le (mem_filter.mp hk).2 ji
    rw [h k ki,hp k x y (fun l lk => h l (lk.trans ki))]
  exact propext ⟨fun a j ji => (e j ji).symm.trans_lt (a j ji),
    fun a j ji => (e j ji).trans_lt (a j ji)⟩

noncomputable def miss (s : Pair N) (a b : ZMod N) : ℝ :=
  if b=a ∨ b=a+1 ∨ b=a+s.1 ∨ b=a+s.2 then 0 else 1
noncomputable def gain (p : Path n N) (L : ℝ) (i : Fin n) (x : Row n N) (a : ZMod N) :=
  if Active p L i x then min (Real.log (N*p i x a)) 2 else 0

lemma select (p : Path n N) (hp : Past p) (pp : ∀ i x, Law (p i x)) (L : ℝ) :
    ∃ K : Pair N → Link n N, (∀ s, Past (K s)) ∧
      (∀ s i x a b, 0 ≤ K s i x a b) ∧
      (∀ s i x a, (∑ b, K s i x a b) = p i x a) ∧
      (∀ s i x, Active p L i x → ∀ b, (∑ a, K s i x a b) = 1 / (N:ℝ)) ∧
      (∀ s i x, ¬Active p L i x → ∀ a b, K s i x a b = if a=b then p i x a else 0) ∧
      ∀ i x, (∑ s, ∑ a, ∑ b, K s i x a b * miss s a b) ≤
        (N:ℝ)^2 * 1024 * ∑ a, p i x a * gain p L i x a := by
  choose H spec using fun (q : {v : ZMod N → ℝ // Law v}) (e : Prop) =>
    UStop.kernel q.val q.property e
  let Q (i x) : {v : ZMod N → ℝ // Law v} := ⟨p i x,pp i x⟩
  refine ⟨fun s i x => H (Q i x) (Active p L i x) s,?_,
    fun s i x => (spec (Q i x) (Active p L i x)).1 s,
    fun s i x => (spec (Q i x) (Active p L i x)).2.1 s,
    fun s i x h => (spec (Q i x) _).2.2.1 h s,fun s i x h => (spec (Q i x) _).2.2.2.1 h s,
    fun i x => (spec (Q i x) (Active p L i x)).2.2.2.2⟩
  intro s i x y h
  have eq : Q i x = Q i y := Subtype.ext (hp i x y h)
  change H (Q i x) (Active p L i x) s = H (Q i y) (Active p L i y) s
  rw [eq,ready p hp L i x y h]

noncomputable def path (K : Link n N) (x y : Row n N) := ∏ i, K i x (x i) (y i)
lemma rows (K : Link n N) (p : Path n N) (row : ∀ i x a, (∑ b, K i x a b) = p i x a)
    (x : Row n N) : ∑ y, path K x y = wt p x :=
  UPath.total (fun i _ b => K i x (x i) b) (fun _ _ _ _ => rfl)
    (fun i => p i x (x i)) (fun i _ => row i x (x i))

lemma columns (X : Finset (Row n N)) (p : Path n N)
    (wp : wt p = uniformOn X) (pos : ∀ i x, x ∈ X → 0 < p i x (x i))
    (L : ℝ) (lp : 1 ≤ L) (big : L * X.card ≤ (N:ℝ)^n)
    (K : Link n N) (hk : Past K) (kn : ∀ i x a b, 0 ≤ K i x a b)
    (row : ∀ i x a, (∑ b, K i x a b) = p i x a)
    (col : ∀ i x, Active p L i x → ∀ b, (∑ a, K i x a b) = 1 / (N:ℝ))
    (diag : ∀ i x, ¬Active p L i x → ∀ a b, K i x a b = if a=b then p i x a else 0)
    (hp : Past p) (y : Row n N) : L * X.card * (∑ x, path K x y) ≤ 1 := by
  let R : Path n N := fun i x a => if Active p L i x then N * K i x a (y i)
    else if a=y i then 1 else 0
  have past : Past R := by
    intro i x v h
    unfold R
    rw [hk i x v h,ready p hp L i x v h]
  have np : 0 < (N:ℝ) := by exact_mod_cast (Fact.out (p:=N.Prime)).pos
  have norm : ∑ x, wt R x = 1 := by
    rw [UPath.total R past (fun _ => 1),prod_const_one]
    intro i x
    by_cases h : Active p L i x
    · simp only [R,if_pos h,←mul_sum,col i x h]
      field_simp
    simp [R,h]
  rw [mul_sum,←norm]
  refine sum_le_sum fun x _ => ?_
  have r0 : 0 ≤ wt R x := by
    unfold UPath.wt
    refine prod_nonneg fun i _ => ?_
    unfold R
    split
    · exact mul_nonneg np.le (kn _ _ _ _)
    split <;> norm_num
  have pn (z) : 0 ≤ path K x z := prod_nonneg fun _ _ => kn _ _ _ _
  by_cases hx : x ∈ X
  · let z (i) := N*p i x (x i)
    have mass : (X.card:ℝ) * wt p x = 1 := by
      rw [wp,uniformOn,if_pos hx]
      have xp : 0 < (X.card:ℝ) := by exact_mod_cast card_pos.mpr (show X.Nonempty from ⟨x,hx⟩)
      field_simp
    have total : L ≤ ∏ i, z i := by
      simp only [z,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
      change L ≤ (N:ℝ)^n * wt p x
      have wpos : 0 ≤ wt p x := by rw [wp]; exact un X x
      calc
        _ = (L * X.card) * wt p x := by rw [mul_assoc,mass,mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right big wpos
    have up := ulam_stopped_gain z L (fun i => mul_pos np (pos i x hx)) lp total
    have grow : L ≤ ∏ i, if Active p L i x then z i else 1 := by
      rw [←prod_filter,filt]
      exact up
    have hstep (i) :
        (if Active p L i x then z i else 1) * K i x (x i) (y i) = R i x (x i) * p i x (x i) := by
      unfold R z
      by_cases h : Active p L i x
      · simp only [if_pos h]; ring
      simp only [if_neg h,diag i x h]
      split <;> ring
    calc
      _ = L * path K x y * X.card := by ring
      _ ≤ ((∏ i, if Active p L i x then z i else 1) * path K x y) * X.card :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right grow (pn y)) (by positivity)
      _ = wt R x := by
        unfold path
        rw [← prod_mul_distrib]
        simp_rw [hstep]
        rw [prod_mul_distrib]
        change (wt R x * wt p x) * X.card = _
        rw [mul_assoc,mul_comm (wt p x),mass,mul_one]
  · have loss := single_le_sum (f:=path K x) (fun z _ => pn z) (mem_univ y)
    rw [rows K p row,wp,uniformOn,if_neg hx] at loss
    have non : 0 ≤ L := le_trans zero_le_one lp
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) loss).trans r0

end UStop

open Finset UPath USeq UStop

theorem ulam_stopped_transport {n N : ℕ} [Fact N.Prime]
    (X : Finset (Fin n → ZMod N)) (xn : X.Nonempty)
    (L : ℝ) (lp : 1 ≤ L) (big : L * X.card ≤ (N:ℝ)^n) :
    ∃ W : (ZMod N × ZMod N) → (Fin n → ZMod N) → (Fin n → ZMod N) → ℝ,
      (∀ s x y, 0 ≤ W s x y) ∧
      (∀ s x, (∑ y, W s x y) = UPath.uniformOn X x) ∧
      (∀ s y, L * X.card * (∑ x, W s x y) ≤ 1) ∧
      (∑ s, ∑ x, ∑ y, W s x y * ∑ i,
        if y i=x i ∨ y i=x i+1 ∨ y i=x i+s.1 ∨ y i=x i+s.2 then (0:ℝ) else 1) ≤
          (N:ℝ)^2 * 1024 * (Real.log L + 2) := by
  classical
  obtain ⟨p,pn,pt,hp,pos,_,_,mean⟩ := USeq.chain X xn
  have pp : ∀ i x, Law (p i x) := fun i x => ⟨pn i x,pt i x⟩
  have wp := UPath.recover X xn p pn pt hp pos mean
  obtain ⟨K,hk,kn,row,col,diag,fee⟩ := UStop.select p hp pp L
  refine ⟨fun s => path (K s),fun s x y => prod_nonneg fun _ _ => kn _ _ _ _ _,
    fun s x => (rows (K s) p (row s) x).trans (congrFun wp x),
    fun s => columns X p wp pos L lp big (K s) (hk s) (kn s) (row s) (col s) (diag s) hp,?_⟩
  let A (i x) := ∑ s, ∑ a, ∑ b, K s i x a b * miss s a b
  let C := (N:ℝ)^2 * 1024
  let G (i x a) := C * gain p L i x a
  have ha : Past A := by
    intro i x y h
    unfold A
    exact sum_congr rfl fun s _ => by rw [hk s i x y h]
  have hg : Past G := by
    intro i x y h
    funext a
    unfold G gain
    rw [ready p hp L i x y h,hp i x y h]
  have bound (i x) : A i x ≤ ∑ a, p i x a * G i x a := by
    refine (fee i x).trans_eq ?_
    rw [mul_sum]
    exact sum_congr rfl fun a _ => mul_left_comm _ _ _
  have np : 0 < (N:ℝ) := by exact_mod_cast (Fact.out (p:=N.Prime)).pos
  have price (x) (hx : x ∈ X) : (∑ i, G i x (x i)) ≤ C * (Real.log L + 2) := by
    unfold G gain
    rw [←mul_sum,← sum_filter,filt]
    refine mul_le_mul_of_nonneg_left ?_ (by unfold C; positivity)
    exact ulam_stopped_cost (fun i => N * p i x (x i)) L (fun i => mul_pos np (pos i x hx)) lp
  calc
    _ = ∑ x, wt p x * ∑ i, A i x := by
      have bill (s : Pair N) :
          (∑ x, ∑ y, path (K s) x y * ∑ i, miss s (x i) (y i)) =
            ∑ x, wt p x * ∑ i, ∑ a, ∑ b, K s i x a b * miss s a b :=
        ulam_path_load (K s) p hp pp (hk s) (row s) (fun _ => miss s)
      change (∑ s, ∑ x, ∑ y, path (K s) x y * ∑ i, miss s (x i) (y i)) = _
      simp_rw [bill]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [←mul_sum,sum_comm]
    _ ≤ ∑ x, wt p x * ∑ i, G i x (x i) := ulam_prefix_charge p hp pp A ha G hg bound
    _ ≤ _ := by
      rw [wp,usum,div_le_iff₀ (show 0 < (X.card:ℝ) by exact_mod_cast card_pos.mpr xn)]
      exact (sum_le_sum price).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_comm])
