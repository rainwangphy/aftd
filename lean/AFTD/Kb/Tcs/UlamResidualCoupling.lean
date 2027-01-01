import AFTD.Prelude

/-!
# ulam_residual_coupling

Topic: combinatorics   Node: 53db667dca19

Provenance: helper lemma. IN-3823, OP-4544. arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. Proposed extension to t ≥ n^ε, state/campaigns/ulam_anticode_conjecture/coupling.md, Section 2. The repair retains the zero entries that prevent unwanted matches.

Let p and q be finite probability vectors and C a nonnegative matrix whose row and column sums are within a relative error e/10 of these vectors, with 0<e≤1/100. For all real functions F,G assume its bilinear form differs from the product of the means by at most e times the product of their respective root mean squares. There is a coupling L with exact marginals p,q supported where C is positive and with maximal correlation at most 4e.
-/

set_option maxHeartbeats 1200000
section

namespace UTransport
open Finset
open scoped Classical

variable {α β : Type} [Fintype α] [Fintype β]

private noncomputable def debit (p : α → ℝ) (u : α) (δ : ℝ) (i : α) : ℝ :=
  p i - (if i = u then δ else 0)

private lemma sum_debit (p : α → ℝ) (u : α) (δ : ℝ) (A : Finset α) :
    (∑ i ∈ A, debit p u δ i) = (∑ i ∈ A, p i) - (if u ∈ A then δ else 0) := by
  simp only [debit, sum_sub_distrib, sum_ite_eq']

private lemma debit_nonneg {p : α → ℝ} {u : α} {δ : ℝ} (hp : ∀ i, 0 ≤ p i)
    (hu : δ ≤ p u) (i : α) : 0 ≤ debit p u δ i := by
  by_cases hi : i = u
  · subst i
    simpa [debit] using sub_nonneg.mpr hu
  · simpa [debit, hi] using hp i

private lemma erase_cost (p : α → ℝ) (A : Finset α) (u : α) (hu : 0 ≤ p u) :
    (∑ i ∈ A, p i) ≤ (∑ i ∈ A.erase u, p i) + p u := by
  by_cases ha : u ∈ A
  · exact (sum_erase_add A p ha).symm.le
  · rw [erase_eq_of_notMem ha]
    exact le_add_of_nonneg_right hu

/-- The largest deficit on a rectangle missing E is the amount to send on
the new edge. The full row set with no columns has deficit zero. -/
private lemma residual (E : Finset (α × β)) (u : α) (v : β)
    (p : α → ℝ) (q : β → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (cut : ∀ A : Finset α, ∀ B : Finset β,
      (∀ i ∈ A, ∀ j ∈ B, (i,j) ∉ insert (u,v) E) →
      (∑ i ∈ A, p i) + (∑ j ∈ B, q j) ≤ ∑ i, p i) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ p u ∧ δ ≤ q v ∧
      ∀ A : Finset α, ∀ B : Finset β, (∀ i ∈ A, ∀ j ∈ B, (i,j) ∉ E) →
        (∑ i ∈ A, debit p u δ i) + (∑ j ∈ B, debit q v δ j) ≤ ∑ i, debit p u δ i := by
  let free (A : Finset α) (B : Finset β) := ∀ i ∈ A, ∀ j ∈ B, (i,j) ∉ E
  have bound (A : Finset α) (B : Finset β) (h : free A B) (skip : u ∉ A ∨ v ∉ B) :
      (∑ i ∈ A, p i) + (∑ j ∈ B, q j) ≤ ∑ i, p i := by
    apply cut A B
    intro i hi j hj hij
    rcases mem_insert.mp hij with pair | edge
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
      exact skip.elim (fun ha => ha hi) (fun hb => hb hj)
    · exact h i hi j hj edge
  let R := (univ : Finset (Finset α × Finset β)).filter fun ab => free ab.1 ab.2
  have valid (A : Finset α) (B : Finset β) (h : free A B) : (A,B) ∈ R :=
    mem_filter.mpr ⟨mem_univ _,h⟩
  have base : free univ ∅ := by simp [free]
  obtain ⟨⟨X,Y⟩,xy,best⟩ := R.exists_max_image
    (fun ab => (∑ i ∈ ab.1, p i) + (∑ j ∈ ab.2, q j)) ⟨_,valid univ ∅ base⟩
  have clean : free X Y := (mem_filter.mp xy).2
  let δ := (∑ i ∈ X, p i) + (∑ j ∈ Y, q j) - ∑ i, p i
  have sharp : (∑ i ∈ X, p i) + (∑ j ∈ Y, q j) = (∑ i, p i) + δ := by
    unfold δ
    ring
  have upper (A : Finset α) (B : Finset β) (h : free A B) :
      (∑ i ∈ A, p i) + (∑ j ∈ B, q j) ≤ (∑ i, p i) + δ := by
    rw [← sharp]
    exact best _ (valid A B h)
  have nonneg : 0 ≤ δ := by
    have base_bound := upper univ ∅ base
    rw [sum_empty,add_zero] at base_bound
    linarith only [base_bound]
  have pu : δ ≤ p u := by
    have h := bound (X.erase u) Y (fun i hi => clean i (mem_of_mem_erase hi))
      (Or.inl (notMem_erase _ _))
    linarith only [h, sharp, erase_cost p X u (hp u)]
  have qv : δ ≤ q v := by
    have h := bound X (Y.erase v) (fun i hi j hj => clean i hi j (mem_of_mem_erase hj))
      (Or.inr (notMem_erase _ _))
    linarith only [h, sharp, erase_cost q Y v (hq v)]
  refine ⟨δ,nonneg,pu,qv,?_⟩
  intro A B h
  simp only [sum_debit, mem_univ, if_true]
  by_cases ua : u ∈ A
  · by_cases vb : v ∈ B
    · rw [if_pos ua,if_pos vb]
      linarith only [upper A B h]
    · rw [if_pos ua,if_neg vb]
      linarith only [bound A B h (Or.inr vb)]
  · by_cases vb : v ∈ B
    · rw [if_neg ua,if_pos vb]
      linarith only [bound A B h (Or.inl ua)]
    rw [if_neg ua,if_neg vb]
    have first : free (X ∪ A) (Y ∩ B) := by
      intro i hi j hj
      obtain ⟨jy,jb⟩ := mem_inter.mp hj
      rcases mem_union.mp hi with ix | ia
      · exact clean i ix j jy
      · exact h i ia j jb
    have second : free (X ∩ A) (Y ∪ B) := by
      intro i hi j hj
      obtain ⟨ix,ia⟩ := mem_inter.mp hi
      rcases mem_union.mp hj with jy | jb
      · exact clean i ix j jy
      · exact h i ia j jb
    have one := bound _ _ first (Or.inr fun hv => vb (mem_inter.mp hv).2)
    have two := bound _ _ second (Or.inl fun hu => ua (mem_inter.mp hu).2)
    have rows := sum_union_inter (s₁ := X) (s₂ := A) (f := p)
    have cols := sum_union_inter (s₁ := Y) (s₂ := B) (f := q)
    linarith only [one,two,rows,cols,sharp]

/-- Transport the prescribed row and column masses along the allowed edges. -/
lemma flow (E : Finset (α × β)) (p : α → ℝ) (q : β → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (eq : ∑ i, p i = ∑ j, q j)
    (cut : ∀ A : Finset α, ∀ B : Finset β, (∀ i ∈ A, ∀ j ∈ B, (i,j) ∉ E) →
      (∑ i ∈ A, p i) + (∑ j ∈ B, q j) ≤ ∑ i, p i) :
    ∃ L : α → β → ℝ, (∀ i j, 0 ≤ L i j) ∧
      (∀ i j, (i,j) ∉ E → L i j = 0) ∧
      (∀ i, ∑ j, L i j = p i) ∧ (∀ j, ∑ i, L i j = q j) := by
  induction E using Finset.induction_on generalizing p q with
  | empty =>
    have both := cut univ univ (by simp)
    have rows : (∑ i, p i) ≤ 0 := by linarith only [both,eq]
    have cols : (∑ j, q j) ≤ 0 := eq.symm.le.trans rows
    refine ⟨fun _ _ => 0,fun _ _ => le_rfl,fun _ _ _ => rfl,?_,?_⟩
    · intro i
      rw [sum_const_zero]
      exact le_antisymm (hp i)
        ((single_le_sum (f := p) (fun a _ => hp a) (mem_univ i)).trans rows)
    · intro j
      rw [sum_const_zero]
      exact le_antisymm (hq j)
        ((single_le_sum (f := q) (fun b _ => hq b) (mem_univ j)).trans cols)
  | @insert e E _ ih =>
    obtain ⟨u,v⟩ := e
    obtain ⟨δ,nonneg,pu,qv,next_cut⟩ := residual E u v p q hp hq cut
    have balance : (∑ i, debit p u δ i) = ∑ j, debit q v δ j := by
      simp only [sum_debit,mem_univ,if_true,eq]
    obtain ⟨L,pos,zero,rows,cols⟩ := ih (debit p u δ) (debit q v δ)
      (debit_nonneg hp pu) (debit_nonneg hq qv) balance next_cut
    refine ⟨fun i j => L i j + (if i = u ∧ j = v then δ else 0),?_,?_,?_,?_⟩
    · intro i j
      apply add_nonneg (pos i j)
      split
      · exact nonneg
      · exact le_rfl
    · intro i j outside
      have off : (i,j) ∉ E := fun h => outside (mem_insert_of_mem h)
      have diff : ¬ (i = u ∧ j = v) := by
        rintro ⟨rfl,rfl⟩
        exact outside (mem_insert_self _ _)
      simp only [zero i j off,if_neg diff,add_zero]
    · intro i
      by_cases hi : i = u <;> simp [sum_add_distrib,hi,rows,debit]
    · intro j
      by_cases hj : j = v <;> simp [sum_add_distrib,hj,cols,debit]

end UTransport

end

section

namespace UTransport
open Finset
open scoped Classical

private lemma indicator_sums {α : Type} [Fintype α] (p : α → ℝ) (A : Finset α) :
    (∑ i, p i * (if i ∈ A then 1 else 0)) = (∑ i ∈ A, p i) ∧
    (∑ i, p i * (if i ∈ A then (1 : ℝ) else 0)^2) = ∑ i ∈ A, p i := by
  rw [← Fintype.sum_ite_mem A p]
  constructor
  · refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ A <;> simp [hi]
  · refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ A <;> simp [hi]

private lemma indicator_joint {α β : Type} [Fintype α] [Fintype β]
    (C : α → β → ℝ) (A : Finset α) (B : Finset β) :
    (∑ i, ∑ j, C i j * (if i ∈ A then 1 else 0) * (if j ∈ B then 1 else 0)) =
    ∑ i ∈ A, ∑ j ∈ B, C i j := by
  rw [← Fintype.sum_ite_mem A (fun i => ∑ j ∈ B, C i j)]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ A
  · simp only [if_pos hi, mul_one, mul_ite, mul_zero]
    exact Fintype.sum_ite_mem B (C i)
  simp [hi]

-- A failed expansion bound forces the opposite complement to have large mass.
private lemma large_complement {e x z M : ℝ}
    (lo : 0 < e) (hi : e ≤ 1/100) (nz : 0 ≤ z) (bad : 2*z < 3*x)
    (mass : (1-e/10)*x ≤ M) (mix : (M-x*z)^2 ≤ e^2*x*z) : 9/10 ≤ z := by
  have hx : 0 < x := by linarith only [bad, nz]
  have bound : e^2*x*z ≤ (2*e*x)^2 := by
    calc
      _ ≤ e^2*x*(4*x) :=
        mul_le_mul_of_nonneg_left (by linarith only [bad, hx]) (mul_nonneg (sq_nonneg e) hx.le)
      _ = _ := by ring
  have excess : M-x*z ≤ 2*e*x := le_of_sq_le_sq (mix.trans bound) (by positivity)
  have lower : 1-e/10-2*e ≤ z := by
    refine le_of_mul_le_mul_left ?_ hx
    linarith only [mass, excess]
  linarith only [hi, lower]

lemma cut {α β : Type} [Fintype α] [Fintype β]
    (p : α → ℝ) (q : β → ℝ) (C : α → β → ℝ) (e : ℝ)
    (lo : 0 < e) (hi : e ≤ 1/100)
    (pn : ∀ i, 0 ≤ p i) (qn : ∀ j, 0 ≤ q j)
    (pt : ∑ i, p i = 1) (qt : ∑ j, q j = 1)
    (row : ∀ i, (1-e/10)*p i ≤ ∑ j, C i j)
    (col : ∀ j, (1-e/10)*q j ≤ ∑ i, C i j)
    (mix : ∀ (F : α → ℝ) (G : β → ℝ),
      ((∑ i, ∑ j, C i j * F i * G j) - (∑ i, p i * F i) * (∑ j, q j * G j))^2 ≤
      e^2 * (∑ i, p i * (F i)^2) * (∑ j, q j * (G j)^2))
    (A : Finset α) (B : Finset β) (empty : ∀ i ∈ A, ∀ j ∈ B, C i j = 0) :
    3 * (∑ i ∈ A, p i) ≤ 2 * (∑ j ∈ Bᶜ, q j) ∨
    3 * (∑ j ∈ B, q j) ≤ 2 * (∑ i ∈ Aᶜ, p i) := by
  have rect (U : Finset α) (V : Finset β) :
      ((∑ i ∈ U, ∑ j ∈ V, C i j) - (∑ i ∈ U, p i) * (∑ j ∈ V, q j))^2 ≤
      e^2 * (∑ i ∈ U, p i) * (∑ j ∈ V, q j) := by
    have h := mix (fun i => if i ∈ U then 1 else 0) (fun j => if j ∈ V then 1 else 0)
    obtain ⟨p₁, p₂⟩ := indicator_sums p U
    obtain ⟨q₁, q₂⟩ := indicator_sums q V
    rw [indicator_joint C U V, p₁, q₁, p₂, q₂] at h
    exact h
  have r : (1-e/10)*(∑ i ∈ A, p i) ≤ ∑ i ∈ A, ∑ j ∈ Bᶜ, C i j := by
    rw [mul_sum]
    refine sum_le_sum fun i hia => ?_
    have zero : ∑ j ∈ B, C i j = 0 := sum_eq_zero fun j hj => empty i hia j hj
    have h := row i
    rw [← sum_add_sum_compl B (C i), zero, zero_add] at h
    exact h
  have c : (1-e/10)*(∑ j ∈ B, q j) ≤ ∑ i ∈ Aᶜ, ∑ j ∈ B, C i j := by
    rw [mul_sum, sum_comm]
    refine sum_le_sum fun j hj => ?_
    have zero : ∑ i ∈ A, C i j = 0 := sum_eq_zero fun i hia => empty i hia j hj
    have h := col j
    rw [← sum_add_sum_compl A (fun i => C i j), zero, zero_add] at h
    exact h
  by_contra! bad
  have nz : 0 ≤ ∑ j ∈ Bᶜ, q j := sum_nonneg fun j _ => qn j
  have nw : 0 ≤ ∑ i ∈ Aᶜ, p i := sum_nonneg fun i _ => pn i
  have z := large_complement lo hi nz bad.1 r (rect A Bᶜ)
  have rev := rect Aᶜ B
  rw [mul_comm (∑ i ∈ Aᶜ, p i) (∑ j ∈ B, q j),
      mul_right_comm (e^2) (∑ i ∈ Aᶜ, p i) (∑ j ∈ B, q j)] at rev
  have w := large_complement lo hi nw bad.2 c rev
  linarith only [bad.1, bad.2, z, w, (sum_add_sum_compl A p).trans pt,
    (sum_add_sum_compl B q).trans qt]

end UTransport

end

section

namespace UTransport
open Finset

private lemma fill_cs {α β : Type} [Fintype α] [Fintype β]
    (R : α → β → ℝ) (rn : ∀ i j, 0 ≤ R i j) (F : α → ℝ) (G : β → ℝ) :
    (∑ i, ∑ j, R i j * F i * G j)^2 ≤
      (∑ i, ∑ j, R i j * (F i)^2) * (∑ i, ∑ j, R i j * (G j)^2) := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ ?_ ?_ ?_
  · exact fun i _ => sum_nonneg fun j _ => mul_nonneg (rn i j) (sq_nonneg _)
  · exact fun i _ => sum_nonneg fun j _ => mul_nonneg (rn i j) (sq_nonneg _)
  · intro i _
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ ?_ ?_ ?_
    · exact fun j _ => mul_nonneg (rn i j) (sq_nonneg _)
    · exact fun j _ => mul_nonneg (rn i j) (sq_nonneg _)
    · intro j _
      exact le_of_eq (by ring)

private lemma fill_rows {α β : Type} [Fintype α] [Fintype β]
    (R : α → β → ℝ) (p F : α → ℝ) (e : ℝ)
    (rb : ∀ i, ∑ j, R i j ≤ 2 * e * p i) :
    (∑ i, ∑ j, R i j * (F i)^2) ≤ 2 * e * (∑ i, p i * (F i)^2) := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (rb i) (sq_nonneg _)

private lemma fill_split {α β : Type} [Fintype α] [Fintype β]
    (C R : α → β → ℝ) (F : α → ℝ) (G : β → ℝ) (e : ℝ) :
    (∑ i, ∑ j, ((1-e)*C i j + R i j) * F i * G j) =
      (1-e)*(∑ i, ∑ j, C i j * F i * G j) + (∑ i, ∑ j, R i j * F i * G j) := by
  simp only [add_mul, sum_add_distrib]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

private lemma fill_scalar {e x y c r : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1)
    (xn : 0 ≤ x) (yn : 0 ≤ y) (m : c^2 ≤ e^2*x*y)
    (b : r^2 ≤ (2*e*x)*(2*e*y)) :
    ((1-e)*c+r)^2 ≤ (4*e)^2*x*y := by
  have a : (1-e)^2 ≤ 1 := by
    nlinarith only [lo, mul_nonneg lo (sub_nonneg.mpr hi)]
  have h : ((1-e)*c)^2 ≤ c^2 := by
    rw [mul_pow]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right a (sq_nonneg c)
  have hn := mul_nonneg (mul_nonneg (sq_nonneg e) xn) yn
  nlinarith only [m, b, h, hn, sq_nonneg ((1-e)*c-r)]

lemma fill_mix {α β : Type} [Fintype α] [Fintype β]
    (p : α → ℝ) (q : β → ℝ) (C R : α → β → ℝ) (e : ℝ)
    (lo : 0 ≤ e) (hi : e ≤ 1)
    (pn : ∀ i, 0 ≤ p i) (qn : ∀ j, 0 ≤ q j) (rn : ∀ i j, 0 ≤ R i j)
    (rb : ∀ i, ∑ j, R i j ≤ 2 * e * p i)
    (cb : ∀ j, ∑ i, R i j ≤ 2 * e * q j)
    (mix : ∀ (F : α → ℝ) (G : β → ℝ),
      (∑ i, p i * F i) = 0 → (∑ j, q j * G j) = 0 →
      (∑ i, ∑ j, C i j * F i * G j)^2 ≤
        e^2 * (∑ i, p i * (F i)^2) * (∑ j, q j * (G j)^2)) :
    ∀ (F : α → ℝ) (G : β → ℝ),
      (∑ i, p i * F i) = 0 → (∑ j, q j * G j) = 0 →
      (∑ i, ∑ j, ((1-e)*C i j + R i j) * F i * G j)^2 ≤
        (4*e)^2 * (∑ i, p i * (F i)^2) * (∑ j, q j * (G j)^2) := by
  intro F G hF hG
  have xn : 0 ≤ ∑ i, p i * (F i)^2 :=
    sum_nonneg fun i _ => mul_nonneg (pn i) (sq_nonneg _)
  have yn : 0 ≤ ∑ j, q j * (G j)^2 :=
    sum_nonneg fun j _ => mul_nonneg (qn j) (sq_nonneg _)
  have right : (∑ i, ∑ j, R i j * (G j)^2) ≤ 2*e*(∑ j, q j * (G j)^2) := by
    rw [sum_comm]
    exact fill_rows (fun j i => R i j) q G e cb
  rw [fill_split C R F G e]
  refine fill_scalar lo hi xn yn (mix F G hF hG) ((fill_cs R rn F G).trans ?_)
  refine mul_le_mul (fill_rows R p F e rb) right ?_ ?_
  · exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (rn i j) (sq_nonneg _)
  · exact mul_nonneg (mul_nonneg (by norm_num) lo) xn

end UTransport

end

namespace UTransport
open Finset

private lemma residue {α β : Type} [Fintype α] [Fintype β]
    (p : α → ℝ) (C : α → β → ℝ) (e : ℝ)
    (lo : 0 < e) (hi : e ≤ 1/100) (pn : ∀ i, 0 ≤ p i)
    (row : ∀ i, (1-e/10)*p i ≤ ∑ j, C i j)
    (row' : ∀ i, ∑ j, C i j ≤ (1+e/10)*p i)
    (r : α → ℝ) (defr : ∀ i, r i = p i - (1-e)*(∑ j, C i j)) :
    (∀ i, 0 ≤ r i) ∧ (∀ i, r i ≤ 2*e*p i) ∧
    ∀ A : Finset α, (9/10)*e*(∑ i ∈ A, p i) ≤ ∑ i ∈ A, r i ∧
      ∑ i ∈ A, r i ≤ (11/10)*e*(∑ i ∈ A, p i) := by
  have b (i : α) : (9/10)*e*p i ≤ r i ∧ r i ≤ (11/10)*e*p i := by
    rw [defr i]
    have h := mul_nonneg (sq_nonneg e) (pn i)
    have h' : 0 ≤ 1-e := by linarith
    constructor
    · nlinarith only [h,mul_le_mul_of_nonneg_left (row' i) h']
    · nlinarith only [h,mul_le_mul_of_nonneg_left (row i) h']
  refine ⟨fun i => le_trans (mul_nonneg (by positivity) (pn i)) (b i).1,
    fun i => le_trans (b i).2 (mul_le_mul_of_nonneg_right (by linarith) (pn i)),?_⟩
  intro A
  rw [mul_sum,mul_sum]
  exact ⟨sum_le_sum (fun i _ => (b i).1),sum_le_sum (fun i _ => (b i).2)⟩

private lemma cutSum {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (p r : α → ℝ) (q s : β → ℝ) (e : ℝ) (lo : 0 < e)
    (A : Finset α) (B : Finset β)
    (u : 3 * (∑ i ∈ A, p i) ≤ 2 * (∑ j ∈ Bᶜ, q j))
    (pn : ∀ i, 0 ≤ p i)
    (a : ∑ i ∈ A, r i ≤ (11/10)*e*(∑ i ∈ A, p i))
    (b : (9/10)*e*(∑ j ∈ Bᶜ, q j) ≤ ∑ j ∈ Bᶜ, s j) :
    ∑ i ∈ A, r i + ∑ j ∈ B, s j ≤ ∑ j, s j := by
  have h : 0 ≤ ∑ i ∈ A, p i := sum_nonneg fun i _ => pn i
  nlinarith only [a,b, sum_add_sum_compl B s, mul_le_mul_of_nonneg_left u lo.le,
    mul_nonneg lo.le h]

end UTransport

open Finset

theorem ulam_residual_coupling {α β : Type} [Fintype α] [Fintype β]
    (p : α → ℝ) (q : β → ℝ) (C : α → β → ℝ) (e : ℝ)
    (lo : 0 < e) (hi : e ≤ 1/100) (pn : ∀ i, 0 ≤ p i) (qn : ∀ j, 0 ≤ q j)
    (pt : ∑ i, p i = 1) (qt : ∑ j, q j = 1) (cn : ∀ i j, 0 ≤ C i j)
    (row : ∀ i, (1-e/10)*p i ≤ ∑ j, C i j)
    (row' : ∀ i, ∑ j, C i j ≤ (1+e/10)*p i)
    (col : ∀ j, (1-e/10)*q j ≤ ∑ i, C i j)
    (col' : ∀ j, ∑ i, C i j ≤ (1+e/10)*q j)
    (mix : ∀ (F : α → ℝ) (G : β → ℝ),
      ((∑ i, ∑ j, C i j * F i * G j) - (∑ i, p i * F i) * (∑ j, q j * G j))^2 ≤
        e^2 * (∑ i, p i * (F i)^2) * (∑ j, q j * (G j)^2)) :
    ∃ L : α → β → ℝ, (∀ i j, 0 ≤ L i j) ∧ (∀ i j, C i j = 0 → L i j = 0) ∧
      (∀ i, ∑ j, L i j = p i) ∧ (∀ j, ∑ i, L i j = q j) ∧
      ∀ (F : α → ℝ) (G : β → ℝ), (∑ i, p i * F i) = 0 → (∑ j, q j * G j) = 0 →
      (∑ i, ∑ j, L i j * F i * G j)^2 ≤
        (4*e)^2 * (∑ i, p i * (F i)^2) * (∑ j, q j * (G j)^2) := by
  classical
  let r := fun i => p i - (1-e)*(∑ j, C i j)
  let s := fun j => q j - (1-e)*(∑ i, C i j)
  obtain ⟨rn,rb,ra⟩ := UTransport.residue p C e lo hi pn row row' r (fun _ => rfl)
  obtain ⟨sn,sb,sa⟩ := UTransport.residue q (fun j i => C i j) e lo hi qn col col' s
    (fun _ => rfl)
  have eq : ∑ i, r i = ∑ j, s j := by
    simp only [r,s,sum_sub_distrib,pt,qt,← mul_sum]
    rw [sum_comm]
  let E := univ.filter (fun x : α × β => C x.1 x.2 ≠ 0)
  have cuts : ∀ A : Finset α, ∀ B : Finset β, (∀ i ∈ A, ∀ j ∈ B, (i,j) ∉ E) →
      ∑ i ∈ A, r i + ∑ j ∈ B, s j ≤ ∑ i, r i := by
    intro A B empty
    have zero : ∀ i ∈ A, ∀ j ∈ B, C i j = 0 := by
      intro i ai j bj
      simpa [E] using empty i ai j bj
    rcases UTransport.cut p q C e lo hi pn qn pt qt row col mix A B zero with u|u
    · rw [eq]
      exact UTransport.cutSum p r q s e lo A B u pn (ra A).2 (sa Bᶜ).1
    · rw [add_comm]
      exact UTransport.cutSum q s p r e lo B A u qn (sa B).2 (ra Aᶜ).1
  obtain ⟨R,rpos,supp,rr,rc⟩ := UTransport.flow E r s rn sn eq cuts
  refine ⟨fun i j => (1-e)*C i j + R i j, fun i j =>
    add_nonneg (mul_nonneg (by linarith) (cn i j)) (rpos i j),?_,?_,?_,?_⟩
  · intro i j z
    simp only [z,mul_zero,zero_add]
    exact supp i j (by simp [E,z])
  · intro i
    rw [sum_add_distrib,← mul_sum,rr]
    unfold r
    ring
  · intro j
    rw [sum_add_distrib,← mul_sum,rc]
    unfold s
    ring
  refine UTransport.fill_mix p q C R e lo.le (by linarith) pn qn rpos
    (fun i => (rr i).trans_le (rb i)) (fun j => (rc j).trans_le (sb j)) ?_
  intro F G fp gq
  simpa only [fp,gq,zero_mul,sub_zero] using mix F G
