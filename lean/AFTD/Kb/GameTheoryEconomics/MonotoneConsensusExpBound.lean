import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# monotone_consensus_exp_bound

Topic: fair_division   Node: 9e7df7796a6b

Provenance: original. Related work: OP-4563. Compare the distance construction for two bundles in arXiv:2509.09252 Section 4 and consensus by necklace splitting in arXiv:2608.04340 Corollary 2. This finite exponential bound allows any number of bundles.

Given any l monotone nonnegative real valuations on m goods and any n at least two, if a positive real t satisfies l times n squared times (n minus two plus twice cosh t) to the power m strictly less than n to the power m times exp((c+1)t), there exists a partition of all the goods into n bundles, possibly empty, such that for each valuation and each ordered pair of bundles, deleting at most c goods from the first leaves value at most that of the second.
-/

set_option maxHeartbeats 1800000
namespace MenuBound
open Finset
variable {n m c : ℕ}
abbrev Menu (n m : ℕ) := Fin m → Fin n
def Bad (c : ℕ) (v : Finset (Fin m) → ℝ) (a b : Fin n) (A : Menu n m) : Prop :=
  ¬ ∃ R ⊆ allocation_bundle A a, R.card ≤ c ∧
    v (allocation_bundle A a \ R) ≤ v (allocation_bundle A b)

lemma expPair {t x y : ℝ} (ht : 0 ≤ t) (hd : |x-y| ≤ 2) :
    Real.exp (x*t) + Real.exp (y*t) ≤ 2 * Real.cosh t * Real.exp (((x+y)/2)*t) := by
  have eq : Real.exp (x*t) + Real.exp (y*t) =
      2 * Real.cosh ((x-y)/2*t) * Real.exp (((x+y)/2)*t) := by
    rw [Real.cosh_eq]
    rw [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num),add_mul,← Real.exp_add,← Real.exp_add]
    ring_nf
  rw [eq]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.cosh_le_cosh.mpr
  rw [abs_mul,abs_div,abs_of_nonneg ht,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  exact mul_le_of_le_one_left ht (by linarith only [hd])

lemma mgf (a b : Fin n) (ne : a ≠ b) (t : ℝ) (ht : 0 ≤ t)
    (f : Menu n m → ℝ)
    (rev : ∀ A, f ((Equiv.swap a b) ∘ A) = -f A)
    (lip : ∀ A B : Menu n m, ∀ x, (∀ i, i ≠ x → A i = B i) → |f A - f B| ≤ 2) :
    ∑ A, Real.exp (f A * t) ≤ ((n:ℝ) - 2 + 2 * Real.cosh t)^m := by
  classical
  induction m with
  | zero =>
    have e (A : Menu n 0) : f A = 0 := by
      have h := rev A
      rw [Subsingleton.elim (Equiv.swap a b ∘ A) A] at h
      linarith only [h]
    simp [e]
  | succ m ih =>
    let swap := Equiv.swap a b
    let add := fun i (A : Menu n m) => (Fin.cons i A : Menu n (m+1))
    let F := fun i (A : Menu n m) => f (add i A)
    let H := fun A : Menu n m => (F a A + F b A)/2
    let q := (n:ℝ) - 2 + 2 * Real.cosh t
    have flip (i) (A : Menu n m) : F (swap i) (swap ∘ A) = -F i A := by
      have eq : add (swap i) (swap ∘ A) = swap ∘ add i A := by
        ext x
        cases x using Fin.cases <;> simp [add]
      unfold F
      rw [eq]
      exact rev _
    have lips (i) (A B : Menu n m) (x) (e : ∀ j, j ≠ x → A j = B j) :
        |F i A - F i B| ≤ 2 := by
      apply lip _ _ x.succ
      intro j
      cases j using Fin.cases with
      | zero => simp [add]
      | succ j => simpa [add] using e j
    have high : ∑ A, Real.exp (H A*t) ≤ q^m := by
      apply ih
      · intro A
        have l := flip a A
        have r := flip b A
        simp only [swap,Equiv.swap_apply_left,Equiv.swap_apply_right] at l r
        unfold H
        rw [r,l]
        ring
      intro A B x e
      obtain ⟨ha,ha'⟩ := abs_le.mp (lips a A B x e)
      obtain ⟨hb,hb'⟩ := abs_le.mp (lips b A B x e)
      unfold H
      apply abs_le.mpr
      constructor <;> linarith only [ha,ha',hb,hb']
    let W := fun i => ∑ A : Menu n m, Real.exp (F i A*t)
    have two : W a + W b ≤ 2 * Real.cosh t * q^m := by
      unfold W
      rw [← sum_add_distrib]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left high
        (mul_nonneg (by norm_num) (Real.cosh_pos _).le))
      rw [mul_sum]
      apply sum_le_sum
      intro A _
      apply expPair ht
      apply lip _ _ 0
      intro x
      cases x using Fin.cases <;> simp [add]
    let E := (univ : Finset (Fin n)).erase a
    have eb : b ∈ E := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
    have rest : ∑ i ∈ E.erase b, W i ≤ ((n:ℝ)-2) * q^m := by
      have r : (E.erase b).card + 2 = n := by
        rw [card_erase_of_mem eb]
        have h := card_erase_add_one (mem_univ a)
        rw [card_univ,Fintype.card_fin] at h
        have p := card_pos.mpr (show E.Nonempty from ⟨b,eb⟩)
        change E.card+1 = n at h
        omega
      calc
        _ ≤ ∑ _i ∈ E.erase b, q^m := by
          apply sum_le_sum
          intro i hi
          have l := (mem_erase.mp (mem_erase.mp hi).2).1
          have u := (mem_erase.mp hi).1
          exact ih (F i) (fun A => by
            simpa only [swap,Equiv.swap_apply_of_ne_of_ne l u] using flip i A) (lips i)
        _ = _ := by
          have rc : ((E.erase b).card:ℝ) + 2 = n := by exact_mod_cast r
          rw [sum_const,nsmul_eq_mul,show ((E.erase b).card:ℝ) = n - 2 by linarith only [rc]]
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ => Fin n),Fintype.sum_prod_type]
    change ∑ i, W i ≤ q^(m+1)
    rw [← add_sum_erase _ W (mem_univ a)]
    change W a + ∑ i ∈ E, W i ≤ _
    rw [← add_sum_erase _ W eb,← add_assoc,pow_succ]
    refine (add_le_add two rest).trans_eq ?_
    unfold q
    ring

lemma separate (v : Finset (Fin m) → ℝ) (hv : is_monotone_valuation v)
    (a b : Fin n) (ne : a ≠ b) (c : ℕ) :
    ∃ f : Menu n m → ℝ, (∀ A, f ((Equiv.swap a b) ∘ A) = - f A) ∧
      (∀ A B : Menu n m, ∀ x, (∀ i, i ≠ x → A i = B i) → |f A - f B| ≤ 2) ∧
      ∀ A, Bad c v a b A → (c : ℝ) + 1 ≤ f A := by
  classical
  let s : Menu n m → Menu n m := fun A => (Equiv.swap a b) ∘ A
  have twice (A : Menu n m) : s (s A) = A := by
    funext i
    exact Equiv.swap_apply_self a b (A i)
  have strict (A B : Menu n m) (bad : Bad c v a b A)
      (h : hammingDist (s A) B ≤ c) :
      v (allocation_bundle A b) < v (allocation_bundle B b) := by
    let R := allocation_bundle A a \ allocation_bundle B b
    have small : R.card ≤ c := by
      apply le_trans _ h
      unfold hammingDist
      apply card_le_card
      intro i hi
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
      have e : A i = a := (mem_filter.mp ha).2
      refine mem_filter.mpr ⟨mem_univ _,fun eq => hb ?_⟩
      exact mem_filter.mpr ⟨mem_univ _,by rw [← eq]; simp [s,e]⟩
    have sub : allocation_bundle A a \ R ⊆ allocation_bundle B b := by
      intro i hi
      obtain ⟨ha,hr⟩ := mem_sdiff.mp hi
      exact Classical.byContradiction fun h => hr (mem_sdiff.mpr ⟨ha,h⟩)
    exact lt_of_not_ge fun hle =>
      bad ⟨R,sdiff_subset,small,(hv.2 _ _ sub).trans hle⟩
  have far (A B : Menu n m) (ha : Bad c v a b A) (hb : Bad c v a b B) :
      c + 1 ≤ hammingDist (s A) B := by
    apply Nat.succ_le_of_lt
    apply lt_of_not_ge
    intro h
    have reverse : hammingDist (s B) A ≤ c := by
      apply le_trans _ h
      unfold hammingDist
      apply card_le_card
      intro i hi
      refine mem_filter.mpr ⟨mem_univ _, fun e => (mem_filter.mp hi).2 ?_⟩
      change Equiv.swap a b (B i) = A i
      rw [← e]
      exact Equiv.swap_apply_self a b (A i)
    exact (strict A B ha h).not_ge (strict B A hb reverse).le
  let S := univ.filter (Bad c v a b)
  by_cases hs : S.Nonempty
  · have near (A : Menu n m) : ∃ B ∈ S, ∀ C ∈ S, hammingDist A B ≤ hammingDist A C :=
      exists_min_image S (fun B => hammingDist A B) hs
    choose q hq best using near
    let d : Menu n m → ℝ := fun A => (hammingDist A (q A) : ℝ)
    have step (A B : Menu n m) (x : Fin m) (eq : ∀ i, i ≠ x → A i = B i) :
        d A ≤ 1 + d B := by
      have one : hammingDist A B ≤ 1 := by
        unfold hammingDist
        apply le_trans _ (card_singleton x).le
        apply card_le_card
        intro i hi
        exact mem_singleton.mpr (Classical.byContradiction fun h =>
          (mem_filter.mp hi).2 (eq i h))
      have h := (best A (q B) (hq B)).trans
        ((hammingDist_triangle A B (q B)).trans (Nat.add_le_add_right one _))
      unfold d
      exact_mod_cast h
    refine ⟨fun A => d (s A) - d A,?_,?_,?_⟩
    · intro A
      change d (s (s A)) - d (s A) = -(d (s A) - d A)
      rw [twice,neg_sub]
    · intro A B x eq
      have es : ∀ i, i ≠ x → s A i = s B i := fun i hi =>
        congrArg (Equiv.swap a b) (eq i hi)
      have ab := step A B x eq
      have ba := step B A x (fun i hi => (eq i hi).symm)
      have ab' := step (s A) (s B) x es
      have ba' := step (s B) (s A) x (fun i hi => (es i hi).symm)
      apply abs_le.mpr
      constructor <;> linarith only [ab,ba,ab',ba']
    · intro A ha
      have h := best A A (mem_filter.mpr ⟨mem_univ _,ha⟩)
      rw [hammingDist_self] at h
      have zero : d A = 0 := by
        unfold d
        rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero]
      have lo := far A (q (s A)) ha (mem_filter.mp (hq (s A))).2
      change (c:ℝ) + 1 ≤ d (s A) - d A
      rw [zero,sub_zero]
      unfold d
      exact_mod_cast lo
  refine ⟨fun _ => 0,fun _ => neg_zero.symm,?_,?_⟩
  · intros
    norm_num
  · intro A ha
    exact (hs ⟨A,mem_filter.mpr ⟨mem_univ _,ha⟩⟩).elim



lemma certificate {v : Finset (Fin m) → ℝ} (hv : is_monotone_valuation v)
    (a b : Fin n) (c : ℕ) (t : ℝ) (ht : 0 < t) (hn : 2 ≤ n) :
    ∃ W : Menu n m → ℝ, (∀ A, 0 ≤ W A) ∧
      (∑ A, W A) ≤ ((n:ℝ) - 2 + 2 * Real.cosh t)^m ∧
      ∀ A, Bad c v a b A → Real.exp (((c:ℝ)+1)*t) ≤ W A := by
  by_cases ne : a = b
  · subst b
    have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    have pos := Real.cosh_pos t
    refine ⟨fun _ => 0,fun _ => le_rfl,?_,?_⟩
    · rw [sum_const_zero]
      exact pow_nonneg (by linarith only [pos,n2]) _
    intro A h
    exact (h ⟨∅,empty_subset _,by simp,by simp⟩).elim
  obtain ⟨f,rev,lip,h⟩ := separate v hv a b ne c
  exact ⟨fun A => Real.exp (f A*t),fun _ => (Real.exp_pos _).le,
    mgf a b ne t ht.le f rev lip,
    fun A bad => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (h A bad) ht.le)⟩

end MenuBound

open Finset MenuBound

theorem monotone_consensus_exp_bound {l n m c : ℕ} (hn : 2 ≤ n)
    (v : Fin l → Finset (Fin m) → ℝ) (hv : ∀ i, is_monotone_valuation (v i))
    (t : ℝ) (ht : 0 < t)
    (budget : (l:ℝ) * n^2 * ((n:ℝ) - 2 + 2 * Real.cosh t)^m <
      (n:ℝ)^m * Real.exp (((c:ℝ)+1)*t)) :
    ∃ A : Fin m → Fin n, ∀ (i : Fin l) (a b : Fin n),
      ∃ R ⊆ allocation_bundle A a, R.card ≤ c ∧
        v i (allocation_bundle A a \ R) ≤ v i (allocation_bundle A b) := by
  classical
  let P := Fin l × Fin n × Fin n
  have cert (x : P) := MenuBound.certificate (hv x.1) x.2.1 x.2.2 c t ht hn
  choose W nn cap high using cert
  by_contra no
  have need (A : Menu n m) : Real.exp (((c:ℝ)+1)*t) ≤ ∑ x : P, W x A := by
    have fail : ∃ x : P, Bad c (v x.1) x.2.1 x.2.2 A := by
      by_contra bad
      exact no ⟨A,fun i a b => by
        by_contra h
        exact bad ⟨(i,a,b),h⟩⟩
    obtain ⟨x,hx⟩ := fail
    exact (high x A hx).trans (single_le_sum (f:=fun x => W x A)
      (fun y _ => nn y A) (mem_univ x))
  apply budget.not_ge
  calc
    _ = ∑ _A : Menu n m, Real.exp (((c:ℝ)+1)*t) := by
      rw [sum_const,nsmul_eq_mul,card_univ]
      simp [Menu,Fintype.card_fun]
    _ ≤ ∑ A : Menu n m, ∑ x : P, W x A := sum_le_sum fun A _ => need A
    _ = ∑ x : P, ∑ A : Menu n m, W x A := sum_comm
    _ ≤ ∑ _x : P, ((n:ℝ) - 2 + 2 * Real.cosh t)^m := sum_le_sum fun x _ => cap x
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_univ]
      simp [P,pow_two]
