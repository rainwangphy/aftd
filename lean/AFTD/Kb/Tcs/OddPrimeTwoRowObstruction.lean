import AFTD.Prelude

/-!
# odd_prime_two_row_obstruction

Topic: graphs   Node: 9f07ac3a4a40

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. The normalized model tests the cofactor demands of two prime groups at every scale.

Fix naturals n,b,M, distinct primes p,q, a function a on naturals and two length b lists R,S of naturals, each without repeated positive entries. Let k be a b by b matrix of naturals with total greater than floor(n/(pq)). Whenever kᵢⱼ is positive require Rᵢ and Sⱼ prime with a(Rᵢ) = p and a(Sⱼ) = q, both larger than 2M+2 with squares below 2n, kᵢⱼ ≤ M and Rᵢ Sⱼ (2kᵢⱼ − 1) < 2n. A permutation e of Fin n for which a(r) divides e(i)+1 whenever a prime r with r² < 2n divides 2i+1 would give a contradiction.
-/

theorem odd_prime_two_row_obstruction {n b p q M : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (a : ℕ → ℕ) (R S : Fin b → ℕ)
    (hr : ∀ i j, 0 < R i → R i = R j → i = j)
    (hs : ∀ i j, 0 < S i → S i = S j → i = j)
    (k : Fin b → Fin b → ℕ)
    (cost : n / (p*q) < ∑ i, ∑ j, k i j)
    (good : ∀ i j, 0 < k i j → (R i).Prime ∧ (S j).Prime ∧
      a (R i) = p ∧ a (S j) = q ∧ 2*M+2 < R i ∧ 2*M+2 < S j ∧
      R i * R i < 2*n ∧ S j * S j < 2*n ∧ k i j ≤ M ∧
      R i * S j * (2*k i j-1) < 2*n)
    (e : Equiv.Perm (Fin n))
    (he : ∀ i : Fin n, ∀ r : ℕ, r.Prime → r*r < 2*n →
      r ∣ 2*i.val+1 → a r ∣ (e i).val+1) : False := by
  classical
  let D := Σ i : Fin b, Σ j : Fin b, Fin (k i j)
  let w : D → ℕ := fun d => R d.1 * S d.2.1 * (2*d.2.2.val+1)
  have distinct : Function.Injective w := by
    rintro ⟨i,j,h⟩ ⟨i',j',h'⟩ hw
    change R i * S j * (2*h.val+1) = R i' * S j' * (2*h'.val+1) at hw
    obtain ⟨ri,sj,ai,aj,bi,bj,_,_,_,_⟩ :=
      good i j (Nat.zero_lt_of_lt h.isLt)
    obtain ⟨ri',sj',ai',aj',_,_,_,_,bm,_⟩ :=
      good i' j' (Nat.zero_lt_of_lt h'.isLt)
    have locate (r : ℕ) (pr : r.Prime) (br : 2*M+2 < r)
        (hd : r ∣ R i * S j * (2*h.val+1)) : r = R i' ∨ r = S j' := by
      rw [hw] at hd
      have small : ¬ r ∣ 2*h'.val+1 := by
        intro dv
        have le := Nat.le_of_dvd (Nat.succ_pos _) dv
        have lt := h'.isLt
        omega
      have fac := (pr.dvd_mul.mp hd).resolve_right small
      exact (pr.dvd_mul.mp fac).imp (Nat.prime_dvd_prime_iff_eq pr ri').mp
        (Nat.prime_dvd_prime_iff_eq pr sj').mp
    have ei : i = i' := by
      apply hr i i' ri.pos
      apply (locate _ ri bi (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).resolve_right
      intro eq
      exact hne (ai.symm.trans ((congrArg a eq).trans aj'))
    have ej : j = j' := by
      apply hs j j' sj.pos
      apply (locate _ sj bj (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).resolve_left
      intro eq
      exact hne (ai'.symm.trans ((congrArg a eq.symm).trans aj))
    subst i'
    subst j'
    have same := Nat.mul_left_cancel (Nat.mul_pos ri.pos sj.pos) hw
    have hh : h = h' := Fin.ext (by omega)
    subst h'
    rfl
  have occupy (d : D) : ∃ y : Fin (n / (p*q)), ∃ z : Fin n,
      2*z.val+1 = w d ∧ (p*q)*(y.val+1) = (e z).val+1 := by
    rcases d with ⟨i,j,h⟩
    obtain ⟨ri,sj,ai,aj,bi,bj,ui,uj,_,bound⟩ :=
      good i j (Nat.zero_lt_of_lt h.isLt)
    have odd : Odd (R i * S j * (2*h.val+1)) :=
      ((ri.odd_iff.mpr (by omega)).mul (sj.odd_iff.mpr (by omega))).mul
        (odd_two_mul_add_one h.val)
    obtain ⟨t,ht⟩ := odd
    have le : 2*h.val+1 ≤ 2*k i j-1 := by
      have := h.isLt
      omega
    have lt := lt_of_le_of_lt (Nat.mul_le_mul_left (R i * S j) le) bound
    rw [ht] at lt
    let z : Fin n := ⟨t,by omega⟩
    have hz : 2*z.val+1 = R i * S j * (2*h.val+1) := ht.symm
    have dp : p ∣ (e z).val+1 := by
      rw [← ai]
      apply he z _ ri ui
      rw [hz]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have dq : q ∣ (e z).val+1 := by
      rw [← aj]
      apply he z _ sj uj
      rw [hz]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    obtain ⟨c,hc⟩ := Nat.Prime.dvd_mul_of_dvd_ne hne hp hq dp dq
    have cp : 0 < c := Nat.pos_of_ne_zero (by
      intro h0
      rw [h0, mul_zero] at hc
      exact Nat.succ_ne_zero _ hc)
    have cb : c ≤ n / (p*q) := by
      apply (Nat.le_div_iff_mul_le (Nat.mul_pos hp.pos hq.pos)).mpr
      rw [Nat.mul_comm c, ← hc]
      exact (e z).isLt
    refine ⟨⟨c-1,by omega⟩,z,hz,?_⟩
    change p*q*(c-1+1) = (e z).val+1
    rw [Nat.sub_add_cancel cp, ← hc]
  choose y z hz hy using occupy
  have inj : Function.Injective y := by
    intro d d' heq
    have ez : e (z d) = e (z d') := by
      apply Fin.ext
      have hval : (e (z d)).val + 1 = (e (z d')).val + 1 := by
        rw [← hy d, ← hy d', heq]
      exact Nat.add_right_cancel hval
    apply distinct
    rw [← hz d, ← hz d', e.injective ez]
  have count := Fintype.card_le_of_injective y inj
  apply cost.not_ge
  simpa only [D, Fintype.card_sigma, Fintype.card_fin] using count
