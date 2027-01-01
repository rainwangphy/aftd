import AFTD.Prelude

/-!
# odd_prime_slot_individual

Topic: graphs   Node: c40d58b14fe4

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. An exact comparison on short intervals of odd cofactors.

Write d=M+1, m(r)=floor(M/r), w(r)=d/(r m(r)). For an odd prime p with p² ≤ M and finite set P of primes r in (p,M], we have w(p)²m(p)+2∑w(p)w(r)m(pr) ≤ d(1/p+1/p²+2∑1/(pr)), both sums over P.
-/

theorem odd_prime_slot_individual {M p : ℕ} (hp : p.Prime) (odd : 2 < p) (sm : p*p ≤ M)
    (P : Finset ℕ) (pr : ∀ r ∈ P, r.Prime ∧ p < r ∧ r ≤ M) :
    let d := (M:ℝ)+1
    let w := fun r : ℕ => d / ((r:ℝ) * ↑(M/r : ℕ))
    w p ^ 2 * ↑(M/p : ℕ) + 2 * ∑ r ∈ P, w p * w r * ↑(M/(p*r) : ℕ) ≤
      d * (1/(p:ℝ) + (1/(p:ℝ))^2 + 2 * ∑ r ∈ P, 1/(p:ℝ) * (1/(r:ℝ))) := by
  intro d w
  let m := M/p
  let Q := P.filter (fun r => r ≤ m)
  let u := 1/(p:ℝ)
  let A := ∑ r ∈ Q, u * (1/(r:ℝ))
  have pm : p ≤ m := (Nat.le_div_iff_mul_le hp.pos).mpr sm
  have pp : (0:ℝ) < p := by exact_mod_cast hp.pos
  have mp : (0:ℝ) < m := by exact_mod_cast hp.pos.trans_le pm
  have dp : 0 < d := by unfold d; positivity
  have un : 0 ≤ u := by unfold u; positivity
  have wn (r : ℕ) : 0 ≤ w r := by unfold w; positivity
  have an : 0 ≤ A := by
    unfold A
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  have sub : Q ⊆ P := Finset.filter_subset _ _
  have info (r : ℕ) (hr : r ∈ Q) : Odd r ∧ p < r ∧ r ≤ m := by
    obtain ⟨prime,lt,_⟩ := pr _ (sub hr)
    exact ⟨prime.odd_of_ne_two (by omega),lt,(Finset.mem_filter.mp hr).2⟩
  have spacing : Q.card ≤ (m-p)/2 := by
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two odd.ne'
    refine le_trans ?_ (Finset.card_range ((m-p)/2)).le
    refine Finset.card_le_card_of_injOn (fun r : ℕ => (r-p)/2-1) ?_ ?_
    · intro r hr
      obtain ⟨⟨j,hj⟩,lo,hi⟩ := info r hr
      apply Finset.mem_range.mpr
      change (r-p)/2-1 < (m-p)/2
      omega
    intro r hr s hs he
    obtain ⟨⟨i,hi⟩,lr,_⟩ := info r hr
    obtain ⟨⟨j,hj⟩,ls,_⟩ := info s hs
    change (r-p)/2-1 = (s-p)/2-1 at he
    omega
  have charge : (u+2*A)/(m:ℝ) ≤ u^2 := by
    have card : (p:ℝ)+2*Q.card ≤ m := by
      exact_mod_cast (show p+2*Q.card ≤ m by omega)
    have bound : A ≤ (Q.card:ℝ)*u^2 := by
      calc
        _ ≤ ∑ _r ∈ Q, u^2 := by
          apply Finset.sum_le_sum
          intro r hr
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (one_div_le_one_div_of_le pp (Nat.cast_le.mpr (info r hr).2.1.le)) un
        _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
    have eq : u = (p:ℝ)*u^2 := by unfold u; field_simp
    apply (div_le_iff₀ mp).mpr
    linarith only [eq,bound,mul_le_mul_of_nonneg_right card (sq_nonneg u)]
  have wp : w p ≤ 1+1/(m:ℝ) := by
    have bd : d ≤ (p:ℝ)*((m:ℝ)+1) := by
      unfold d m
      exact_mod_cast (show M+1 ≤ p*(M/p+1) from Nat.lt_mul_div_succ M hp.pos)
    change d / ((p:ℝ)*m) ≤ _
    apply (div_le_iff₀ (mul_pos pp mp)).mpr
    exact bd.trans_eq (by field_simp)
  have row (r : ℕ) (rp : 0 < r) (hr : r ≤ M) :
      w r * ↑(M/r : ℕ) = d * (1/(r:ℝ)) := by
    have pos : (0:ℝ) < r := by exact_mod_cast rp
    have cnt : (0:ℝ) < (M/r : ℕ) := by exact_mod_cast Nat.div_pos hr rp
    unfold w
    field_simp
  have diag : w p ^ 2 * ↑(M/p : ℕ) = w p * d * u := by
    unfold u
    rw [sq,mul_assoc,row p hp.pos ((Nat.le_mul_of_pos_right p hp.pos).trans sm),← mul_assoc]
  have restrict : (∑ r ∈ Q, w p * w r * ↑(M/(p*r) : ℕ)) =
      ∑ r ∈ P, w p * w r * ↑(M/(p*r) : ℕ) := by
    apply Finset.sum_subset sub
    intro r hr hq
    have lt : m < r := lt_of_not_ge fun h => hq (Finset.mem_filter.mpr ⟨hr,h⟩)
    have low : M < p*r := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hp.pos).mp lt
    rw [Nat.div_eq_of_lt low, Nat.cast_zero, mul_zero]
  have cross : (∑ r ∈ P, w p * w r * ↑(M/(p*r) : ℕ)) ≤ w p * d * A := by
    rw [← restrict]
    unfold A
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hr
    obtain ⟨prime,_,le⟩ := pr _ (sub hr)
    have div : (↑(M/(p*r) : ℕ) : ℝ) ≤ ↑(M/r : ℕ)/(p:ℝ) := by
      rw [Nat.mul_comm p r, ← Nat.div_div_eq_div_mul]
      exact Nat.cast_div_le
    calc
      _ ≤ w p * w r * (↑(M/r : ℕ)/(p:ℝ)) :=
        mul_le_mul_of_nonneg_left div (mul_nonneg (wn p) (wn r))
      _ = _ := by
        rw [← mul_div_assoc,mul_assoc (w p) (w r),row r prime.pos le]
        unfold u
        ring
  have full : A ≤ ∑ r ∈ P, u * (1/(r:ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
  calc
    _ ≤ w p*d*(u+2*A) := by linarith only [diag,cross]
    _ = d*(w p*(u+2*A)) := by ring
    _ ≤ d*((1+1/(m:ℝ))*(u+2*A)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right wp (by positivity)) dp.le
    _ = d*((u+2*A)+(u+2*A)/m) := by ring
    _ ≤ d*(u+u^2+2*∑ r ∈ P, u*(1/(r:ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ dp.le
      linarith only [charge,full]
