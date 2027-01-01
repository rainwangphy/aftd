import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimePeriodDemands
import AFTD.Kb.Tcs.OddPrimePeriodSlots
import AFTD.Kb.Tcs.OddPrimePeriodCut
import AFTD.Kb.Tcs.OddPrimeDiscountProduct
import AFTD.Kb.Tcs.OddPrimeDisjointReciprocals
import AFTD.Kb.Tcs.FiniteIndependentDiscountGap

/-!
# odd_prime_bounded_union_gap

Topic: graphs   Node: 2922023ffd2f

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Counts for unbounded disjoint families in the small-prime assignment.

Let integers T ≥ H ≥ 2 and D positive be given. Assign a finite set of odd primes to primes with group reciprocal sums at most (1−1/max(H,p))/p. Let Γ consist of pairwise disjoint sets of at least two targets each, one with product at most T. Suppose D is divisible by the product of each set and by the product of all sources for each set. Among n odd labels, count those having a source divisor in every group of some set in Γ. This count plus n/(2T²) is at most 2D plus the count of inputs in [1,n] divisible by a product of some set in Γ.
-/

theorem odd_prime_bounded_union_gap (H T D n : ℕ) (hH : 2 ≤ H) (ht : H ≤ T) (hd : 0 < D)
    (S : Finset ℕ) (a : ℕ → ℕ) (pr : ∀ r ∈ S, r.Prime ∧ 2 < r ∧ (a r).Prime)
    (cap : ∀ p ∈ S.image a, (∑ r ∈ S.filter (fun r => a r = p), 1/(r:ℝ)) ≤
      (1-1/max (H:ℝ) (p:ℝ))/p)
    (Γ : Finset (Finset ℕ)) (valid : ∀ P ∈ Γ, 2 ≤ P.card ∧ P ⊆ S.image a)
    (dis : ∀ P ∈ Γ, ∀ Q ∈ Γ, P ≠ Q → Disjoint P Q)
    (dvd : ∀ P ∈ Γ, (∏ p ∈ P,p) ∣ D)
    (dv : ∀ P ∈ Γ, (∏ r ∈ S.filter (fun r => a r ∈ P),r) ∣ D)
    (small : ∃ P ∈ Γ, (∏ p ∈ P,p) ≤ T) :
    (((Finset.range n).filter (fun i => ∃ P ∈ Γ, ∀ p ∈ P,
      ∃ r ∈ S, a r=p ∧ r ∣ 2*i+1)).card:ℝ) + (n:ℝ)/(2*T*T) ≤
      (((Finset.range n).filter (fun i => ∃ P ∈ Γ, (∏ p ∈ P,p) ∣ i+1)).card:ℝ) + 2*D := by
  classical
  let U := fun P : Finset ℕ => ∏ p ∈ P,p
  let F := fun (P : Finset ℕ) (i : ℕ) => ∀ p ∈ P, ∃ r ∈ S, a r=p ∧ r ∣ 2*i+1
  let x := fun P => (((Finset.range D).filter (F P)).card:ℝ)/D
  let y := fun P => 1/(U P:ℝ)
  have dp : (0:ℝ) < D := by exact_mod_cast hd
  have tp : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have prime (P : Finset ℕ) (h : P ∈ Γ) (p : ℕ) (hp : p ∈ P) : p.Prime := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ((valid P h).2 hp)
    exact (pr _ hr).2.2
  have pos (P : Finset ℕ) (h : P ∈ Γ) : 0 < U P :=
    Finset.prod_pos fun p hp => (prime _ h p hp).pos
  have ex (P : Finset ℕ) (h : P ∈ Γ) : P.Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (valid _ h).1)
  have single (P : Finset ℕ) (h : P ∈ Γ) (p : ℕ) (hp : p ∈ P) :
      x P ≤ (1-1/max (H:ℝ) (p:ℝ))/(U P) := by
    apply (div_le_iff₀ dp).mpr
    rw [mul_comm _ (D:ℝ)]
    refine le_trans (odd_prime_period_cut D S a P (fun r h => ⟨(pr _ h).1,(pr _ h).2.1⟩)
      (valid _ h).2 ?_ (fun p => (1-1/max (H:ℝ) (p:ℝ))/p)
      (fun q hq => cap q ((valid P h).2 hq)))
      (mul_le_mul_of_nonneg_left (odd_prime_discount_product H hH P p hp) dp.le)
    intro r hr har
    exact dvd_trans (Finset.dvd_prod_of_mem (fun q => q) (Finset.mem_filter.mpr ⟨hr,har⟩)) (dv P h)
  obtain ⟨P,hP,sm⟩ := small
  obtain ⟨p,hp⟩ := ex P hP
  have gain : 1/((T:ℝ)*T) ≤ y P - x P := by
    have pu : p ≤ U P := Nat.le_of_dvd (pos P hP) (Finset.dvd_prod_of_mem (fun q => q) hp)
    have pm : 0 < max (H:ℝ) (p:ℝ) := (show (0:ℝ) < H by
      exact_mod_cast (show 0 < H by omega)).trans_le (le_max_left _ _)
    have up : (0:ℝ) < U P := by exact_mod_cast pos P hP
    have mb := max_le (show (H:ℝ) ≤ T by exact_mod_cast ht)
      (show (p:ℝ) ≤ T by exact_mod_cast pu.trans sm)
    calc
      _ ≤ 1/(max (H:ℝ) (p:ℝ)*U P) := one_div_le_one_div_of_le (mul_pos pm up)
        (mul_le_mul mb (by exact_mod_cast sm) up.le tp.le)
      _ = y P - (1-1/max (H:ℝ) (p:ℝ))/(U P) := by dsimp only [y]; ring
      _ ≤ _ := sub_le_sub_left (single P hP p hp) _
  have bound (Q : Finset ℕ) (h : Q ∈ Γ) : 0 ≤ x Q ∧ x Q ≤ y Q := by
    obtain ⟨q,hq⟩ := ex Q h
    exact ⟨by unfold x; positivity,(single Q h q hq).trans
      (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (Nat.cast_nonneg _))⟩
  have mass := odd_prime_disjoint_reciprocals Γ (fun Q h => ⟨(valid _ h).1,prime Q h⟩) dis
  have g := finite_independent_discount_gap Γ x y bound mass P hP
  have source := (abs_le.mp (odd_prime_period_demands S a
    (fun r h => ⟨(pr _ h).1,(pr _ h).2.1⟩) Γ dis D hd dv n)).2
  have target := (abs_le.mp (odd_prime_period_slots Γ prime dis D hd dvd n)).1
  have z := mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) n)
  have z' := mul_le_mul_of_nonneg_left gain (Nat.cast_nonneg (α:=ℝ) n)
  rw [show (n:ℝ)/(2*T*T) = n*(1/((T:ℝ)*T))/2 by ring]
  dsimp only [x,y,F,U] at z z' source target
  linarith only [z,z',source,target]
