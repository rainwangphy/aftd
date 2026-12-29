import AFTD.Prelude

/-!
# wenger_extension_size

Topic: graphs   Node: 42d56e88481f

Provenance: helper lemma. OP-4398. Length arithmetic for the cell tours in odd characteristic.

For integers p at least seven, q at least p² and n+1 at least p, suppose q is at most p^(d+1) and m p^d p^p equals q^(n+1) for positive m. For each k above the short-cycle bound and at most q^(n+1), some j at most d gives a tour size M=m p^j at least p^p with Mp at most k and M p^p at least k.
-/

theorem wenger_extension_size (p q n d m k : ℕ) (hp : 7 ≤ p) (hq : p^2 ≤ q)
    (hn : p ≤ n+1) (hm : 0 < m) (hd : q ≤ p^d*p)
    (hc : m*p^d*p^p=q^(n+1)) (hk : (2*q+1)*q^(n-1) < k) (hu : k ≤ q^(n+1)) :
    ∃ j ≤ d, p^p ≤ m*p^j ∧ (m*p^j)*p ≤ k ∧ k ≤ (m*p^j)*p^p := by
  have pos : 0 < p := by omega
  have sq : p^2 ≤ p^p := Nat.pow_le_pow_right pos (by omega)
  have low : q^n < k := by
    calc
      q^n = q*q^(n-1) := by rw [← pow_succ',show n-1+1=n by omega]
      _ ≤ (2*q+1)*q^(n-1) := Nat.mul_le_mul_right _ (by omega)
      _ < k := hk
  have small : p^p*p^2 ≤ q^n := by
    calc
      p^p*p^2 = p^(p+2) := (pow_add _ _ _).symm
      _ ≤ p^(2*n) := Nat.pow_le_pow_right pos (by omega)
      _ = (p^2)^n := pow_mul _ _ _
      _ ≤ q^n := Nat.pow_le_pow_left hq n
  have top : p^p ≤ m*p^d := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos pos p)
    calc
      p^p*p^p = p^(p+p) := (pow_add _ _ _).symm
      _ ≤ p^(2*(n+1)) := Nat.pow_le_pow_right pos (by omega)
      _ = (p^2)^(n+1) := pow_mul _ _ _
      _ ≤ q^(n+1) := Nat.pow_le_pow_left hq (n+1)
      _ = m*p^d*p^p := hc.symm
  let M (j : ℕ) := m*p^j
  have last : p^p ≤ M d ∧ k ≤ M d*p^p := ⟨top,hu.trans_eq hc.symm⟩
  have hex : ∃ j, p^p ≤ M j ∧ k ≤ M j*p^p := ⟨d,last⟩
  let j := Nat.find hex
  have hj : p^p ≤ M j ∧ k ≤ M j*p^p := Nat.find_spec hex
  refine ⟨j,Nat.find_min' hex last,hj.1,?_,hj.2⟩
  change M j*p ≤ k
  by_cases hz : j = 0
  · have base : 0 < m*p ∧ m*p ≤ q^n := by
      refine ⟨Nat.mul_pos hm pos,?_⟩
      apply Nat.le_of_mul_le_mul_right _ (show 0 < p^d*p^p by positivity)
      calc
        m*p*(p^d*p^p) = m*p^d*p^p*p := by ring
        _ = q^n*(q*p) := by rw [hc,pow_succ]; ring
        _ ≤ q^n*(p^d*p*p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hd)
        _ = q^n*(p^d*p^2) := by ring
        _ ≤ q^n*(p^d*p^p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sq)
    simpa only [hz,M,pow_zero,mul_one] using base.2.trans low.le
  have prev : ¬ (p^p ≤ M (j-1) ∧ k ≤ M (j-1)*p^p) :=
    Nat.find_min hex (show j-1 < j by omega)
  have step : M j*p = M (j-1)*p^2 := by
    calc
      M j*p = M (j-1+1)*p := congrArg (fun t => M t*p) (show j=j-1+1 by omega)
      _ = M (j-1)*p^2 := by unfold M; rw [pow_succ p (j-1)]; ring
  rw [step]
  by_cases h : p^p ≤ M (j-1)
  · have cap : M (j-1)*p^p < k := lt_of_not_ge (fun e => prev ⟨h,e⟩)
    exact (Nat.mul_le_mul_left _ sq).trans cap.le
  · exact (Nat.mul_le_mul_right _ (le_of_not_ge h)).trans (small.trans low.le)
