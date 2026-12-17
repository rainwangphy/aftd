import AFTD.Prelude
import AFTD.Kb.Tcs.LuSplitPrimeGroupCover
import AFTD.Kb.Tcs.LuSplitPrimeSupply
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuQuadraticSieveData

/-!
# lu_split_label_pad

Topic: graphs   Node: 9494e4475a56

Provenance: helper lemma. Helper for OP-3475, Conjecture 1 of arXiv:2612.15984. Prescribing two leading windows in the split prime construction.

Realize every uniform multiplicative label on monics of any exact degree d≥2050N by a product of allowed split primes and copies of one fixed split linear prime B. Apply lu_split_prime_group_cover to θ(D) divided by θ(B)^deg D, targeting g divided by θ(B)^d. The normalization translates the label fibres in each degree. Then pad the resulting product with B.
-/

open Polynomial Finset LUPoly LUCover Classical in
theorem lu_split_label_pad {F G : Type} [Field F] [Finite F]
    [CommGroup G] [Finite G] (odd : Odd (Nat.card G)) {K : F}
    (h2 : (2:F)≠0) (hq : 5≤Nat.card F) (hk : K≠0) {a r N n d : ℕ}
    (ha : 2≤a) (hl : 100*(a+r)≤N) (hn : N≤n) (field : 100*n≤Nat.card F^(a/2))
    (size : 2050*N≤d) {B : F[X]} (base : B ∈ splitPrimes n K 1)
    (θ : F[X] → G) (one : θ 1=1)
    (mul : ∀ A B : F[X], A.Monic → B.Monic → θ (A*B)=θ A*θ B)
    (flat : ∀ j, r≤j → ∀ g : G, Nat.card G*((mons F j).filter fun D => θ D=g).card=Nat.card F^j)
    (g : G) :
    ∃ R ∈ mons F d, θ R = g ∧
      ∀ p : F[X], p.Monic → Irreducible p → p ∣ R →
        p = B ∨ ∃ j ∈ Ico a N, p ∈ splitPrimes n K j := by
  let b : G := θ B
  let θn : F[X] → G := fun D => θ D * (b⁻¹) ^ D.natDegree
  have hθn_one : θn 1 = 1 := by
    simp [θn, one]
  have hθn_mul : ∀ A C : F[X], A.Monic → C.Monic → θn (A*C) = θn A * θn C := by
    intro A C hA hC
    change θ (A*C) * (b⁻¹) ^ (A * C).natDegree =
      θ A * (b⁻¹) ^ A.natDegree * (θ C * (b⁻¹) ^ C.natDegree)
    rw [mul A C hA hC, hA.natDegree_mul hC, pow_add]
    ac_rfl
  have hθn_flat : ∀ j, r ≤ j → ∀ g' : G,
      Nat.card G * ((mons F j).filter fun D => θn D = g').card = Nat.card F ^ j := by
    intro j hj g'
    have hfilter : (mons F j).filter (fun D => θn D = g') =
        (mons F j).filter (fun D => θ D = g' * b ^ j) := by
      apply Finset.filter_congr
      intro D hD
      have hdeg : D.natDegree = j := (LUPoly.mem_mons.1 hD).2
      change (θ D * (b⁻¹) ^ D.natDegree = g') ↔ (θ D = g' * b ^ j)
      rw [hdeg]
      constructor
      · intro h
        rw [← h]
        group
      · intro h
        rw [h]
        group
    calc
      Nat.card G * ((mons F j).filter fun D => θn D = g').card
          = Nat.card G * ((mons F j).filter fun D => θ D = g' * b ^ j).card := by rw [hfilter]
      _ = Nat.card F ^ j := flat j hj (g' * b ^ j)
  obtain ⟨w, hwlen, hwmem, hwprod⟩ :=
    lu_split_prime_group_cover (F := F) (G := G) odd h2 hq hk ha hl hn field
      θn hθn_one hθn_mul hθn_flat (g * (b⁻¹) ^ d)
  have hsplit_facts : ∀ {P : F[X]} {j : ℕ}, P ∈ splitPrimes n K j →
      P.Monic ∧ Irreducible P ∧ P.natDegree = j := by
    intro P j hP
    have hp : P ∈ LUCount.primes F j := by
      simp only [LUCover.splitPrimes, Finset.mem_filter] at hP
      exact hP.1
    exact LUCount.mem_primes.1 hp
  have hBfacts := hsplit_facts (j := 1) base
  have hBmonic : B.Monic := hBfacts.1
  have hBirr : Irreducible B := hBfacts.2.1
  have hBdeg : B.natDegree = 1 := hBfacts.2.2
  have hw_monic : ∀ P ∈ w, P.Monic := by
    intro P hP
    rcases hwmem P hP with ⟨j, hj, hsp⟩
    exact (hsplit_facts hsp).1
  have hw_deg_lt : ∀ P ∈ w, P.natDegree < N := by
    intro P hP
    rcases hwmem P hP with ⟨j, hj, hsp⟩
    have hdeg : P.natDegree = j := (hsplit_facts hsp).2.2
    rw [hdeg]
    exact (Finset.mem_Ico.1 hj).2
  have list_prod_monic : ∀ l : List F[X], (∀ P ∈ l, P.Monic) → l.prod.Monic := by
    intro l
    induction l with
    | nil =>
        intro _
        exact monic_one
    | cons P t ih =>
        intro hl
        rw [List.prod_cons]
        exact (hl P (by simp)).mul
          (ih (fun Q hQ => hl Q (by simp [hQ])))
  have list_prod_deg_le : ∀ (l : List F[X]),
      (∀ P ∈ l, P.natDegree < N) → l.prod.natDegree ≤ l.length * N := by
    intro l
    induction l with
    | nil =>
        intro _
        simp
    | cons P t ih =>
        intro hlt
        rw [List.prod_cons, List.length_cons]
        have hP : P.natDegree < N := hlt P (by simp)
        have ht : t.prod.natDegree ≤ t.length * N :=
          ih (fun Q hQ => hlt Q (by simp [hQ]))
        calc
          (P * t.prod).natDegree ≤ P.natDegree + t.prod.natDegree := Polynomial.natDegree_mul_le
          _ ≤ N + t.length * N := Nat.add_le_add (Nat.le_of_lt hP) ht
          _ = (t.length + 1) * N := by ring
  let W : F[X] := w.prod
  have hWmonic : W.Monic := list_prod_monic w hw_monic
  have hWdeg_le : W.natDegree ≤ w.length * N := list_prod_deg_le w hw_deg_lt
  have hWdeg_d : W.natDegree ≤ d := by
    calc
      W.natDegree ≤ w.length * N := hWdeg_le
      _ ≤ 2050 * N := Nat.mul_le_mul_right N hwlen
      _ ≤ d := size
  let k : ℕ := d - W.natDegree
  let R : F[X] := W * (B ^ k)
  have hBpow_monic : (B ^ k).Monic := hBmonic.pow k
  have hRmonic : R.Monic := hWmonic.mul hBpow_monic
  have hBpow_deg : (B ^ k).natDegree = k := by
    rw [hBmonic.natDegree_pow, hBdeg, Nat.mul_one]
  have hRdeg : R.natDegree = d := by
    dsimp [R]
    rw [hWmonic.natDegree_mul hBpow_monic, hBpow_deg]
    exact Nat.add_sub_of_le hWdeg_d
  have hlist_theta_prod : ∀ l : List F[X], (∀ P ∈ l, P.Monic) →
      (l.map θn).prod = θn l.prod := by
    intro l
    induction l with
    | nil =>
        intro _
        exact hθn_one.symm
    | cons P t ih =>
        intro hl
        have hP : P.Monic := hl P (by simp)
        have htmonic : t.prod.Monic := list_prod_monic t (fun Q hQ => hl Q (by simp [hQ]))
        have ht : (∀ Q ∈ t, Q.Monic) := fun Q hQ => hl Q (by simp [hQ])
        rw [List.map_cons, List.prod_cons, List.prod_cons,
          hθn_mul P t.prod hP htmonic, ih ht]
  have hθn_W : θn W = g * (b⁻¹) ^ d := by
    calc
      θn W = (w.map θn).prod := (hlist_theta_prod w hw_monic).symm
      _ = g * (b⁻¹) ^ d := hwprod
  have hθW : θ W = (g * (b⁻¹) ^ d) * b ^ W.natDegree := by
    have hdef : θn W = θ W * (b⁻¹) ^ W.natDegree := rfl
    calc
      θ W = (θ W * (b⁻¹) ^ W.natDegree) * b ^ W.natDegree := by group
      _ = θn W * b ^ W.natDegree := by rw [hdef]
      _ = (g * (b⁻¹) ^ d) * b ^ W.natDegree := by rw [hθn_W]
  have hθBpow : ∀ m : ℕ, θ (B ^ m) = b ^ m := by
    intro m
    induction m with
    | zero =>
        simpa [b] using one
    | succ m ih =>
        rw [pow_succ', pow_succ', mul B (B ^ m) hBmonic (hBmonic.pow m), ih]
  have hθR : θ R = g := by
    dsimp [R]
    rw [mul W (B ^ k) hWmonic hBpow_monic, hθW, hθBpow]
    have hsum : W.natDegree + k = d := Nat.add_sub_of_le hWdeg_d
    calc
      (g * (b⁻¹) ^ d * b ^ W.natDegree) * b ^ k
          = g * (b⁻¹) ^ d * (b ^ W.natDegree * b ^ k) := by ac_rfl
      _ = g * (b⁻¹) ^ d * b ^ d := by rw [← pow_add, hsum]
      _ = g := by group
  have monic_eq_of_dvd_irred : ∀ {p q : F[X]},
      p.Monic → Irreducible p → q.Monic → Irreducible q → p ∣ q → p = q := by
    intro p q hp hpi hq hqi hpq
    have hnotunit : ¬ IsUnit p := hpi.not_isUnit
    have hass : Associated q p := (hqi.dvd_iff.mp hpq).resolve_left hnotunit
    rcases hass with ⟨u, hu⟩
    rcases (Polynomial.isUnit_iff.mp u.isUnit) with ⟨c, hcunit, hcC⟩
    have huC : q * Polynomial.C c = p := by
      rw [hcC]
      exact hu
    have hc : c = 1 := by
      have hlead := congrArg Polynomial.leadingCoeff huC
      simpa [Polynomial.leadingCoeff_mul, hp.leadingCoeff, hq.leadingCoeff] using hlead
    have hCu : (↑u : F[X]) = 1 := by
      rw [← hcC, hc]
      simp
    rw [hCu, mul_one] at hu
    exact hu.symm
  refine ⟨R, ?_, hθR, ?_⟩
  · exact (LUPoly.mem_mons).2 ⟨hRmonic, hRdeg⟩
  · intro p hpmon hpirr hpdiv
    have hpprime : Prime p := hpirr.prime
    have hpdiv' : p ∣ W * (B ^ k) := by
      simpa [R] using hpdiv
    rcases (Prime.dvd_mul hpprime).1 hpdiv' with hpW | hpBpow
    · have hpw : p ∣ w.prod := by simpa [W] using hpW
      rcases (Prime.dvd_prod_iff hpprime).1 hpw with ⟨Q, hQw, hpQ⟩
      rcases hwmem Q hQw with ⟨j, hj, hQsp⟩
      have hQfacts := hsplit_facts hQsp
      have hpeqQ : p = Q := monic_eq_of_dvd_irred hpmon hpirr hQfacts.1 hQfacts.2.1 hpQ
      refine Or.inr ⟨j, hj, ?_⟩
      rw [hpeqQ]
      exact hQsp
    · have hpB : p ∣ B := hpprime.dvd_of_dvd_pow hpBpow
      have hp_eq_B : p = B := monic_eq_of_dvd_irred hpmon hpirr hBmonic hBirr hpB
      exact Or.inl hp_eq_B
