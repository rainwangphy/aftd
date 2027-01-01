import AFTD.Prelude
import AFTD.Kb.Tcs.OddLabelAnchors
import AFTD.Kb.Tcs.FiniteLoadExcessBound
import AFTD.Kb.Tcs.OddPrimeAnchorRowLoad

/-!
# odd_prime_separated_row_obstruction

Topic: graphs   Node: d7a0a5279c8b

Provenance: helper lemma. OP-4714, arXiv:2612.45069 §1. Restricted prime assignment tested in experiments 98947, 98952, 98953. This obstructs the proposed spacing, without excluding other labelings.

For any order n between 14965 and 14980 inclusive, let a send every prime from 179 through 503 to a natural number greater than 113. Suppose it also makes the assignments 59→37, 61→41, 67→43, 73→47, 83→53, 89→59, 101→67, 107→71, 127→79, 137→89, 151→101. Then no permutation e of Fin n can satisfy all the requirements odd_label_anchors a i ⊆ primeFactors(e(i)+1).
-/

theorem odd_prime_separated_row_obstruction {n : ℕ} (lo : 14965 ≤ n) (hi : n ≤ 14980)
    (a : ℕ → ℕ) (big : ∀ r : ℕ, r.Prime → 179 ≤ r → r ≤ 503 → 113 < a r)
    (h59 : a 59 = 37)
    (h61 : a 61 = 41)
    (h67 : a 67 = 43)
    (h73 : a 73 = 47)
    (h83 : a 83 = 53)
    (h89 : a 89 = 59)
    (h101 : a 101 = 67)
    (h107 : a 107 = 71)
    (h127 : a 127 = 79)
    (h137 : a 137 = 89)
    (h151 : a 151 = 101) :
    ¬ ∃ e : Equiv.Perm (Fin n), ∀ i, odd_label_anchors a i ⊆ ((e i).val + 1).primeFactors := by
  classical
  rintro ⟨e,he⟩
  let R := (Finset.range 504).filter fun r => r.Prime ∧ 179 ≤ r
  let Q := (Finset.range 405).filter fun p => p.Prime ∧ 113 < p
  let k (r : ℕ) := (29929/r + 1)/2
  let m (p : ℕ) := 14980/p
  let c (p : ℕ) :=
    if 14980 < p*37 then 59/2 else
    if 14980 < p*41 then 61/2 else
    if 14980 < p*43 then 67/2 else
    if 14980 < p*47 then 73/2 else
    if 14980 < p*53 then 83/2 else
    if 14980 < p*59 then 89/2 else
    if 14980 < p*67 then 101/2 else
    if 14980 < p*71 then 107/2 else
    if 14980 < p*79 then 127/2 else
    if 14980 < p*89 then 137/2 else
    if 14980 < p*101 then 151/2 else
    84
  have hb (r : ℕ) (hr : r ∈ R) :
      r.Prime ∧ 179 ≤ r ∧ r ≤ 503 ∧ 30 ≤ k r ∧ k r ≤ 84 := by
    obtain ⟨hr',hp,hl⟩ := Finset.mem_filter.mp hr
    have hu := Finset.mem_range.mp hr'
    have h1 : 59 ≤ 29929/r := (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (by omega)
    have h2 : 29929/r < 169 := (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mpr (by omega)
    dsimp [k]
    exact ⟨hp,hl,by omega,by omega,by omega⟩
  have hodd (r : ℕ) (hr : r ∈ R) (j : ℕ) (hj : j < k r) : r*(2*j+1) < 2*n := by
    have h := (hb _ hr).2.1
    dsimp [k] at hj
    have hm := (Nat.le_div_iff_mul_le (by omega : 0 < r)).mp
      (show 2*j+1 ≤ 29929/r by omega)
    rw [Nat.mul_comm] at hm
    omega
  have anchor (i : Fin n) (r : ℕ) (hr : r.Prime) (hl : 3*r < 2*n)
      (hd : r ∣ 2*i.val+1) : a r ∈ ((e i).val+1).primeFactors := by
    apply he
    exact Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr
      ⟨hr.mem_primeFactors hd (by omega),hl⟩,rfl⟩
  have key (r : ℕ) (hr : r ∈ R) (s t : ℕ) (hs : s.Prime) (h2 : s ≠ 2)
      (hsb : s ≤ 151) (ht : t.Prime) (htb : t ≤ 113) (heq : a s = t)
      (hk : s/2 < k r) : (a r).Prime ∧ a r * t ≤ 14980 := by
    obtain ⟨hp,hlo,hhi,_⟩ := hb _ hr
    have hlarge := big _ hp hlo hhi
    have hso := hs.odd_of_ne_two h2
    have hlt := hodd _ hr _ hk
    have he' : 2*(s/2)+1 = s := by obtain ⟨u,hu⟩ := hso; omega
    rw [he'] at hlt
    let i : Fin n := ⟨r*s/2,by omega⟩
    have hi' : 2*i.val+1 = r*s := by
      obtain ⟨z,hz⟩ := (hp.odd_of_ne_two (by omega)).mul hso
      dsimp [i]
      omega
    have ha := anchor i r hp (by omega) (by rw [hi']; exact dvd_mul_right _ _)
    have ht' := anchor i s hs (by omega) (by rw [hi']; exact dvd_mul_left _ _)
    rw [heq] at ht'
    have hpr := Nat.prime_of_mem_primeFactors ha
    have hc := (Nat.coprime_primes hpr ht).mpr (by omega)
    have hd := hc.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors ha)
      (Nat.dvd_of_mem_primeFactors ht')
    exact ⟨hpr, (Nat.le_of_dvd (Nat.succ_pos _) hd).trans (by omega)⟩
  have dest (r : ℕ) (hr : r ∈ R) : a r ∈ Q := by
    obtain ⟨hp,hl,hh,hk,_⟩ := hb _ hr
    have hu := key r hr 59 37 (by decide) (by decide) (by decide) (by decide)
      (by decide) h59 (by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hu.1,big _ hp hl hh⟩
  have size (r : ℕ) (hr : r ∈ R) : 29 ≤ k r ∧ k r ≤ c (a r) := by
    obtain ⟨_,_,_,h1,h2⟩ := hb _ hr
    refine ⟨by omega,?_⟩
    have hstep (s t : ℕ) (hs : s.Prime) (h2 : s ≠ 2) (hsb : s ≤ 151)
        (ht : t.Prime) (htb : t ≤ 113) (heq : a s = t)
        (hcost : 14980 < a r*t) : k r ≤ s/2 := by
      by_contra! h
      exact (not_lt_of_ge (key r hr s t hs h2 hsb ht htb heq h).2) hcost
    have step (s t : ℕ) (hs : s.Prime) (h2 : s ≠ 2) (hsb : s ≤ 151)
        (ht : t.Prime) (htb : t ≤ 113) (heq : a s = t) {z : ℕ} (hz : k r ≤ z) :
        k r ≤ if 14980 < a r*t then s/2 else z := by
      split
      · exact hstep s t hs h2 hsb ht htb heq ‹_›
      exact hz
    unfold c
    refine step 59 37 (by decide) (by decide) (by decide) (by decide) (by decide) h59 ?_
    refine step 61 41 (by decide) (by decide) (by decide) (by decide) (by decide) h61 ?_
    refine step 67 43 (by decide) (by decide) (by decide) (by decide) (by decide) h67 ?_
    refine step 73 47 (by decide) (by decide) (by decide) (by decide) (by decide) h73 ?_
    refine step 83 53 (by decide) (by decide) (by decide) (by decide) (by decide) h83 ?_
    refine step 89 59 (by decide) (by decide) (by decide) (by decide) (by decide) h89 ?_
    refine step 101 67 (by decide) (by decide) (by decide) (by decide) (by decide) h101 ?_
    refine step 107 71 (by decide) (by decide) (by decide) (by decide) (by decide) h107 ?_
    refine step 127 79 (by decide) (by decide) (by decide) (by decide) (by decide) h127 ?_
    refine step 137 89 (by decide) (by decide) (by decide) (by decide) (by decide) h137 ?_
    refine step 151 101 (by decide) (by decide) (by decide) (by decide) (by decide) h151 ?_
    exact h2
  have load (q : ℕ) (hq : q ∈ Q) : (∑ r ∈ R with a r = q, k r) ≤ m q := by
    have hq' := (Finset.mem_filter.mp hq).2.1
    apply le_trans _ (show n/q ≤ m q from Nat.div_le_div_right hi)
    refine odd_prime_anchor_row_load a k _ hq'.pos ?_ ?_ e he
    · intro r hr
      obtain ⟨hr,hqr⟩ := Finset.mem_filter.mp hr
      obtain ⟨hp,hl,hh,_⟩ := hb _ hr
      exact ⟨hp,by omega,by omega,hqr⟩
    intro r hr j hj
    have hr' := (Finset.mem_filter.mp hr).1
    refine ⟨hodd _ hr' j hj, ?_⟩
    intro s hs
    have hs' := (hb s (Finset.mem_filter.mp hs).1).2.1
    have hu := (hb _ hr').2.2.2.2
    omega
  have hbnd := finite_load_excess_bound R Q a k m c 29 dest size load
  have hdem : (∑ r ∈ R, (k r - 29)) = 1089 := by
    dsimp only [R,k]
    decide +kernel
  have hcap : (∑ p ∈ Q, max (c p - 29) (m p - 2*29)) = 1084 := by
    dsimp only [Q,c,m]
    decide +kernel
  omega
