import AFTD.Prelude
import AFTD.Kb.Tcs.OddLabelAnchors
import AFTD.Kb.Tcs.FiniteMatchingForceSlots

/-!
# odd_prime_five_cofactor_extension

Topic: graphs   Node: 9d9692b32c26

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. Transfer from odd labels to initial labels by divisibility.

For n at least 56, let a send every prime r with 3r < 2n to a prime, with a(3)=a(5)=2 and a(7)=3. For each prime r with 3r < 2n ≤ 11r, require that q=a(r)>3 be distinct from all other images of primes s with 3s < 2n, and 2q≤n, also 4q≤n when 5r < 2n and 8q≤n when 9r < 2n. Suppose a permutation e of Fin n already sends each odd label 2i+1 divisible by a prime r with 11r < 2n to an input e(i)+1 divisible by a(r). Then some permutation meets all odd_label_anchors requirements, including the omitted primes.
-/

theorem odd_prime_five_cofactor_extension {n : ℕ} (hn : 56 ≤ n)
    (a : ℕ → ℕ) (ha : ∀ r : ℕ, r.Prime → 3*r < 2*n → (a r).Prime)
    (a3 : a 3 = 2) (a5 : a 5 = 2) (a7 : a 7 = 3)
    (room : ∀ r : ℕ, r.Prime → 3*r < 2*n → 2*n ≤ 11*r →
      3 < a r ∧ 2*a r ≤ n ∧ (5*r < 2*n → 4*a r ≤ n) ∧ (9*r < 2*n → 8*a r ≤ n) ∧
      ∀ s : ℕ, s.Prime → 3*s < 2*n → a s = a r → s = r)
    (core : ∃ e : Equiv.Perm (Fin n), ∀ i, ∀ r : ℕ, r.Prime → 11*r < 2*n →
      r ∣ 2*i.val+1 → a r ∣ (e i).val+1) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, odd_label_anchors a i ⊆ ((e i).val+1).primeFactors := by
  classical
  let M : ℕ → ℕ := fun s => if s = 1 then 1 else if s = 3 then 2 else
    if s = 5 then 4 else if s = 7 then 3 else 8
  let S : ℕ → Prop := fun s => s = 1 ∨ s = 3 ∨ s = 5 ∨ s = 7 ∨ s = 9
  let T : ℕ → Prop := fun r => r.Prime ∧ 3*r < 2*n ∧ 2*n ≤ 11*r
  let R := fun i j : Fin n => ∀ p : ℕ, p.Prime → 11*p < 2*n →
    p ∣ 2*i.val+1 → a p ∣ j.val+1
  let F := fun i j : Fin n => ∃ r s : ℕ, T r ∧ S s ∧
    2*i.val+1 = r*s ∧ j.val+1 = a r*M s
  have hp2 : Nat.Prime 2 := by decide
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have msmall {s p : ℕ} (hs : S s) (hp : p.Prime) (hd : p ∣ M s) :
      p = 2 ∨ p = 3 := by
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact (hp.ne_one (Nat.eq_one_of_dvd_one hd)).elim
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hp2).mp hd)
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hp2).mp
        (hp.dvd_of_dvd_pow (show p ∣ 2^2 from hd)))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp hp3).mp hd)
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hp2).mp
        (hp.dvd_of_dvd_pow (show p ∣ 2^3 from hd)))
  have fromSmall {p s : ℕ} (hs : S s) (hp : p.Prime) (hd : p ∣ s) :
      a p ∣ M s := by
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact (hp.ne_one (Nat.eq_one_of_dvd_one hd)).elim
    · rw [(Nat.prime_dvd_prime_iff_eq hp hp3).mp hd, a3]
      exact dvd_refl 2
    · rw [(Nat.prime_dvd_prime_iff_eq hp hp5).mp hd, a5]
      exact (by decide : 2 ∣ 4)
    · rw [(Nat.prime_dvd_prime_iff_eq hp hp7).mp hd, a7]
      exact dvd_refl 3
    · rw [(Nat.prime_dvd_prime_iff_eq hp hp3).mp
        (hp.dvd_of_dvd_pow (show p ∣ 3^2 from hd)), a3]
      exact (by decide : 2 ∣ 8)
  have toSmall {s q : ℕ} (hs : S s) (hq : q.Prime) (hd : q ∣ M s) :
      ∃ p : ℕ, p.Prime ∧ 11*p < 2*n ∧ p ∣ s ∧ a p = q := by
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact (hq.ne_one (Nat.eq_one_of_dvd_one hd)).elim
    · exact ⟨3, hp3, by omega, dvd_refl _, a3.trans
        ((Nat.prime_dvd_prime_iff_eq hq hp2).mp hd).symm⟩
    · exact ⟨5, hp5, by omega, dvd_refl _, a5.trans
        ((Nat.prime_dvd_prime_iff_eq hq hp2).mp
          (hq.dvd_of_dvd_pow (show q ∣ 2^2 from hd))).symm⟩
    · exact ⟨7, hp7, by omega, dvd_refl _, a7.trans
        ((Nat.prime_dvd_prime_iff_eq hq hp3).mp hd).symm⟩
    · exact ⟨3, hp3, by omega, by decide, a3.trans
        ((Nat.prime_dvd_prime_iff_eq hq hp2).mp
          (hq.dvd_of_dvd_pow (show q ∣ 2^3 from hd))).symm⟩
  have one : ∀ i j y, F i y → F j y → i = j := by
    rintro i j y ⟨r, s, hr, hs, hi, hy⟩ ⟨r', s', hr', hs', hj, hy'⟩
    obtain ⟨hb, _, _, _, uniq⟩ := room r hr.1 hr.2.1 hr.2.2
    have hq := ha r hr.1 hr.2.1
    have hd : a r ∣ a r' * M s' := hy' ▸ (show a r ∣ y.val + 1 by rw [hy]; exact dvd_mul_right _ _)
    have heq : a r' = a r := by
      rcases hq.dvd_mul.mp hd with h | h
      · exact ((Nat.prime_dvd_prime_iff_eq hq (ha r' hr'.1 hr'.2.1)).mp h).symm
      · have := msmall hs' hq h
        omega
    have he := uniq r' hr'.1 hr'.2.1 heq
    subst r'
    have hm : M s = M s' := Nat.eq_of_mul_eq_mul_left hq.pos (hy.symm.trans hy')
    have he : s = s' := by
      rcases hs with rfl | rfl | rfl | rfl | rfl <;>
        rcases hs' with rfl | rfl | rfl | rfl | rfl <;> simp [M] at hm ⊢
    subst s'
    omega
  have swap : ∀ i j y z, F i y → R j y → R i z → R i y ∧ R j z := by
    rintro i j y z ⟨r,s,hr,hs,hi,hy⟩ hj hz
    constructor
    · intro p hp hpb hd
      rw [hi] at hd
      rw [hy]
      rcases hp.dvd_mul.mp hd with hd | hd
      · have he := (Nat.prime_dvd_prime_iff_eq hp hr.1).mp hd
        have := hr.2.2
        omega
      · exact dvd_mul_of_dvd_right (fromSmall hs hp hd) _
    · intro p hp hpb hd
      have hq := ha p hp (by omega)
      have h := hj p hp hpb hd
      rw [hy] at h
      rcases hq.dvd_mul.mp h with hd' | hd'
      · have he := (Nat.prime_dvd_prime_iff_eq hq (ha r hr.1 hr.2.1)).mp hd'
        have := (room r hr.1 hr.2.1 hr.2.2).2.2.2.2 p hp (by omega) he
        have := hr.2.2
        omega
      · obtain ⟨t, ht, ht', hts, he⟩ := toSmall hs hq hd'
        rw [← he]
        exact hz t ht ht' (by rw [hi]; exact dvd_mul_of_dvd_right hts _)
  obtain ⟨e, he, hf⟩ := finite_matching_force_slots R F one swap core
  refine ⟨e, ?_⟩
  intro i q hq
  obtain ⟨p, hmem, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hp, hpb⟩ := Finset.mem_filter.mp hmem
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  refine Nat.mem_primeFactors.mpr ⟨ha p hpp hpb, ?_, by omega⟩
  by_cases hsmall : 11*p < 2*n
  · exact he i p hpp hsmall hd
  have htp : T p := ⟨hpp, hpb, le_of_not_gt hsmall⟩
  obtain ⟨s, hs⟩ := hd
  have hss : S s := by
    have hlt : s < 11 := by
      by_contra! h
      have := Nat.mul_le_mul_left p h
      rw [Nat.mul_comm p 11] at this
      omega
    have hodd : Odd (p * s) := ⟨i.val, hs.symm⟩
    obtain ⟨k,hk⟩ := (Nat.odd_mul.mp hodd).2
    dsimp [S]
    omega
  obtain ⟨_, hb2, hb4, hb8, _⟩ := room p hpp hpb htp.2.2
  have hle : a p * M s ≤ n := by
    rcases hss with rfl | rfl | rfl | rfl | rfl <;> simp [M] <;> omega
  have hpos : 0 < a p * M s := by
    apply Nat.mul_pos (ha p hpp hpb).pos
    rcases hss with rfl | rfl | rfl | rfl | rfl <;> simp [M]
  have hfi : ∃ y, F i y := by
    refine ⟨⟨a p * M s - 1, by omega⟩, p, s, htp, hss, hs, ?_⟩
    exact Nat.sub_add_cancel hpos
  obtain ⟨r,t,hr,ht,hi,hy⟩ := hf i hfi
  have hdiv : p ∣ r*t := by rw [← hi, hs]; exact dvd_mul_right _ _
  have hpr : p = r := by
    rcases hpp.dvd_mul.mp hdiv with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hpp hr.1).mp h
    · have hlt : t < p := by rcases ht with rfl | rfl | rfl | rfl | rfl <;> omega
      have hpos : 0 < t := by rcases ht with rfl | rfl | rfl | rfl | rfl <;> omega
      exact (not_le_of_gt hlt (Nat.le_of_dvd hpos h)).elim
  rw [hpr, hy]
  exact dvd_mul_right _ _
