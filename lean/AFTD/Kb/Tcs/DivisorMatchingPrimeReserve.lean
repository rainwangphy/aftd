import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteMatchingForceSlots

/-!
# divisor_matching_prime_reserve

Topic: graphs   Node: aeaf59490897

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. Transfer from odd labels to initial labels by divisibility.

For positive integer demands indexed by Fin n and naturals T ≤ B, suppose demands in a set S have prime factors at most T and all other demands have some prime factor exceeding B. Let G consist of primes in (T,B]. For each d greater than 1 with Bd ≤ n, assume at most |G| requests in S equal d. Suppose one permutation supplies a multiple of D i as the slot e(i)+1 for indices in S with B·D i > n, and another permutation does so for all indices outside S. Then a single permutation supplies a multiple of every demand.
-/

theorem divisor_matching_prime_reserve {n T B : ℕ} (hTB : T ≤ B)
    (D : Fin n → ℕ) (pos : ∀ i, 0 < D i) (S : Finset (Fin n))
    (small : ∀ i ∈ S, ∀ p : ℕ, p.Prime → p ∣ D i → p ≤ T)
    (large : ∀ i ∉ S, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ∣ D i)
    (G : Finset ℕ) (gap : ∀ q ∈ G, q.Prime ∧ T < q ∧ q ≤ B)
    (budget : ∀ d : ℕ, 1 < d → B*d ≤ n →
      (S.filter fun i => D i = d).card ≤ G.card)
    (high : ∃ e : Equiv.Perm (Fin n), ∀ i ∈ S, n < B*D i → D i ∣ (e i).val+1)
    (tail : ∃ e : Equiv.Perm (Fin n), ∀ i ∉ S, D i ∣ (e i).val+1) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, D i ∣ (e i).val+1 := by
  classical
  obtain ⟨e, he⟩ := high
  obtain ⟨f, hf⟩ := tail
  let L (d : ℕ) := S.filter fun i => D i = d
  have embed (d : ℕ) (hd : 1 < d) (hb : B*d ≤ n) : Nonempty (L d ↪ G) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Fintype.card_coe] using budget d hd hb
  let emb (d : ℕ) (hd : 1 < d) (hb : B*d ≤ n) := (embed d hd hb).some
  let F := fun i j : Fin n =>
    (i ∉ S ∧ j = f i) ∨
    (i ∈ S ∧ n < B*D i ∧ j = e i) ∨
    ∃ d : ℕ, ∃ hd : 1 < d, ∃ hb : B*d ≤ n, ∃ u : L d, i = u.val ∧
      j.val+1 = (emb d hd hb u).val * d
  have key (i j : Fin n) (h : F i j) : D i ∣ j.val+1 := by
    rcases h with ⟨hi,rfl⟩ | ⟨hi, hb, rfl⟩ | ⟨d, hd, hb, u, rfl, hj⟩
    · exact hf i hi
    · exact he i hi hb
    · rw [hj, (Finset.mem_filter.mp u.property).2]
      exact dvd_mul_left _ _
  have dis (i j y : Fin n) (hi : i ∉ S) (hy : y = f i)
      (hj : j ∈ S) (hb : n < B*D j) (he' : y = e j) : False := by
    obtain ⟨p,hp,hpB,hpd⟩ := large i hi
    have h1 : p ∣ y.val+1 := hy.symm ▸ hpd.trans (hf i hi)
    have h2 : D j ∣ y.val+1 := he'.symm ▸ he j hj hb
    have hcop : p.Coprime (D j) :=
      hp.coprime_iff_not_dvd.mpr fun hh => (not_le_of_gt (hTB.trans_lt hpB)) (small j hj p hp hh)
    have hl := Nat.le_of_dvd (Nat.succ_pos y.val) (hcop.mul_dvd_of_dvd_of_dvd h1 h2)
    have hh := Nat.mul_le_mul_right (D j) hpB.le
    omega
  have tailLow (i y : Fin n) (hi : i ∉ S) (hy : y = f i)
      (d : ℕ) (hd : 1 < d) (hb : B*d ≤ n) (u : L d)
      (hv : y.val+1 = (emb d hd hb u).val * d) : False := by
    obtain ⟨p,hp,hpB,hpd⟩ := large i hi
    obtain ⟨hq,_,hqB⟩ := gap _ (emb d hd hb u).property
    have hh : p ∣ y.val+1 := hy.symm ▸ hpd.trans (hf i hi)
    rw [hv] at hh
    rcases hp.dvd_mul.mp hh with h | h
    · have := Nat.le_of_dvd hq.pos h
      omega
    · obtain ⟨hu, heq⟩ := Finset.mem_filter.mp u.property
      have := small _ hu p hp (heq.symm ▸ h)
      omega
  have highLow (i y : Fin n) (hi : i ∈ S) (hbi : n < B*D i) (hy : y = e i)
      (d : ℕ) (hd : 1 < d) (hb : B*d ≤ n) (u : L d)
      (hv : y.val+1 = (emb d hd hb u).val * d) : False := by
    obtain ⟨hq,hqt,_⟩ := gap _ (emb d hd hb u).property
    have hh : D i ∣ y.val+1 := hy.symm ▸ he i hi hbi
    rw [hv] at hh
    have hcop := hq.coprime_iff_not_dvd.mpr fun h =>
      (not_le_of_gt hqt) (small i hi _ hq h)
    have hle := Nat.le_of_dvd (show 0 < d by omega) (hcop.symm.dvd_of_dvd_mul_left hh)
    exact (not_le_of_gt hbi) ((Nat.mul_le_mul_left B hle).trans hb)
  have one : ∀ i j y, F i y → F j y → i = j := by
    intro i j y ha hb
    rcases ha with ⟨hi,hiy⟩ | ⟨hi,hbi,hiy⟩ | ⟨d,hd,hbd,u,rfl,hiy⟩ <;>
      rcases hb with ⟨hj,hjy⟩ | ⟨hj,hbj,hjy⟩ | ⟨c,hc,hbc,v,rfl,hjy⟩
    · exact f.injective (hiy.symm.trans hjy)
    · exact (dis i j y hi hiy hj hbj hjy).elim
    · exact (tailLow i y hi hiy c hc hbc v hjy).elim
    · exact (dis j i y hj hjy hi hbi hiy).elim
    · exact e.injective (hiy.symm.trans hjy)
    · exact (highLow i y hi hbi hiy c hc hbc v hjy).elim
    · exact (tailLow j y hj hjy d hd hbd u hiy).elim
    · exact (highLow j y hj hbj hjy d hd hbd u hiy).elim
    · obtain ⟨hp,hpt,_⟩ := gap _ (emb d hd hbd u).property
      obtain ⟨hq,_,_⟩ := gap _ (emb c hc hbc v).property
      have hmul := hiy.symm.trans hjy
      have hdiv : (emb d hd hbd u).val ∣ (emb c hc hbc v).val * c := by
        rw [← hmul]
        exact dvd_mul_right _ _
      have heq : (emb d hd hbd u).val = (emb c hc hbc v).val := by
        rcases hp.dvd_mul.mp hdiv with h | h
        · exact (Nat.prime_dvd_prime_iff_eq hp hq).mp h
        obtain ⟨hv, heq⟩ := Finset.mem_filter.mp v.property
        exact ((not_le_of_gt hpt) (small _ hv _ hp (heq.symm ▸ h))).elim
      rw [← heq] at hmul
      have hdc := Nat.eq_of_mul_eq_mul_left hp.pos hmul
      subst c
      exact congrArg Subtype.val ((emb d hd hbd).injective (Subtype.ext heq))
  obtain ⟨g, -, hg⟩ := finite_matching_force_slots (fun _ _ => True) F one
    (by intros; exact ⟨trivial,trivial⟩) ⟨Equiv.refl _, by simp⟩
  refine ⟨g, ?_⟩
  intro i
  by_cases h1 : D i = 1
  · rw [h1]; exact one_dvd _
  refine key i _ (hg i ?_)
  by_cases hs : i ∈ S
  · by_cases hb : n < B * D i
    · exact ⟨e i, Or.inr (Or.inl ⟨hs, hb, rfl⟩)⟩
    · have hi := pos i
      have hd : 1 < D i := by omega
      let u : L (D i) := ⟨i, Finset.mem_filter.mpr ⟨hs, rfl⟩⟩
      let q := emb (D i) hd (le_of_not_gt hb) u
      obtain ⟨hq, _, hqB⟩ := gap _ q.property
      have hpos := Nat.mul_pos hq.pos hi
      have hle := (Nat.mul_le_mul_right (D i) hqB).trans (le_of_not_gt hb)
      refine ⟨⟨q.val * D i - 1, by omega⟩, Or.inr (Or.inr
        ⟨D i, hd, le_of_not_gt hb, u, rfl, ?_⟩)⟩
      exact Nat.sub_add_cancel hpos
  · exact ⟨f i, Or.inl ⟨hs, rfl⟩⟩
