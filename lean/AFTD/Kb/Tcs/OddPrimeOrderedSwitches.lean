import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeResidueSwitch

/-!
# odd_prime_ordered_switches

Topic: graphs   Node: a65915350227

Provenance: helper lemma. OP-4714, arXiv:2208.08488 Conjecture 25. Transfer of the constraints on a finite set of odd prime factors by successive permutations of residue classes.

Let S be a finite set of odd primes and a a map on the naturals sending each r in S to a smaller prime. For each p in a(S), form P by multiplying all distinct q in a(S) below p and all r in S with a(r) above p. Suppose the sum over r in S mapping to p of floor(n/(Pr))+1 is at most floor(n/(Pp)). Then there is a permutation e of Fin n such that for every i and every r in S dividing 2i+1 the prime a(r) divides e(i)+1.
-/

theorem odd_prime_ordered_switches {n : ℕ} (S : Finset ℕ) (a : ℕ → ℕ)
    (prime : ∀ r ∈ S, r.Prime ∧ 2 < r ∧ (a r).Prime ∧ a r < r)
    (quota : ∀ p ∈ S.image a,
      let P := (∏ q ∈ (S.image a).filter (fun q => q < p), q) *
        ∏ r ∈ S.filter (fun r => p < a r), r
      (∑ r ∈ S.filter (fun r => a r = p), (n/(P*r)+1)) ≤ n/(P*p)) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, ∀ r ∈ S, r ∣ 2*i.val+1 → a r ∣ (e i).val+1 := by
  classical
  let A := S.image a
  have pr (p : ℕ) (hp : p ∈ A) : p.Prime := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hp
    exact (prime _ hr).2.2.1
  have aux (B : Finset ℕ) (hB : B ⊆ A) :
      ∃ e : Equiv.Perm (Fin n),
      (∀ i, ∀ r ∈ S, a r ∈ B → r ∣ 2*i.val+1 → a r ∣ (e i).val+1) ∧
      ∀ i, ∀ r ∈ S, (∀ q ∈ B, q < a r) → (e i).val ≡ i.val [MOD r] := by
    induction B using Finset.induction_on_max with
    | empty => exact ⟨Equiv.refl _,by simp,fun _ _ _ _ => Nat.ModEq.rfl⟩
    | insert p B hb ih =>
      have hp := hB (Finset.mem_insert_self p B)
      obtain ⟨e,he,ht⟩ := ih (fun _ h => hB (Finset.mem_insert_of_mem h))
      let L := A.filter (fun q => q < p)
      let R := S.filter (fun r => p < a r)
      let G := S.filter (fun r => a r = p)
      let P := (∏ q ∈ L, q) * ∏ r ∈ R, r
      have hP : 0 < P := Nat.mul_pos
        (Finset.prod_pos fun q hq => (pr q (Finset.mem_filter.mp hq).1).pos)
        (Finset.prod_pos fun r hr => (prime _ (Finset.mem_filter.mp hr).1).1.pos)
      have hc (t : ℕ) (pt : t.Prime) (lo : p ≤ t)
          (out : ∀ r ∈ R, r ≠ t) : P.Coprime t := by
        apply Nat.Coprime.mul_left
        · refine Nat.coprime_prod_left_iff.mpr fun q hq => ?_
          obtain ⟨hq,hlt⟩ := Finset.mem_filter.mp hq
          exact (Nat.coprime_primes (pr _ hq) pt).mpr (hlt.trans_le lo).ne
        refine Nat.coprime_prod_left_iff.mpr fun r hr => ?_
        exact (Nat.coprime_primes (prime _ (Finset.mem_filter.mp hr).1).1 pt).mpr (out _ hr)
      have hcp : P.Coprime p := hc p (pr _ hp) le_rfl (by
        intro r hr
        obtain ⟨hr,ht⟩ := Finset.mem_filter.mp hr
        exact (ht.trans (prime _ hr).2.2.2).ne')
      have hG (r : ℕ) (hr : r ∈ G) : 0 < r ∧ r.Coprime 2 ∧ P.Coprime r := by
        obtain ⟨hr,heq⟩ := Finset.mem_filter.mp hr
        obtain ⟨rpr,odd,_,hlt⟩ := prime _ hr
        refine ⟨rpr.pos,(Nat.coprime_primes rpr Nat.prime_two).mpr odd.ne',
          hc r rpr (heq ▸ hlt.le) ?_⟩
        intro s hs he'
        subst s
        exact (Finset.mem_filter.mp hs).2.ne heq.symm
      obtain ⟨g,hg,hgood⟩ := odd_prime_residue_switch G hP (pr _ hp).pos hcp hG (quota p hp)
      refine ⟨e.trans g,?_,?_⟩
      · intro i r hr hm hd
        rcases Finset.mem_insert.mp hm with eq|old
        · rw [eq]
          apply hgood
          refine ⟨r,Finset.mem_filter.mpr ⟨hr,eq⟩,?_⟩
          have ht' := ht i r hr (by rw [eq]; exact hb)
          exact Nat.modEq_zero_iff_dvd.mp (((ht'.mul_left 2).add_right 1).trans
            (Nat.modEq_zero_iff_dvd.mpr hd))
        have hmem : a r ∈ L := Finset.mem_filter.mpr
          ⟨hB (Finset.mem_insert_of_mem old),hb _ old⟩
        have dv : a r ∣ P := dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hmem) _
        exact Nat.modEq_zero_iff_dvd.mp ((((hg (e i)).of_dvd dv).add_right 1).trans
          (Nat.modEq_zero_iff_dvd.mpr (he i r hr old hd)))
      intro i r hr hm
      have hmem : r ∈ R := Finset.mem_filter.mpr ⟨hr,hm _ (Finset.mem_insert_self p B)⟩
      have dv : r ∣ P := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hmem) _
      exact ((hg (e i)).of_dvd dv).trans
        (ht i r hr (fun q hq => hm q (Finset.mem_insert_of_mem hq)))
  obtain ⟨e,he,_⟩ := aux A (Finset.Subset.refl _)
  exact ⟨e,fun i r hr => he i r hr (Finset.mem_image_of_mem a hr)⟩
