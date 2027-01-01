import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteRankTwoMatch
import AFTD.Kb.Tcs.OddPrimeTargetRank
import AFTD.Kb.Tcs.OddPrimeTargetCount
import AFTD.Kb.Tcs.OddPrimeBandSingletons
import AFTD.Kb.Tcs.OddPrimePowerPrincipalCuts

/-!
# odd_prime_band_permutation

Topic: graphs   Node: 8700865262c3

Provenance: original. Related work: OP-4714, arXiv:2208.08488 Conjecture 25. An asymptotic sufficient condition for the transfer on the upper band of the square-root prime assignment.

For natural n ≥ 20000 with log(2n) ≥ 30000 let a assign a finite set S of odd primes r with r² < 2n to primes p ≤ r with 2p² ≤ n. Suppose in each group p the sum of r^(log(2)/log(2n)−1) is at most 1/p. There is a permutation e of Fin n such that for all i and all r in S with a(r)⁵ ≥ (2n)², if r divides 2i+1 then a(r) divides e(i)+1.
-/

theorem odd_prime_band_permutation {n : ℕ} (hn : 20000 ≤ n) (hl : 30000 ≤ Real.log (2*(n:ℝ)))
    (S : Finset ℕ) (a : ℕ → ℕ)
    (pr : ∀ r ∈ S, r.Prime ∧ 2 < r ∧ r*r < 2*n ∧ (a r).Prime ∧ 2*(a r)*(a r) ≤ n ∧ a r ≤ r)
    (cap : ∀ p ∈ S.image a, (∑ r ∈ S.filter (fun r => a r=p),
      (r:ℝ)^(Real.log 2 / Real.log (2*n) - 1)) ≤ 1/(p:ℝ)) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, ∀ r ∈ S, (2*n)^2 ≤ (a r)^5 →
      r ∣ 2*i.val+1 → a r ∣ (e i).val+1 := by
  classical
  let P := (S.image a).filter fun p => (2*n)^2 ≤ p^5
  let d := fun i : Fin n => P.filter fun p => ∃ r ∈ S, a r=p ∧ r ∣ 2*i.val+1
  let c := fun i : Fin n => P.filter fun p => p ∣ i.val+1
  have tp (p : ℕ) (h : p ∈ P) : p.Prime := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
    exact (pr _ hr).2.2.2.1
  have band (p : ℕ) (h : p ∈ P) : (2*n)^2 ≤ p^5 := (Finset.mem_filter.mp h).2
  have ps : P ⊆ S.image a := Finset.filter_subset _ _
  have rank (i : Fin n) : (c i).card ≤ 2 := odd_prime_target_rank (by omega) P tp band i
  have principal (T : Finset ℕ) (h : T ∈ Finset.univ.image d) :
      (Finset.univ.filter fun i => T ⊆ d i).card ≤ (Finset.univ.filter fun i => T ⊆ c i).card := by
    have ts : T ⊆ P := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.filter_subset _ _
    have cnt := odd_prime_power_principal_cuts (show 32 ≤ n by omega) S a
      (fun r hr => ⟨(pr _ hr).1,(pr _ hr).2.2.2.1⟩) cap T (ts.trans ps)
    refine (Finset.card_le_card ?_).trans (cnt.trans (odd_prime_target_count P T ts tp))
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ h =>
      (Finset.mem_filter.mp ((Finset.mem_filter.mp hi).2 h)).2⟩
  have same (F : ℕ → Prop) [DecidablePred F] :
      (Finset.univ.filter fun i : Fin n => F i.val).card =
        ((Finset.range n).filter F).card := by
    rw [← Finset.image_fin_univ,Finset.filter_image]
    exact (Finset.card_image_of_injective _ Fin.val_injective).symm
  have single (T : Finset ℕ) :
      (Finset.univ.filter fun i => ∃ p ∈ T, p ∈ d i).card ≤
        (Finset.univ.filter fun i => ∃ p ∈ T, p ∈ c i).card := by
    let Q := T ∩ P
    have qs : Q ⊆ P := Finset.inter_subset_right
    have cmp := odd_prime_band_singletons hn hl S a pr cap Q (qs.trans ps)
      (fun p h => band p (qs h))
    rw [← same,← same] at cmp
    refine (Finset.card_le_card ?_).trans (cmp.trans (Finset.card_le_card ?_))
    · intro i hi
      obtain ⟨_,p,hp,hd⟩ := Finset.mem_filter.mp hi
      obtain ⟨pp,r,hr,rfl,hdiv⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,r,hr,Finset.mem_inter.mpr ⟨hp,pp⟩,hdiv⟩
    · intro i hi
      obtain ⟨_,p,hp,hdiv⟩ := Finset.mem_filter.mp hi
      obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,h₁,Finset.mem_filter.mpr ⟨h₂,hdiv⟩⟩
  obtain ⟨e,he⟩ := finite_rank_two_match d c rank principal single
  refine ⟨e,?_⟩
  intro i r hr b hd
  have h : a r ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem a hr,b⟩
  exact (Finset.mem_filter.mp (he i (Finset.mem_filter.mpr ⟨h,r,hr,rfl,hd⟩))).2
