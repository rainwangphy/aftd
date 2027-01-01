import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeRescaledPair
import AFTD.Kb.Tcs.FinitePrimeCommonTransfer

/-!
# odd_prime_shared_small_pair

Topic: graphs   Node: 1a9a310a3367

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

Fix integers H ≥ 2 and J ≥ 0. For n sufficiently large, let a assign a finite set S of odd primes to primes, with reciprocal sum strictly below 1/p and sum of r^(log(2)/log(2n)−1) at most 1/p per group p. For disjoint target sets C,P,Q with products c,u,v suppose C is nonempty, 2 ≤ u < v < H and cuv ≤ n. Assume the groups in P ∪ Q can be transferred by a permutation at each order m ≥ J. The number of odd labels below 2n meeting the demands C ∪ P or C ∪ Q is at most floor(n/(cu))+floor(n/(cv))−floor(n/(cuv)).
-/

theorem odd_prime_shared_small_pair (H J : ℕ) (hH : 2 ≤ H) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (S : Finset ℕ) (a : ℕ → ℕ),
      (∀ r ∈ S, r.Prime ∧ 2 < r ∧ (a r).Prime) →
      (∀ p ∈ S.image a, (∑ r ∈ S.filter (fun r => a r = p), 1/(r:ℝ)) < 1/(p:ℝ)) →
      (∀ p ∈ S.image a, (∑ r ∈ S.filter (fun r => a r = p),
        (r:ℝ)^(Real.log 2 / Real.log (2*n) - 1)) ≤ 1/(p:ℝ)) →
      ∀ C P Q : Finset ℕ, C ⊆ S.image a → P ⊆ S.image a → Q ⊆ S.image a → C.Nonempty →
      Disjoint C P → Disjoint C Q → Disjoint P Q →
      (∀ m : ℕ, J ≤ m → ∃ e : Equiv.Perm (Fin m),
        ∀ i, ∀ r ∈ S, a r ∈ P ∪ Q → r ∣ 2*i.val+1 → a r ∣ (e i).val+1) →
      let c := ∏ p ∈ C,p
      let u := ∏ p ∈ P,p
      let v := ∏ p ∈ Q,p
      2 ≤ u → u < v → v < H → c*u*v ≤ n →
      (Finset.univ.filter fun i : Fin n =>
        (∀ p ∈ C ∪ P, ∃ r ∈ S, a r = p ∧ r ∣ 2*i.val+1) ∨
        (∀ q ∈ C ∪ Q, ∃ r ∈ S, a r = q ∧ r ∣ 2*i.val+1)).card +
        n/(c*u*v) ≤ n/(c*u)+n/(c*v) := by
  obtain ⟨N,hN⟩ := odd_prime_rescaled_pair H J hH
  refine ⟨N,?_⟩
  intro n hn S a pr cap pow C P Q hC hP hQ ne cp cq pq perm c u v hu hv low big
  have pos : 0 < c := by
    apply Finset.prod_pos
    intro p hp
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp (hC hp)
    exact (pr _ hr).2.2.pos
  let x := fun i : Fin n => 2*i.val+1
  let good := fun (D : Finset ℕ) (y : ℕ) => ∀ p ∈ D, ∃ r ∈ S, a r=p ∧ r ∣ y
  let Z := Finset.univ.filter fun i => good (C ∪ P) (x i) ∨ good (C ∪ Q) (x i)
  let w := fun d : ℕ => (d:ℝ)^(Real.log 2 / Real.log (2*n) - 1)
  let b := n/(c*u)+n/(c*v)-n/(c*u*v)
  have sat (i : Fin n) (hi : i ∈ Z) : good C (x i) := by
    intro p hp
    exact ((Finset.mem_filter.mp hi).2).elim
      (fun h => h _ (Finset.mem_union_left _ hp)) (fun h => h _ (Finset.mem_union_left _ hp))
  have goal : Z.card ≤ b := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply finite_prime_common_transfer Z x S a (fun r h => ⟨(pr _ h).1,(pr _ h).2.2⟩)
      w (by intros; unfold w; positivity) (by simp [w])
      (by intros; unfold w; rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)])
      pow C hC ne sat b (Nat.cast_nonneg _)
    intro d hd dx cop
    let T := Z.filter fun i => d ∣ x i
    let f := fun i => x i / d
    let Y := T.image f
    have back (i : Fin n) (hi : i ∈ T) : d * f i = x i :=
      Nat.mul_div_cancel' (Finset.mem_filter.mp hi).2
    have inj : Set.InjOn f ↑T := by
      intro i hi j hj eq
      have h : x i = x j := (back i hi).symm.trans ((congrArg (d*·) eq).trans (back j hj))
      apply Fin.ext
      dsimp only [x] at h
      omega
    have hy (y : ℕ) (hy : y ∈ Y) : Odd y ∧ y ≤ 2*n/d := by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
      have h : Odd (d * f i) := by rw [back i hi]; exact ⟨i.val,rfl⟩
      exact ⟨(Nat.odd_mul.mp h).2,Nat.div_le_div_right (by unfold x; omega)⟩
    have sy (y : ℕ) (hy : y ∈ Y) : good P y ∨ good Q y := by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
      have aux (D : Finset ℕ) (hD : Disjoint C D) (g : good (C ∪ D) (x i)) :
          good D (f i) := by
        intro p hp
        obtain ⟨r,hr,ar,dr⟩ := g p (Finset.mem_union_right _ hp)
        rw [← back i hi] at dr
        have hc := cop r hr (by rw [ar]; exact fun h => Finset.disjoint_left.mp hD h hp)
        exact ⟨r,hr,ar,hc.symm.dvd_of_dvd_mul_left dr⟩
      exact ((Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2).imp (aux P cp) (aux Q cq)
    have est := hN n hn S a pr cap P Q hP hQ pq perm hu hv low c d pos big hd dx Y hy sy
    rw [show Y.card = T.card from Finset.card_image_of_injOn inj] at est
    exact est
  have sub : n/(c*u*v) ≤ n/(c*u)+n/(c*v) := by
    have up : 0 < u := by omega
    have vp : 0 < v := by omega
    exact le_trans (Nat.div_le_div_left (Nat.le_mul_of_pos_right _ vp) (by positivity))
      (Nat.le_add_right _ _)
  exact (Nat.le_sub_iff_add_le sub).mp goal
