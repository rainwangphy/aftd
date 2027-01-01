import AFTD.Prelude
import AFTD.Kb.Tcs.FinitePrimeWeightedCut
import AFTD.Kb.Tcs.OddPrimeHazardMultiples
import AFTD.Kb.Tcs.OddPrimeHazardUnion

/-!
# odd_prime_hazard_cuts

Topic: graphs   Node: 9513ec8dc95b

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

Let R ≥ 0 and Y be a finite set of odd natural numbers at most R. Let a map a finite set S of primes to naturals with the reciprocal sum of each group p at most c(p) in [0,1]. For any finite family Γ of subsets of the image of S, the number of y in Y for which the images of its divisors in S contain some P in Γ is at most R·(1−∏_{P∈Γ}(1−∏_{p∈P}c(p))).
-/

theorem odd_prime_hazard_cuts {R : ℝ} (hR : 0 ≤ R)
    (Y : Finset ℕ) (hY : ∀ y ∈ Y, Odd y ∧ (y:ℝ) ≤ R)
    (S : Finset ℕ) (a : ℕ → ℕ) (c : ℕ → ℝ)
    (pr : ∀ r ∈ S, r.Prime) (hc : ∀ p ∈ S.image a, 0 ≤ c p ∧ c p ≤ 1)
    (cap : ∀ p ∈ S.image a, (∑ r ∈ S.filter (fun r => a r = p), 1 / (r:ℝ)) ≤ c p)
    (Γ : Finset (Finset ℕ)) (sub : ∀ P ∈ Γ, P ⊆ S.image a) :
    ((Y.filter fun y => ∃ P ∈ Γ, ∀ p ∈ P, ∃ r ∈ S, a r = p ∧ r ∣ y).card:ℝ) ≤
      R * (1 - ∏ P ∈ Γ, (1 - ∏ p ∈ P, c p)) := by
  classical
  let A := fun P : Finset ℕ => Y.filter fun y =>
    ∀ p ∈ P, ∃ r ∈ S, a r = p ∧ r ∣ y
  have eq : (Y.filter fun y => ∃ P ∈ Γ, ∀ p ∈ P, ∃ r ∈ S, a r = p ∧ r ∣ y) =
      Γ.biUnion A := by
    ext y
    simp only [A, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hy,P,hP,all⟩
      exact ⟨P,hP,hy,all⟩
    · rintro ⟨P,hP,hy,all⟩
      exact ⟨hy,P,hP,all⟩
  rw [eq]
  apply odd_prime_hazard_union hR Γ A (fun P => ∏ p ∈ P, c p)
  · exact fun _ _ _ hy => hY _ (Finset.mem_filter.mp hy).1
  · intro P hP
    exact Finset.prod_le_one (fun p hp => (hc p (sub _ hP hp)).1)
      (fun p hp => (hc p (sub _ hP hp)).2)
  intro P hP
  let b := fun d : ℕ => 1 / (d:ℝ)
  have base (d : ℕ) (hd : 0 < d) :
      (∑ y ∈ Y.filter (fun y => d ∣ id y), 2 / (R + y)) ≤ b d := by
    apply odd_prime_hazard_multiples hR hd
    intro y hy
    obtain ⟨hy,hdv⟩ := Finset.mem_filter.mp hy
    exact ⟨(hY _ hy).1,hdv,(hY _ hy).2⟩
  have mult (d : ℕ) (_ : 0 < d) (r : ℕ) (_ : r ∈ S) : b (d*r) ≤ b d * b r := by
    simp only [b,Nat.cast_mul,div_mul_div_comm,one_mul,le_refl]
  have h := finite_prime_weighted_cut Y id (fun y => 2 / (R + y)) S a b b c
    (fun _ _ => by positivity) pr (fun p hp => (hc p hp).1)
    (fun d _ => by dsimp [b]; positivity) mult base cap P (sub P hP)
  simpa only [A,id_eq,b,Nat.cast_one,div_one,one_mul] using h
