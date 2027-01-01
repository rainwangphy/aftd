import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeSlotMoment
import AFTD.Kb.Tcs.OddPrimeCofactorMass

/-!
# odd_prime_cofactor_sieve

Topic: graphs   Node: c2663e81d0d4

Provenance: original. Related work: OP-4714, arXiv:2208.08488 Conjecture 25. A finite inequality for all singleton unions with odd cofactors and ordinary inputs up to the same endpoint.

Let M be any natural number, Y a finite set of odd natural numbers at most M, S a finite set of positive integers, P a finite set of primes and a a map on naturals. Suppose every y in Y has a divisor r in S with a(r) in P and, for each p in P, the reciprocals of those r in S with a(r)=p sum to at most 1/p. Then at least |Y| positive integers at most M are divisible by a prime in P.
-/

open Finset in
theorem odd_prime_cofactor_sieve (M : ℕ) (Y : Finset ℕ)
    (hy : ∀ y ∈ Y, Odd y ∧ y ≤ M)
    (S : Finset ℕ) (a : ℕ → ℕ) (pr : ∀ r ∈ S, 0 < r)
    (P : Finset ℕ) (pp : ∀ p ∈ P, p.Prime)
    (cap : ∀ p ∈ P, (∑ r ∈ S.filter (fun r => a r=p), 1/(r:ℝ)) ≤ 1/(p:ℝ))
    (sat : ∀ y ∈ Y, ∃ r ∈ S, a r ∈ P ∧ r ∣ y) :
    Y.card ≤ ((range M).filter fun i => ∃ p ∈ P, p ∣ i+1).card := by
  classical
  let W := fun T : Finset ℕ => (range M).filter fun i => ∃ p ∈ T,p ∣ i+1
  change Y.card ≤ (W P).card
  induction P using Finset.strongInductionOn generalizing Y with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with rfl|ne
    · have e : Y = ∅ := eq_empty_of_forall_notMem fun y h => by simpa using sat y h
      simp [e]
    let q := P.min' ne
    have mem : q ∈ P := min'_mem _ _
    have low : ∀ p ∈ P, q ≤ p := fun _ h => min'_le _ _ h
    by_cases all : ∀ p ∈ P, q*p ≤ M
    · have bound := odd_prime_slot_moment (pp _ mem) P mem
        (fun p h => ⟨pp p h,low _ h,all _ h⟩)
      have mass := odd_prime_cofactor_mass Y hy S a pr P cap sat
      let s := ∑ p ∈ P, 1/(p:ℝ)
      have sn : 0 ≤ s := by unfold s; positivity
      have h : (Y.card:ℝ)*(1+s) < ((W P).card+1:ℝ)*(1+s) :=
        lt_of_le_of_lt (by dsimp only [s]; linarith only [mass]) bound
      have z := lt_of_mul_lt_mul_right h (by positivity : 0 ≤ 1+s)
      exact Nat.le_of_lt_succ (by exact_mod_cast z)
    push Not at all
    obtain ⟨p,hp,big⟩ := all
    let T := P.erase p
    have sub : T ⊆ P := erase_subset _ _
    let F := fun y : ℕ => ∃ r ∈ S, a r=p ∧ r ∣ y
    let Z := Y.filter F
    have nz : Z.card ≤ M/p := by
      have prp : (0:ℝ)<p := by exact_mod_cast (pp _ hp).pos
      have mass := odd_prime_cofactor_mass (M:=M) Z
        (fun _ h => hy _ (mem_filter.mp h).1) S a pr {p}
        (by intro t h; rw [mem_singleton.mp h]; exact cap p hp)
        (fun y h => by simpa only [mem_singleton] using (mem_filter.mp h).2)
      rw [sum_singleton,mul_one_div,le_div_iff₀ prp] at mass
      apply (Nat.le_div_iff_mul_le (pp _ hp).pos).mpr
      by_cases z : Z.card = 0
      · simp [z]
      have one : (1:ℝ) ≤ Z.card := by exact_mod_cast (show 1 ≤ Z.card by omega)
      exact_mod_cast (show (Z.card:ℝ)*p ≤ M by linarith only [one,mass])
    have left : (Y.filter (fun y => ¬ F y)).card ≤ (W T).card := by
      apply ih T (erase_ssubset hp) _ (fun y h => hy y (mem_filter.mp h).1)
        (fun t h => pp t (sub h)) (fun t h => cap t (sub h))
      intro y h
      obtain ⟨hy',no⟩ := mem_filter.mp h
      obtain ⟨r,hr,ar,hd⟩ := sat y hy'
      exact ⟨r,hr,mem_erase.mpr ⟨fun e => no ⟨r,hr,e,hd⟩,ar⟩,hd⟩
    let D := (range M).filter fun i => p ∣ i+1
    have dj : Disjoint D (W T) := by
      apply disjoint_left.mpr
      intro i hi h
      obtain ⟨m,dv⟩ := mem_filter.mp hi
      obtain ⟨t,ht,td⟩ := (mem_filter.mp h).2
      have cop := (Nat.coprime_primes (pp t (sub ht)) (pp p hp)).mpr (mem_erase.mp ht).1
      have le := (Nat.le_of_dvd (Nat.succ_pos i) (cop.mul_dvd_of_dvd_of_dvd td dv)).trans
        (show i+1 ≤ M from mem_range.mp m)
      exact big.not_ge ((Nat.mul_le_mul_right p (low _ (sub ht))).trans le)
    have sub' : D ∪ W T ⊆ W P := by
      intro i h
      rcases mem_union.mp h with h|h
      · exact mem_filter.mpr ⟨(mem_filter.mp h).1,p,hp,(mem_filter.mp h).2⟩
      obtain ⟨m,t,ht,hd⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨m,t,sub ht,hd⟩
    refine le_trans ?_ (card_le_card sub')
    rw [card_union_of_disjoint dj,show D.card = M/p from Nat.card_multiples _ _,
      ← card_filter_add_card_filter_not F]
    exact Nat.add_le_add nz left
