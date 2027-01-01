import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeOddCount
import AFTD.Kb.Tcs.OddPrimeMomentCeiling
import AFTD.Kb.Tcs.OddPrimeMomentRatio
import AFTD.Kb.Tcs.OddPrimeCutMoment

/-!
# odd_prime_pair_cofactor_ratio

Topic: graphs   Node: 1f04bfee1067

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

Let a map a finite set of odd primes S to primes with reciprocal sum strictly below 1/p in each group p. For target sets P,Q with products 2 ≤ u < v, suppose Y is a nonempty set of odd integers between 1 and R. Each member has a divisor in every P group or in every Q group. Then |Y|uv(u+v+2) < R(u+v)(u+v−1).
-/

theorem odd_prime_pair_cofactor_ratio (Y : Finset ℕ) (ny : Y.Nonempty)
    (R : ℕ) (hy : ∀ y ∈ Y, Odd y ∧ y ≤ R)
    (S : Finset ℕ) (a : ℕ → ℕ) (pr : ∀ r ∈ S, r.Prime ∧ 2 < r ∧ (a r).Prime)
    (cap : ∀ p ∈ S.image a, (∑ r ∈ S.filter (fun r => a r = p), 1/(r:ℝ)) < 1/(p:ℝ))
    (P Q : Finset ℕ) (hp : P ⊆ S.image a) (hq : Q ⊆ S.image a)
    (sat : ∀ y ∈ Y, (∀ p ∈ P, ∃ r ∈ S, a r=p ∧ r ∣ y) ∨
      (∀ p ∈ Q, ∃ r ∈ S, a r=p ∧ r ∣ y))
    (hu : 2 ≤ ∏ p ∈ P,p) (hv : (∏ p ∈ P,p) < ∏ p ∈ Q,p) :
    let u := ∏ p ∈ P,p
    let v := ∏ p ∈ Q,p
    Y.card*u*v*(u+v+2) < R*(u+v)*(u+v-1) := by
  intro u v
  have ep : P.Nonempty := by
    by_contra! h
    simp [h] at hu
  have eq : Q.Nonempty := by
    by_contra! h
    have z := hu.trans hv.le
    simp [h] at z
  let good := fun (D : Finset ℕ) (y : ℕ) => ∀ p ∈ D, ∃ r ∈ S, a r=p ∧ r ∣ y
  have lo (y : ℕ) (h : y ∈ Y) : 3 ≤ y := by
    have pos : 0 < y := by have := Nat.odd_iff.mp (hy _ h).1; omega
    have aux (D : Finset ℕ) (e : D.Nonempty) (g : good D y) : 3 ≤ y := by
      obtain ⟨p,hd⟩ := e
      obtain ⟨r,hr,_,dv⟩ := g p hd
      exact (show 3 ≤ r from (pr r hr).2.1).trans (Nat.le_of_dvd pos dv)
    exact (sat _ h).elim (aux _ ep) (aux _ eq)
  have space := odd_prime_odd_count R Y (fun y h => ⟨(hy _ h).1,lo _ h,(hy _ h).2⟩) ny
  have moment (D : Finset ℕ) (hs : D ⊆ S.image a) (e : D.Nonempty) (T : Finset ℕ)
      (sub : T ⊆ Y) (ok : ∀ y ∈ T, good D y) :
      (∏ p ∈ D,p)*T.card^2 + (if T.card=0 then 0 else 1) ≤ ∑ y ∈ T,y := by
    rcases T.eq_empty_or_nonempty with rfl|nt
    · simp
    rw [if_neg nt.card_pos.ne']
    exact odd_prime_cut_moment T (fun y h => (hy _ (sub h)).1) S a
      (fun r h => ⟨(pr r h).1,(pr r h).2.2⟩) cap D hs e ok nt
  let Z := Y.filter (good P)
  let W := Y.filter fun y => ¬good P y
  have count : Z.card + W.card = Y.card := Finset.card_filter_add_card_filter_not _
  have total : (∑ y ∈ Z, y) + (∑ y ∈ W, y) = ∑ y ∈ Y, y :=
    Finset.sum_filter_add_sum_filter_not Y (good P) (fun y => y)
  have l := moment P hp ep Z (Finset.filter_subset _ _) (fun y h => (Finset.mem_filter.mp h).2)
  have r := moment Q hq eq W (Finset.filter_subset _ _) (fun y h =>
    (sat _ (Finset.mem_filter.mp h).1).resolve_left (Finset.mem_filter.mp h).2)
  have mx := odd_prime_moment_ceiling R Y hy
  rw [← count] at space mx ⊢
  apply odd_prime_moment_ratio hu hv (by rw [count]; exact ny.card_pos) space
  omega
