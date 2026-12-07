import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# op1056_coprime_checks_through_recursive_tail

Topic: combinatorics   Node: 2349bf701385

Provenance: helper lemma. OP-1056, well-covered powers of Cartesian products, https://arxiv.org/html/2611.03956 §5.2.

In a length t mixed product with all alphabets at least two, suppose the prefix through j has pairwise coprime moduli between 2 and a j. Suppose its recursive bound fails at j, and every later coordinate satisfies its recursive bound. The moduli extend to pairwise coprime positive moduli on every coordinate, keeping the prefix exactly, such that a j < M i ≤ a i at every later i.
-/

namespace WCPTail
private theorem next (n : ℕ) (hn : 2 ≤ n) : ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2*n-1 := by
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have ne : p≠2*n := by
    intro h; rw [h] at hp
    have hh := (Nat.prime_mul_iff.mp hp)
    rcases hh with ⟨_,h⟩|⟨_,h⟩ <;> omega
  exact ⟨p,hp,hl,by omega⟩

private theorem primes (b : ℕ) (hb : 2 ≤ b) :
    ∃ f : ℕ → ℕ, f 0=b ∧ StrictMono f ∧
      (∀ k, (f (k+1)).Prime) ∧ ∀ k,f k ≤ 2^k*(b-1)+1 := by
  classical
  let step (n : ℕ) := if h : 2 ≤ n then (next n h).choose else n+1
  let f : ℕ → ℕ := fun k => Nat.rec (motive:=fun _ => ℕ) b (fun _ x => step x) k
  have hzero : f 0=b := rfl
  have hsucc (k : ℕ) : f (k+1)=step (f k) := rfl
  have hf (k : ℕ) : 2 ≤ f k := by
    induction k with
    | zero => exact hb
    | succ k ih =>
      rw [hsucc]; dsimp [step]; rw [dif_pos ih]
      exact (next (f k) ih).choose_spec.1.two_le
  have hs (k : ℕ) : (f (k+1)).Prime ∧ f k < f (k+1) ∧ f (k+1) ≤ 2*f k-1 := by
    rw [hsucc]; dsimp [step]; rw [dif_pos (hf k)]; exact (next (f k) (hf k)).choose_spec
  refine ⟨f,hzero,strictMono_nat_of_lt_succ (fun k => (hs k).2.1),fun k => (hs k).1,?_⟩
  intro k
  induction k with
  | zero => simp only [hzero,pow_zero,one_mul]; omega
  | succ k ih => have hh := (hs k).2.2; rw [pow_succ]; nlinarith [show 2*f k-1+1=2*f k by have := hf k; omega]

private theorem tail_growth (t : ℕ) (a : Fin t → ℕ) (j : Fin t)
    (ha : ∀ i,2 ≤ a i) (fail : a j≤∑ i∈Finset.Iio j,(a i-1))
    (tail : ∀ k,j < k → 1+∑ i∈Finset.Iio k,(a i-1) ≤ a k) :
    ∀ k,j < k → 2^(k.val-j.val)*(a j-1)+1 ≤ a k := by
  classical
  let S (i : Fin t) := ∑ l∈Finset.Iio i,(a l-1)
  have hsum (i k : Fin t) (h : k.val=i.val+1) : S k=S i+(a i-1) := by
    have he : Finset.Iio k=insert i (Finset.Iio i) := by ext l; simp only [Finset.mem_Iio,Finset.mem_insert]; change (l.val < k.val) ↔ l=i ∨ l.val < i.val; rw [←Fin.val_inj]; omega
    dsimp [S]; rw [he,Finset.sum_insert (by simp),add_comm]
  have hl : ∀ s (k : Fin t),k.val=j.val+s → 2^s*(a j-1) ≤ S k := by
    intro s; induction s with
    | zero => intro k hk; have e : k=j := Fin.ext (by omega); subst k; simpa [S] using (Nat.le_trans (Nat.sub_le ..) fail)
    | succ s ih =>
      intro k hk
      let i : Fin t := ⟨j.val+s,by omega⟩
      have hstep : k.val=i.val+1 := by dsimp [i]; omega
      have h₁ := ih i rfl
      have h₂ : 2^s*(a j-1) ≤ a i-1 := by
        by_cases hz : s=0
        · subst s; have he : i=j := Fin.ext (by simp [i]); rw [he]; simp
        · have hi : j < i := by change j.val < j.val+s; omega
          have hh : 1+S i ≤ a i := tail _ hi
          omega
      rw [hsum i k hstep,pow_succ]; nlinarith
  intro k hk
  have h := hl (k.val-j.val) k (by have := hk; change j.val < k.val at this; omega)
  have h' : 1+S k ≤ a k := tail k hk
  omega
end WCPTail

theorem op1056_coprime_checks_through_recursive_tail (t : ℕ) (a m : Fin t → ℕ) (j : Fin t)
    (ha : ∀ i,2 ≤ a i) (hm : ∀ i,i ≤ j → 2 ≤ m i ∧ m i ≤ a j)
    (hc : ∀ i,i ≤ j → ∀ k,k ≤ j → i≠k → (m i).Coprime (m k))
    (fail : a j≤∑ i∈Finset.Iio j,(a i-1))
    (tail : ∀ k,j < k → 1+∑ i∈Finset.Iio k,(a i-1) ≤ a k) :
    ∃ M : Fin t → ℕ, (∀ i,i ≤ j → M i=m i) ∧ (∀ i,j < i → a j < M i ∧ M i ≤ a i) ∧
      (∀ i,0 < M i) ∧ Pairwise (fun i k => (M i).Coprime (M k)) := by
  classical
  obtain ⟨f,h₀,hmono,hprime,hbound⟩ := WCPTail.primes (a j) (ha j)
  let M (i : Fin t) := if i ≤ j then m i else f (i.val-j.val)
  have hp (i : Fin t) (hi : j < i) : (M i).Prime := by
    have h := hprime (i.val-j.val-1)
    have he : i.val-j.val-1+1=i.val-j.val := by change j.val < i.val at hi; omega
    simpa [M,not_le.mpr hi,he] using h
  have ho (i : Fin t) (hi : j < i) : a j < M i ∧ M i ≤ a i := by
    have he : 0 < i.val-j.val := by change j.val < i.val at hi; omega
    have h := hmono he
    simp only [h₀] at h
    simpa [M,not_le.mpr hi] using And.intro h ((hbound _).trans (WCPTail.tail_growth t a j ha fail tail i hi))
  refine ⟨M,fun i hi => by simp [M,hi],ho,?_,?_⟩
  · intro i; by_cases h : i ≤ j
    · have hh := (hm i h).1; simpa [M,h] using (show 0< m i by omega)
    · exact (hp _ (lt_of_not_ge h)).pos
  · intro i k ne; wlog h : i < k generalizing i k
    · exact (this ne.symm (lt_of_le_of_ne (le_of_not_gt h) ne.symm)).symm
    by_cases hk : k ≤ j
    · have hi := h.le.trans hk; simpa [M,hi,hk] using hc i hi k hk ne
    have hjk := lt_of_not_ge hk
    have lt : M i < M k := by
      by_cases hi : i ≤ j
      · exact (show M i ≤ a j by simpa [M,hi] using (hm i hi).2).trans_lt (ho k hjk).1
      · simp only [M,if_neg hi,if_neg hk]; apply hmono
        change i.val < k.val at h; have hh := lt_of_not_ge hi; change j.val < i.val at hh; omega
    have pos : 0 < M i := by by_cases hi : i ≤ j; have := (hm i hi).1; simp [M,hi]; omega; exact (hp _ (lt_of_not_ge hi)).pos
    exact ((hp k hjk).coprime_iff_not_dvd.mpr (fun hd => (Nat.not_le_of_lt lt) (Nat.le_of_dvd pos hd))).symm
