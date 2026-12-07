import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# op1056_recursive_tail_growth

Topic: combinatorics   Node: b4f6679ac19f

Provenance: helper lemma. OP-1056, https://arxiv.org/html/2611.03956 §5.2; induction from the recursive alphabet-size condition.

Let a be a sequence of length t, and let j be an index such that every k after j satisfies the recursive alphabet bound. For each k after j, a(k) is at least one plus 2 to the power k-j-1 times the sum of the deficits of all alphabets through j.
-/

theorem op1056_recursive_tail_growth (t : ℕ) (a : Fin t → ℕ) (j : Fin t)
    (tail : ∀ k,j < k → 1+∑ i∈Finset.Iio k,(a i-1) ≤ a k) :
    ∀ k,j < k → 2^(k.val-j.val-1)*((∑ i∈Finset.Iio j,(a i-1))+(a j-1))+1 ≤ a k := by
  let S (i : Fin t) := ∑ l∈Finset.Iio i,(a l-1)
  have sum (i k : Fin t) (h : k.val=i.val+1) : S k=S i+(a i-1) := by
    have he : Finset.Iio k=insert i (Finset.Iio i) := by
      ext l; simp only [Finset.mem_Iio,Finset.mem_insert]; change (l.val < k.val) ↔ l=i ∨ l.val < i.val; rw [←Fin.val_inj]; omega
    dsimp [S]; rw [he,Finset.sum_insert (by simp),add_comm]
  have H : ∀ s (k : Fin t),k.val=j.val+1+s → 2^s*(S j+(a j-1)) ≤ S k := by
    intro s; induction s with
    | zero => intro k hk; simpa [sum j k (by omega)]
    | succ s ih =>
      intro k hk; let i : Fin t := ⟨j.val+1+s,by omega⟩
      have hi : j < i := by change j.val < j.val+1+s; omega
      have h1 := ih i rfl; have h2 : 1+S i ≤ a i := tail i hi
      rw [sum i k (by dsimp [i]; omega),pow_succ]; nlinarith [show S i ≤ a i-1 by omega]
  intro k hk
  have e : k.val=j.val+1+(k.val-j.val-1) := by change j.val < k.val at hk; omega
  have h := H _ _ e; have bound := tail k hk; dsimp only [S] at h; omega
