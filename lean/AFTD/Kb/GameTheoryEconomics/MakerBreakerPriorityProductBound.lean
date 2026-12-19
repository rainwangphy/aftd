import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# maker_breaker_priority_product_bound

Topic: combinatorial_games   Node: 40a84b74586f

Provenance: helper lemma. arXiv:2612.27130, Theorem 4.3 and Claim 4.4. A degree-sum invariant replacing the half-degree stopping-time estimate in Claim 4.4. It allows both sets of possible diagonals to be blocked.

For an edge between u and v in the free set F let d denote the Maker degrees. Assume every free edge xy satisfies b d(x)d(y) at most the sum of the two endpoint loads, where the load at x sums d(w) over w with xw outside F. If b is positive and four times the degree sum is at most b squared, then 2d(u)d(v) is at most b.
-/

namespace CliqueBreaker
open Finset
variable {n : ℕ}
abbrev Edges (n : ℕ) := Finset (Sym2 (Fin n))
def near (M : Edges n) (x : Fin n) := univ.filter fun w => s(x,w) ∈ M
def deg (M : Edges n) (x : Fin n) := (near M x).card
def load (M F : Edges n) (x : Fin n) :=
  ∑ w ∈ univ.filter (fun w => s(x,w) ∉ F), deg M w
def ctrl (b : ℕ) (M F : Edges n) : Prop :=
  ∀ x y : Fin n, s(x,y) ∈ F → b * deg M x * deg M y ≤ load M F x + load M F y

@[simp] lemma mem_near (M : Edges n) (x y : Fin n) : y ∈ near M x ↔ s(x,y) ∈ M := by
  simp [near]

lemma mono {M M' : Edges n} (h : M ⊆ M') (x : Fin n) : deg M x ≤ deg M' x := by
  apply card_le_card
  intro y hy
  exact (mem_near ..).mpr (h ((mem_near ..).mp hy))

lemma inc (M : Edges n) (u v x : Fin n) :
    deg (insert s(u,v) M) x ≤ deg M x + if x=u ∨ x=v then 1 else 0 := by
  unfold deg
  by_cases hu : x = u
  · subst x
    have e : near (insert s(u,v) M) u = insert v (near M u) := by
      ext y; simp [Sym2.eq_iff] <;> grind
    rw [e,if_pos (Or.inl rfl)]
    exact card_insert_le _ _
  by_cases hv : x = v
  · subst x
    have e : near (insert s(u,v) M) v = insert u (near M v) := by
      rw [@Sym2.eq_swap _ u v]
      ext y; simp [Sym2.eq_iff] <;> grind
    rw [e,if_pos (Or.inr rfl)]
    exact card_insert_le _ _
  have e : near (insert s(u,v) M) x = near M x := by
    ext y; simp [Sym2.eq_iff,hu,hv]
  rw [e]; omega

lemma growth (M : Edges n) (u v : Fin n) :
    ∑ w, deg (insert s(u,v) M) w ≤ (∑ w, deg M w) + 2 := by
  have h (x : Fin n) : deg (insert s(u,v) M) x ≤
      deg M x + ((if x=u then 1 else 0) + (if x=v then 1 else 0)) := by
    have h := inc M u v x
    split_ifs at * <;> omega
  simpa only [sum_add_distrib,sum_ite_eq',mem_univ,if_true] using
    sum_le_sum (s:=univ) (fun x _ => h x)
end CliqueBreaker

open CliqueBreaker Finset in
theorem maker_breaker_priority_product_bound {n : ℕ} {b : ℕ} {M F : Edges n} (hb : 0 < b) (hc : ctrl b M F)
    (hs : 4 * (∑ w, deg M w) ≤ b^2) {u v : Fin n} (he : s(u,v) ∈ F) :
    2 * deg M u * deg M v ≤ b := by
  have h (x : Fin n) : load M F x ≤ ∑ w, deg M w :=
    sum_le_sum_of_subset (subset_univ _)
  apply Nat.le_of_mul_le_mul_left _ hb
  nlinarith only [h u, h v, hs, hc u v he]
