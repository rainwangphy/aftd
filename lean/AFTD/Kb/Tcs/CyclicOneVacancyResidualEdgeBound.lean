import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cyclic_one_vacancy_residual_edge_bound

Topic: graphs   Node: f61beabab1f6

Provenance: helper lemma. Structural step for the bounded-capacity odd-cycle diameter conjecture, arXiv:2611.06275, Conjecture 4.5 (OP-1169).

An integer function around a finite cycle whose increments are nonpositive except for a possible increase of one at one site is everywhere nonnegative whenever its sum is nonnegative.
-/

open SimpleGraph Finset Fin.CommRing

theorem cyclic_one_vacancy_residual_edge_bound {n : ℕ} [NeZero n]
    (g : Fin n→ℤ) (h : Fin n) (inc : ∀ v,g (v+1) ≤ g v+if v=h then 1 else 0)
    (total : 0 ≤ ∑ v,g v) : ∀ v,0 ≤ g v := by
  classical
  intro u
  by_contra! hu
  let f (i : ℕ) := u+(i:Fin n)
  let b (v : Fin n) : ℤ := if v=h then 1 else 0
  have path (d : ℕ) : g (f d) ≤ g u+∑ j ∈ range d,b (f j) := by
    induction d with
    | zero => simp [f]
    | succ d ih =>
      rw [sum_range_succ]
      have bound := inc (f d)
      change g (f d+1) ≤ g (f d)+b (f d) at bound
      have eq : f (d+1)=f d+1 := by simp [f,Nat.cast_succ,add_assoc]
      rw [eq]; omega
  have neg (w : Fin n) : g w ≤ 0 := by
    let d := (w-u).val
    have hd : d < n := (w-u).isLt
    have fw : f d=w := by simp [f,d]
    have inj : Set.InjOn f (↑(range d) : Set ℕ) := by
      intro i hi j hj eq
      have iv : i < n := (mem_range.mp hi).trans hd
      have jv : j < n := (mem_range.mp hj).trans hd
      have hc : (i:Fin n)=(j:Fin n) := add_left_cancel eq
      have hh := congrArg Fin.val hc
      simpa only [Fin.val_natCast,Nat.mod_eq_of_lt iv,Nat.mod_eq_of_lt jv] using hh
    have part : (∑ j ∈ range d,b (f j)) ≤ ∑ v,b v := by
      rw [←sum_image inj]
      exact sum_le_univ_sum_of_nonneg (fun v => by dsimp [b]; split <;> omega)
    have all : ∑ v,b v=1 := by simp [b]
    have t := path d
    rw [fw] at t
    omega
  have e : (∑ v ∈ (univ : Finset (Fin n)).erase u,g v) ≤ 0 := sum_nonpos (fun i _ => neg i)
  rw [←sum_erase_add _ g (mem_univ u)] at total
  omega
