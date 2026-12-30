import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# kneser_overlap_walk_span

Topic: combinatorics   Node: 0cf01fdf6268

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Walk reduction for the case of one completely covered point. Tested the class bound in experiment 94490.

Consider a walk x with unit steps from zero through N ending at −c, beginning with p down steps, and 2k≤N≤2k+c. There is a unique pair l≤r≤k such that 2l and 2r are zeros enclosing every positive time of nonnegative height through N. Require l=0 if p=0 and either r=0 or p≤2l.
-/

theorem kneser_overlap_walk_span {N k p c : ℕ} (hn : 2*k ≤ N) (last : N ≤ 2*k+c)
    (x : ℕ → ℤ) (x0 : x 0 = 0) (xN : x N = -(c : ℤ))
    (step : ∀ t < N, x (t+1) = x t+1 ∨ x (t+1) = x t-1)
    (first : ∀ t ≤ p, x t = -(t : ℤ)) :
    ∃! u : ℕ × ℕ, u.1 ≤ u.2 ∧ u.2 ≤ k ∧ x (2*u.1) = 0 ∧ x (2*u.2) = 0 ∧
      (p = 0 → u.1 = 0) ∧ (u.2 = 0 ∨ p ≤ 2*u.1) ∧
      ∀ t ≤ N, 0 < t → 0 ≤ x t → 2*u.1 ≤ t ∧ t ≤ 2*u.2 := by
  classical
  let P (u : ℕ × ℕ) := u.1 ≤ u.2 ∧ u.2 ≤ k ∧ x (2*u.1) = 0 ∧ x (2*u.2) = 0 ∧
    (p = 0 → u.1 = 0) ∧ (u.2 = 0 ∨ p ≤ 2*u.1) ∧
    ∀ t ≤ N, 0 < t → 0 ≤ x t → 2*u.1 ≤ t ∧ t ≤ 2*u.2
  have upper (u v : ℕ × ℕ) (hu : P u) (hv : P v) : u.2 ≤ v.2 := by
    by_cases h : u.2 = 0
    · omega
    have b := hu.2.1
    have := hv.2.2.2.2.2.2 (2*u.2) (by omega) (by omega) hu.2.2.2.1.ge
    omega
  have lower (u v : ℕ × ℕ) (hu : P u) (hv : P v) : u.1 ≤ v.1 := by
    have a := upper u v hu hv
    by_cases z : v.1 = 0
    · have b := hv.2.2.2.2.2.1
      have d := hu.2.2.2.2.1
      have e := hu.1
      omega
    have b := hv.2.1
    have d := hv.1
    have := hu.2.2.2.2.2.2 (2*v.1) (by omega) (by omega) hv.2.2.1.ge
    omega
  suffices ex : ∃ u, P u by
    obtain ⟨u,hu⟩ := ex
    exact ⟨u,hu,fun v hv => Prod.ext
      (le_antisymm (lower v u hv hu) (lower u v hu hv))
      (le_antisymm (upper v u hv hu) (upper u v hu hv))⟩
  let Z := (Finset.range (N+1)).filter fun t => 0 < t ∧ 0 ≤ x t
  have mem (t) : t ∈ Z ↔ t ≤ N ∧ 0 < t ∧ 0 ≤ x t := by simp [Z]
  rcases Z.eq_empty_or_nonempty with h|ne
  · refine ⟨(0,0),le_rfl,Nat.zero_le _,x0,x0,fun _ => rfl,Or.inl rfl,?_⟩
    intro t ht hp hx
    have e := (mem t).mpr ⟨ht,hp,hx⟩
    simp [h] at e
  let a := Z.min' ne
  let b := Z.max' ne
  have az : a ∈ Z := Z.min'_mem ne
  have bz : b ∈ Z := Z.max'_mem ne
  obtain ⟨ah,ap,an⟩ := (mem a).mp az
  obtain ⟨bh,bp,bn⟩ := (mem b).mp bz
  have ab : a ≤ b := Z.le_max' a az
  have b0 : x b = 0 := by
    by_contra h
    have lt : b < N := by
      by_contra! l
      rw [show b=N by omega] at bn h
      omega
    have d := step b lt
    have z := Z.le_max' (b+1) ((mem _).mpr ⟨lt,by omega,by omega⟩)
    exact (Nat.not_succ_le_self b) z
  have parity (t) (ht : t ≤ N) : x t % 2 = (t : ℤ) % 2 := by
    induction t with
    | zero => simp [x0]
    | succ t ih =>
      have := ih (by omega)
      have := step t ht
      omega
  have ub : b ≤ 2*k := by
    have lower (t) (lo : b ≤ t) (hi : t ≤ N) : (b : ℤ) ≤ x t + t := by
      induction t,lo using Nat.le_induction with
      | base => omega
      | succ i h ih =>
        have := ih (by omega)
        have := step i hi
        omega
    have := lower N bh le_rfl
    omega
  have even := parity b bh
  have eb : 2*(b/2) = b := by omega
  by_cases hp : p = 0
  · refine ⟨(0,b/2),Nat.zero_le _,by simpa using (show b/2 ≤ k by omega),x0,?_,
      fun _ => rfl,Or.inr (by simp [hp]),?_⟩
    · simpa only [eb] using (show x (2*(b/2)) = 0 by rw [eb,b0])
    intro t ht tp tx
    have u : t ≤ b := Z.le_max' t ((mem _).mpr ⟨ht,tp,tx⟩)
    exact ⟨Nat.zero_le _,by change t ≤ 2*(b/2); omega⟩
  have pa : p < a := by
    by_contra! ha
    have := first a ha
    omega
  have a0 : x a = 0 := by
    by_contra h
    have st := step (a-1) (by omega)
    rw [show a-1+1=a by omega] at st
    have u : a ≤ a-1 := Z.min'_le _ ((mem (a-1)).mpr ⟨by omega,by omega,by omega⟩)
    omega
  have even' := parity a ah
  have ea : 2*(a/2)=a := by omega
  refine ⟨(a/2,b/2),?_,?_,?_,?_,fun h => (hp h).elim,Or.inr ?_,?_⟩
  · change a/2 ≤ b/2; omega
  · change b/2 ≤ k; omega
  · change x (2*(a/2)) = 0; rw [ea,a0]
  · change x (2*(b/2)) = 0; rw [eb,b0]
  · change p ≤ 2*(a/2); omega
  intro t ht pt xt
  have tm := (mem _).mpr ⟨ht,pt,xt⟩
  have lt : a ≤ t := Z.min'_le t tm
  have ut : t ≤ b := Z.le_max' t tm
  change 2*(a/2) ≤ t ∧ t ≤ 2*(b/2)
  omega
