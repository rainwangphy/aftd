import AFTD.Prelude

/-!
# long_unit_multiplicity_forces_cyclic_index_one

Topic: elementary_number_theory   Node: 3448b12627a1

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 and Conjecture 1

In a cyclic group of order D, a minimal zero sum with c positive unit copies, c<D and 2c≥D, has total ordinary least-positive representatives D in the coordinate where those copies are one.
-/

theorem long_unit_multiplicity_forces_cyclic_index_one
    (D c : ℕ) (hD : 0<D) (hc : 0<c) (hcD : c<D) (hhalf : D≤2*c)
    (T : Multiset ℕ) (hreps : ∀ t∈T,0<t ∧ t≤D)
    (hz : (c+T.sum)%D=0)
    (hmin : ∀ U≤T, ∀ k≤c, (k+U.sum)%D=0 → (k=0 ∧ U=0) ∨ (k=c ∧ U=T)) :
    c+T.sum=D := by
  classical
  have residues (U : Multiset ℕ) (hU : U≤T) (hne : U≠0) :
      0<U.sum%D ∧ U.sum%D≤D-c := by
    let r := U.sum%D
    have hr : r<D := Nat.mod_lt _ hD
    have pos : 0<r := by
      by_contra! h
      have z : (0+U.sum)%D=0 := by simpa [r] using (show r=0 by omega)
      rcases hmin U hU 0 (Nat.zero_le _) z with empty|full
      · exact hne empty.2
      · omega
    refine ⟨pos,?_⟩
    change r≤D-c
    by_contra! bad
    let k := D-r
    have kc : k<c := by dsimp [k]; omega
    have eq : (k+U.sum)%D=0 := by
      rw [Nat.add_mod,Nat.mod_eq_of_lt (show k<D by omega)]
      change (D-r+r)%D=0
      rw [Nat.sub_add_cancel hr.le,Nat.mod_self]
    rcases hmin U hU k kc.le eq with empty|full
    · exact hne empty.2
    · omega
  have small (U : Multiset ℕ) (hU : U≤T) : U.sum≤D-c := by
    induction U using Multiset.induction_on with
    | empty => simp
    | @cons t U ih =>
      have rest := ih ((Multiset.le_cons_self ..).trans hU)
      have single : ({t}:Multiset ℕ)≤T :=
        Multiset.singleton_le.mpr (Multiset.mem_of_le hU (Multiset.mem_cons_self ..))
      obtain ⟨p1,p2⟩ := residues {t} single (by simp)
      simp only [Multiset.sum_singleton] at p1 p2
      have upper := (hreps t (Multiset.singleton_le.mp single)).2
      have lt : t<D := by
        by_contra! no
        have eq : t=D := by omega
        simp [eq] at p1
      rw [Nat.mod_eq_of_lt lt] at p2
      obtain ⟨z1,z2⟩ := residues (t ::ₘ U) hU (by simp)
      rw [Multiset.sum_cons] at z1 z2 ⊢
      have lt' : t+U.sum<D := by
        by_contra! no
        have eq : t+U.sum=D := by omega
        simp [eq] at z1
      simpa [Nat.mod_eq_of_lt lt'] using z2
  have bound := small T le_rfl
  by_contra he
  have lt : c+T.sum<D := by omega
  rw [Nat.mod_eq_of_lt lt] at hz
  omega
