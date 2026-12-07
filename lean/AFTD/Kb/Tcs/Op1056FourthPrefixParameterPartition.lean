import AFTD.Prelude

/-!
# op1056_fourth_prefix_parameter_partition

Topic: combinatorics   Node: 03e4274fe0ff

Provenance: helper lemma. OP-1056, https://arxiv.org/html/2611.03956 §5.2.

For ordered positive deficits and a failed fourth bound, either a modulus coprime to six fits the given budgets, the sparse-prefix bound holds, or the parameters lie in the displayed finite list.
-/

set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

theorem op1056_fourth_prefix_parameter_partition (A B C d : ℕ) (hA : 1 ≤ A) (hAB : A ≤ B)
    (hBC : B ≤ C) (hCd : C < d) (hU : d ≤ A+B+C) :
    (∃ m : ℕ,C < m ∧ Nat.Coprime 6 m ∧ (m ≤ d ∨ 2*m ≤ A+B+C+d)) ∨
      3*A+2*B < d ∨ (A,B,C,d) ∈ ([(1,1,1,2),(1,1,1,3),(1,1,2,3),(1,1,2,4),(1,1,3,4),(1,2,2,3),(1,2,2,4),(1,3,7,8),(1,3,7,9),(1,3,8,9),(1,4,7,8),(1,4,7,9),(1,5,7,8),(2,2,2,3),(2,2,7,8),(2,2,7,9),(2,2,7,10),(2,2,8,9),(2,3,7,8),(2,3,7,9),(2,4,7,8),(2,4,13,14),(3,3,7,8),(3,3,13,14)] : List (ℕ × ℕ × ℕ × ℕ)) := by
  let T := C/6
  let h := C%6
  have hn : C=h+6*T := (Nat.mod_add_div C 6).symm
  have hr : h<6 := Nat.mod_lt _ (by decide)
  have choose : ∃ m,C< m ∧ m≤C+4 ∧ Nat.Coprime 6 m := by
    interval_cases h
    · refine ⟨1+6*T,by omega,by omega,?_⟩; rw [Nat.coprime_add_mul_left_right]; decide
    · refine ⟨5+6*T,by omega,by omega,?_⟩; rw [Nat.coprime_add_mul_left_right]; decide
    · refine ⟨5+6*T,by omega,by omega,?_⟩; rw [Nat.coprime_add_mul_left_right]; decide
    · refine ⟨5+6*T,by omega,by omega,?_⟩; rw [Nat.coprime_add_mul_left_right]; decide
    · refine ⟨5+6*T,by omega,by omega,?_⟩; rw [Nat.coprime_add_mul_left_right]; decide
    · refine ⟨7+6*T,by omega,by omega,?_⟩; rw [Nat.coprime_add_mul_left_right]; decide
  obtain ⟨m,lower,upper,cop⟩ := choose
  by_cases fits : ∃ v : ℕ,C < v ∧ Nat.Coprime 6 v ∧ (v ≤ d ∨ 2*v ≤ A+B+C+d)
  · exact Or.inl fits
  right
  by_cases sparse : 3*A+2*B < d
  · exact Or.inl sparse
  right
  have tight (v : ℕ) (hv : C < v) (hc : Nat.Coprime 6 v) : d < v ∧ A+B+C+d < 2*v := by
    constructor
    · by_contra! le; exact fits ⟨v,hv,hc,Or.inl le⟩
    · by_contra! le; exact fits ⟨v,hv,hc,Or.inr le⟩
  obtain ⟨_,hm⟩ := tight m lower cop
  have AB : A+B ≤ 6 := by omega
  have ccap : C ≤ 17 := by omega
  have v5 : C<5 → d<5 ∧ A+B+C+d<10 := fun h => tight 5 h (by decide)
  have v7 : C<7 → d<7 ∧ A+B+C+d<14 := fun h => tight 7 h (by decide)
  have v11 : C<11 → d<11 ∧ A+B+C+d<22 := fun h => tight 11 h (by decide)
  have v13 : C<13 → d<13 ∧ A+B+C+d<26 := fun h => tight 13 h (by decide)
  have v17 : C<17 → d<17 ∧ A+B+C+d<34 := fun h => tight 17 h (by decide)
  have v19 : C<19 → d<19 ∧ A+B+C+d<38 := fun h => tight 19 h (by decide)
  interval_cases C <;> simp only [List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] <;> norm_num at * <;> omega
