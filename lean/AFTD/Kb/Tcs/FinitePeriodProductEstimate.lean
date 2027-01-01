import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteCoprimePeriodUnion
import AFTD.Kb.Tcs.FinitePeriodCountError

/-!
# finite_period_product_estimate

Topic: graphs   Node: fec2807d933b

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Counts for unbounded disjoint families in the small-prime assignment.

For a finite family of predicates with pairwise coprime positive periods dividing D > 0, let x(p) be each predicate’s frequency in [0,D). The count of indices in [0,n) satisfying at least one predicate differs by at most D from n·(1−∏ₚ(1−x(p))).
-/

theorem finite_period_product_estimate {ι : Type} (Γ : Finset ι) (m : ι → ℕ)
    (F : ι → ℕ → Prop) [∀ p, DecidablePred (F p)] (D : ℕ) (hD : 0 < D)
    (pos : ∀ p ∈ Γ, 0 < m p) (dvd : ∀ p ∈ Γ, m p ∣ D)
    (cop : ∀ p ∈ Γ, ∀ q ∈ Γ, p ≠ q → (m p).Coprime (m q))
    (per : ∀ p ∈ Γ, ∀ i j : ℕ, i ≡ j [MOD m p] → (F p i ↔ F p j)) (n : ℕ) :
    |(((Finset.range n).filter (fun i => ∃ p ∈ Γ, F p i)).card : ℝ) -
      n*(1 - ∏ p ∈ Γ, (1-(((Finset.range D).filter (F p)).card:ℝ)/D))| ≤ D := by
  classical
  let E := fun (T : Finset ι) (i : ℕ) => ∃ p ∈ T, F p i
  let M := fun (T : Finset ι) => ∏ p ∈ T, m p
  let U := fun (T : Finset ι) => (((Finset.range D).filter (E T)).card : ℝ)
  let V := fun p => (((Finset.range D).filter (F p)).card : ℝ)
  have dr : (0:ℝ) < D := by exact_mod_cast hD
  have con (T : Finset ι) (sub : T ⊆ Γ) (i j : ℕ) (eq : i ≡ j [MOD M T]) :
      E T i ↔ E T j := by
    unfold E
    exact exists_congr fun p => and_congr_right fun hp => per p (sub hp) i j
      (eq.of_dvd (Finset.dvd_prod_of_mem m hp))
  have calcT (T : Finset ι) (sub : T ⊆ Γ) :
      M T ∣ D ∧ 1-U T/D = ∏ p ∈ T, (1-V p/D) := by
    induction T using Finset.induction_on with
    | empty => simp [M,U,E]
    | @insert p T hp ih =>
      have hpg := sub (Finset.mem_insert_self p T)
      have s : T ⊆ Γ := fun q hq => sub (Finset.mem_insert_of_mem hq)
      obtain ⟨td,tprod⟩ := ih s
      have ct : (m p).Coprime (M T) := Nat.coprime_prod_right_iff.mpr
        (fun q hq => cop p hpg q (s hq) (by rintro rfl; exact hp hq))
      constructor
      · dsimp only [M]
        rw [Finset.prod_insert hp]
        exact ct.mul_dvd_of_dvd_of_dvd (dvd p hpg) td
      have union : U (insert p T)*D + V p*U T = V p*D + U T*D := by
        have eq : E (insert p T) = fun i => F p i ∨ E T i := by
          funext i
          exact propext (by simp only [E,Finset.exists_mem_insert])
        have h := finite_coprime_period_union (pos p hpg)
          (Finset.prod_pos fun q hq => pos q (s hq)) ct hD (dvd p hpg) td (F p) (E T)
          (per p hpg) (con T s)
        dsimp only [U,V]
        have fil : (Finset.range D).filter (E (insert p T)) = (Finset.range D).filter (fun i => F p i ∨ E T i) :=
          Finset.filter_congr fun i _ => iff_of_eq (congrFun eq i)
        rw [fil]
        exact_mod_cast h
      rw [Finset.prod_insert hp,← tprod]
      field_simp
      linarith only [union]
  obtain ⟨dv,prod⟩ := calcT Γ (Finset.Subset.refl Γ)
  have err := finite_period_count_error hD (E Γ)
    (fun i j eq => con Γ (Finset.Subset.refl Γ) i j (eq.of_dvd dv)) n
  change |(((Finset.range n).filter (E Γ)).card : ℝ) - n*(1-∏ p ∈ Γ, (1-V p/D))| ≤ D
  rw [← prod,sub_sub_cancel,← mul_div_assoc]
  exact err
