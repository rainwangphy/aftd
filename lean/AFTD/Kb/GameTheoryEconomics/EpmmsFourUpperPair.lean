import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsEquivOfTakes
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue

/-!
# epmms_four_upper_pair

Topic: fair_division   Node: fd234f7a42b0

Provenance: helper lemma. Helper for arXiv:2612.28336, Theorem 3.1, Steps 1 and 2.

For four agents in a hypothetical counterexample, assign two lower slots for a divider to two other agents who accept them. If the remaining agent rejects the second slot, she must accept the first and value it strictly more than the second.
-/

set_option maxHeartbeats 2000000
open E3130 Finset
namespace E3130
abbrev J4 := Fin 4
def quad (a b c d : J4) := a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
lemma four_inj {a b c d} (e : quad a b c d) : Function.Injective (![a,b,c,d] : J4 → J4) := by
  rcases e with ⟨ab,ac,ad,bc,bd,cd⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> grind
noncomputable def fourPerm {a b c d} (e : quad a b c d) : J4 ≃ J4 :=
  Equiv.ofBijective ![a,b,c,d] (Finite.injective_iff_bijective.mp (four_inj e))
lemma cover4 {a b c d} (e : quad a b c d) (i) : i=a ∨ i=b ∨ i=c ∨ i=d := by
  obtain ⟨j,hj⟩ := (fourPerm e).surjective i
  rw [← hj]
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
lemma complete4 {x y : J4} (h : x ≠ y) : ∃ z w, quad x y z w := by
  fin_cases x <;> fin_cases y <;> first | exact (h rfl).elim | (unfold quad; decide)
variable {m : ℕ} {u : J4 → Fin m → ℝ} {x : J4 → Goods m}
lemma win4 (hx : part x) {a b c d l k h j} (e : quad a b c d) (p : quad l k h j)
    (A : likes u x a l) (B : likes u x b k) (C : likes u x c h) (D : likes u x d j) : Sol u := by
  apply epmms_equiv_of_takes u x hx ((fourPerm p).symm.trans (fourPerm e))
  intro i
  obtain ⟨r,rfl⟩ := (fourPerm p).surjective i
  rw [Equiv.trans_apply,Equiv.symm_apply_apply]
  fin_cases r
  · exact A
  · exact B
  · exact C
  · exact D
def arranged (u : J4 → Fin m → ℝ) (x : J4 → Goods m) (a b c d z : J4) :=
  part x ∧ quad a b c d ∧ likes u x a z ∧ (∀ w, w ≠ z → likes u x b w) ∧
  ¬ likes u x c z ∧ ¬ likes u x d z

lemma last {i : J4} (u : J4 → Fin m → ℝ) (x : J4 → Goods m) :
    ∃ z, ∀ w, vslot u x i z ≤ vslot u x i w := by
  obtain ⟨z,_,p⟩ := exists_min_image univ (vslot u x i) ⟨i,mem_univ _⟩
  exact ⟨z,fun _ => p _ (mem_univ _)⟩
end E3130

theorem epmms_four_upper_pair {m : ℕ} {u : J4 → Fin m → ℝ} (hu : ∀ i g, 0 ≤ u i g)
    (bad : ¬ Sol u) {x : J4 → Goods m} (hx : part x)
    {a b c d z w h k} (e : quad a b c d) (p : quad z w h k)
    (A : likes u x a z) (B : likes u x b w) (D : ¬ likes u x d w)
    (low : ∀ f ∈ ({z,w} : Finset J4), ∀ t, t ∉ ({z,w} : Finset J4) →
       vslot u x c f ≤ vslot u x c t) :
    likes u x d z ∧ vslot u x d w < vslot u x d z := by
  obtain ⟨y,hy,fix,acc⟩ := upper u hu x hx c {z,w} low
  have ez := fix z (by simp)
  have ew := fix w (by simp)
  have az : likes u y a z := by unfold likes;rw [ez];exact A
  have bw : likes u y b w := by unfold likes;rw [ew];exact B
  have dw : ¬ likes u y d w := by unfold likes;rw [ew];exact D
  obtain ⟨t,dt,gt⟩ := fav u hu y hy d
  rcases cover4 p t with et|et|et|et <;> subst t
  · have l : vslot u y d w < vslot u y d z := by
      by_contra! hn
      exact dw (best u hu y hy _ _ (fun j => (gt j).trans hn))
    unfold likes at dt ⊢
    unfold vslot at l ⊢
    rw [ez] at dt l
    rw [ew] at l
    exact ⟨dt,l⟩
  · exact (dw dt).elim
  · exact (bad (win4 hy e (show quad z w k h by grind [quad]) az bw
      (acc k (by simp;grind [quad])) dt)).elim
  · exact (bad (win4 hy e p az bw (acc h (by simp;grind [quad])) dt)).elim
