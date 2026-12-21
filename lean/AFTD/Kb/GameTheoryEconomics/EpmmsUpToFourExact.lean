import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsFourAgentsExactPartition
import AFTD.Kb.GameTheoryEconomics.EpmmsEquivOfTakes
import AFTD.Kb.GameTheoryEconomics.IsAlphaEpmmsGoods
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.Tcs.G

/-!
# epmms_up_to_four_exact

Topic: fair_division   Node: b5abfc7f02d5

Provenance: formalization of a published result. Source: arXiv:2612.28336, Section 3, including the three-agent argument preceding Theorem 3.1.

With one to four agents and arbitrary nonnegative additive values on a finite set of goods, some allocation satisfies exact epistemic pairwise maximin share fairness.
-/

set_option maxHeartbeats 2000000
open Finset E3130
namespace E3130
variable {m : ℕ}
lemma triple_win (u : Fin 3 → Fin m → ℝ) (x : Fin 3 → Goods m) (hx : part x)
    (A : ∀ a, likes u x 0 a) {a b} (ne : a ≠ b) (B : likes u x 1 a) (C : likes u x 2 b) :
    Sol u := by
  obtain ⟨k,hk⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset (Fin 3)).card < (univ : Finset (Fin 3)).card by simp [ne])
  simp at hk
  have inj : Function.Injective (![k,a,b] : Fin 3 → Fin 3) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> grind
  let e := Equiv.ofBijective ![k,a,b] (Finite.injective_iff_bijective.mp inj)
  apply epmms_equiv_of_takes _ _ hx e.symm
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [e.symm_apply_apply]
  fin_cases i
  · exact A _
  · exact B
  · exact C

lemma tri (u : Fin 3 → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g) : Sol u := by
  obtain ⟨x,hx,A⟩ := divider u hu 0
  obtain ⟨z,_,mn⟩ := exists_min_image univ (vslot u x 1) univ_nonempty
  by_cases cz : likes u x 2 z
  · have ne : (univ.erase z).Nonempty := card_pos.mp (by simp)
    obtain ⟨a,ha,mx⟩ := exists_max_image (univ.erase z) (vslot u x 1) ne
    refine triple_win u x hx A (mem_erase.mp ha).1 (best u hu x hx _ _ ?_) cz
    intro j
    by_cases e : j=z
    · subst j; exact mn _ (mem_univ _)
    exact mx _ (mem_erase.mpr ⟨e,mem_univ _⟩)
  obtain ⟨y,hy,fy,acc⟩ := upper u hu x hx 1 {z} (by
    intro a ha j _; rw [mem_singleton.mp ha]; exact mn _ (mem_univ _))
  obtain ⟨b,cb,_⟩ := fav u hu y hy 2
  have yz := fy z (by simp)
  have bz : b ≠ z := by
    rintro rfl;apply cz;unfold likes at cb;rw [yz] at cb;exact cb
  obtain ⟨a,ha⟩ := exists_mem_notMem_of_card_lt_card
    (show ({b,z} : Finset (Fin 3)).card < (univ : Finset (Fin 3)).card by simp [bz])
  simp at ha
  have inj : Function.Injective (![z,a,b] : Fin 3 → Fin 3) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> grind
  let e := Equiv.ofBijective ![z,a,b] (Finite.injective_iff_bijective.mp inj)
  apply epmms_equiv_of_takes _ _ hy e.symm
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [e.symm_apply_apply]
  fin_cases i
  · change likes u y 0 z; unfold likes; rw [yz]; exact A _
  · exact acc a (by simp [ha])
  · exact cb

lemma two (u : Fin 2 → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g) : Sol u := by
  obtain ⟨x,hx,A⟩ := divider u hu 0
  obtain ⟨i,hi,_⟩ := fav u hu x hx 1
  apply epmms_equiv_of_takes u x hx (Equiv.swap i 1)
  intro j
  by_cases e : j=i
  · subst j; rw [Equiv.swap_apply_left]; exact hi
  have g : Equiv.swap i (1:Fin 2) j = 0 := by
    fin_cases i <;> fin_cases j <;> first | contradiction | decide
  rw [g]
  exact A _
end E3130

theorem epmms_up_to_four_exact (n m : ℕ) (hn : 1 ≤ n) (small : n ≤ 4)
    (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g) :
    ∃ σ : Fin m → Fin n, is_alpha_epmms_goods 1 u σ := by
  interval_cases n
  · obtain ⟨x,hx,A⟩ := divider u hu 0
    apply epmms_equiv_of_takes u x hx (Equiv.refl _)
    intro j
    fin_cases j
    exact A _
  · exact E3130.two u hu
  · exact E3130.tri u hu
  · exact epmms_four_agents_exact_partition _ u hu
