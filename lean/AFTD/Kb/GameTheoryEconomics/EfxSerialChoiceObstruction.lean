import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_serial_choice_obstruction

Topic: fair_division   Node: 21fe246c0b45

Provenance: original. Related work: OP-7, IN-3824. Tests the ordered priority strengthening of EFX, compared with EF1 priority guarantees in https://www.sciencedirect.com/science/article/pii/S0890540126000052. Reorder the rows of 99054 and 99053 by priority. The last two matrices are from 99058 and 99067.

For the explicit matrices a,b,c,d in EfxChoiceOrder, the Obstruction predicate holds respectively with owner lists [2,0,2,1], [1,2,2,1,0], [0,1,2,2], [2,2,1,0]. Specifically the entries of each matrix are positive, the indicated assignment is EFX and gives agent 0 a favorite slot, and every assignment with those two properties equals the indicated one. Agent 1 values the bundle of 0 at most as much as her own, and hers strictly less than the bundle of 2. In addition, for d viewed as real additive item values, no assignment ρ is EFX and satisfies S d ρ i j ≤ S d ρ i i for all i<j, where S counts the i-value of j's bundle. Thus sequential choice in a prescribed order can fail.
-/

set_option maxHeartbeats 900000
set_option maxRecDepth 1600
namespace EfxChoiceOrder
open Finset
abbrev A := Fin 3
variable {m : ℕ}
abbrev W (m : ℕ) := A → Fin m → ℕ
def a : W 4 := ![![33,66,20,56],![65,82,52,88],![81,82,68,24]]
def b : W 5 := ![![1,2,68,40,80],![1,130,36,136,16],![1,34,4,8,48]]
def c : W 4 := ![![257,242,52,40],![17,274,260,40],![337,242,308,280]]
def d : W 4 := ![![1,2,3,4],![2,2,3,1],![2,1,1,3]]
abbrev V (u : W m) (i : A) (B : Finset (Fin m)) := ∑ x ∈ B, u i x
abbrev S (u : W m) (σ : Fin m → A) (i j : A) := V u i (bundle_of σ j)
def Fits (u : W m) (σ : Fin m → A) : Prop :=
  (∀ j, S u σ 0 j ≤ S u σ 0 0) ∧
  ∀ i j, i ≠ j → ∀ x ∈ bundle_of σ j, V u i ((bundle_of σ j).erase x) ≤ S u σ i i
instance (u : W m) (σ : Fin m → A) : Decidable (Fits u σ) := by unfold Fits; infer_instance
def Obstruction (u : W m) (σ : Fin m → A) : Prop :=
  (∀ i x, 0 < u i x) ∧ Fits u σ ∧
  S u σ 1 0 ≤ S u σ 1 1 ∧ S u σ 1 1 < S u σ 1 2 ∧
  ∀ ρ, Fits u ρ → ρ = σ
lemma four {u : W 4} {σ : Fin 4 → A} (p : ∀ i x, 0 < u i x)
    (h : Fits u σ) (r : S u σ 1 0 ≤ S u σ 1 1) (t : S u σ 1 1 < S u σ 1 2)
    (u4 : ∀ i j k l : A, Fits u ![i,j,k,l] →
      i = σ 0 ∧ j = σ 1 ∧ k = σ 2 ∧ l = σ 3) : Obstruction u σ := by
  refine ⟨p,h,r,t,?_⟩
  intro ρ ok
  have E : ![ρ 0,ρ 1,ρ 2,ρ 3] = ρ := by funext x; fin_cases x <;> rfl
  obtain ⟨a0,a1,a2,a3⟩ := u4 (ρ 0) (ρ 1) (ρ 2) (ρ 3) (by rw [E]; exact ok)
  funext x; fin_cases x <;> assumption

lemma five : Obstruction b ![1,2,2,1,0] := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro ρ ok
  have general : ∀ i j k l v : A, Fits b ![i,j,k,l,v] →
      i = 1 ∧ j = 2 ∧ k = 2 ∧ l = 1 ∧ v = 0 := by decide +kernel
  have E : ![ρ 0,ρ 1,ρ 2,ρ 3,ρ 4] = ρ := by funext x; fin_cases x <;> rfl
  obtain ⟨a0,a1,a2,a3,a4⟩ := general (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (by rw [E]; exact ok)
  funext x; fin_cases x <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4

lemma cast {u : W m} {σ : Fin m → A} (H : Obstruction u σ) :
    ¬ ∃ ρ : Fin m → A, is_efx_goods (fun i x => (u i x : ℝ)) ρ ∧
      ∀ i j, i < j → S u ρ i j ≤ S u ρ i i := by
  rintro ⟨ρ,pass,ord⟩
  have good : Fits u ρ := by
    refine ⟨?_,?_⟩
    · intro j
      rcases eq_or_ne j 0 with rfl|ne
      · exact le_rfl
      exact ord 0 j (lt_of_le_of_ne (Fin.zero_le _) ne.symm)
    · intro i j ne x hx
      have key := pass i j ne x hx
      unfold additive_valuation at key
      unfold S V
      apply (Nat.cast_le (α := ℝ)).mp
      simpa only [Nat.cast_sum] using key
  have w := ord 1 2 (by decide)
  rw [H.2.2.2.2 ρ good] at w
  exact H.2.2.2.1.not_ge w
end EfxChoiceOrder
open EfxChoiceOrder in

theorem efx_serial_choice_obstruction :
    Obstruction a ![2,0,2,1] ∧ Obstruction b ![1,2,2,1,0] ∧
    Obstruction c ![0,1,2,2] ∧ Obstruction d ![2,2,1,0] ∧
    ¬ ∃ ρ : Fin 4 → A, is_efx_goods (fun i x => (d i x : ℝ)) ρ ∧
      ∀ i j, i < j → S d ρ i j ≤ S d ρ i i := by
  have w : Obstruction d ![2,2,1,0] := by apply four <;> decide +kernel
  exact ⟨by apply four <;> decide +kernel, five, by apply four <;> decide +kernel, w, EfxChoiceOrder.cast w⟩
