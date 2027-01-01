import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxSecretiveThreeExtra
import AFTD.Kb.GameTheoryEconomics.EfxSecretiveTwoExtra

/-!
# efx_favorite_coverage_obstruction

Topic: fair_division   Node: 2e6e02bde2c2

Provenance: original. Related work: OP-7, IN-3824. Experiments 99100, 99139 and 99142. Compare the additive priority menu in efx_secretive_three_extra. Distinguishes a favorite from a best vacancy even when EFX is attainable.

In EfxCoveredChoice on the two positive helper rows of EfxSecret.rows, cov is zero on the empty set, monotone and submodular (cov(A∪B)+cov(A∩B) ≤ cov(A)+cov(B) for all A,B). The plan first satisfies fair cov and has cov-value 6 at slot 0. The plan second satisfies fair total and has total-value 15 at slot 0. The plan first is legal, has slot 0 as a favorite under total and gives it total-value 14. For every legal plan σ, slot 0 has cov-value at most 6 and is not a favorite under cov. Under total it has value at most 15 and if that value is 15 then its bundle is {2,3,4} and some slot has total-value at least 18. Here legal means both helpers seated in order at slots 1 and 2 pass EFX against every slot. Fair requires in addition that row 0 passes EFX. A favorite weakly maximizes value among all three slots. The total function uses item values (9,9,5,5,5,9).
-/

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
namespace EfxCoveredChoice
open EfxSecret Finset
abbrev Set6 := Finset Gd
def hit (T A : Set6) : ℕ := if (A ∩ T).Nonempty then 1 else 0

lemma grows (T : Set6) : Monotone (hit T) := by
  intro A B h
  have up : (A ∩ T).Nonempty → (B ∩ T).Nonempty :=
    fun e => e.mono (inter_subset_inter h (Subset.refl T))
  unfold hit
  split_ifs <;> first | omega | tauto

lemma submod (T A B : Set6) :
    hit T (A ∪ B) + hit T (A ∩ B) ≤ hit T A + hit T B := by
  have p := grows T (show A ∩ B ⊆ A from inter_subset_left)
  have q := grows T (show A ∩ B ⊆ B from inter_subset_right)
  have h : ((A ∪ B) ∩ T).Nonempty → (A ∩ T).Nonempty ∨ (B ∩ T).Nonempty := by
    rintro ⟨g,hg⟩
    obtain ⟨ab,t⟩ := mem_inter.mp hg
    rcases mem_union.mp ab with a|b
    · exact Or.inl ⟨g,mem_inter.mpr ⟨a,t⟩⟩
    exact Or.inr ⟨g,mem_inter.mpr ⟨b,t⟩⟩
  unfold hit at *
  split_ifs at * <;> first | omega | tauto

def cov (A : Set6) : ℕ :=
  2 * hit {0,4} A + 2 * hit {0,5} A + 2 * hit {1,2,3,5} A + hit {5} A

lemma covMono : Monotone cov := by
  intro A B s
  unfold cov
  have a := grows {0,4} s
  have b := grows {0,5} s
  have c := grows {1,2,3,5} s
  have d := grows {5} s
  omega

lemma covSub (A B : Set6) :
    cov (A ∪ B) + cov (A ∩ B) ≤ cov A + cov B := by
  unfold cov
  have a := submod {0,4} A B
  have b := submod {0,5} A B
  have c := submod {1,2,3,5} A B
  have d := submod {5} A B
  omega

def total (A : Set6) : ℕ := ∑ x ∈ A, (![9,9,5,5,5,9] : Gd → ℕ) x
def legal (σ : Plan) := seats rows σ 0 1 ∧ seats rows σ 1 2
instance (σ : Plan) : Decidable (legal σ) := by unfold legal; infer_instance
def top (f : Set6 → ℕ) (σ : Plan) := ∀ j : Pos, f (bag σ j) ≤ f (bag σ 0)
instance (f : Set6 → ℕ) (σ : Plan) : Decidable (top f σ) := by unfold top; infer_instance
def fair (f : Set6 → ℕ) (σ : Plan) :=
  legal σ ∧ ∀ j : Pos, ∀ x ∈ bag σ j, f ((bag σ j).erase x) ≤ f (bag σ 0)
instance (f : Set6 → ℕ) (σ : Plan) : Decidable (fair f σ) := by unfold fair; infer_instance
def first : Plan := ![0,1,0,1,2,2]
def second : Plan := ![1,1,0,0,0,2]
def bound (σ : Plan) := legal σ →
  (cov (bag σ 0) ≤ 6 ∧ ¬top cov σ) ∧ total (bag σ 0) ≤ 15 ∧
  (total (bag σ 0) = 15 → bag σ 0 = {2,3,4} ∧ ∃ j : Pos, 18 ≤ total (bag σ j))
instance (σ : Plan) : Decidable (bound σ) := by unfold bound; infer_instance
lemma ban (σ : Plan) : bound σ := by
  have all : ∀ a b c d e f : Pos, bound ![a,b,c,d,e,f] := by decide +kernel
  have h : ![σ 0,σ 1,σ 2,σ 3,σ 4,σ 5] = σ := by funext x; fin_cases x <;> rfl
  simpa only [h] using all (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5)
end EfxCoveredChoice

open EfxSecret EfxCoveredChoice in

theorem efx_favorite_coverage_obstruction :
    cov ∅ = 0 ∧ Monotone cov ∧
    (∀ A B, cov (A ∪ B) + cov (A ∩ B) ≤ cov A + cov B) ∧
    (fair cov first ∧ cov (bag first 0) = 6) ∧
    (fair total second ∧ total (bag second 0) = 15) ∧
    (legal first ∧ top total first ∧ total (bag first 0) = 14) ∧
    ∀ σ : Plan, legal σ →
      (cov (bag σ 0) ≤ 6 ∧ ¬ top cov σ) ∧ total (bag σ 0) ≤ 15 ∧
      (total (bag σ 0) = 15 → bag σ 0 = {2,3,4} ∧ ∃ j : Pos, 18 ≤ total (bag σ j)) := by
  exact ⟨by decide +kernel,covMono,covSub,by decide +kernel,by decide +kernel,
    by decide +kernel,ban⟩
