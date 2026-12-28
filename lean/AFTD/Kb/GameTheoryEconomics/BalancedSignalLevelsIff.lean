import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneBinary

/-!
# balanced_signal_levels_iff

Topic: fair_division   Node: f2c7b93b2af0

Provenance: helper lemma. IN-3145, OP-3985. Balanced Fair Division, arXiv:2612.29275 Theorems 2–3, §7. Compare Fair Division with a Secretive Agent, arXiv:1811.10859 §5.1. For balanced_ef_one_one_arbitrary_valuations_exists.

Fix the valuations of all but one observer s. Begin with all outcomes obtainable in principle, meaning every subset. At each step keep own outcomes obtainable after at most one deletion at a balanced allocation satisfying all known observers where every other bundle admits a deletion into the previous layer. The kth layer is nonempty exactly if every valuation of s into the ordered set Fin k is accommodated. Each rival may be trimmed independently.
-/

set_option maxHeartbeats 1200000
open Finset BDel
namespace Sig3145
variable {n m : ℕ}
abbrev Out (m : ℕ) := Finset (Fin m)
def ready (s : Fin n) (v : Fin n → Out m → ℝ) (σ : Fin m → Fin n) : Prop :=
  balanced σ ∧ ∀ i, i ≠ s → ∀ j, ∃ X ⊆ bundle_of σ i, ∃ Y ⊆ bundle_of σ j,
    X.card ≤ 1 ∧ Y.card ≤ 1 ∧ v i (bundle_of σ j \ Y) ≤ v i (bundle_of σ i \ X)
def step (s : Fin n) (v : Fin n → Out m → ℝ) (L : Set (Out m)) : Set (Out m) :=
  {x | ∃ σ, ready s v σ ∧ near (bundle_of σ s) x ∧
    ∀ j, j ≠ s → ∃ y, near (bundle_of σ j) y ∧ y ∈ L}
def layer (s : Fin n) (v : Fin n → Out m → ℝ) : ℕ → Set (Out m)
  | 0 => Set.univ
  | k+1 => step s v (layer s v k)
def accommodates {α : Type} [LE α] (s : Fin n) (v : Fin n → Out m → ℝ) (w : Out m → α) : Prop :=
  ∃ σ, ready s v σ ∧ ∃ x, near (bundle_of σ s) x ∧
    ∀ j, j ≠ s → ∃ y, near (bundle_of σ j) y ∧ w y ≤ w x

variable (s : Fin n) (v : Fin n → Out m → ℝ)
lemma step_mono : Monotone (step s v) := by
  rintro L K sub x ⟨σ,ok,own,riv⟩
  refine ⟨σ,ok,own,fun j ne => ?_⟩
  obtain ⟨y,hy,mem⟩ := riv j ne
  exact ⟨y,hy,sub mem⟩
lemma decreasing : Antitone (layer s v) := by
  apply antitone_nat_of_succ_le
  intro k
  induction k with
  | zero => exact Set.subset_univ _
  | succ k ih => exact step_mono s v ih
lemma loses {k : ℕ} (w : Out m → Fin k) (h : ¬ accommodates s v w)
    (j : ℕ) (x : Out m) (hx : x ∈ layer s v j) : (w x).val + j < k := by
  induction j generalizing x with
  | zero => simpa using (w x).isLt
  | succ j ih =>
    obtain ⟨σ,ok,own,riv⟩ := hx
    by_contra! bad
    refine h ⟨σ,ok,x,own,fun i ne => ?_⟩
    obtain ⟨y,hy,mem⟩ := riv i ne
    refine ⟨y,hy,?_⟩
    have := ih y mem
    change (w y).val ≤ (w x).val
    omega

lemma no_score (d : Out m → ℕ) (h : ∀ x, x ∉ layer s v (d x))
    (prev : ∀ x j, j < d x → x ∈ layer s v j)
    {α : Type} [LE α] (w : Out m → α) (hw : ∀ x y, w y ≤ w x → d x ≤ d y) :
    ¬ accommodates s v w := by
  rintro ⟨σ,ok,x,own,riv⟩
  apply h x
  cases e : d x with
  | zero =>
    have he := h x
    rw [e] at he
    exact (he (Set.mem_univ x)).elim
  | succ i =>
    refine ⟨σ,ok,own,fun j ne => ?_⟩
    obtain ⟨y,hy,le⟩ := riv j ne
    exact ⟨y,hy,prev y i (lt_of_lt_of_le (by omega) (hw x y le))⟩
end Sig3145
open Sig3145

theorem balanced_signal_levels_iff {n m : ℕ} (s : Fin n) (v : Fin n → Out m → ℝ) (k : ℕ) :
    (∀ w : Out m → Fin k, accommodates s v w) ↔ (layer s v k).Nonempty := by
  classical
  constructor
  · intro all
    by_contra fail
    have e (x : Out m) : ∃ j, x ∉ layer s v j := ⟨k,fun mem => fail ⟨x,mem⟩⟩
    let d := fun x => Nat.find (e x)
    have bad : ∀ x, x ∉ layer s v (d x) := fun x => Nat.find_spec (e x)
    have prev : ∀ x j, j < d x → x ∈ layer s v j :=
      fun x _ lt => not_not.mp (Nat.find_min (e x) lt)
    have bounds (x) : 0 < d x ∧ d x ≤ k := by
      refine ⟨Nat.pos_of_ne_zero (fun he => ?_), Nat.find_min' (e x) (fun mem => fail ⟨x,mem⟩)⟩
      have b := bad x
      rw [he] at b
      exact b (Set.mem_univ _)
    let w : Out m → Fin k := fun x => ⟨k - d x,by have := bounds x; omega⟩
    refine no_score s v d bad prev w ?_ (all w)
    intro x y le
    change k - d y ≤ k - d x at le
    have := bounds x
    have := bounds y
    omega
  · rintro ⟨x,hx⟩ w
    by_contra h
    have := loses s v w h k x hx
    omega
