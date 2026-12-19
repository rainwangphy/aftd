import AFTD.Prelude
import AFTD.Kb.Tcs.StableCompressionAdaptivePair
import AFTD.Kb.Tcs.StableCompressionOfDomainCardLeTwoMul
import AFTD.Kb.Tcs.HasStableSampleCompression

/-!
# stable_compression_of_adaptive_pair_plan

Topic: learning   Node: 0e75e4c5959d

Provenance: helper lemma. OP-3800. Iteration of stable_compression_adaptive_pair for the nine-coordinate strategy of experiment 69100.

Let H be a binary class on a finite domain X, and k,r natural numbers with |X| ≤ 2(k+r)+2. Assume H has a depth r plan. Depth zero requires stable compression of size k. At each positive depth there must be a pair of different coordinates such that each of the four single-coordinate label conditions on that pair, followed by deletion of both coordinates, gives a class with a plan of depth one less. Then H has stable compression of size k+r. A stable learner of size k assigns one total Boolean prediction to each finite labeled sample. On every sample S realizable by the class it agrees with S, and some C ⊆ S of size at most k keeps the entire prediction fixed on every intermediate sample R with C ⊆ R ⊆ S. Predictions need not belong to the class.
-/

namespace StableBranch
universe u
open Finset
open scoped Classical

def plan (k : ℕ) : (r : ℕ) → {X : Type u} → Set (X → Bool) → Prop
  | 0, _, H => has_stable_sample_compression H k
  | r+1, X, H => ∃ (x y : X) (U : Finset X), x ≠ y ∧
      (∀ z,z ∈ U ↔ z ≠ x ∧ z ≠ y) ∧
      ∀ z, z=x ∨ z=y → ∀ b : Bool, plan k r (U.restrict '' {h ∈ H | h z=b})

lemma count_rest {X : Type*} [Fintype X] {x y : X} {U : Finset X} (d : x≠y)
    (w : ∀ z,z ∈ U ↔ z ≠ x ∧ z ≠ y) : U.card + 2 = Fintype.card X := by
  classical
  have e : insert x (insert y U)=univ := by ext z; simp [w]; tauto
  have nx : x ∉ insert y U := by simp [w,d]
  have ny : y ∉ U := by simp [w]
  have t := congrArg Finset.card e
  rw [card_insert_of_notMem nx,card_insert_of_notMem ny,card_univ] at t
  exact t

end StableBranch

open StableBranch in
theorem stable_compression_of_adaptive_pair_plan {X : Type*} [Fintype X] (H : Set (X → Bool))
    (k r : ℕ) (n : Fintype.card X ≤ 2*(k+r)+2) (s : plan k r H) :
    has_stable_sample_compression H (k+r) := by
  induction r generalizing X with
  | zero => exact s
  | succ r ih =>
    rw [plan] at s
    obtain ⟨x,y,U,d,m,w⟩ := s
    have h := count_rest d m
    have q : Fintype.card U ≤ 2*(k+r)+2 := by rw [Fintype.card_coe];omega
    exact stable_compression_adaptive_pair H x y d U m (k+r)
      (stable_compression_of_domain_card_le_two_mul _ _ (by omega))
      fun z a b => ih _ q (w z a b)
