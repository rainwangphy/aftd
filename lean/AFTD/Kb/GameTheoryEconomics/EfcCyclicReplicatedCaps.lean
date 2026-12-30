import AFTD.Prelude

/-!
# efc_cyclic_replicated_caps

Topic: fair_division   Node: e155cb019ae7

Provenance: helper lemma. OP-4563, IN-3118. Replication test for the example from arXiv:2610.14994, Theorem 5.1. Experiments 82099 and 93010. Checks the specific capped family motivating positive_slopes_replicated_ef2_subsidies.

For any integer k at least two give each of four goods a,b,c,d exactly k identical copies. The first of three agents values a count vector by the sum of two capped linear forms with coefficients (5,8,11,0) and (9,1,0,10) and caps 11k and 10k respectively. Rotate a,b,c cyclically for the other agents, keeping d fixed. There exist three bundles of natural counts using exactly the available copies, and nonnegative integer subsidies, satisfying EF1 before subsidies and envy-freeness after them. For k at least three these same bundles are envy-free without payments and the subsidies are all zero.
-/

namespace EfcReplicate
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000

/-- Counts of the four types of goods in the order a, b, c, d. -/
abbrev Bundle := ℕ × ℕ × ℕ × ℕ

/-- The cyclic pair of capped sums, with both caps scaled by the copy count. -/
def value (k : ℕ) (i : Fin 3) (X : Bundle) : ℕ :=
  let a := X.1
  let b := X.2.1
  let c := X.2.2.1
  let d := X.2.2.2
  min (11*k) (![5*a + 8*b + 11*c, 11*a + 5*b + 8*c, 8*a + 11*b + 5*c] i) +
    min (10*k) (![9*a + b + 10*d, 9*b + c + 10*d, a + 9*c + 10*d] i)

def complete (k : ℕ) (B : Fin 3 → Bundle) : Prop :=
  (B 0).1 + (B 1).1 + (B 2).1 = k ∧
  (B 0).2.1 + (B 1).2.1 + (B 2).2.1 = k ∧
  (B 0).2.2.1 + (B 1).2.2.1 + (B 2).2.2.1 = k ∧
  (B 0).2.2.2 + (B 1).2.2.2 + (B 2).2.2.2 = k

def envyFree (k : ℕ) (B : Fin 3 → Bundle) : Prop :=
  ∀ i j, value k i (B j) ≤ value k i (B i)

def paid (k : ℕ) (B : Fin 3 → Bundle) (p : Fin 3 → ℕ) : Prop :=
  ∀ i j, value k i (B j) + p j ≤ value k i (B i) + p i

/-- A copy can be removed from an envied bundle only when present. -/
def ef1 (k : ℕ) (B : Fin 3 → Bundle) : Prop :=
  ∀ i j,
    let x := value k i (B i)
    let a := (B j).1
    let b := (B j).2.1
    let c := (B j).2.2.1
    let d := (B j).2.2.2
    value k i (B j) ≤ x ∨
    (0 < a ∧ value k i (a-1,b,c,d) ≤ x) ∨
    (0 < b ∧ value k i (a,b-1,c,d) ≤ x) ∨
    (0 < c ∧ value k i (a,b,c-1,d) ≤ x) ∨
    (0 < d ∧ value k i (a,b,c,d-1) ≤ x)

/- Each agent gets all copies of one type and between k/10 and 2k/5
copies of d. The owner's value is 15k and a rival values any such
bundle at most 11k plus the contribution of d. -/
private lemma pureBundles (k x y z : ℕ) (total : x + y + z = k)
    (lo : k ≤ 10*x) (xy : x ≤ y) (yz : y ≤ z) (hi : 10*z ≤ 4*k) :
    ∃ B, complete k B ∧ envyFree k B := by
  refine ⟨![(k,0,0,x), (0,k,0,y), (0,0,k,z)], ?_, ?_⟩
  · simp [complete, Matrix.cons_val, total]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [value, Matrix.cons_val] <;> omega

theorem large (k : ℕ) (hk : 3 ≤ k) : ∃ B, complete k B ∧ envyFree k B := by
  by_cases h4 : k = 4
  · subst k
    refine ⟨![(4,1,1,0), (0,2,1,2), (0,1,2,2)], ?_⟩
    unfold complete envyFree
    decide +kernel
  by_cases h7 : k = 7
  · subst k
    refine ⟨![(7,1,1,1), (0,5,1,3), (0,1,5,3)], ?_⟩
    unfold complete envyFree
    decide +kernel
  let m := k / 3
  have residues : k = 3*m ∨ k = 3*m+1 ∨ k = 3*m+2 := by
    dsimp [m]
    omega
  rcases residues with h | h | h
  · apply pureBundles k m m m <;> omega
  · apply pureBundles k m m (m+1) <;> omega
  · apply pureBundles k m (m+1) (m+1) <;> omega

theorem two :
    ∃ B p, complete 2 B ∧ ef1 2 B ∧ paid 2 B p := by
  refine ⟨![(1,0,1,1), (0,2,0,0), (1,0,1,1)], ![0,2,0], ?_⟩
  unfold complete ef1 paid
  decide +kernel

end EfcReplicate

open EfcReplicate in
theorem efc_cyclic_replicated_caps (k : ℕ) (hk : 2 ≤ k) :
    ∃ (B : Fin 3 → Bundle) (p : Fin 3 → ℕ),
      complete k B ∧ ef1 k B ∧ paid k B p ∧
      (3 ≤ k → envyFree k B ∧ ∀ i, p i = 0) := by
  by_cases h : 3 ≤ k
  · obtain ⟨B, hB, hf⟩ := large k h
    exact ⟨B, fun _ => 0, hB, fun i j => Or.inl (hf i j),
      fun i j => hf i j, fun _ => ⟨hf, fun _ => rfl⟩⟩
  · have eq : k = 2 := by omega
    subst k
    obtain ⟨B, p, hB, he, hp⟩ := two
    exact ⟨B, p, hB, he, hp, fun h3 => (h h3).elim⟩
