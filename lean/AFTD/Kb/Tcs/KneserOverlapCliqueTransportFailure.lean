import AFTD.Prelude

/-!
# kneser_overlap_clique_transport_failure

Topic: combinatorics   Node: bed930c52631

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

For ten-sets of 22 points with slack two, count majority hits on the first one and first five positions and the corresponding final segments. In the resulting nine rows, every coupling with uniform multiplicities satisfying the displayed comparisons requires at least 297110 exceptions per copy. The maximum of the majority formula is at most 293930. This obstructs the proposed coupling for prefix energy.
-/

open Finset in
theorem kneser_overlap_clique_transport_failure :
    let D := (range 2) ×ˢ (range 5)
    let s (p : ℕ × ℕ) := p.1 + p.2
    let r (p : ℕ × ℕ) := p.1 + (if 3 ≤ s p then 1 else 0)
    let T (h : ℕ × ℕ → ℕ) := ∑ p ∈ D, ∑ q ∈ D,
      Nat.choose 4 p.2 * Nat.choose 4 q.2 * Nat.choose 12 (10-s p-s q) * h (r p,r q)
    let M (a : ℕ) := ∑ i ∈ range 11,
      if a < i ∨ i+2 ≤ a then (2*a+1).choose i * (21-2*a).choose (10-i) else 0
    T (fun _ => 1) = 646646 ∧ (∀ a ∈ range 10, M a ≤ 293930) ∧
    ∀ (m : ℕ) (_ : 0 < m) (I : Finset ℕ),
    let uniform (P : ℕ → ℕ × ℕ) := (∀ i ∈ I, (P i).1 ≤ 2 ∧ (P i).2 ≤ 2) ∧
      ∀ h : ℕ × ℕ → ℕ, (∑ i ∈ I, h (P i)) = m * T h
    ∀ P Q A B : ℕ → ℕ × ℕ, uniform P → uniform Q → uniform A → uniform B →
    ∀ E ⊆ I,
    (∀ i ∈ I, (P i).1 + (Q i).1 ≤ 2 ∧ (A i).2 + (B i).2 ≤ 2) →
    (∀ i ∈ I, i ∉ E →
      (0 < (P i).1 → (A i).2 + (B i).2 ≤ (P i).2) ∧
      (A i).2 + (B i).2 ≤ (Q i).2 ∧
      (0 < (A i).2 → (P i).1 + (Q i).1 ≤ (A i).1) ∧
      (P i).1 + (Q i).1 ≤ (B i).1) →
    m*297110 ≤ E.card := by
  classical
  intro D s r T M
  let f (p : ℕ × ℕ) := if p.2 = 2 then 0 else p.1
  let x (p : ℕ × ℕ) := if p.2 = 2 then 2 else if p.1 = 2 then 0 else p.2
  have c : T (fun _ => 1) = 646646 ∧ T f + T x = 943756 ∧
      (∀ a ∈ range 10, M a ≤ 293930) := by
    dsimp only [T,D,f,x,r,s,M]
    decide +kernel
  refine ⟨c.1,c.2.2,?_⟩
  intro m _ I uniform P Q A B p q a b E sub pair good
  have point (i) (hi : i ∈ I) :
      (f (P i) + f (Q i)) + (x (A i) + x (B i)) ≤
        2 + (if i ∈ E then 2 else 0) := by
    obtain ⟨pr,pt⟩ := p.1 i hi
    obtain ⟨qr,qt⟩ := q.1 i hi
    obtain ⟨ar,at'⟩ := a.1 i hi
    obtain ⟨br,bt⟩ := b.1 i hi
    obtain ⟨l,u⟩ := pair i hi
    have fl (p : ℕ × ℕ) : f p ≤ p.1 := by unfold f; split <;> omega
    have xl (p : ℕ × ℕ) : x p ≤ p.2 := by unfold x; split_ifs <;> omega
    have c₁ := fl (P i)
    have c₂ := fl (Q i)
    have c₃ := xl (A i)
    have c₄ := xl (B i)
    split_ifs with e
    · omega
    obtain ⟨v,w,y,z⟩ := good i hi e
    by_cases h : (A i).2 + (B i).2 = 2
    · have f₁ : f (P i) = 0 := by unfold f; split <;> omega
      have f₂ : f (Q i) = 0 := by unfold f; split <;> omega
      omega
    by_cases j : (P i).1 + (Q i).1 = 2
    · have x₁ : x (A i) = 0 := by unfold x; split_ifs <;> omega
      have x₂ : x (B i) = 0 := by unfold x; split_ifs <;> omega
      omega
    omega
  have total := sum_le_sum (s := I) point
  have count : (∑ i ∈ I, if i ∈ E then 2 else 0) = E.card * 2 := by
    have e : I.filter (fun i => i ∈ E) = E := by
      ext i
      rw [mem_filter]
      exact ⟨And.right, fun h => ⟨sub h,h⟩⟩
    rw [← sum_filter,e,sum_const,smul_eq_mul]
  simp only [sum_add_distrib,p.2 f,q.2 f,a.2 x,b.2 x,count,sum_const,smul_eq_mul] at total
  have card := p.2 (fun _ => 1)
  rw [sum_const,smul_eq_mul,mul_one,c.1] at card
  have score := congrArg (fun j => m*j) c.2.1
  change m * (T f + T x) = m * 943756 at score
  rw [Nat.mul_add] at score
  omega
