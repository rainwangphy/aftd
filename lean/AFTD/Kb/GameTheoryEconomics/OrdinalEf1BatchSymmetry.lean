import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchRule
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1PairLottery
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchNeighbors
import AFTD.Kb.GameTheoryEconomics.AllocationDist
import AFTD.Kb.GameTheoryEconomics.IsEqualMarginalLottery

/-!
# ordinal_ef1_batch_symmetry

Topic: fair_division   Node: 85e66db0d4b7

Provenance: helper lemma. OP-4259, IN-2620. The lottery variant proposed here uses the owner-change distance of arXiv:2612.18859 §2. Theorem 3 there studies repairs of deterministic allocations. Here both laws are prescribed and each pair of rankings can have its own coupling.

For every m, h and real cost threshold r, a rule attaining that threshold exists if and only if one exists that uses the same distribution on rank-ordered owner words for every ranking.
-/

open Finset
set_option maxHeartbeats 2000000
namespace NeutralPairs
noncomputable section

abbrev Order (m : ℕ) := Equiv.Perm (Fin m)
abbrev Owners (m : ℕ) := Fin m → Fin 2
variable {m h : ℕ} {r : ℝ}

def move (τ : Order m) : Equiv.Perm (Owners m) where
  toFun a := a ∘ τ.symm
  invFun a := a ∘ τ
  left_inv a := by ext; simp
  right_inv a := by ext; simp

lemma close {π σ : Order m} (u : ordinal_ef1_batch_neighbors h π σ) (τ : Order m) :
    ordinal_ef1_batch_neighbors h (π.trans τ) (σ.trans τ) := by
  obtain ⟨D,d,f⟩ := u
  refine ⟨D.map τ.toEmbedding,by simpa,fun x hx y hy => ?_⟩
  have a : τ.symm x ∉ D := fun e => hx (mem_map.mpr ⟨τ.symm x,e,τ.apply_symm_apply x⟩)
  have b : τ.symm y ∉ D := fun e => hy (mem_map.mpr ⟨τ.symm y,e,τ.apply_symm_apply y⟩)
  exact f _ a _ b

lemma dist (τ : Order m) (a b : Owners m) :
    allocation_dist (move τ a) (move τ b) = allocation_dist a b := by
  have ham (x y : Owners m) :
      allocation_dist x y = ∑ g, if x g ≠ y g then 1 else 0 := by
    simpa only [Nat.cast_id,allocation_dist,hammingDist] using (Finset.natCast_card_filter (R:=ℕ) (fun g => x g ≠ y g) univ)
  rw [ham,ham]
  exact Equiv.sum_comp τ.symm (fun g => if a g ≠ b g then (1:ℕ) else 0)

def avg (μ : Order m → Owners m → ℝ) (π : Order m) (a : Owners m) : ℝ :=
  (∑ τ : Order m, μ (π.trans τ) (move τ a)) / (Fintype.card (Order m) : ℝ)

lemma neutral (μ : Order m → Owners m → ℝ) (π : Order m) (a : Owners m) :
    avg μ π a = avg μ 1 (a ∘ π) := by
  let e : Equiv.Perm (Order m) :=
    ⟨fun τ => π.trans τ,fun τ => π.symm.trans τ,by intro τ;ext;simp,by intro τ;ext;simp⟩
  unfold avg
  apply congrArg (fun x : ℝ => x / (Fintype.card (Order m) : ℝ))
  refine Fintype.sum_equiv e _ _ ?_
  intro τ
  have z : move (e τ) (a ∘ π) = move τ a := by ext; simp [e,move]
  rw [z]
  have j : (1 : Order m).trans (e τ) = π.trans τ := by ext; rfl
  rw [j]

lemma fair {μ : Order m → Owners m → ℝ} (u : ordinal_ef1_batch_rule h r μ)
    (π : Order m) : ordinal_ef1_pair_lottery π (avg μ π) := by
  have z : 0 < (Fintype.card (Order m):ℝ) := by positivity
  have reindex (τ : Order m) : (∑ a, μ (π.trans τ) (move τ a)) = 1 :=
    (Equiv.sum_comp (move τ) (μ (π.trans τ))).trans (u.1 _).1.2
  refine ⟨⟨fun a => div_nonneg (sum_nonneg fun τ _ => (u.1 _).1.1 _) z.le,?_⟩,?_,?_⟩
  · unfold avg
    rw [←sum_div,sum_comm]
    simp [reindex,z.ne']
  · intro g i
    have item (τ : Order m) :
        (∑ a, if a g=i then μ (π.trans τ) (move τ a) else 0) = 1 / (↑(2:ℕ):ℝ) := by
      rw [←(u.1 (π.trans τ)).2.1 (τ g) i]
      refine Fintype.sum_equiv (move τ) _ _ ?_
      intro a
      simp [move]
    have split (a : Owners m) :
        (if a g=i then avg μ π a else 0) =
          (∑ τ : Order m, if a g=i then μ (π.trans τ) (move τ a) else 0) /
            (Fintype.card (Order m):ℝ) := by
      by_cases e : a g=i <;> simp [e,avg]
    simp_rw [split]
    rw [←sum_div,sum_comm]
    simp only [item,sum_const,card_univ,nsmul_eq_mul]
    field_simp
  · intro a pa i hi
    by_contra bad
    have each (τ : Order m) : μ (π.trans τ) (move τ a) ≤ 0 := by
      by_contra! p
      have q := (u.1 _).2.2 _ p i hi
      exact q (by simpa [move] using bad)
    exact pa.not_ge (div_nonpos_of_nonpos_of_nonneg (sum_nonpos fun τ _ => each τ) z.le)

lemma preserve {μ : Order m → Owners m → ℝ} (u : ordinal_ef1_batch_rule h r μ) :
    ordinal_ef1_batch_rule h r (avg μ) := by
  refine ⟨fair u, ?_⟩
  intro π σ hπ
  choose γ pos row col pay using fun τ : Order m => u.2 _ _ (close hπ τ)
  let c : ℝ := Fintype.card (Order m)
  have z : 0 < c := by unfold c; positivity
  let W := fun (τ : Order m) a b => γ τ (move τ a) (move τ b)
  refine ⟨fun a b => (∑ τ, W τ a b)/c,?_,?_,?_,?_⟩
  · intro a b
    exact div_nonneg (sum_nonneg fun τ _ => pos τ _ _) z.le
  · intro a
    rw [←sum_div,sum_comm]
    refine congrArg (fun x : ℝ => x/c) (sum_congr rfl fun τ _ => ?_)
    exact (Equiv.sum_comp (move τ) (γ τ (move τ a))).trans (row τ _)
  · intro b
    rw [←sum_div,sum_comm]
    refine congrArg (fun x : ℝ => x/c) (sum_congr rfl fun τ _ => ?_)
    exact (Equiv.sum_comp (move τ) (fun a => γ τ a (move τ b))).trans (col τ _)
  · let cost := fun τ a b => W τ a b * (allocation_dist a b : ℝ)
    have pc (τ) : (∑ a, ∑ b, cost τ a b) ≤ r := by
      refine le_trans (le_of_eq ?_) (pay τ)
      refine Fintype.sum_equiv (move τ) _ _ fun a => ?_
      refine Fintype.sum_equiv (move τ) _ _ fun b => ?_
      simp only [cost,W,dist]
    have e (a b : Owners m) : (∑ τ, W τ a b) / c * (allocation_dist a b : ℝ) =
        (∑ τ, cost τ a b) / c := by
      simp only [cost,←sum_mul,div_mul_eq_mul_div]
    simp_rw [e,←sum_div]
    have v (a : Owners m) : (∑ b, ∑ τ, cost τ a b) = ∑ τ, ∑ b, cost τ a b := sum_comm
    simp_rw [v]
    rw [sum_comm,div_le_iff₀ z]
    refine (sum_le_sum (fun τ _ => pc τ)).trans_eq ?_
    simp [c,mul_comm]
end
end NeutralPairs

theorem ordinal_ef1_batch_symmetry (m h : ℕ) (r : ℝ) :
    (∃ μ : Equiv.Perm (Fin m) → (Fin m → Fin 2) → ℝ, ordinal_ef1_batch_rule h r μ) ↔
    ∃ p : (Fin m → Fin 2) → ℝ, ordinal_ef1_batch_rule h r (fun π a => p (a ∘ π)) := by
  constructor
  · rintro ⟨μ,u⟩
    refine ⟨NeutralPairs.avg μ 1, ?_⟩
    have e : (fun (π : Equiv.Perm (Fin m)) a => NeutralPairs.avg μ 1 (a ∘ π)) =
        NeutralPairs.avg μ := by
      funext π a
      exact (NeutralPairs.neutral μ π a).symm
    rw [e]
    exact NeutralPairs.preserve u
  · rintro ⟨p,u⟩
    exact ⟨_,u⟩
