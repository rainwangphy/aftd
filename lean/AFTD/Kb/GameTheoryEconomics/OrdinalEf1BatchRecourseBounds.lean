import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchRecourse
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchRule
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1PairLottery
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchNeighbors
import AFTD.Kb.GameTheoryEconomics.IsEqualMarginalLottery
import AFTD.Kb.GameTheoryEconomics.AllocationDist

/-!
# ordinal_ef1_batch_recourse_bounds

Topic: fair_division   Node: 72b4f7147f5b

Provenance: helper lemma. OP-4259, IN-2620. The lottery variant proposed here uses the owner-change distance of arXiv:2612.18859 §2. Theorem 3 there studies repairs of deterministic allocations. Here both laws are prescribed and each pair of rankings can have its own coupling.

For every number m of goods and edit budget h the minimax expected number of owner changes lies between zero and m/2.
-/

open Finset
set_option maxHeartbeats 1400000
namespace PairRecourse
abbrev A (m : ℕ) := Fin m → Fin 2
abbrev P (m : ℕ) := Equiv.Perm (Fin m)
variable {m h : ℕ} {r : ℝ}

lemma same (h : ℕ) (π : P m) : ordinal_ef1_batch_neighbors h π π :=
  ⟨∅,by simp,fun _ _ _ _ => Iff.rfl⟩

lemma zero_le {μ : P m → A m → ℝ} (u : ordinal_ef1_batch_rule h r μ) : 0 ≤ r := by
  obtain ⟨γ,g,_,_,le⟩ := u.2 1 1 (same h 1)
  exact le_trans (sum_nonneg fun a _ => sum_nonneg fun b _ =>
    mul_nonneg (g a b) (Nat.cast_nonneg _)) le

def alt (π : P m) (g : Fin m) : Fin 2 := if (π.symm g).val % 2 = 0 then 0 else 1
def rev (a : A m) : A m := fun g => if a g=0 then 1 else 0
noncomputable def mix (π : P m) (a : A m) : ℝ :=
  (if a=alt π then 1/2 else 0)+(if a=rev (alt π) then 1/2 else 0)

lemma marginal (π : P m) : ordinal_ef1_pair_lottery π (mix π) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro a
    unfold mix
    split_ifs <;> norm_num
  · simp [mix,sum_add_distrib]
    norm_num
  · intro g i
    have eq (b : A m) : (∑ a : A m, if a g=i then (if a=b then (1:ℝ)/2 else 0) else 0) =
        if b g=i then 1/2 else 0 := by
      rw [sum_eq_single b]
      · simp
      · intro a _ ne
        simp [ne]
      · simp
    have split (a : A m) : (if a g=i then mix π a else 0) =
        (if a g=i then (if a=alt π then (1:ℝ)/2 else 0) else 0) +
        (if a g=i then (if a=rev (alt π) then (1:ℝ)/2 else 0) else 0) := by
      by_cases ha : a g=i <;> simp [ha,mix]
    simp only [split,sum_add_distrib,eq,rev]
    have fact (j i : Fin 2) : ((if j=i then (1:ℝ)/2 else 0)+(if (if j=0 then (1:Fin 2) else 0)=i then 1/2 else 0)) = 1/(↑(2:ℕ):ℝ) := by
      fin_cases i <;> fin_cases j <;> norm_num
    exact fact (alt π g) i
  · intro a ha i hi
    have left : alt π (π ⟨2*i,by omega⟩) = 0 := by simp [alt]
    have right : alt π (π ⟨2*i+1,hi⟩) = 1 := by
      simp [alt]
    by_cases e : a=alt π
    · rw [e,left,right]; decide
    have f : a=rev (alt π) := by
      by_contra ne
      simp [mix,e,ne] at ha
    simp [f,rev,left,right]

lemma independent (a : A m) (p : A m → ℝ) (total : ∑ b, p b=1)
    (fair : is_equal_marginal_lottery p) :
    (∑ b, p b * (allocation_dist a b : ℝ)) = (m:ℝ)/2 := by
  have dist (b : A m) : (allocation_dist a b : ℝ) =
      ∑ g, if b g = a g then (0:ℝ) else 1 := by
    rw [allocation_dist,hammingDist,←sum_boole]
    refine sum_congr rfl ?_
    intro g _
    by_cases h : a g=b g
    · simp [h]
    simp [h,Ne.symm h]
  simp_rw [dist,mul_sum]
  rw [sum_comm]
  have item (g : Fin m) : (∑ b, p b * (if b g = a g then (0:ℝ) else 1)) = 1/2 := by
    have e := fair g (a g)
    norm_num only [Nat.cast_ofNat] at e
    have eq : (∑ b, p b*(if b g = a g then (0:ℝ) else 1)) +
        (∑ b, if b g=a g then p b else 0) = 1 := by
      rw [←sum_add_distrib]
      refine Eq.trans ?_ total
      exact sum_congr rfl fun b _ => by split <;> ring
    linarith
  simp_rw [item]
  simp
  ring

lemma feasible (h m : ℕ) : ordinal_ef1_batch_rule (m:=m) h (m/2:ℝ) mix := by
  refine ⟨marginal,fun π σ _ => ⟨fun a b => mix π a*mix σ b,?_,?_,?_,?_⟩⟩
  · exact fun a b => mul_nonneg ((marginal π).1.1 a) ((marginal σ).1.1 b)
  · intro a
    rw [←mul_sum,(marginal σ).1.2,mul_one]
  · intro b
    rw [←sum_mul,(marginal π).1.2,one_mul]
  · simp only [mul_assoc,←mul_sum,independent _ _ (marginal σ).1.2 (marginal σ).2.1,
      ←sum_mul,(marginal π).1.2,one_mul,le_refl]
end PairRecourse

theorem ordinal_ef1_batch_recourse_bounds (h m : ℕ) :
    0 ≤ ordinal_ef1_batch_recourse h m ∧ ordinal_ef1_batch_recourse h m ≤ (m:ℝ)/2 := by
  let S := {r : ℝ | ∃ μ : Equiv.Perm (Fin m) → (Fin m → Fin 2) → ℝ,
    ordinal_ef1_batch_rule h r μ}
  have a : (m:ℝ)/2 ∈ S := ⟨_,PairRecourse.feasible h m⟩
  have b : 0 ∈ lowerBounds S := by rintro r ⟨μ,hμ⟩;exact PairRecourse.zero_le hμ
  exact ⟨le_csInf ⟨_,a⟩ b,csInf_le ⟨_,b⟩ a⟩
