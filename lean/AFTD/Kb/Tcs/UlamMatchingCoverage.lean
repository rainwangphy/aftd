import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ulam_matching_coverage

Topic: combinatorics   Node: 41f772b1c3c8

Provenance: helper lemma. IN-3898, OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6. Toward the uniform case at common length three in ulam_anticode_conjecture. See state/campaigns/ulam_anticode_conjecture/matching.md.

On n ordered vertices with n positive, symmetric real pair weights and zero diagonal, a matching with no nested edges has weight at least the total weight over ordered pairs divided by 4n.
-/

set_option maxHeartbeats 1800000
namespace UWeak
open UBound Finset
open scoped BigOperators

variable {n : ℕ}

abbrev Edge (n : ℕ) := Fin n × Fin n

noncomputable def score (A : Fin n → Fin n → ℝ) (p : Word n) : ℝ :=
  ∑ i, A i (p i)

noncomputable def gap (A : Fin n → Fin n → ℝ) (p : Word n) (e : Edge n) : ℝ :=
  A e.1 (p e.1) + A e.2 (p e.2) - A e.1 (p e.2) - A e.2 (p e.1)

def Good (M : Finset (Edge n)) : Prop :=
  (∀ e ∈ M, e.1 < e.2) ∧
  (∀ e ∈ M, ∀ f ∈ M, e.1 < f.1 → e.2 < f.2) ∧
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2
end UWeak
open UWeak UBound Finset
open scoped BigOperators

theorem ulam_matching_coverage {n : ℕ} (f : Edge n → ℝ)
    (sym : ∀ i j, f (i,j) = f (j,i)) (zero : ∀ i, f (i,i) = 0) (hn : 0 < n) :
    ∃ M : Finset (Edge n), Good M ∧
      (∑ i, ∑ j, f (i,j)) ≤ 4*(n:ℝ)*(∑ e ∈ M, f e) := by
  classical
  let S := (univ : Finset (Edge n)).filter fun e => e.1 < e.2
  let d (e : Edge n) := e.2.val - e.1.val
  let key (e : Edge n) : Fin n × Fin 2 :=
    (⟨d e,(Nat.sub_le _ _).trans_lt e.2.isLt⟩,
     ⟨(e.1.val / d e) % 2,Nat.mod_lt _ (by decide)⟩)
  let M (z : Fin n × Fin 2) := S.filter fun e => key e = z
  have lt (z) (e) (he : e ∈ M z) : e.1 < e.2 :=
    (mem_filter.mp (mem_filter.mp he).1).2
  have eq (z) (e) (he : e ∈ M z) (u) (hu : u ∈ M z) : key e = key u :=
    (mem_filter.mp he).2.trans (mem_filter.mp hu).2.symm
  have delta (z) (e) (he : e ∈ M z) (u) (hu : u ∈ M z) : d e = d u :=
    congrArg (fun a : Fin n × Fin 2 => a.1.val) (eq z e he u hu)
  have skip (z) (e) (he : e ∈ M z) (u) (hu : u ∈ M z) : e.2 ≠ u.1 := by
    intro h
    have l := lt z e he
    have pos : 0 < d e := by unfold d; omega
    have endpt : u.1.val = e.1.val + d e := by unfold d; omega
    have c : (e.1.val / d e) % 2 = (u.1.val / d u) % 2 :=
      congrArg (fun a : Fin n × Fin 2 => a.2.val) (eq z e he u hu)
    rw [← delta z e he u hu,endpt,Nat.add_div_right _ pos] at c
    omega
  have ok (z) : Good (M z) := by
    refine ⟨lt z,?_,?_⟩
    · intro e he u hu h
      have l := lt z e he
      have r := lt z u hu
      have a := delta z e he u hu
      unfold d at a
      omega
    · intro e he u hu ne
      have l := lt z e he
      have r := lt z u hu
      have a := delta z e he u hu
      unfold d at a
      refine ⟨?_,(skip z u hu e he).symm,skip z e he u hu,?_⟩
      · intro h
        exact ne (Prod.ext h (by omega))
      · intro h
        exact ne (Prod.ext (by omega) h)
  let g (i j : Fin n) := if i < j then f (i,j) else 0
  have pair (i j) : f (i,j) = g i j + g j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [g,h,not_lt_of_ge h.le]
    · subst j; simp [g,zero]
    · simpa [g,h,not_lt_of_ge h.le] using sym i j
  have upper : (∑ e ∈ S, f e) = ∑ i, ∑ j, g i j := by
    unfold S
    rw [sum_filter,Fintype.sum_prod_type]
  have tot : (∑ i, ∑ j, f (i,j)) = 2 * ∑ e ∈ S, f e := by
    rw [upper]
    simp_rw [pair, sum_add_distrib]
    rw [two_mul]
    congr 1
    exact sum_comm
  let w (z : Fin n × Fin 2) := ∑ e ∈ M z, f e
  have ne : (univ : Finset (Fin n × Fin 2)).Nonempty :=
    ⟨(⟨0,hn⟩,0),mem_univ _⟩
  obtain ⟨z,_,hz⟩ := exists_max_image univ w ne
  have bound : (∑ e ∈ S, f e) ≤ ((n:ℝ)*2) * w z := by
    calc
      _ = ∑ u, w u := (Finset.sum_fiberwise S key f).symm
      _ ≤ ∑ _u : Fin n × Fin 2, w z := sum_le_sum hz
      _ = _ := by rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
                       Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  refine ⟨M z,ok z,?_⟩
  change (∑ i, ∑ j, f (i,j)) ≤ 4*(n:ℝ)*w z
  rw [tot]
  linarith
