import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.OpenNecklaceCuts
import AFTD.Kb.GameTheoryEconomics.IsFairNecklaceSplitting
import AFTD.Kb.GameTheoryEconomics.IsEf1NecklaceSplitting
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# necklace_three_winding_certificate

Topic: fair_division   Node: 6a8b64490b12

Provenance: helper lemma. OP-3243, arXiv:2612.09956 §6.2. Tests an ordinal route to the sharp multi-color theorem for three recipients using a finite triangle obstruction.

Let n,k,m be arbitrary natural numbers. Take n beads colored by k colors with nonnegative real values v and a permutation p listing the beads in nonincreasing order of v. Suppose a family s indexed by Fin m of allocations to three recipients is fair for all colors and each uses at most 2(k+1) transitions. Say Near(a,b,u) holds if for every row r and every prefix of p the counts in row r of a and row r+u of b differ by at most one, with labels modulo three. Suppose there exists no integer array e(a,b,u) on pairs of family indices and shifts satisfying the following congruences. For all a,b,c and shifts u,w with Near(s(a),s(b),u), Near(s(b),s(c),w) and Near(s(a),s(c),u+w), require e(a,b,u)+e(b,c,w)+floor((u+w)/3)−e(a,c,u+w) to be zero modulo three. Here the floor uses representatives 0,1,2 before adding and the last shift uses addition modulo three. Then there is a fair EF1 allocation of all beads with at most 2(k+1) transitions.
-/

set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
namespace NeckWind
open Finset
variable {n : ℕ}

/-- Subtract the smallest value from each entry and recurse on the shorter tuple. -/
private lemma weights (w : Fin n → ℝ) (hw : ∀ x, 0 ≤ w x) (ha : Antitone w) :
    ∃ d : Fin n → ℝ, (∀ j, 0 ≤ d j) ∧
      ∀ x, w x = ∑ j, if x ≤ j then d j else 0 := by
  induction n with
  | zero => exact ⟨w, hw, fun x => Fin.elim0 x⟩
  | succ n ih =>
    let b := w (Fin.last n)
    let f (i : Fin n) := w i.castSucc - b
    have hf (i : Fin n) : 0 ≤ f i := sub_nonneg.mpr (ha (Fin.le_last i.castSucc))
    have hfa : Antitone f := by
      intro i j h
      exact sub_le_sub (ha (Fin.castSucc_le_castSucc_iff.mpr h)) le_rfl
    obtain ⟨d, dh, de⟩ := ih f hf hfa
    let D : Fin (n+1) → ℝ := Fin.snoc d b
    have Dl : D (Fin.last n) = b := by simp [D]
    have Dc (i : Fin n) : D i.castSucc = d i := by simp [D]
    refine ⟨D, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · rw [Dl]; exact hw _
      · intro i; rw [Dc]; exact dh i
    intro x
    refine Fin.lastCases ?_ ?_ x
    · have ht (i : Fin n) : ¬ Fin.last n ≤ i.castSucc :=
        not_le.mpr (Fin.castSucc_lt_last i)
      rw [Fin.sum_univ_castSucc]
      simp [ht, Dl, b]
    intro i
    rw [Fin.sum_univ_castSucc]
    simp only [Dc, Dl, Fin.castSucc_le_castSucc_iff, Fin.le_last, if_true]
    rw [← de i]
    exact (sub_add_cancel _ _).symm

def Close {n : ℕ} (p : Fin n ≃ Fin n) (A B : Finset (Fin n)) : Prop :=
  ∀ j, (A.filter fun i => p.symm i ≤ j).card ≤ (B.filter fun i => p.symm i ≤ j).card + 1

/-- Removing the earliest member of A eliminates its excess in every prefix. -/
lemma excess {n : ℕ} (p : Fin n ≃ Fin n) (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hp : Antitone (fun j => v (p j))) (A B : Finset (Fin n)) (h : Close p A B) :
    (∑ x ∈ A, v x) ≤ ∑ x ∈ B, v x ∨
      ∃ g ∈ A, ∑ x ∈ A.erase g, v x ≤ ∑ x ∈ B, v x := by
  obtain ⟨d, hd, hdv⟩ := weights (fun i => v (p i)) (fun i => hv (p i)) hp
  have ev (i : Fin n) : v i = ∑ j, if p.symm i ≤ j then d j else 0 := by
    simpa only [p.apply_symm_apply] using hdv (p.symm i)
  have mass (S : Finset (Fin n)) :
      (∑ i ∈ S, v i) = ∑ j, d j * (((S.filter fun i => p.symm i ≤ j).card) : ℝ) := by
    simp_rw [ev]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  by_cases ne : A.Nonempty
  · obtain ⟨g, hg, hmin⟩ := exists_min_image A (fun i => p.symm i) ne
    right
    refine ⟨g, hg, ?_⟩
    rw [mass, mass]
    apply sum_le_sum
    intro j _
    refine mul_le_mul_of_nonneg_left ?_ (hd j)
    apply Nat.cast_le.mpr
    rw [filter_erase]
    by_cases hj : p.symm g ≤ j
    · rw [card_erase_of_mem (mem_filter.mpr ⟨hg, hj⟩)]
      have bound := h j
      omega
    have emp : (A.filter fun i => p.symm i ≤ j) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨ha, le⟩ := mem_filter.mp ha
      exact hj ((hmin a ha).trans le)
    simp [emp]
  · left
    have emp : A = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => ne ⟨i, hi⟩
    rw [emp, sum_empty]
    exact sum_nonneg fun i _ => hv i

end NeckWind

namespace NeckWind

/-- The signed number of turns that puts the displacement in [-1,1]. -/
def wrap (a b u : Fin 3) : ℤ :=
  -(((a.val : ℤ) + u.val - b.val + 1) / 3)

lemma wrap_bounds (a b u : Fin 3) :
    -1 ≤ (a.val : ℤ) + u.val - b.val + 3 * wrap a b u ∧
    (a.val : ℤ) + u.val - b.val + 3 * wrap a b u ≤ 1 := by
  unfold wrap
  omega

/-- If one side vanishes, the centered displacements add exactly. The
quotient term accounts for the carry when adding the two shifts in Fin 3. -/
lemma wrap_triangle_exact (a b c u v : Fin 3)
    (h : a + u = b ∨ b + v = c ∨ a + (u + v) = c) :
    wrap a b u + wrap b c v + ((u.val : ℤ) + v.val) / 3 - wrap a c (u + v) = 0 := by
  revert a b c u v
  decide +kernel

lemma wrap_triangle (a b c u v : Fin 3)
    (h : a + u = b ∨ b + v = c ∨ a + (u + v) = c) :
    (wrap a b u + wrap b c v + ((u.val : ℤ) + v.val) / 3 - wrap a c (u + v)) % 3 = 0 := by
  simp [wrap_triangle_exact a b c u v h]

end NeckWind

namespace NeckWind
open Finset
variable {n : ℕ}

def Near (p : Fin n ≃ Fin n) (a b : Fin n → Fin 3) (u : Fin 3) : Prop :=
  ∀ r, Close p (bundle_of a r) (bundle_of b (r + u)) ∧
    Close p (bundle_of b (r + u)) (bundle_of a r)

def Rich (v : Fin n → ℝ) (a : Fin n → Fin 3) (i : Fin 3) : Prop :=
  ∃ r, ¬ ((∑ x ∈ bundle_of a i, v x) ≤ ∑ x ∈ bundle_of a r, v x ∨
    ∃ g ∈ bundle_of a i, ∑ x ∈ (bundle_of a i).erase g, v x ≤ ∑ x ∈ bundle_of a r, v x)

private lemma excludes_lower (p : Fin n ≃ Fin n) (v : Fin n → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hp : Antitone (fun j => v (p j)))
    {A B W : Finset (Fin n)}
    (bad : ¬ ((∑ x ∈ A, v x) ≤ ∑ x ∈ W, v x ∨
      ∃ g ∈ A, ∑ x ∈ A.erase g, v x ≤ ∑ x ∈ W, v x))
    (lower : (∑ x ∈ B, v x) ≤ ∑ x ∈ W, v x) (close : Close p A B) : False := by
  apply bad
  rcases excess p v hv hp A B close with h | ⟨g, hg, h⟩
  · exact Or.inl (h.trans lower)
  · exact Or.inr ⟨g, hg, h.trans lower⟩

private lemma three_labels (x y z : Fin 3) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (r : Fin 3) : r = x ∨ r = y ∨ r = z := by omega

/-- The least of the three witness bundles rules out all three shifted rich
labels at its position. Thus two of the rich labels must agree. -/
lemma two_agree (p : Fin n ≃ Fin n) (v : Fin n → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hp : Antitone (fun j => v (p j)))
    (a b c : Fin n → Fin 3) (i j l u w : Fin 3)
    (ha : Rich v a i) (hb : Rich v b j) (hc : Rich v c l)
    (ab : Near p a b u) (bc : Near p b c w) (ac : Near p a c (u + w)) :
    i + u = j ∨ j + w = l ∨ i + (u + w) = l := by
  by_contra h
  have hij : i + (u + w) ≠ j + w := by
    rw [← add_assoc]
    exact fun e => h (Or.inl (add_right_cancel e))
  have hil : i + (u + w) ≠ l := fun e => h (Or.inr (Or.inr e))
  have hjl : j + w ≠ l := fun e => h (Or.inr (Or.inl e))
  have cover := three_labels _ _ _ hij hil hjl
  obtain ⟨ra, badA⟩ := ha
  obtain ⟨rb, badB⟩ := hb
  obtain ⟨rc, badC⟩ := hc
  let va := ∑ x ∈ bundle_of a ra, v x
  let vb := ∑ x ∈ bundle_of b rb, v x
  let vc := ∑ x ∈ bundle_of c rc, v x
  have least : (va ≤ vb ∧ va ≤ vc) ∨ (vb ≤ va ∧ vb ≤ vc) ∨ (vc ≤ va ∧ vc ≤ vb) := by
    rcases le_total va vb with hab | hba
    · rcases le_total va vc with hac | hca
      · exact Or.inl ⟨hab, hac⟩
      · exact Or.inr (Or.inr ⟨hca, hca.trans hab⟩)
    · rcases le_total vb vc with hbc | hcb
      · exact Or.inr (Or.inl ⟨hba, hbc⟩)
      · exact Or.inr (Or.inr ⟨hcb.trans hba, hcb⟩)
  rcases least with ⟨hab, hac⟩ | ⟨hba, hbc⟩ | ⟨hca, hcb⟩
  · rcases cover (ra + (u + w)) with e | e | e
    · have er : ra = i := add_right_cancel e
      rw [er] at badA
      exact badA (Or.inl le_rfl)
    · rw [← add_assoc] at e
      have er : ra + u = j := add_right_cancel e
      have close := (ab ra).2
      rw [er] at close
      exact excludes_lower p v hv hp badB hab close
    · have close := (ac ra).2
      rw [e] at close
      exact excludes_lower p v hv hp badC hac close
  · rcases cover (rb + w) with e | e | e
    · rw [← add_assoc] at e
      have er : rb = i + u := add_right_cancel e
      have close := (ab i).1
      rw [← er] at close
      exact excludes_lower p v hv hp badA hba close
    · have er : rb = j := add_right_cancel e
      rw [er] at badB
      exact badB (Or.inl le_rfl)
    · have close := (bc rb).2
      rw [e] at close
      exact excludes_lower p v hv hp badC hbc close
  · rcases cover rc with e | e | e
    · have close := (ac i).1
      rw [← e] at close
      exact excludes_lower p v hv hp badA hca close
    · have close := (bc j).1
      rw [← e] at close
      exact excludes_lower p v hv hp badB hcb close
    · rw [e] at badC
      exact badC (Or.inl le_rfl)

end NeckWind

open NeckWind in
theorem necklace_three_winding_certificate {n k m : ℕ}
    (color : Fin n → Fin k) (v : Fin n → ℝ) (hv : ∀ x, 0 ≤ v x)
    (p : Fin n ≃ Fin n) (hp : Antitone (fun j => v (p j)))
    (s : Fin m → Fin n → Fin 3)
    (cuts : ∀ a, open_necklace_cuts (s a) ≤ 2 * (k + 1))
    (fair : ∀ a, is_fair_necklace_splitting color (s a))
    (obstruct : ¬ ∃ e : Fin m → Fin m → Fin 3 → ℤ,
      ∀ (a b c : Fin m) (u w : Fin 3),
        Near p (s a) (s b) u → Near p (s b) (s c) w → Near p (s a) (s c) (u+w) →
        (e a b u + e b c w + ((u.val : ℤ) + w.val) / 3 - e a c (u+w)) % 3 = 0) :
    ∃ σ : Fin n → Fin 3, open_necklace_cuts σ ≤ 2 * (k+1) ∧
      is_fair_necklace_splitting color σ ∧ is_ef1_necklace_splitting v σ := by
  classical
  by_contra no
  have bad (a : Fin m) : ∃ r, Rich v (s a) r := by
    have f : ¬ is_ef1_necklace_splitting v (s a) :=
      fun h => no ⟨s a, cuts a, fair a, h⟩
    unfold is_ef1_necklace_splitting at f
    obtain ⟨i, hi⟩ := not_forall.mp f
    obtain ⟨j, hj⟩ := not_forall.mp hi
    exact ⟨j, i, hj⟩
  choose r hr using bad
  apply obstruct
  refine ⟨fun a b u => wrap (r a) (r b) u, ?_⟩
  intro a b c u w ab bc ac
  exact wrap_triangle (r a) (r b) (r c) u w
    (two_agree p v hv hp (s a) (s b) (s c) (r a) (r b) (r c) u w
      (hr a) (hr b) (hr c) ab bc ac)
