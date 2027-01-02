import AFTD.Prelude
import AFTD.Kb.Tcs.UlamAnchorGapCoupling
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamOrderedGapSupport

/-!
# ulam_buffered_anchor_table

Topic: combinatorics   Node: 9ddf1b9714b9

Provenance: helper lemma. IN-3959, toward ulam_three_regular_slices for OP-4544, arXiv:2403.02276. See state/campaigns/ulam_anticode_conjecture/deterministic-3959.md and cells-3959.md.

For any d≥2 and partition into d opposite anchor orders, prescribe an integer lower bound L on every selected colored edge of UGapBlock.support. There is a total offset B. For integers K,M with K B n ≤ M, each weak composition of M into n+1 parts gives an integer table on that support, with total M+B, entries at least L there, and both maps from the composition to the margins injective. At least the fraction (K−1)/K of all compositions of M+B occurs on each side if K>0.
-/

set_option maxHeartbeats 1500000
namespace UBuffered
open UBound UGap Finset
open scoped Classical
noncomputable section
variable {n d M : ℕ}

lemma size (v : Sym (Gap n) M) : ∑ i, v.val.count i = M := by
  exact (Multiset.sum_count_eq_card (m := v.val) (fun _ _ => mem_univ _)).trans v.property

lemma uniqueCounts {v w : Sym (Gap n) M} (h : ∀ i, v.val.count i = w.val.count i) :
    v = w := by
  obtain ⟨s, hs⟩ := v
  obtain ⟨t, ht⟩ := w
  have eq : s = t := by
    ext i
    exact h i
  subst t
  rfl

lemma fingerprint {X : Type} (R : X → Gap n → ℕ) (p : Equiv.Perm (Gap n))
    (g : X → Sym (Gap n) M) (hg : Function.Injective g) (b : Gap n → ℕ)
    (h : ∀ x i, R x (p i) = b (p i) + (g x).val.count i) : Function.Injective R := by
  intro x y xy
  apply hg
  apply uniqueCounts
  intro i
  exact Nat.add_left_cancel ((h x i).symm.trans ((congrFun xy (p i)).trans (h y i)))


def spike (p : Equiv.Perm (Gap n)) (f : Gap n → Fin d) (v : Sym (Gap n) M)
    (i j : Gap n) (c : Fin d) : ℕ :=
  if j = p i ∧ c = f i then v.val.count i else 0

lemma left (p : Equiv.Perm (Gap n)) (f : Gap n → Fin d) (v : Sym (Gap n) M)
    (i : Gap n) : (∑ j, ∑ c, spike p f v i j c) = v.val.count i := by
  rw [sum_eq_single (p i)]
  · simp [spike]
  · intro j _ hj
    simp [spike, hj]
  · exact fun h => (h (mem_univ _)).elim

lemma right (p : Equiv.Perm (Gap n)) (f : Gap n → Fin d) (v : Sym (Gap n) M)
    (i : Gap n) : (∑ j, ∑ c, spike p f v j (p i) c) = v.val.count i := by
  rw [sum_eq_single i]
  · simp [spike]
  · intro j _ hj
    have h : p i ≠ p j := fun e => hj (p.injective e).symm
    simp [spike, h]
  · exact fun h => (h (mem_univ _)).elim


lemma fraction (n M B K : ℕ) (h : K*B*n ≤ M) :
    (K-1)*Fintype.card (Sym (Gap n) (M+B)) ≤ K*Fintype.card (Sym (Gap n) M) := by
  let C (i : ℕ) := (n+i).choose i
  have count (i : ℕ) : Fintype.card (Sym (Gap n) i) = C i := by
    unfold C
    rw [Sym.card_sym_eq_choose, show Fintype.card (Gap n) = n+1 by simp [UGap.Gap],
      show n+1+i-1 = n+i by omega]
  rw [count (M+B), count M]
  by_cases hb : B = 0
  · subst B
    rw [Nat.add_zero]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have mono (i j : ℕ) (ij : i ≤ j) : C i ≤ C j := by
    calc
      C i = (n+i).choose n := Nat.choose_symm_add.symm
      _ ≤ (n+j).choose n := Nat.choose_le_choose n (Nat.add_le_add_left ij n)
      _ = C j := Nat.choose_symm_add
  have step (i : ℕ) (hi : M ≤ i) : K*B*C (i+1) ≤ K*B*C i + C i := by
    have eq : C (i+1)*(i+1) = (n+i+1)*C i := by
      simpa only [C, Nat.add_assoc] using (Nat.add_one_mul_choose_eq (n+i) i).symm
    have hn : K*B*n ≤ i+1 := h.trans (hi.trans (Nat.le_succ _))
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos i)
    calc
      K*B*C (i+1)*(i+1) = K*B*((n+i+1)*C i) := by
        rw [Nat.mul_assoc (K*B) (C (i+1)) (i+1), eq]
      _ = K*B*C i*(i+1) + K*B*n*C i := by ring
      _ ≤ K*B*C i*(i+1) + (i+1)*C i :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _
      _ = (K*B*C i + C i)*(i+1) := by ring
  have telesc (b : ℕ) (le : b ≤ B) :
      K*B*C (M+b) ≤ K*B*C M + b*C (M+B) := by
    induction b with
    | zero => simp
    | succ b ih =>
      have bb : b ≤ B := (Nat.le_succ b).trans le
      calc
        K*B*C (M+b.succ) ≤ K*B*C (M+b) + C (M+b) :=
          step (M+b) (Nat.le_add_right _ _)
        _ ≤ K*B*C M + b*C (M+B) + C (M+B) :=
          Nat.add_le_add (ih bb) (mono _ _ (Nat.add_le_add_left bb M))
        _ = K*B*C M + b.succ*C (M+B) := by rw [Nat.succ_mul, Nat.add_assoc]
  have bound : K*C (M+B) ≤ K*C M + C (M+B) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hb)
    calc
      B*(K*C (M+B)) = K*B*C (M+B) := by ring
      _ ≤ K*B*C M + B*C (M+B) := telesc B le_rfl
      _ = B*(K*C M + C (M+B)) := by ring
  rw [Nat.sub_mul, one_mul]
  omega

end
end UBuffered
open UGap Finset
open scoped Classical

theorem ulam_buffered_anchor_table {n d : ℕ} (hd : 2 ≤ d)
    {a b : UBound.Word n} {r : Fin n → ℕ} (hr : UGap.Ranked a b d r)
    (L : ℕ) :
    ∃ B : ℕ, ∀ K M : ℕ, K * B * n ≤ M →
      (K-1) * Fintype.card (Sym (UGap.Gap n) (M+B)) ≤
        K * Fintype.card (Sym (UGap.Gap n) M) ∧
      ∃ W : Sym (UGap.Gap n) M → UGap.Gap n → UGap.Gap n → Fin d → ℕ,
        Function.Injective (fun v i => ∑ j, ∑ c, W v i j c) ∧
        Function.Injective (fun v j => ∑ i, ∑ c, W v i j c) ∧
        (∀ v, ∑ i, ∑ j, ∑ c, W v i j c = M+B) ∧
        (∀ v i j c, UGapBlock.support a b r d i j c.val → L ≤ W v i j c) ∧
        (∀ v i j c, ¬UGapBlock.support a b r d i j c.val → W v i j c = 0) := by
  obtain ⟨p,hp⟩ := UGapBlock.matched hd hr
  choose g hg using hp
  let f (i : UGap.Gap n) : Fin d := ⟨g i,(hg i).1⟩
  let T (i j : UGap.Gap n) (c : Fin d) : ℕ :=
    if UGapBlock.support a b r d i j c.val then L else 0
  let B := ∑ i, ∑ j, ∑ c, T i j c
  refine ⟨B, ?_⟩
  intro K M h
  let W (v : Sym (UGap.Gap n) M) (i j : UGap.Gap n) (c : Fin d) :=
    T i j c + UBuffered.spike p f v i j c
  have row (v) (i) : (∑ j, ∑ c, W v i j c) = (∑ j, ∑ c, T i j c) + v.val.count i := by
    simp only [W, Finset.sum_add_distrib, UBuffered.left]
  have col (v) (i) : (∑ j, ∑ c, W v j (p i) c) =
      (∑ j, ∑ c, T j (p i) c) + v.val.count i := by
    simp only [W, Finset.sum_add_distrib, UBuffered.right]
  refine ⟨UBuffered.fraction n M B K h,W,?_,?_,?_,?_,?_⟩
  · exact UBuffered.fingerprint _ (Equiv.refl _) id Function.injective_id
      (fun i => ∑ j, ∑ c, T i j c) row
  · exact UBuffered.fingerprint _ p id Function.injective_id
      (fun j => ∑ i, ∑ c, T i j c) col
  · intro v
    simp only [row, Finset.sum_add_distrib, UBuffered.size]
    exact Nat.add_comm B M
  · intro v i j c e
    simp [W,T,e]
  intro v i j c e
  have ne : ¬(j = p i ∧ c = f i) := by
    rintro ⟨rfl,rfl⟩
    exact e (hg i)
  simp [W, T, e, UBuffered.spike, if_neg ne]
