import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BordaScore
import AFTD.Kb.GameTheoryEconomics.PermCardValLt
import AFTD.Kb.GameTheoryEconomics.RankPairExcursionsTwo
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# tournament_scores_unit_ballots_ferrers

Topic: social_choice   Node: 698d1af857ec

Provenance: original. Related work: IN-3896. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2. An unconditional decomposition criterion for three ballots, without prescribing the first ballot. See https://arxiv.org/pdf/2612.15764#page=17. Experiments 101242, 101246, 101260, and 101261. The asymmetric family in tournament_scores_unit_ballots_asymmetric has arbitrarily large deviations on both sides.

Take any natural p,q and monotone natural scores d on Fin (p+q). Let L on Fin p and R on Fin q be nonincreasing natural lists bounded respectively by q and p with j<L(i) iff i<R(j). Assume two natural height functions H,K on the naturals satisfy Short p H and Short q K respectively, meaning both start and end at height zero and every excursion above any integer level begins or ends within two of that level. Require d(i)+H(i)=i+L(i)+H(i+1) in the first block and p+q−1+K(j)=j+d(p+q−1−j)+R(j)+K(j+1) in the second block read backwards. Then there are three permutation ballots on Fin (p+q) with some voter placing i before j for every ordered pair of distinct alternatives i,j, and every Borda score is p+q−1+d(i).
-/

set_option maxHeartbeats 1800000
open Finset

namespace UnitFerrers

def Short (n : ℕ) (H : ℕ → ℕ) := H 0 = 0 ∧ H n = 0 ∧
  ∀ l u h : ℕ, l+2 ≤ u → u ≤ n → H l ≤ h → H u ≤ h →
    (∀ k, l < k → k < u → h < H k) → H (l+1) ≤ h+2 ∨ H (u-1) ≤ h+2

variable {p q : ℕ}

private lemma cases {P : Fin (p+q) → Prop}
    (l : ∀ i : Fin p, P (i.castAdd q)) (r : ∀ j : Fin q, P (j.rev.natAdd p)) : ∀ k, P k := by
  intro k
  obtain ⟨a,rfl⟩ := (finSumFinEquiv (m:=p) (n:=q)).surjective k
  cases a with
  | inl i => exact l i
  | inr j => change P (j.natAdd p); simpa only [Fin.rev_rev] using r j.rev

private lemma pack (U : Fin p → ℕ) (V : Fin q → ℕ)
    (hu : ∀ i, U i < p+q) (hv : ∀ j, V j < p+q)
    (iu : Function.Injective U) (iv : Function.Injective V) (sep : ∀ i j, U i ≠ V j) :
    ∃ P : Equiv.Perm (Fin (p+q)), (∀ i, (P (i.castAdd q)).val = U i) ∧
      (∀ j, (P (j.rev.natAdd p)).val = V j) := by
  let e : Fin p ⊕ Fin q ≃ Fin (p+q) := finSumFinEquiv
  let h : Fin p ⊕ Fin q → Fin (p+q) :=
    Sum.elim (fun i => ⟨U i,hu i⟩) (fun j => ⟨V j.rev,hv _⟩)
  have inj : Function.Injective h := by
    intro a b hh
    have t := congrArg Fin.val hh
    rcases a with i|j <;> rcases b with k|l <;> simp only [h,Sum.elim_inl,Sum.elim_inr] at t
    · exact congrArg Sum.inl (iu t)
    · exact (sep _ _ t).elim
    · exact (sep _ _ t.symm).elim
    · exact congrArg Sum.inr (by simpa only [Fin.rev_rev] using congrArg Fin.rev (iv t))
  let P : Equiv.Perm (Fin (p+q)) := Equiv.ofBijective (h ∘ e.symm)
    (Finite.injective_iff_bijective.mp (inj.comp e.symm.injective))
  refine ⟨P,fun i => ?_,fun j => ?_⟩
  · change (h (e.symm (e (.inl i)))).val = _
    rw [e.symm_apply_apply]; rfl
  · change (h (e.symm (e (.inr j.rev)))).val = _
    rw [e.symm_apply_apply]
    simp [h]

private lemma ballots {n : ℕ} (d : Fin n → ℕ) (X Y Z : Equiv.Perm (Fin n))
    (split : ∀ i j, i ≠ j → X j < X i ∨ Y j < Y i ∨ Z j < Z i)
    (total : ∀ i, (X i).val + (Y i).val + (Z i).val = n-1+d i) :
    ∃ P : Fin 3 → Equiv.Perm (Fin n),
      (∀ i j, i ≠ j → ∃ v, P v i < P v j) ∧
      ∀ i, borda_score 3 n P i = n-1+d i := by
  let Q : Fin 3 → Equiv.Perm (Fin n) := ![X,Y,Z]
  let P (v) := (Q v).trans Fin.revPerm
  refine ⟨P,fun i j ne => ?_,fun i => ?_⟩
  · rcases split i j ne with h|h|h
    · exact ⟨0,Fin.rev_lt_rev.mpr h⟩
    · exact ⟨1,Fin.rev_lt_rev.mpr h⟩
    · exact ⟨2,Fin.rev_lt_rev.mpr h⟩
  have s : (∑ v, (Q v i).val) = n-1+d i := by rw [Fin.sum_univ_three]; exact total i
  unfold borda_score
  refine Eq.trans ?_ s
  refine sum_congr rfl fun v _ => ?_
  have e : (univ.filter fun j => P v i < P v j) =
      (univ.filter fun j => (Q v j).val < (Q v i).val) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,P,Equiv.trans_apply,
      Fin.revPerm_apply,Fin.rev_lt_rev]
    rfl
  rw [e,perm_card_val_lt]

end UnitFerrers
open UnitFerrers

theorem tournament_scores_unit_ballots_ferrers (p q : ℕ) (d : Fin (p+q) → ℕ)
    (hd : Monotone d) (L : Fin p → ℕ) (R : Fin q → ℕ)
    (al : Antitone L) (ar : Antitone R) (bl : ∀ i, L i ≤ q) (br : ∀ j, R j ≤ p)
    (shape : ∀ (i : Fin p) (j : Fin q), j.val < L i ↔ i.val < R j)
    (H K : ℕ → ℕ) (hl : Short p H) (hr : Short q K)
    (left : ∀ i : Fin p, d (i.castAdd q) + H i.val = i.val + L i + H (i.val+1))
    (right : ∀ j : Fin q, p + q - 1 + K j.val =
      j.val + d (j.rev.natAdd p) + R j + K (j.val+1)) :
    ∃ P : Fin 3 → Equiv.Perm (Fin (p+q)),
      (∀ i j, i ≠ j → ∃ v, P v i < P v j) ∧
      ∀ i, borda_score 3 (p+q) P i = p+q-1+d i := by
  obtain ⟨A,B,u⟩ := rank_pair_excursions_two p H hl.1 hl.2.1 hl.2.2
  obtain ⟨C,D,w⟩ := rank_pair_excursions_two q K hr.1 hr.2.1 hr.2.2
  let f (i : Fin p) := p-1-i.val + L i
  let g (j : Fin q) := p+j.val - R j
  have lf : StrictAnti f := by
    intro i k lt
    have := al lt.le
    unfold f
    omega
  have rg : StrictMono g := by
    intro j k lt
    have := ar lt.le
    have := br j
    unfold g
    omega
  obtain ⟨X,xl,xr⟩ := UnitFerrers.pack f g
    (fun i => by have := bl i; unfold f; omega) (fun j => by unfold g; omega)
    lf.injective rg.injective (fun i j => by
      have := shape i j
      have := br j
      unfold f g
      omega)
  obtain ⟨Y,yl,yr⟩ := UnitFerrers.pack (fun i => q+(A i).val) (fun j => q-1-(C j).val)
    (by intro i; omega) (by intro j; omega)
    (by intro i k e; dsimp only at e; apply A.injective; omega)
    (by intro j k e; dsimp only at e; apply C.injective; omega)
    (by intro i j; omega)
  obtain ⟨Z,zl,zr⟩ := UnitFerrers.pack (fun i => (B i).val) (fun j => p+q-1-(D j).val)
    (by intro i; omega) (by intro j; omega)
    (by intro i k e; dsimp only at e; apply B.injective; omega)
    (by intro j k e; dsimp only at e; apply D.injective; omega)
    (by intro i j; omega)
  apply UnitFerrers.ballots d X Y Z
  · apply UnitFerrers.cases
    · intro i
      apply UnitFerrers.cases
      · intro k ne
        simp only [Fin.lt_def,xl,yl,zl]
        rcases lt_or_gt_of_ne (show i ≠ k from fun e => ne (congrArg (Fin.castAdd q) e)) with h|h
        · exact .inl (lf h)
        have := hd (show k.castAdd q ≤ i.castAdd q from h.le)
        have := al h.le
        have := u i
        have := u k
        have := left i
        have := left k
        omega
      · intro j _
        exact .inr (.inl (by rw [Fin.lt_def,yr,yl]; omega))
    · intro j
      apply UnitFerrers.cases
      · intro i _
        exact .inr (.inr (by rw [Fin.lt_def,zl,zr]; omega))
      intro k ne
      simp only [Fin.lt_def,xr,yr,zr]
      rcases lt_or_gt_of_ne (show j ≠ k by rintro rfl; exact ne rfl) with h|h
      · have := hd (show k.rev.natAdd p ≤ j.rev.natAdd p by
          simp only [Fin.le_def,Fin.val_natAdd,Fin.val_rev]; omega)
        have := ar h.le
        have := w j
        have := w k
        have := right j
        have := right k
        omega
      exact .inl (rg h)
  apply UnitFerrers.cases
  · intro i
    rw [xl,yl,zl]
    have := u i
    have := left i
    unfold f
    omega
  intro j
  rw [xr,yr,zr]
  have := w j
  have := right j
  have := br j
  unfold g
  omega
