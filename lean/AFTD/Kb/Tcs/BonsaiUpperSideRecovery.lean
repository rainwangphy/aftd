import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiRawDeweightWindow
import AFTD.Kb.Tcs.BonsaiSingleStretchRecognition
import AFTD.Kb.Tcs.BonsaiSingleStretchWindow
import AFTD.Kb.Tcs.BonsaiHookRowPunctureWindow
import AFTD.Kb.Tcs.BonsaiLeafPolynomialWindow
import AFTD.Kb.Tcs.BonsaiHookTwoSizes
import AFTD.Kb.Tcs.BonsaiDescendants
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.BonsaiHookRow
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.BonsaiFringeCount

/-!
# bonsai_upper_side_recovery

Topic: combinatorics   Node: 08d4cd8c4213

Provenance: original. Related work: OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2386. Experiments 69910 and 69922. Uses bonsai_raw_deweight_window and the bounded leaf polynomial window.

For every natural L there exists a positive natural C such that the following holds for all natural n,k. Assume 2*(C*(k+1)) < n and 2*L*2^(4*L)*(C*(k+1)+1)^(2*L*(L+1)) < n−C*(k+1). Let A and B be relations on Fin n satisfying is_bonsai_ancestor_order. Assume A has at most L leaves (vertices x with A x y implying x=y for every y) and bonsai_hook_moment A (n−i) equals bonsai_hook_moment B (n−i) for every natural i ≤ C*(k+1). Write D_A(x) for bonsai_descendants A x, and similarly D_B. For every x,y with n−k ≤ |D_A(x)|, |D_A(x)|+1 < |D_A(y)| and no z having |D_A(z)| strictly between those two sizes, there exist p,q with |D_B(p)|=|D_A(x)| and |D_B(q)|=|D_A(y)| such that the following holds. Let U be D_A(y) with y and D_A(x) removed and V be D_B(q) with q and D_B(p) removed. There exists f from Fin n to Fin n bijective from U onto V such that for every i,j in U, A i j holds if and only if B (f i) (f j) holds.
-/

theorem bonsai_upper_side_recovery (L : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {n k : ℕ}, 2*(C*(k+1)) < n →
      2*L*2^(4*L)*(C*(k+1)+1)^(2*L*(L+1)) < n-C*(k+1) →
      ∀ A B : Fin n → Fin n → Prop,
      is_bonsai_ancestor_order A → is_bonsai_ancestor_order B →
      {x | ∀ y, A x y → x=y}.ncard ≤ L →
      (∀ i ≤ C*(k+1), bonsai_hook_moment A (n-i) = bonsai_hook_moment B (n-i)) →
      ∀ x y : Fin n, n-k ≤ (bonsai_descendants A x).card →
        (bonsai_descendants A x).card+1 < (bonsai_descendants A y).card →
        (∀ z, (bonsai_descendants A x).card < (bonsai_descendants A z).card →
          (bonsai_descendants A z).card < (bonsai_descendants A y).card → False) →
        ∃ p q : Fin n, (bonsai_descendants A x).card = (bonsai_descendants B p).card ∧
          (bonsai_descendants A y).card = (bonsai_descendants B q).card ∧
          let U := (bonsai_descendants A y).erase y \ bonsai_descendants A x
          let V := (bonsai_descendants B q).erase q \ bonsai_descendants B p
          ∃ f : Fin n → Fin n, Set.BijOn f (↑U) (↑V) ∧
            ∀ i ∈ U, ∀ j ∈ U, A i j ↔ B (f i) (f j) := by
  let C := BonsaiDepth.factor L^(2*L+2)
  have cp : 0<C := pow_pos (by unfold BonsaiDepth.factor; positivity) _
  refine ⟨C,cp,?_⟩
  intro n k hn large A B ha hb a h x y lo hi na
  have c : C*(k+1) = BonsaiDepth.cap L k := Nat.mul_comm _ _
  have j := Nat.le_mul_of_pos_left (k+1) cp
  have b := (BonsaiRecognize.leafEq ha hb (by omega) (h 1 (by omega))).symm.le.trans a
  have raw := bonsai_leaf_polynomial_window ha hb a b large h
  have t (A : Fin n → Fin n → Prop) :
      {x | ∀ y, A x y → x=y}.ncard = (BonsaiLeaf.tips A Finset.univ).card := by
    rw [←Set.ncard_coe_finset]
    congr 1
    ext
    simp [BonsaiLeaf.tips]
  rw [t] at a b
  rw [c] at hn raw j
  have u : ∀ i, n-BonsaiDepth.cap L k ≤ i → i ≤ n →
      bonsai_hook_row A i = bonsai_hook_row B i := by
    intro i s r
    have f := raw (n-i) (by omega)
    rwa [Nat.sub_sub_self r] at f
  have w (v) (hv : n-k ≤ (bonsai_descendants A v).card) :
      ∃ t, (bonsai_descendants A v).card = (bonsai_descendants B t).card := by
    have m : (bonsai_descendants A v).card ≤ n := BonsaiRecognize.le A v
    have q := (bonsai_hook_row_puncture_window u _ (by omega) m).1
    have r : BonsaiRecognize.occurs B (bonsai_descendants A v).card :=
      (BonsaiRecognize.fringe B _).mpr (by rw [←q]; exact (BonsaiRecognize.fringe A _).mp ⟨v,rfl⟩)
    obtain ⟨t,z⟩ := r
    exact ⟨_,z.symm⟩
  obtain ⟨p,px⟩ := w x lo
  obtain ⟨q,qy⟩ := w y (by omega)
  refine ⟨p,q,px,qy,?_⟩
  have e := (BonsaiDepth.deweight ha hb a b hn u).2 x y p q lo hi na px qy
  have z := congrArg Polynomial.natDegree e
  rw [(BonsaiLong.fd ha _).2,(BonsaiLong.fd hb _).2] at z
  exact BonsaiLong.forestIso ha hb z e
