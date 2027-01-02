import AFTD.Prelude
import AFTD.Kb.Tcs.UlamAnchorGapCoupling
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_short_degree

Topic: combinatorics   Node: 8a082865a9b1

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Compare shattering by orders in arXiv:2112.01946 and independent transversals in arXiv:1811.02687. See state/campaigns/ulam_anticode_conjecture/shatter-4048.md

For each permutation w on n labels, at most (t−1)^(2n) permutations share with w a longest common subsequence of length less than t.
-/

set_option maxHeartbeats 900000
open Finset UBound

namespace UPacked
variable {n t : ℕ}

lemma restore {a b w : Word n} (r : Fin n → Fin t)
    (eq : ∀ i, r (a i) = r (b i))
    (left : ∀ x y, r x = r y → pos w x < pos w y → pos a y < pos a x)
    (right : ∀ x y, r x = r y → pos w x < pos w y → pos b y < pos b x) : a = b := by
  classical
  by_contra ne
  let J := univ.filter fun i => a i ≠ b i
  have jn : J.Nonempty := by
    by_contra hn
    apply ne
    apply Equiv.ext
    intro i
    by_contra hi
    exact hn ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let i := J.min' jn
  have diff : a i ≠ b i := (mem_filter.mp (J.min'_mem jn)).2
  have l : pos a (a i) ≤ pos a (b i) := by
    have mem : a.symm (b i) ∈ J := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro h
      rw [Equiv.apply_symm_apply] at h
      exact diff (by simpa using (congrArg a (b.injective h)))
    have mn : i ≤ a.symm (b i) := J.min'_le _ mem
    unfold pos
    rw [Equiv.symm_apply_apply]
    exact mn
  have u : pos b (b i) ≤ pos b (a i) := by
    have mem : b.symm (a i) ∈ J := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro h
      rw [Equiv.apply_symm_apply] at h
      have e := a.injective h
      exact diff (by simpa using (congrArg b e))
    have mn : i ≤ b.symm (a i) := J.min'_le _ mem
    unfold pos
    rw [Equiv.symm_apply_apply]
    exact mn
  rcases lt_trichotomy (pos w (a i)) (pos w (b i)) with lt | e | gt
  · exact (left _ _ (eq i) lt).not_ge l
  · exact diff (w.symm.injective (Fin.ext e))
  · exact (right _ _ (eq i).symm gt).not_ge u

end UPacked

theorem ulam_short_degree {n t : ℕ} (w : Word n) :
    (univ.filter fun a : Word n => ulam_lcs n w a < t).card ≤ (t-1)^(2*n) := by
  classical
  let A := univ.filter fun a : Word n => ulam_lcs n w a < t
  have assign (a : A) : ∃ r : Fin n → Fin (t-1),
      ∀ x y, r x = r y → pos w x < pos w y → pos a.val y < pos a.val x := by
    have lt : ulam_lcs n w a.val < t := (mem_filter.mp a.property).2
    obtain ⟨r,hr,h⟩ := UGap.ranks w a.val (show ulam_lcs n w a.val ≤ t-1 by omega)
    exact ⟨fun x => ⟨r x,hr x⟩, fun x y e => h x y (congrArg Fin.val e)⟩
  choose r hr using assign
  let enc (a : A) := (r a,fun i => r a (a.val i))
  have inj : Function.Injective enc := by
    intro a b e
    obtain ⟨er,es⟩ := Prod.mk.inj e
    apply Subtype.ext
    apply UPacked.restore (w:=w) (r a)
    · intro i
      exact (congrFun es i).trans (congrFun er.symm _)
    · exact hr a
    rw [er]
    exact hr b
  have c := Fintype.card_le_of_injective enc inj
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at c
  rw [two_mul,pow_add]
  exact c
