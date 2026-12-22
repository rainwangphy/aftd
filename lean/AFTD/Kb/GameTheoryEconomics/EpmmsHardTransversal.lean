import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue

/-!
# epmms_hard_transversal

Topic: fair_division   Node: 567e6de72330

Provenance: helper lemma. Helper for OP-3130. Compare arXiv:2612.06515 Section 6 and arXiv:2612.28336 Section 3. Insertion by two alternative deletions.

A hard partition with low bundles U and V in increasing value order and favorite C cannot admit the following description. Split the value of U into three real numbers a,d,g. Take three subsets b,e,h of V whose values sum to V, and three subsets c,f,i of C whose values sum to C. Interpret a subset as its value. The six sums abc, def, ghi, afh, bdi, ceg, each meaning addition of three entries, cannot all reach the value of the rejected bundle Y. In particular the two low bundles and the favorite cannot be three disjoint transversals of a three by three array of bundles whose row and column sums all reach Y.
-/

set_option maxHeartbeats 2200000
open E3130 E3130.Spare E3130.Obstacle Finset
namespace E3130.Obstacle
variable {n m : ℕ} {u : Fin n → Fin m → ℝ}
  {P Q R A B C X Y U V : Goods m} {a b c i : Fin n}

lemma hardAt.trade (d : hardAt u b U V C Y) (hu : ∀ k g, 0 ≤ u k g)
    (e : indexed a b c i) (sv : A ⊆ V) (sc : B ⊆ C)
    (l : worth (u b) Y ≤ worth (u b) V - worth (u b) A + worth (u b) B)
    (r : worth (u b) Y ≤ worth (u b) C - worth (u b) B + worth (u b) A) :
    False := by
  let L := (V \ A) ∪ B
  let R := (C \ B) ∪ A
  have cv : Disjoint C V := d.1.ab.bc.ab.dj
  have j : Disjoint (V \ A) B := (cv.symm.mono_left sdiff_subset).mono_right sc
  have k : Disjoint (C \ B) A := (cv.mono_left sdiff_subset).mono_right sv
  have l0 : worth (u b) Y ≤ worth (u b) L := by
    unfold L
    rw [worth_add _ j]
    linarith [worth_diff (u b) sv]
  have r0 : worth (u b) Y ≤ worth (u b) R := by
    unfold R
    rw [worth_add _ k]
    linarith [worth_diff (u b) sc]
  have dj : Disjoint L R := by
    apply disjoint_left.mpr
    intro g p q
    simp only [L,R,mem_union,mem_sdiff] at p q
    have ng : g ∈ C → g ∉ V := fun gg => disjoint_left.mp cv gg
    grind
  have eq : L ∪ R = C ∪ V := by
    ext g
    have va : g ∈ A → g ∈ V := @sv g
    have cb : g ∈ B → g ∈ C := @sc g
    simp only [L,R,mem_union,mem_sdiff]
    tauto
  have z := d.1.ab.bc.ab.replace dj eq
  have w := d.low hu e
  apply d.2.2.2.2.2
  rw [← eq]
  exact upperPair hu e b z (w.le.trans l0) (w.le.trans r0) l0 r0

lemma sixPrices (y p q a b c d e f g h i : ℝ)
    (p0 : p = a + d + g) (q0 : q = b + e + h)
    (pq : p ≤ q) (qy : q < y)
    (x1 : y ≤ a + b + c) (x2 : y ≤ d + e + f) (x3 : y ≤ g + h + i)
    (z1 : y ≤ a + f + h) (z2 : y ≤ b + d + i) (z3 : y ≤ c + e + g) :
    (y ≤ q - b + f ∧ y ≤ c + f + i - f + b) ∨
    (y ≤ q - e + i ∧ y ≤ c + f + i - i + e) ∨
    (y ≤ q - h + c ∧ y ≤ c + f + i - c + h) := by
  have r1 : y ≤ c + f + i - f + b := by linarith
  have r2 : y ≤ c + f + i - i + e := by linarith
  have r3 : y ≤ c + f + i - c + h := by linarith
  rcases le_or_gt y (q - b + f) with t|t
  · exact .inl ⟨t,r1⟩
  rcases le_or_gt y (q - e + i) with z|z
  · exact .inr (.inl ⟨z,r2⟩)
  exact .inr (.inr ⟨by linarith,r3⟩)
end E3130.Obstacle

theorem epmms_hard_transversal {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ k g, 0 ≤ u k g) (s k t l : Fin n) (idx : indexed s k t l)
    (U V C Y : Goods m) (bad : hardAt u k U V C Y) (le : worth (u k) U ≤ worth (u k) V)
    (a d g : ℝ) (b e h c f i : Goods m)
    (u0 : worth (u k) U = a+d+g)
    (b0 : b ⊆ V) (e0 : e ⊆ V) (h0 : h ⊆ V)
    (v0 : worth (u k) V = worth (u k) b + worth (u k) e + worth (u k) h)
    (c0 : c ⊆ C) (f0 : f ⊆ C) (i0 : i ⊆ C)
    (w0 : worth (u k) C = worth (u k) c + worth (u k) f + worth (u k) i)
    (x1 : worth (u k) Y ≤ a + worth (u k) b + worth (u k) c)
    (x2 : worth (u k) Y ≤ d + worth (u k) e + worth (u k) f)
    (x3 : worth (u k) Y ≤ g + worth (u k) h + worth (u k) i)
    (z1 : worth (u k) Y ≤ a + worth (u k) f + worth (u k) h)
    (z2 : worth (u k) Y ≤ worth (u k) b + d + worth (u k) i)
    (z3 : worth (u k) Y ≤ worth (u k) c + worth (u k) e + g) : False := by
  rcases sixPrices _ _ _ _ _ _ _ _ _ _ _ _ u0 v0 le (bad.flip.low hu idx)
      x1 x2 x3 z1 z2 z3 with r|r|r
  · exact bad.trade hu idx b0 f0 r.1 (w0.symm ▸ r.2)
  · exact bad.trade hu idx e0 i0 r.1 (w0.symm ▸ r.2)
  exact bad.trade hu idx h0 c0 r.1 (w0.symm ▸ r.2)
