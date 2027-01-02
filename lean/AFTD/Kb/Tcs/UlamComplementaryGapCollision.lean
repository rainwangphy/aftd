import AFTD.Prelude
import AFTD.Kb.Tcs.UlamPacketPair
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamRankTail

/-!
# ulam_complementary_gap_collision

Topic: combinatorics   Node: ee8b1346f843

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/cyclic-3959.md

Let S be a pool of marks, a and b two words with UBound.Same a b S and S.card + 1 ≤ ulam_lcs n a b. Fix a natural j. Suppose that for all x and y outside S with rk a S x = rk a S y and rk b S x = rk b S y, pos a x < pos a y implies pos b y < pos b x. Then it is impossible that for every x outside S, rk a S x = j iff rk b S x ≠ j.
-/

namespace UGapMatch
open Finset UBound UPacket
variable {n : ℕ} {a b : Word n} {S L : Pool n}

-- Exactly one gap equals j. Delete j from the numbering of the other gaps.
def charge (j r s : ℕ) : ℕ :=
  if r+s < j+j then r+s-j else r+s-j-1

lemma between {j r s : ℕ} (axis : r = j ↔ s ≠ j) :
    (r ≤ charge j r s ∧ charge j r s < s) ∨
    (s ≤ charge j r s ∧ charge j r s < r) := by
  unfold charge
  split <;> omega

lemma increasing {j r s u v : ℕ} (axis : r = j ↔ s ≠ j)
    (axis' : u = j ↔ v ≠ j) (lt : r+s < u+v) :
    charge j r s < charge j u v := by
  unfold charge
  split_ifs <;> omega

lemma full_rank (a : Word n) (S : Pool n) : S.image (rk a S) = range S.card := by
  have inj : Set.InjOn (rk a S) (S : Set (Fin n)) := by
    intro y hy z hz he
    rcases lt_trichotomy (pos a y) (pos a z) with h|h|h
    · exact (((rk_lt (a := a) hy hz).mpr h).ne he).elim
    · exact pos_inj a h
    exact (((rk_lt (a := a) hz hy).mpr h).ne he.symm).elim
  apply eq_of_subset_of_card_le
  · refine image_subset_iff.mpr fun y hy => mem_range.mpr ?_
    have sub := filter_subset (fun z => pos a z < pos a y) S
    exact card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨y,hy,by simp⟩)
  rw [card_range,card_image_of_injOn inj]

lemma missing (co : Same a b S) (keep : Same a b L) {x : Fin n} (xl : x ∈ L)
    {j : ℕ} (axis : rk a S x = j ↔ rk b S x ≠ j) :
    charge j (rk a S x) (rk b S x) ∈ (S \ L).image (rk a S) := by
  have sep := between axis
  have mem : charge j (rk a S x) (rk b S x) ∈ S.image (rk a S) := by
    rw [full_rank,mem_range]
    rcases sep with h|h
    · exact h.2.trans_le (rk_bound b S x)
    · exact h.2.trans_le (rk_bound a S x)
  obtain ⟨y,ys,eq⟩ := mem_image.mp mem
  refine mem_image.mpr ⟨y,mem_sdiff.mpr ⟨ys,?_⟩,eq⟩
  intro yl
  have sameRank : rk a S y = rk b S y := by
    unfold rk
    exact congrArg Finset.card (filter_congr fun z zs => co z zs y ys)
  have edge := keep y yl x xl
  rcases sep with h|h
  · have lt : pos b y < pos b x := pos_of_rk (S:=S) (by omega)
    have := rk_strict (a:=a) ys (edge.mpr lt)
    omega
  · have lt : pos a y < pos a x := pos_of_rk (S:=S) (by omega)
    have := rk_strict (a:=b) ys (edge.mp lt)
    omega

lemma bound (co : Same a b S) (keep : Same a b L) (j : ℕ)
    (rev : ∀ x ∉ S, ∀ y ∉ S, rk a S x = rk a S y → rk b S x = rk b S y →
      pos a x < pos a y → pos b y < pos b x)
    (axis : ∀ x ∉ S, rk a S x = j ↔ rk b S x ≠ j) :
    L.card ≤ S.card := by
  let f := fun x => charge j (rk a S x) (rk b S x)
  have strict (x : Fin n) (hx : x ∈ L \ S) (y : Fin n) (hy : y ∈ L \ S)
      (lt : pos a x < pos a y) : f x < f y := by
    obtain ⟨xl,xs⟩ := mem_sdiff.mp hx
    obtain ⟨yl,ys⟩ := mem_sdiff.mp hy
    have lt' := (keep x xl y yl).mp lt
    have left := rk_mono (S:=S) lt.le
    have right := rk_mono (S:=S) lt'.le
    apply increasing (axis x xs) (axis y ys)
    by_contra! no
    exact lt'.asymm (rev x xs y ys (by omega) (by omega) lt)
  have inj : Set.InjOn f ↑(L \ S) := by
    intro x hx y hy he
    rcases lt_trichotomy (pos a x) (pos a y) with lt|eq|gt
    · exact ((strict x hx y hy lt).ne he).elim
    · exact pos_inj a eq
    exact ((strict y hy x hx gt).ne he.symm).elim
  have sub : (L \ S).image f ⊆ (S \ L).image (rk a S) := by
    apply image_subset_iff.mpr
    intro x hx
    obtain ⟨xl,xs⟩ := mem_sdiff.mp hx
    exact missing co keep xl (axis x xs)
  have le : (L \ S).card ≤ (S \ L).card := by
    rw [← card_image_of_injOn inj]
    exact (card_le_card sub).trans card_image_le
  have first := card_sdiff_add_card_inter L S
  have second := card_sdiff_add_card_inter S L
  rw [inter_comm S L] at second
  omega

end UGapMatch
open Finset UBound

theorem ulam_complementary_gap_collision {n : ℕ} {S : Pool n} {a b : Word n}
    (co : Same a b S) (long : S.card+1 ≤ ulam_lcs n a b) (j : ℕ)
    (rev : ∀ x ∉ S, ∀ y ∉ S, rk a S x = rk a S y → rk b S x = rk b S y →
      pos a x < pos a y → pos b y < pos b x) :
    ¬ (∀ x ∉ S, rk a S x = j ↔ rk b S x ≠ j) := by
  intro axis
  obtain ⟨D,du,dc,keep⟩ := deletion a b univ
  have le := UGapMatch.bound co keep j rev axis
  have lim : ulam_lcs n a b ≤ n := by
    unfold ulam_lcs
    exact Finset.sup_le fun X _ => by simpa using card_le_univ X
  rw [card_sdiff_of_subset du,card_univ,Fintype.card_fin] at le
  rw [dist_univ] at dc
  omega
