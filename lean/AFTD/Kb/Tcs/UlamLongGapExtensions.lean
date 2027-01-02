import AFTD.Prelude
import AFTD.Kb.Tcs.UlamBloomPlace
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamBloomTwo

/-!
# ulam_long_gap_extensions

Topic: combinatorics   Node: a1fc86b5feb7

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Use the five-list result ulam_five_blocks on a triple and the colored gap matching of ulam_peel_matching on the full support. See state/campaigns/ulam_anticode_conjecture/thick-4048.md

Let C and X be disjoint sets covering the labels of a permutation. Let R be a subset of C and suppose b and w have the same order on R. If each gap of R in b contains at least |C| times L letters of X, there are at least L^(|C|−|R|) permutations agreeing with w on C and with b on R union X.
-/

set_option maxHeartbeats 1800000
open Finset UBound
open scoped Classical

namespace UReinsert

open UPacket
variable {n L : ℕ}

-- Each bin of X comes just before the R letter of the same rank, if present.
noncomputable def earlier (b : Word n) (R X : Pool n) (i : ℕ) : Pool n :=
  (R ∪ X).filter fun z => rk b R z < i

noncomputable def bin (b : Word n) (R X : Pool n) (i : ℕ) : Pool n :=
  X.filter fun z => rk b R z = i

lemma separate (b : Word n) (R X : Pool n) (i : ℕ) :
    Disjoint (earlier b R X i) (bin b R X i) := by
  refine disjoint_left.mpr fun z hz he => ?_
  exact (mem_filter.mp hz).2.ne (mem_filter.mp he).2

lemma capacity (b : Word n) (R X : Pool n) (i : ℕ) :
    (earlier b R X i).card + (bin b R X i).card ≤ (R ∪ X).card := by
  rw [← card_union_of_disjoint (separate b R X i)]
  unfold earlier bin
  exact card_le_card (union_subset (filter_subset _ _)
    ((filter_subset _ _).trans subset_union_right))

lemma rk_here {a b : Word n} {S : Pool n} (same : Same a b S)
    {x : Fin n} (hx : x ∈ S) : rk a S x = rk b S x := by
  unfold rk
  exact congrArg Finset.card (filter_congr fun y hy => same y hy x hx)

lemma anchor_left (b : Word n) (R X : Pool n) (i : ℕ) (j : Fin n) (hj : j ∈ R)
    (lt : rk b R j < i) : rk b (R ∪ X) j < (earlier b R X i).card := by
  have sub : ((R ∪ X).filter fun z => pos b z < pos b j) ⊆ earlier b R X i := by
    intro z hz
    obtain ⟨mem, before⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem,lt_of_le_of_lt (rk_mono before.le) lt⟩
  exact card_lt_card ((ssubset_iff_of_subset sub).mpr
    ⟨j,mem_filter.mpr ⟨mem_union_left X hj,lt⟩,by simp⟩)

lemma anchor_right (b : Word n) (R X : Pool n) (dis : Disjoint R X)
    (i : ℕ) (j : Fin n) (hj : j ∈ R) (le : i ≤ rk b R j) :
    (earlier b R X i).card + (bin b R X i).card ≤ rk b (R ∪ X) j := by
  rw [← card_union_of_disjoint (separate b R X i)]
  unfold rk
  apply card_le_card
  intro z hz
  rcases mem_union.mp hz with h|h
  · obtain ⟨mem,lt⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem,pos_of_rk (lt.trans_le le)⟩
  obtain ⟨zx,eq⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨mem_union_right R zx,?_⟩
  rcases lt_trichotomy (pos b z) (pos b j) with lt|same|lt
  · exact lt
  · exact (disjoint_left.mp dis hj (pos_inj b same ▸ zx)).elim
  exact ((eq.le.trans le).not_gt (rk_strict hj lt)).elim

lemma gap {a b w : Word n} {R X : Pool n} (dis : Disjoint R X)
    (same : Same a b (R ∪ X)) (eq : Same b w R) (y : Fin n)
    (lo : (earlier b R X (rk w R y)).card ≤ rk a (R ∪ X) y)
    (hi : rk a (R ∪ X) y < (earlier b R X (rk w R y)).card + (bin b R X (rk w R y)).card)
    (j : Fin n) (hj : j ∈ R) : pos a j < pos a y ↔ pos w j < pos w y := by
  have js := mem_union_left X hj
  constructor
  · intro lt
    apply pos_of_rk (S := R)
    rw [← rk_here eq hj]
    by_contra! ge
    have step := rk_strict js lt
    rw [rk_here same js] at step
    exact (step.trans hi).not_ge (anchor_right b R X dis _ j hj ge)
  intro lt
  apply pos_of_rk (S := R ∪ X)
  rw [rk_here same js]
  have step := rk_strict hj lt
  rw [← rk_here eq hj] at step
  exact (anchor_left b R X _ j hj step).trans_le lo

lemma offset_lt {j k u : ℕ} (lt : j < k) (small : u < L) :
    j * L + u < k * L := by
  have le := Nat.mul_le_mul_right L (show j + 1 ≤ k from lt)
  rw [Nat.add_mul,Nat.one_mul] at le
  omega

-- Reserve a separate run of L cuts in the designated bin for each C rank.
noncomputable def start (w b : Word n) (C R X : Pool n) (L : ℕ) (y : Fin n) : ℕ :=
  (earlier b R X (rk w R y)).card + rk w C y * L

lemma place (w b : Word n) (C R X : Pool n) (rc : R ⊆ C) (dis : Disjoint C X)
    (eq : Same b w R)
    (long : ∀ i ≤ R.card, C.card * L ≤ (X.filter fun x => rk b R x = i).card)
    (e : Fin n → ℕ) (small : ∀ y ∈ C \ R, e y < L) :
    ∃ a : Word n, Same a w C ∧ Same a b (R ∪ X) ∧
      ∀ y ∈ C \ R, rk a (R ∪ X) y = start w b C R X L y + e y := by
  let cut (y : Fin n) := start w b C R X L y + e y
  have bounds (y : Fin n) (hy : y ∈ C \ R) :
      (earlier b R X (rk w R y)).card ≤ cut y ∧
      cut y < (earlier b R X (rk w R y)).card + (bin b R X (rk w R y)).card := by
    have lt : rk w C y < C.card := by
      unfold rk
      have sub := filter_subset (fun z => pos w z < pos w y) C
      exact card_lt_card ((ssubset_iff_of_subset sub).mpr
        ⟨y,(mem_sdiff.mp hy).1,by simp⟩)
    have space : rk w C y * L + e y < (bin b R X (rk w R y)).card :=
      (offset_lt lt (small y hy)).trans_le (long _ (rk_bound w R y))
    unfold cut start
    omega
  have le (y : Fin n) (hy : y ∈ C \ R) : cut y ≤ (R ∪ X).card :=
    (bounds y hy).2.le.trans (capacity b R X _)
  let v : Word n := Fin.revPerm.trans w
  have flip (x y : Fin n) : pos v y < pos v x ↔ pos w x < pos w y := by
    change (w.symm y).rev < (w.symm x).rev ↔ w.symm x < w.symm y
    exact Fin.rev_lt_rev
  have mono (x : Fin n) (hx : x ∈ C \ R) (y : Fin n) (_ : y ∈ C \ R)
      (lt : pos v y < pos v x) : cut x ≤ cut y := by
    have before := (flip x y).mp lt
    have sub : earlier b R X (rk w R x) ⊆ earlier b R X (rk w R y) := by
      intro z hz
      obtain ⟨mem,hz⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem,hz.trans_le (rk_mono before.le)⟩
    have first := card_le_card sub
    have second := offset_lt (rk_strict (mem_sdiff.mp hx).1 before) (small x hx)
    unfold cut start
    omega
  have ds : Disjoint (R ∪ X) (C \ R) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨xc,xr⟩ := mem_sdiff.mp hy
    exact disjoint_left.mp dis xc ((mem_union.mp hx).resolve_left xr)
  obtain ⟨a,same,order,placed⟩ :=
    ulam_bloom_place b v (R ∪ X) (C \ R) (R ∪ X) ds Subset.rfl cut le mono
  have val : ∀ y ∈ C \ R, rk a (R ∪ X) y = cut y := placed
  have mixed (j : Fin n) (hj : j ∈ R) (y : Fin n) (hy : y ∈ C \ R) :
      pos a j < pos a y ↔ pos w j < pos w y := by
    have bd := bounds y hy
    rw [← val y hy] at bd
    exact gap (dis.mono rc (Subset.refl X)) same eq y bd.1 bd.2 j hj
  refine ⟨a,?_,same,val⟩
  intro x hx y hy
  by_cases xr : x ∈ R
  · by_cases yr : y ∈ R
    · exact ((same.mono subset_union_left).trans eq) x xr y yr
    exact mixed x xr y (mem_sdiff.mpr ⟨hy,yr⟩)
  have xd := mem_sdiff.mpr ⟨hx,xr⟩
  by_cases yr : y ∈ R
  · have rel := mixed y yr x xd
    have na : pos a x ≠ pos a y := fun h => xr (pos_inj a h ▸ yr)
    have nw : pos w x ≠ pos w y := fun h => xr (pos_inj w h ▸ yr)
    omega
  exact (order x xd y (mem_sdiff.mpr ⟨hy,yr⟩)).trans (flip x y)

end UReinsert

open UReinsert

theorem ulam_long_gap_extensions {n L : ℕ} (w b : Word n) (C R X : Pool n)
    (rc : R ⊆ C) (dis : Disjoint C X) (cover : C ∪ X = univ) (eq : Same b w R)
    (long : ∀ i ≤ R.card, C.card * L ≤ (X.filter fun x => rk b R x = i).card) :
    L ^ (C.card-R.card) ≤
      ((univ : Fam n).filter fun a => Same a w C ∧ Same a b (R ∪ X)).card := by
  clear cover
  have codes (c : ↥(C \ R) → Fin L) :
      ∃ a : Word n, Same a w C ∧ Same a b (R ∪ X) ∧
        ∀ y : ↥(C \ R), rk a (R ∪ X) y = start w b C R X L y + (c y).val := by
    let e (y : Fin n) := if h : y ∈ C \ R then (c ⟨y,h⟩).val else 0
    have small (y : Fin n) (hy : y ∈ C \ R) : e y < L := by
      simp only [e,dif_pos hy]
      exact (c ⟨y,hy⟩).isLt
    obtain ⟨a,aw,ab,val⟩ := UReinsert.place w b C R X rc dis eq long e small
    refine ⟨a,aw,ab,fun y => ?_⟩
    simpa only [e,dif_pos y.property] using val y y.property
  choose build good using codes
  have inj : Function.Injective build := by
    intro c d h
    funext y
    apply Fin.ext
    have val := (good c).2.2 y
    rw [h,(good d).2.2 y] at val
    exact (Nat.add_left_cancel val).symm
  have raw : (univ : Finset (↥(C \ R) → Fin L)).card ≤
      ((univ : Fam n).filter fun a => Same a w C ∧ Same a b (R ∪ X)).card :=
    card_le_card_of_injOn build
      (fun c _ => mem_filter.mpr ⟨mem_univ _,(good c).1,(good c).2.1⟩) inj.injOn
  simpa only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
    card_sdiff_of_subset rc] using raw
