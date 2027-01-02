import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFiveBlocks
import AFTD.Kb.Tcs.UlamBloomPlace
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ulam_triple_plan

Topic: combinatorics   Node: 039856b75517

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Use the five-list result ulam_five_blocks on a triple and the colored gap matching of ulam_peel_matching on the full support. See state/campaigns/ulam_anticode_conjecture/thick-4048.md

For distinct orders on three labels there is a fixed assignment of five source pieces to the five lists, with an involution of the four output gaps and a coloring by two colors. The first source gap is split. In each of the four merges of the five-list theorem, the two orders reverse each comparison within one color of marks, each same-color comparison of a piece with a mark, and the order of the destination gaps of same-color pieces.
-/

set_option maxHeartbeats 1800000
open UBound Finset UPacket

namespace UDeepSlots

noncomputable def gap {n : ℕ} (a : Word n) (R X : Pool n) (i : ℕ) : Pool n :=
  X.filter fun x => rk a R x = i

noncomputable def piece {n : ℕ} (a : Word n) (R : Pool n) (v x : Fin n) : ℕ :=
  if pos a x < pos a v then 0 else rk a R x + 1

lemma piece_mono {n : ℕ} {a : Word n} {R : Pool n} {v x y : Fin n}
    (h : pos a x ≤ pos a y) : piece a R v x ≤ piece a R v y := by
  unfold piece
  by_cases hx : pos a x < pos a v
  · rw [if_pos hx]
    exact Nat.zero_le _
  have hy : ¬ pos a y < pos a v := fun e => hx (h.trans_lt e)
  rw [if_neg hx, if_neg hy]
  exact Nat.add_le_add_right (rk_mono h) 1

lemma piece_gap {n : ℕ} {a : Word n} {R : Pool n} {v : Fin n}
    (h : rk a R v = 0) (x : Fin n) : piece a R v x - 1 = rk a R x := by
  unfold piece
  split
  · rename_i lt
    have := rk_mono (S := R) lt.le
    omega
  omega

lemma thick_sub {n L : ℕ} (a : Word n) (C R X : Pool n) (rc : R ⊆ C)
    (dis : Disjoint C X) (thick : ∀ i ≤ C.card, L ≤ (gap a C X i).card) :
    ∀ i ≤ R.card, L ≤ (gap a R X i).card := by
  clear dis
  intro i hi
  rcases hi.eq_or_lt with rfl | lt
  · refine (thick C.card le_rfl).trans (card_le_card ?_)
    intro x hx
    obtain ⟨xX, last⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨xX, ?_⟩
    have lower := (rank_delta a rc x).2
    have upper := rk_bound a R x
    omega
  -- Take the C-gap just before the R-label of rank i.
  have hit : ∃ y ∈ R, rk a R y = i := by
    by_contra! miss
    have eq : (R.filter fun y => rk a R y < i + 1) = (R.filter fun y => rk a R y < i) := by
      apply filter_congr
      intro y hy
      have := miss y hy
      omega
    have count := UBloom.initial_count a R (i + 1) lt
    rw [eq, UBloom.initial_count a R i lt.le] at count
    omega
  obtain ⟨y, _, ry⟩ := hit
  refine (thick (rk a C y) (rk_bound a C y)).trans (card_le_card ?_)
  intro x hx
  obtain ⟨xX, same⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨xX, ?_⟩
  rw [← ry]
  unfold rk
  apply congrArg Finset.card
  apply filter_congr
  intro z hz
  constructor
  · intro zx
    have lt := rk_strict (rc hz) zx
    rw [same] at lt
    exact pos_of_rk lt
  intro zy
  have lt := rk_strict (rc hz) zy
  rw [← same] at lt
  exact pos_of_rk lt

end UDeepSlots

open UDeepSlots

lemma ulam_thick_cuts {n L : ℕ} (a : Word n) (R X : Pool n)
    (dis : Disjoint R X) (thick : ∀ i ≤ R.card, 3*L ≤ (gap a R X i).card) :
    ∃ V ⊆ X, L ≤ V.card ∧ ∀ v ∈ V, rk a R v = 0 ∧
      ∀ i ≤ R.card + 1, L ≤ (X.filter fun x => piece a R v x = i).card := by
  clear dis
  let Z := gap a R X 0
  let P := Z.filter fun x => rk a Z x < L
  let T := Z.filter fun x => rk a Z x < 2*L
  have cz : 3*L ≤ Z.card := thick 0 (Nat.zero_le _)
  have cp : P.card = L := UBloom.initial_count a Z L (by omega)
  have ct : T.card = 2*L := UBloom.initial_count a Z (2*L) (by omega)
  have zx : Z ⊆ X := filter_subset _ _
  have tz : T ⊆ Z := filter_subset _ _
  have pt : P ⊆ T := by
    intro x hx
    obtain ⟨xz, low⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨xz, by omega⟩
  refine ⟨T \ P, fun x hx => zx (tz (mem_sdiff.mp hx).1), ?_, ?_⟩
  · rw [card_sdiff_of_subset pt, ct, cp]
    omega
  intro v hv
  obtain ⟨vt, vp⟩ := mem_sdiff.mp hv
  obtain ⟨vz, high⟩ := mem_filter.mp vt
  have low : L ≤ rk a Z v := le_of_not_gt fun h => vp (mem_filter.mpr ⟨vz,h⟩)
  have zero : rk a R v = 0 := (mem_filter.mp vz).2
  refine ⟨zero, ?_⟩
  intro i hi
  rcases i with _ | i
  · refine cp.ge.trans (card_le_card ?_)
    intro x hx
    obtain ⟨xz, small⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨zx xz, ?_⟩
    rw [piece, if_pos (pos_of_rk (small.trans_le low))]
  rcases i with _ | i
  · have tail : L ≤ (Z \ T).card := by
      rw [card_sdiff_of_subset tz, ct]
      omega
    refine tail.trans (card_le_card ?_)
    intro x hx
    obtain ⟨xz, xt⟩ := mem_sdiff.mp hx
    have large : 2*L ≤ rk a Z x := le_of_not_gt fun h => xt (mem_filter.mpr ⟨xz,h⟩)
    have vx := pos_of_rk (high.trans_le large)
    refine mem_filter.mpr ⟨zx xz, ?_⟩
    have first : rk a R x = 0 := (mem_filter.mp xz).2
    rw [piece, if_neg vx.not_gt, first]
  have many := thick (i+1) (by omega)
  refine (show L ≤ 3*L by omega).trans (many.trans (card_le_card ?_))
  intro x hx
  obtain ⟨xX, rank⟩ := mem_filter.mp hx
  have vx := pos_of_rk (show rk a R v < rk a R x by omega)
  refine mem_filter.mpr ⟨xX, ?_⟩
  rw [piece, if_neg vx.not_gt, rank]

set_option maxHeartbeats 1400000
open Finset UBound UFourGaps UPacket
noncomputable section
namespace UDeepSlots
variable {n d : ℕ}

structure Plan (p w : Word n) (R : Pool n) where
  f : Fin 5 → Fin 5
  g : Fin 4 → Fin 4
  r : Fin n → ℕ
  h : Fin 5 → ℕ
  fi : Function.Bijective f
  gi : Function.Involutive g
  rb : ∀ x ∈ R, r x < 2
  hb : ∀ i, h i < 2
  rev : ∀ x ∈ R, ∀ y ∈ R, r x = r y → pos p x < pos p y → pos w y < pos w x
  mix : ∀ e, ∀ x ∈ R, ∀ i : Fin 5, r x = h i →
    (rk p R x < i.val - 1 ↔ ¬ rk w R x < (g (merge e (f i))).val)
  dec : ∀ e, ∀ i j : Fin 5, i < j → h i = h j → g (merge e (f j)) < g (merge e (f i))

structure Labels (n d : ℕ) (X : Pool n) where
  x : Fin d → Fin n
  inj : Function.Injective x
  range : ∀ i, x i ∈ X
  onto : ∀ y ∈ X, ∃ i, x i = y

def mark (a : Word n) (R : Pool n) (v x : Fin n) : Fin 5 := Fin.ofNat 5 (piece a R v x)
def cell (b : Word n) (R : Pool n) (x : Fin n) : Fin 4 := Fin.ofNat 4 (rk b R x)

lemma mark_val {a : Word n} {R : Pool n} (rr : R.card = 3) (v x : Fin n) :
    (mark a R v x).val = piece a R v x := by
  have r := rk_bound a R x
  have e : piece a R v x < 5 := by unfold piece; split <;> omega
  exact Nat.mod_eq_of_lt e

lemma cell_val {b : Word n} {R : Pool n} (rr : R.card = 3) (x : Fin n) :
    (cell b R x).val = rk b R x := by
  have r := rk_bound b R x
  exact Nat.mod_eq_of_lt (by omega : rk b R x < 4)

variable {X R : Pool n} {p w : Word n}
def Fits (P : Plan p w R) (L : Labels n d X) (a : Word n) (v : Fin n) (u : Row d) : Prop :=
  Valid u ∧ (∀ i, u.1 i = P.f (mark a R v (L.x i))) ∧
    ∀ i j, u.1 i = u.1 j → (pos u.2 i < pos u.2 j ↔ pos a (L.x j) < pos a (L.x i))

def code (P : Plan p w R) (L : Labels n d X) (b : Word n) : Shape d :=
  liftCode (fun i => P.g (cell b R (L.x i))) (fun i => pos b (L.x i))

end UDeepSlots
end

open UBound UFourGaps Finset

namespace UDeepSlots

-- IN-4048, OP-4544, experiment 103359. The entries of m are the target
-- ranks of the three anchors in source order. Use explicit finite quantifiers
-- so that the five certificates reduce in the kernel.
private def tripleChecks (m : Fin 3 → Fin 3) (f : Fin 5 → Fin 5)
    (g : Fin 4 → Fin 4) (r : Fin 3 → ℕ) (h : Fin 5 → ℕ) : Prop :=
  (∀ i j, f i = f j → i = j) ∧
  (∀ i, g (g i) = i) ∧
  (∀ x, r x < 2) ∧
  (∀ i, h i < 2) ∧
  (∀ x y, r x = r y → x < y → m y < m x) ∧
  (∀ e x i, r x = h i →
    (x.val < i.val - 1 ↔ ¬ (m x).val < (g (merge e (f i))).val)) ∧
  (∀ e i j, i < j → h i = h j → g (merge e (f j)) < g (merge e (f i)))

private lemma tripleTable (m : Fin 3 → Fin 3) (inj : Function.Injective m)
    (dif : ¬ ∀ i, m i = i) :
    ∃ f g r h, tripleChecks m f g r h := by
  have cases3 : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 2 ∧ c = 1) ∨
      (a = 1 ∧ b = 0 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨
      (a = 2 ∧ b = 0 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 0) := by
    decide +kernel
  have repr : m = ![m 0, m 1, m 2] := by
    funext i
    fin_cases i <;> rfl
  have tab := cases3 (m 0) (m 1) (m 2) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide))
  rcases tab with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · exfalso
    apply dif
    rw [repr, a, b, c]
    decide +kernel
  · rw [repr, a, b, c]
    refine ⟨![2,4,0,3,1], ![0,1,2,3], ![0,1,1], ![0,1,0,1,1], ?_⟩
    unfold tripleChecks
    decide +kernel
  · rw [repr, a, b, c]
    refine ⟨![0,1,3,4,2], ![3,2,1,0], ![0,0,1], ![1,0,0,0,1], ?_⟩
    unfold tripleChecks
    decide +kernel
  · rw [repr, a, b, c]
    refine ⟨![0,1,3,2,4], ![3,2,1,0], ![0,1,0], ![1,0,0,1,0], ?_⟩
    unfold tripleChecks
    decide +kernel
  · rw [repr, a, b, c]
    refine ⟨![2,4,3,0,1], ![0,1,2,3], ![0,1,0], ![1,0,0,1,0], ?_⟩
    unfold tripleChecks
    decide +kernel
  · rw [repr, a, b, c]
    refine ⟨![0,1,2,3,4], ![3,2,1,0], ![0,1,1], ![0,1,0,1,1], ?_⟩
    unfold tripleChecks
    decide +kernel

end UDeepSlots

open UDeepSlots

theorem ulam_triple_plan {n : ℕ} (p w : Word n) (R : Pool n) (rr : R.card = 3)
    (dif : ¬ Same p w R) : Nonempty (UDeepSlots.Plan p w R) := by
  classical
  let idx (a : Word n) (x : Fin n) : Fin 3 := Fin.ofNat 3 (rk a R x)
  have val (a : Word n) (x : Fin n) (hx : x ∈ R) : (idx a x).val = rk a R x := by
    have sub := filter_subset (fun z => pos a z < pos a x) R
    have lt : rk a R x < R.card :=
      card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨x, hx, by simp⟩)
    rw [rr] at lt
    exact Nat.mod_eq_of_lt lt
  have ord (a : Word n) (x : Fin n) (hx : x ∈ R) (y : Fin n) (hy : y ∈ R) :
      idx a x < idx a y ↔ pos a x < pos a y := by
    change (idx a x).val < (idx a y).val ↔ _
    rw [val a x hx, val a y hy]
    exact rk_lt hx hy
  have one (a : Word n) : Set.InjOn (idx a) ↑R := by
    intro x hx y hy eq
    rcases lt_trichotomy (pos a x) (pos a y) with lt | e | gt
    · exact (((ord a x hx y hy).mpr lt).ne eq).elim
    · exact pos_inj a e
    · exact (((ord a y hy x hx).mpr gt).ne eq.symm).elim
  have hit (i : Fin 3) : ∃ x ∈ R, idx p x = i := by
    have lt : i.val < R.card := by rw [rr]; exact i.isLt
    by_contra! miss
    have eq : (R.filter fun y => rk p R y < i.val + 1) =
        (R.filter fun y => rk p R y < i.val) := by
      apply filter_congr
      intro y hy
      have ne : rk p R y ≠ i.val := fun e =>
        miss y hy (Fin.ext ((val p y hy).trans e))
      omega
    have cnt := UBloom.initial_count p R (i.val + 1) lt
    rw [eq, UBloom.initial_count p R i.val lt.le] at cnt
    omega
  choose lab mem rank using hit
  let m (i : Fin 3) := idx w (lab i)
  have inj : Function.Injective m := by
    intro i j eq
    have e : lab i = lab j := one w (mem i) (mem j) eq
    exact (rank i).symm.trans ((congrArg (idx p) e).trans (rank j))
  have link (x : Fin n) (hx : x ∈ R) : m (idx p x) = idx w x :=
    congrArg (idx w) (one p (mem (idx p x)) hx (rank (idx p x)))
  have different : ¬ ∀ i, m i = i := by
    intro same
    apply dif
    intro x hx y hy
    have agree (z : Fin n) (hz : z ∈ R) : idx w z = idx p z :=
      (link z hz).symm.trans (same _)
    rw [← ord p x hx y hy, ← ord w x hx y hy, agree x hx, agree y hy]
  obtain ⟨f, g, r, h, fi, gi, rb, hb, rev, mix, dec⟩ := tripleTable m inj different
  have bij : Function.Bijective f := Finite.injective_iff_bijective.mp (fun {_ _} => fi _ _)
  refine ⟨⟨f, g, fun x => r (idx p x), h, bij, gi, fun x _ => rb (idx p x),
    hb, ?_, ?_, dec⟩⟩
  · intro x hx y hy eq lt
    have step := rev (idx p x) (idx p y) eq ((ord p x hx y hy).mpr lt)
    rw [link x hx, link y hy] at step
    exact (ord w y hy x hx).mp step
  · intro e x hx i eq
    have step := mix e (idx p x) i eq
    rw [link x hx, val p x hx, val w x hx] at step
    exact step
