import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTriplePlan
import AFTD.Kb.Tcs.UlamPeelOpposite
import AFTD.Kb.Tcs.UlamPeelColors
import AFTD.Kb.Tcs.UlamFiveBlocks
import AFTD.Kb.Tcs.UlamBloomPlace
import AFTD.Kb.Tcs.UlamTransitiveChartCount
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamBloomTwo

/-!
# ulam_five_conflict

Topic: combinatorics   Node: 10cd09ab1d08

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Use the five-list result ulam_five_blocks on a triple and the colored gap matching of ulam_peel_matching on the full support. See state/campaigns/ulam_anticode_conjecture/thick-4048.md

Take a source permutation and a triple of marked labels. Split its first marked gap before an ordinary label, form the five reversed pieces according to a triple plan, and merge two of them by the specified rule. If a target realizes the other marked order, the designated destination gaps and the reversal inside each piece, the two orders on the triple together with the ordinary labels have common length at most two.
-/

set_option maxHeartbeats 1800000
open Finset UBound UFourGaps UPacket

namespace UDeepSlots

lemma fits_exists {n d : ℕ} {R X : Pool n} {p w : Word n}
    (P : Plan p w R) (L : Labels n d X) (a : Word n) (v : Fin n) :
    ∃ u, Fits P L a v u := by
  let c (i : Fin d) := P.f (mark a R v (L.x i))
  let priority (i : Fin d) := (c i).val * (n+1) + (n - pos a (L.x i))
  obtain ⟨b,hb⟩ := UChart.realizing priority
  have inc (i j : Fin d) (lt : c i < c j) : pos b i < pos b j := by
    apply hb
    have block := Nat.mul_le_mul_right (n+1) (show (c i).val + 1 ≤ (c j).val from lt)
    rw [Nat.add_mul,Nat.one_mul] at block
    unfold priority
    omega
  have rev (i j : Fin d) (eq : c i = c j) (lt : pos a (L.x j) < pos a (L.x i)) :
      pos b i < pos b j := by
    apply hb
    have bound : pos a (L.x i) < n := (a.symm (L.x i)).isLt
    unfold priority
    rw [eq]
    omega
  refine ⟨(c,b),inc,fun _ => rfl,?_⟩
  change ∀ i j, c i = c j → (pos b i < pos b j ↔ pos a (L.x j) < pos a (L.x i))
  intro i j eq
  refine ⟨fun lt => ?_,rev i j eq⟩
  apply lt_of_le_of_ne (le_of_not_gt (fun gt => lt.asymm (rev j i eq.symm gt)))
  intro e
  exact lt.ne (congrArg (pos b) (L.inj (pos_inj a e)).symm)

end UDeepSlots

open UDeepSlots

lemma ulam_cut_recovery {n d : ℕ} {R X : Pool n} {p w a a' : Word n}
    {P : Plan p w R} {L : Labels n d X} {v v' : Fin n} {u : Row d}
    (rr : R.card = 3) (dis : Disjoint R X) (co : Same a a' R)
    (vx : v ∈ X) (vx' : v' ∈ X) (zero : rk a R v = 0) (zero' : rk a' R v' = 0)
    (fit : Fits P L a v u) (fit' : Fits P L a' v' u) :
    Same a a' (R ∪ X) ∧ v = v' := by
  clear dis
  have piece_eq (x) (hx : x ∈ X) : piece a R v x = piece a' R v' x := by
    obtain ⟨i,rfl⟩ := L.onto x hx
    rw [← mark_val (a := a) rr v (L.x i), ← mark_val (a := a') rr v' (L.x i)]
    exact congrArg Fin.val (P.fi.1 ((fit.2.1 i).symm.trans (fit'.2.1 i)))
  have rk_eq (x) (hx : x ∈ X) : rk a R x = rk a' R x := by
    rw [← piece_gap zero x, ← piece_gap zero' x, piece_eq x hx]
  have test (x) (hx : x ∈ R) (y) (hy : y ∈ X) :
      pos a x < pos a y ↔ pos a' x < pos a' y := by
    rw [UPeel.before hx, UPeel.before hx a', rk_eq y hy, UPeel.rank_eq co Subset.rfl hx]
  have mix (x) (hx : x ∈ X) (y) (hy : y ∈ X)
      (lt : pos a x < pos a y) (gt : pos a' y < pos a' x) : False := by
    have le := piece_mono (v := v) (R := R) lt.le
    have ge := piece_mono (v := v') (R := R) gt.le
    rw [← piece_eq x hx, ← piece_eq y hy] at ge
    have block := le.antisymm ge
    obtain ⟨i,rfl⟩ := L.onto x hx
    obtain ⟨j,rfl⟩ := L.onto y hy
    have eq : u.1 i = u.1 j := by
      rw [fit.2.1 i,fit.2.1 j]
      apply congrArg P.f
      apply Fin.ext
      rw [mark_val rr,mark_val rr]
      exact block
    exact ((fit.2.2 j i eq.symm).mpr lt).asymm ((fit'.2.2 i j eq).mpr gt)
  have same : Same a a' (R ∪ X) := by
    have one (x) (hx : x ∈ R ∪ X) (y) (hy : y ∈ R ∪ X)
        (lt : pos a x < pos a y) (gt : pos a' y < pos a' x) : False := by
      rcases mem_union.mp hx with xr|xx <;> rcases mem_union.mp hy with yr|yx
      · exact gt.asymm ((co _ xr _ yr).mp lt)
      · exact gt.asymm ((test _ xr _ yx).mp lt)
      · exact lt.asymm ((test _ yr _ xx).mpr gt)
      exact mix _ xx _ yx lt gt
    intro x hx y hy
    exact ⟨fun lt => lt_of_le_of_ne (le_of_not_gt (one _ hx _ hy lt))
        (fun h => lt.ne (congrArg (pos a) (pos_inj a' h))),
      fun gt => lt_of_le_of_ne (le_of_not_gt (fun lt => one _ hy _ hx lt gt))
        (fun h => gt.ne (congrArg (pos a') (pos_inj a h)))⟩
  refine ⟨same,?_⟩
  have a1 : pos a' v' ≤ pos a' v := by
    have e := piece_eq v vx
    unfold piece at e
    split_ifs at e <;> omega
  have a2 : pos a v ≤ pos a v' := by
    have e := piece_eq v' vx'
    unfold piece at e
    split_ifs at e <;> omega
  apply pos_inj a
  exact a2.antisymm (le_of_not_gt fun lt => a1.not_gt
    ((same v (mem_union_right _ vx) v' (mem_union_right _ vx')).mp lt))

open Finset UBound UFourGaps

namespace UDeepSlots

lemma code_same {n d : ℕ} {R X : Pool n} {p w a b : Word n}
    (P : Plan p w R) (D : Labels n d X) (same : Same a b (R ∪ X)) :
    UDeepSlots.code P D a = UDeepSlots.code P D b := by
  have mem (i : Fin d) : D.x i ∈ R ∪ X := mem_union_right R (D.range i)
  have cells : (fun i => P.g (cell a R (D.x i))) = (fun i => P.g (cell b R (D.x i))) := by
    funext i
    have ranks : rk a R (D.x i) = rk b R (D.x i) := by
      unfold rk
      apply congrArg Finset.card
      exact filter_congr fun z hz => same z (mem_union_left X hz) _ (mem i)
    unfold cell
    rw [ranks]
  unfold UDeepSlots.code
  rw [cells]
  unfold liftCode
  refine congrArg (Prod.mk (fun i => P.g (cell b R (D.x i)))) ?_
  funext i j
  exact propext (and_congr_right fun _ => same _ (mem i) _ (mem j))

end UDeepSlots

open UDeepSlots

lemma ulam_wide_output {n d : ℕ} {R X : Pool n} {p w : Word n}
    (P : Plan p w R) (D : Labels n d X) (rr : R.card = 3) (dis : Disjoint R X)
    (k : Fin d → Fin 4) (m : Fin d → ℕ)
    (sep : ∀ i j, k i = k j → m i = m j → i = j) :
    ∃ b : Word n, Same b w R ∧
      (∀ i, rk b R (D.x i) = (P.g (k i)).val) ∧
      (∀ i j, k i = k j → (pos b (D.x i) < pos b (D.x j) ↔ m i < m j)) ∧
      UDeepSlots.code P D b = liftCode k m := by
  classical
  -- Sort by gap and then by the requested score within the gap.
  let cut := Function.extend D.x (fun i => (P.g (k i)).val) (fun _ => 0)
  let score := Function.extend D.x m (fun _ => 0)
  have cuts (i) : cut (D.x i) = (P.g (k i)).val :=
    D.inj.extend_apply (fun j => (P.g (k j)).val) (fun _ => 0) i
  have scores (i) : score (D.x i) = m i := D.inj.extend_apply m (fun _ => 0) i
  let K := (∑ x, score x) + 1
  have small (x) : score x < K :=
    Nat.lt_succ_of_le (single_le_sum (f := score) (fun _ _ => Nat.zero_le _) (mem_univ x))
  obtain ⟨v,cmp⟩ := UChart.realizing (fun x => cut x * K + score x)
  let rev : Word n := Fin.revPerm.trans v
  have flip (x y : Fin n) : pos rev y < pos rev x ↔ pos v x < pos v y := by
    change (v.symm y).rev < (v.symm x).rev ↔ v.symm x < v.symm y
    exact Fin.rev_lt_rev
  have le (x : Fin n) (hx : x ∈ X) : cut x ≤ R.card := by
    obtain ⟨i,rfl⟩ := D.onto x hx
    rw [cuts,rr]
    exact Nat.le_of_lt_succ (P.g (k i)).isLt
  have mono (x : Fin n) (_ : x ∈ X) (y : Fin n) (_ : y ∈ X)
      (lt : pos rev y < pos rev x) : cut x ≤ cut y := by
    by_contra! bad
    have h : (cut y + 1) * K ≤ cut x * K := Nat.mul_le_mul_right K bad
    rw [Nat.add_mul,one_mul] at h
    have bound := small y
    exact ((flip x y).mp lt).asymm (cmp y x (by omega))
  obtain ⟨b,bw,order,placed⟩ := ulam_bloom_place w rev R X R dis Subset.rfl cut le mono
  have ranks (i) : rk b R (D.x i) = (P.g (k i)).val :=
    (placed _ (D.range i)).trans (cuts i)
  have up (i j) (eq : k i = k j) (lt : m i < m j) : pos b (D.x i) < pos b (D.x j) := by
    rw [order _ (D.range i) _ (D.range j),flip]
    apply cmp
    rw [cuts,cuts,scores,scores,eq]
    exact Nat.add_lt_add_left lt _
  have ord (i j) (eq : k i = k j) : pos b (D.x i) < pos b (D.x j) ↔ m i < m j := by
    refine ⟨fun h => ?_,up i j eq⟩
    rcases lt_trichotomy (m i) (m j) with lt|e|gt
    · exact lt
    · exact (h.ne (congrArg (fun z => pos b (D.x z)) (sep i j eq e))).elim
    exact (h.asymm (up j i eq.symm gt)).elim
  refine ⟨b,bw,ranks,ord,?_⟩
  have cells : (fun i => P.g (cell b R (D.x i))) = k := by
    funext i
    have ci : cell b R (D.x i) = P.g (k i) :=
      Fin.ext ((cell_val (b := b) rr _).trans (ranks i))
    rw [ci]
    exact P.gi (k i)
  unfold UDeepSlots.code
  rw [cells]
  unfold liftCode
  refine congrArg (Prod.mk k) ?_
  funext i j
  exact propext (and_congr_right fun h => ord i j h)

open UDeepSlots UBound Finset UFourGaps UPacket
open scoped Classical
set_option maxHeartbeats 1400000

namespace UDeepSlots
variable {n d : ℕ} {R X : Pool n} {p w : Word n}

lemma onto_merge (e : Fin 4) (j : Fin 4) : ∃ i, merge e i = j := by
  revert e j
  decide +kernel

lemma thick_merged (P : Plan p w R) (D : Labels n d X)
    (rr : R.card = 3) {a b : Word n} {v : Fin n} {u : Row d} (e : Fin 4)
    (fit : Fits P D a v u) (m : ℕ)
    (thick : ∀ i ≤ R.card + 1, m ≤ (X.filter fun x => piece a R v x = i).card)
    (place : ∀ i, rk b R (D.x i) = (P.g (merged e u i)).val) :
    ∀ j ≤ R.card, m ≤ (gap b R X j).card := by
  intro j hj
  let s : Fin 4 := ⟨j,by omega⟩
  obtain ⟨i,hi⟩ := onto_merge e (P.g s)
  obtain ⟨k,hk⟩ := P.fi.surjective i
  refine (thick k.val (by omega)).trans (card_le_card ?_)
  intro x hx
  obtain ⟨xx,xk⟩ := mem_filter.mp hx
  obtain ⟨z,rfl⟩ := D.onto _ xx
  have eq : mark a R v (D.x z) = k := Fin.ext ((mark_val (a:=a) rr _ _).trans xk)
  refine mem_filter.mpr ⟨xx,?_⟩
  rw [place]
  unfold merged
  rw [Function.comp_apply,fit.2.1,eq,hk,hi,P.gi s]

end UDeepSlots

theorem ulam_five_conflict {n d : ℕ} {R X : Pool n} {a b p w : Word n}
    {P : Plan p w R} {D : Labels n d X} {v : Fin n} {u : Row d}
    (rr : R.card = 3) (dis : Disjoint R X) (co : Same a p R)
    (bw : Same b w R) (zero : rk a R v = 0) (fit : Fits P D a v u) (e : Fin 4)
    (place : ∀ i, rk b R (D.x i) = (P.g (merged e u i)).val)
    (back : ∀ i j, u.1 i = u.1 j → pos a (D.x i) < pos a (D.x j) → pos b (D.x j) < pos b (D.x i)) :
    (R ∪ X).card < UBound.dist a b (R ∪ X) + 3 := by
  let f (x : Fin n) := mark a R v x
  let z (x : Fin n) := if x ∈ R then P.r x else P.h (f x)
  have inside (x) (hx : x ∈ R) : z x = P.r x := if_pos hx
  have outside (x) (hx : x ∈ X) : z x = P.h (f x) := if_neg (disjoint_right.mp dis hx)
  have dest (x) (hx : x ∈ X) :
      rk b R x = (P.g (merge e (P.f (f x)))).val := by
    obtain ⟨i,rfl⟩ := D.onto _ hx
    rw [place,merged,Function.comp_apply,fit.2.1]
  have mixed (x) (hx : x ∈ R) (y) (hy : y ∈ X) (eq : z x = z y) :
      pos a x < pos a y ↔ ¬ pos b x < pos b y := by
    rw [inside _ hx, outside _ hy] at eq
    have op := P.mix e x hx (f y) eq
    have gap_eq : (f y).val - 1 = rk a R y := by
      rw [show f y = mark a R v y from rfl,mark_val rr,piece_gap zero]
    rw [gap_eq] at op
    rw [UPeel.before hx a y, UPeel.before hx b y, UPeel.rank_eq co Subset.rfl hx,
      UPeel.rank_eq bw Subset.rfl hx,dest _ hy]
    exact op
  apply UPeel.short (d:=2) (r:=z)
  constructor
  · intro x hx
    rcases mem_union.mp hx with xc|xx
    · rw [inside x xc]
      exact P.rb x xc
    rw [outside x xx]
    exact P.hb _
  intro x hx y hy eq lt
  rcases mem_union.mp hx with xc|xx <;> rcases mem_union.mp hy with yc|yx
  · rw [inside _ xc, inside _ yc] at eq
    exact (bw y yc x xc).mpr (P.rev _ xc _ yc eq ((co _ xc _ yc).mp lt))
  · exact lt_of_le_of_ne (le_of_not_gt ((mixed _ xc _ yx eq).mp lt))
      fun h => lt.ne (congrArg (pos a) (pos_inj b h.symm))
  · by_contra h
    exact lt.asymm ((mixed y yc x xx eq.symm).mpr h)
  rw [outside _ xx, outside _ yx] at eq
  have le : f x ≤ f y := by
    rw [Fin.le_def]
    unfold f
    rw [mark_val rr,mark_val rr]
    exact piece_mono lt.le
  rcases le.eq_or_lt with same|diff
  · obtain ⟨i,rfl⟩ := D.onto _ xx
    obtain ⟨j,rfl⟩ := D.onto _ yx
    change mark a R v (D.x i) = mark a R v (D.x j) at same
    exact back i j (by rw [fit.2.1,fit.2.1,same]) lt
  apply pos_of_rk (S:=R)
  rw [dest _ yx,dest _ xx]
  exact P.dec _ _ _ diff eq
