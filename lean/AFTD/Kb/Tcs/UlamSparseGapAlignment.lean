import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFlatGapDistance
import AFTD.Kb.Tcs.UlamOrderedGapVote
import AFTD.Kb.Tcs.UlamTwoPacketTest
import AFTD.Kb.Tcs.UlamTransitiveChartCount
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamPacketPair

/-!
# ulam_sparse_gap_alignment

Topic: combinatorics   Node: 69710e2e90bd

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/cyclic-3959.md

For n natural, let S be a pool of marks with 4 ≤ S.card < n and let F be a family of words on Fin n. Assume UGapTurn.Long S F, meaning all pairs from F share at least S.card+1 letters in order, and UGapTurn.Paired S F, meaning for every word p and subset A of Fin n there is a row in F that orders ordinary labels according to p within each gap, placing the ordinary labels belonging to A at some gap r and all the other ordinary labels at gap r+2 modulo S.card+1. Then there exists i of type UGapTurn.Gap S such that all three properties hold. Every two words a,b in F have UBound.Same a b S. Every a in F admits x outside S with rk a S x = i.val. For every word p there exists a in F with UGapTurn.Flat S p a i, meaning all ordinary letters are in gap i in their p order.
-/

set_option maxHeartbeats 1200000
namespace UGapTurn
open Finset UBound
open scoped Classical
variable {n : ℕ} {S : Pool n} {F : Fam n} {p q a b : Word n}
abbrev Gap (S : Pool n) := Fin (S.card+1)
abbrev rest (S : Pool n) := (univ : Pool n) \ S

def Fits (S : Pool n) (p a : Word n) :=
  ∀ x ∉ S, ∀ y ∉ S, rk a S x = rk a S y →
    (pos a x < pos a y ↔ pos p x < pos p y)

def Covers (S : Pool n) (F : Fam n) :=
  ∀ p : Word n, ∀ f : Fin n → Gap S, ((rest S).image f).card ≤ 3 →
    ∃ a ∈ F, Fits S p a ∧ ∃ r : Gap S, ∀ x ∉ S, rk a S x = (f x + r).val

def Flat (S : Pool n) (p a : Word n) (i : Gap S) :=
  Fits S p a ∧ ∀ x ∉ S, rk a S x = i.val

def Opp (p q : Word n) :=
  ∀ x y, pos p x < pos p y → pos q y < pos q x

lemma reverse (p : Word n) : ∃ q, Opp p q := by
  obtain ⟨q,h⟩ := UChart.realizing (fun x => n-pos p x)
  refine ⟨q,fun x y l => h y x ?_⟩
  have := (show pos p y < n from (p.symm y).isLt)
  omega

lemma Opp.symm (h : Opp p q) : Opp q p := by
  intro x y l
  rcases lt_trichotomy (pos p y) (pos p x) with z|z|z
  · exact z
  · exact (l.ne (congrArg (pos q) (pos_inj p z).symm)).elim
  exact (l.asymm (h _ _ z)).elim

lemma two (h : Covers S F) (p : Word n) (A : Pool n) (u v : Gap S) :
    ∃ b ∈ F, Fits S p b ∧ ∃ r : Gap S,
      ∀ x ∉ S, rk b S x = ((if x ∈ A then u else v) + r).val := by
  apply h p (fun x => if x ∈ A then u else v)
  have sub : (rest S).image (fun x => if x ∈ A then u else v) ⊆ {u,v} := by
    apply image_subset_iff.mpr
    intro x _
    split <;> simp
  have m := (card_le_card sub).trans (card_insert_le u {v})
  rw [card_singleton] at m
  omega

def Long (S : Pool n) (F : Fam n) :=
  ∀ a ∈ F, ∀ b ∈ F, S.card+1 ≤ ulam_lcs n a b

lemma crosses {i : Gap S} (h : Long S F)
    (af : a ∈ F) (fl : Flat S p a i) (bf : b ∈ F) (fit : Fits S q b)
    (r k : Gap S) (range : ∀ x ∉ S, rk b S x = r.val ∨ rk b S x = k.val)
    (op : ∀ x ∉ S, ∀ y ∉ S, rk b S x = rk b S y → pos q x < pos q y → pos p y < pos p x) :
    (i.val = r.val ∨ i.val = k.val) ∧
      ((r.val+2 ≤ k.val ∨ k.val+2 ≤ r.val) → Same a b S) := by
  apply ulam_two_packet_test (h _ af _ bf) fl.2 range
  intro x xs y ys eq l
  exact (fl.1 y ys x xs ((fl.2 _ ys).trans (fl.2 _ xs).symm)).mpr
    (op _ xs _ ys eq ((fit _ xs _ ys eq).mp l))


lemma aligned (h : Long S F) (af : a ∈ F) (bf : b ∈ F)
    (op : ∀ x ∉ S, ∀ y ∉ S, pos a x < pos a y → pos b y < pos b x) :
    Same a b S ∧ ∃ x ∉ S, rk a S x = rk b S x := by
  obtain ⟨D,du,dc,co⟩ := deletion a b univ
  let L : Pool n := univ \ D
  have same : Same a b L := co
  have big : S.card + 1 ≤ L.card := by
    have lt := h _ af _ bf
    have sn : ulam_lcs n a b ≤ n := by
      unfold ulam_lcs
      exact Finset.sup_le (fun s _ => by simpa using card_le_univ s)
    unfold L
    rw [card_sdiff_of_subset du,card_univ,Fintype.card_fin,dc,dist_univ]
    omega
  have small : (L \ S).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xl,xs⟩ := mem_sdiff.mp hx
    obtain ⟨yl,ys⟩ := mem_sdiff.mp hy
    rcases lt_trichotomy (pos a x) (pos a y) with l|e|l
    · exact ((op x xs y ys l).asymm ((same x xl y yl).mp l)).elim
    · exact pos_inj a e
    exact ((op y ys x xs l).asymm ((same y yl x xl).mp l)).elim
  have count := card_sdiff_add_card_inter L S
  have sub : L ∩ S ⊆ S := inter_subset_right
  have cnt := card_le_card sub
  have sl : S ⊆ L := (eq_of_subset_of_card_le sub (by omega)).symm.subset.trans inter_subset_left
  obtain ⟨x,xh⟩ := card_pos.mp (show 0 < (L \ S).card by omega)
  obtain ⟨xl,xs⟩ := mem_sdiff.mp xh
  refine ⟨same.mono sl,x,xs,?_⟩
  unfold rk
  exact congrArg Finset.card (filter_congr (fun z zs => same z (sl zs) x xl))

def step (S : Pool n) : Gap S :=
  ⟨2 % (S.card+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

def Paired (S : Pool n) (F : Fam n) :=
  ∀ p : Word n, ∀ A : Pool n, ∃ a ∈ F, Fits S p a ∧
    ∃ r : Gap S, ∀ x ∉ S, rk a S x = (if x ∈ A then r else step S + r).val

lemma paired (cov : Covers S F) : Paired S F := by
  intro p A
  obtain ⟨a,af,fit,r,h⟩ := two cov p A 0 (step S)
  refine ⟨a,af,fit,r,fun x xs => ?_⟩
  rw [h _ xs]
  by_cases xa : x ∈ A <;> simp [xa]

lemma single (h : Paired S F) (p : Word n) :
    ∃ a ∈ F, ∃ i : Gap S, Flat S p a i := by
  obtain ⟨a,af,fit,r,h⟩ := h p univ
  exact ⟨a,af,r,fit,fun x xs => by simpa using h x xs⟩

lemma step_val (sc : 4 ≤ S.card) : (step S).val = 2 :=
  Nat.mod_eq_of_lt (by omega)

lemma spread (sc : 4 ≤ S.card) (r : Gap S) :
    r.val + 2 ≤ (step S+r).val ∨ (step S+r).val + 2 ≤ r.val := by
  rw [Fin.val_add_eq_ite,step_val sc]
  split <;> omega

lemma compare {i j : Gap S} (sc : 4 ≤ S.card) (h : Long S F) (cov : Paired S F)
    (af : a ∈ F) (fl : Flat S p a i) (bf : b ∈ F) (fr : Flat S q b j)
    (x : Fin n) (away : Same p q (univ \ {x})) :
    i = j ∧ Same a b S := by
  obtain ⟨w,op⟩ := UGapTurn.reverse p
  obtain ⟨c,cf,fit,r,rule⟩ := cov w {x}
  let d := step S
  have gap : r.val + 2 ≤ (d+r).val ∨ (d+r).val + 2 ≤ r.val := spread sc r
  simp only [mem_singleton] at rule
  change ∀ z ∉ S, rk c S z = (if z = x then r else d + r).val at rule
  have range (z) (zs : z ∉ S) : rk c S z = r.val ∨ rk c S z = (d+r).val := by
    rw [rule z zs]; split <;> simp
  have first := crosses h af fl cf fit r (d+r) range
    (fun u _ v _ _ l => op.symm _ _ l)
  have second := crosses h bf fr cf fit r (d+r) range (by
    intro u us v vs eq l
    have neq : (d+r).val ≠ r.val := by
      omega
    have diff : u ≠ v := fun e => l.ne (congrArg _ e)
    rw [rule u us,rule v vs] at eq
    have ux : u ≠ x := by
      intro e
      have ne : v ≠ x := fun h => diff (e.trans h.symm)
      rw [if_pos e,if_neg ne] at eq
      exact neq eq.symm
    have vx : v ≠ x := by
      intro e
      rw [if_neg ux,if_pos e] at eq
      exact neq eq
    exact (away v (by simp [vx]) u (by simp [ux])).mp (op.symm _ _ l))
  refine ⟨?_,(first.2 gap).trans (second.2 gap).symm⟩
  obtain ⟨e,ef,k,fd⟩ := single cov w
  have opp (u) (us : u ∉ S) (v) (vs : v ∉ S) (l : pos a u < pos a v) :
      pos e v < pos e u :=
    (fd.1 _ vs _ us ((fd.2 _ vs).trans (fd.2 _ us).symm)).mpr
      (op _ _ ((fl.1 u us v vs ((fl.2 _ us).trans (fl.2 _ vs).symm)).mp l))
  obtain ⟨_,z,zs,eq⟩ := aligned h af ef opp
  rw [fl.2 _ zs,fd.2 _ zs] at eq
  have dist := ulam_flat_gap_distance (h _ bf _ ef) fr.2 fd.2 x (by
    intro u us v vs ux vx l
    refine (fd.1 _ vs _ us ((fd.2 _ vs).trans (fd.2 _ us).symm)).mpr (op _ _ ?_)
    exact (away u (by simp [ux]) v (by simp [vx])).mpr
      ((fr.1 u us v vs ((fr.2 _ us).trans (fr.2 _ vs).symm)).mp l))
  exact Fin.ext (by omega)

end UGapTurn
open Finset UBound UGapTurn

theorem ulam_sparse_gap_alignment {n : ℕ} (S : Pool n) (sc : 4 ≤ S.card)
    (sn : S.card < n) (F : Fam n) (h : UGapTurn.Long S F) (cov : UGapTurn.Paired S F) :
    ∃ i : UGapTurn.Gap S, (∀ a ∈ F, ∀ b ∈ F, Same a b S) ∧
      (∀ a ∈ F, ∃ x ∉ S, rk a S x = i.val) ∧
      (∀ p : Word n, ∃ a ∈ F, UGapTurn.Flat S p a i) := by
  classical
  choose a af k fl using UGapTurn.single cov
  let c (p : Word n) := (k p, fun w : Word n => Same (a p) w S)
  have step (p : Word n) (x y : Fin n) (eq : x.val+1 = y.val) : c p = c (p * Equiv.swap x y) := by
    have e := UGapChoice.same_swap p eq (A:=univ \ {p x}) (.inl (by simp))
    obtain ⟨r,o⟩ := UGapTurn.compare sc h cov (af _) (fl _) (af _) (fl _) (p x) e
    exact Prod.ext r (funext fun w => propext ⟨o.symm.trans,o.trans⟩)
  have id (p) : c 1 = c p := UGapChoice.uniformChoice (by omega) c step p
  have all (p) : UGapTurn.Flat S p (a p) (k 1) := by
    rw [show k 1 = k p from congrArg Prod.fst (id p)]
    exact fl _
  have hit (b) (bf : b ∈ F) : Same (a 1) b S ∧ ∃ x ∉ S, rk b S x = (k 1).val := by
    obtain ⟨p,op⟩ := UGapTurn.reverse b
    have rev (x) (xs : x ∉ S) (y) (ys : y ∉ S) (lt : pos b x < pos b y) :
        pos (a p) y < pos (a p) x :=
      ((all p).1 _ ys _ xs (((all p).2 _ ys).trans ((all p).2 _ xs).symm)).mpr (op _ _ lt)
    obtain ⟨co,x,xs,g⟩ := UGapTurn.aligned h bf (af _) rev
    have e : Same (a 1) b S = Same (a p) b S :=
      congrArg (fun d => d.2 b) (id p)
    exact ⟨e.symm ▸ co.symm,x,xs,g.trans ((all p).2 _ xs)⟩
  exact ⟨k 1,fun b hb v hv => (hit b hb).1.symm.trans (hit v hv).1,
    fun b hb => (hit b hb).2,fun p => ⟨a p,af p,all p⟩⟩
