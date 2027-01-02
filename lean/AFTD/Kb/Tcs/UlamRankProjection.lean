import AFTD.Prelude
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamMarkedCrossExtension
import AFTD.Kb.Tcs.UlamAdaptiveExtension
import AFTD.Kb.Tcs.UlamPeakPolicy
import AFTD.Kb.Tcs.UlamGapMarkSum
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_rank_projection

Topic: combinatorics   Node: 44ddcdfbbe73

Provenance: original. Related work: OP-4544, IN-4040. Conjecture 1 of arXiv:2403.02276 for common length three, arXiv:2612.40620 Section 6. Auxiliary rank question ulam_mean_rank_spread. See state/campaigns/ulam_three_anticode/rank-projection.md. The papers do not assert the auxiliary statements.

For any natural n take a set Q of at least three of the n labels, write m=|Q| and take x,y in Q (possibly equal). Let F be a family of permutations with Anti F (n−3), meaning that every two members share an ordered triple on the full alphabet. Assume that for every A⊆F and B⊆F such that dist(a,b,Q)+3≤m for every a∈A and b∈B (they share a triple on Q), bill(Q,x,y,A)+bill(Q,x,y,B)≤4(m+1) times m.descFactorial(m−3). The bill counts each distinct relative order on Q in the indicated family once, with weight 3(m+1)+2r(x)−2r(y) using zero-based ranks among Q. Then 3(n+1)|F| plus twice the sum of full zero-based positions of x in F is at most 2(n+1) times n.descFactorial(n−3) plus twice the sum of full positions of y in F.
-/

open UBound UGapMark Finset
namespace URankProjection
noncomputable section
variable {n : ℕ}

abbrev Key (n : ℕ) := Fin n → ℕ
def code (Q : Pool n) (w : Word n) : Key n := fun i => if i ∈ Q then rk w Q i else 0

def charge (m i j : ℕ) := 3*(m+1) + 2*i - 2*j
def bill (Q : Pool n) (x y : Fin n) (G : Fam n) :=
  ∑ k ∈ G.image (code Q), charge Q.card (k x) (k y)

def chunk (Q : Pool n) (F : Fam n) (k : Key n) := F.filter fun a => code Q a = k

lemma ranked (w : Word n) {Q : Pool n} {x : Fin n} (hx : x ∈ Q) :
    (∑ i ∈ range (rk w Q x + 1), UGapMark.wt Q i w) = pos w x + 1 := by
  let Z := (univ \ Q).filter fun t => pos w t < pos w x
  have iffFor (z) (hz : z ∈ univ \ Q) : pos w z < pos w x ↔ rk w Q z ≤ rk w Q x := by
    have ne : pos w z ≠ pos w x := fun e => (mem_sdiff.mp hz).2 (pos_inj w e ▸ hx)
    exact ⟨fun h => UPacket.rk_mono h.le,fun h =>
      lt_of_le_of_ne (le_of_not_gt fun b => (UPacket.rk_strict hx b).not_ge h) ne⟩
  have maps : Set.MapsTo (rk w Q) ↑Z ↑(range (rk w Q x + 1)) := by
    intro z hz
    obtain ⟨h,l⟩ := mem_filter.mp hz
    exact mem_range.mpr (Nat.lt_succ_of_le ((iffFor z h).mp l))
  have t : (∑ i ∈ range (rk w Q x + 1), ((univ \ Q).filter fun z => rk w Q z = i).card) =
      Z.card := by
    refine Eq.trans ?_ (card_eq_sum_card_fiberwise maps).symm
    refine sum_congr rfl fun i hi => congrArg card ?_
    ext z
    simp only [Z,mem_filter]
    have bound := mem_range.mp hi
    exact ⟨fun h => ⟨⟨h.1,(iffFor z h.1).mpr (by rw [h.2]; omega)⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  have split : rk w Q x + Z.card = pos w x := by
    unfold rk Z
    rw [← card_union_of_disjoint, ← filter_union,
      show Q ∪ (univ \ Q) = univ by ext; simp,count_preceding]
    exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_sdiff
  change (∑ i ∈ range (rk w Q x + 1), (1 + ((univ \ Q).filter fun z => rk w Q z = i).card)) =
      pos w x + 1
  simp only [sum_add_distrib,t,sum_const,card_range,smul_eq_mul,mul_one]
  omega

def rate (i j l : ℕ) := 1 + (if l ≤ i then 2 else 0) + (if j < l then 2 else 0)

lemma rate_sum (a b m : ℕ) (ha : a ≤ m) (hb : b ≤ m) (W : ℕ → ℕ) :
    (∑ l ∈ range (m+1), rate a b l * W l) + 2*(∑ l ∈ range (b+1), W l) =
      3*(∑ l ∈ range (m+1), W l) + 2*(∑ l ∈ range (a+1), W l) := by
  have low (j) (hj : j ≤ m) : (∑ l ∈ range (m+1), if l ≤ j then 2 * W l else 0) =
      2 * (∑ l ∈ range (j+1), W l) := by
    have eq : (range (m+1)).filter (fun l => l ≤ j) = range (j+1) := by
      ext l
      simp only [mem_filter,mem_range]
      omega
    rw [← sum_filter,eq,mul_sum]
  rw [← low a ha,← low b hb,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  unfold rate
  split_ifs <;> omega

lemma unit_rate (m i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) :
    (∑ l ∈ range (m+1), rate i j l) = charge m i j := by
  have h := rate_sum i j m hi hj (fun _ => 1)
  simp only [mul_one,sum_const,card_range,smul_eq_mul] at h
  unfold charge
  omega

lemma price_eq {Q : Pool n} {x y : Fin n} (hx : x ∈ Q) (hy : y ∈ Q) (w : Word n) :
    charge n (pos w x) (pos w y) =
      ∑ l ∈ range (Q.card+1), rate (code Q w x) (code Q w y) l * UGapMark.wt Q l w := by
  have h := rate_sum _ _ _ (UPacket.rk_bound w Q x) (UPacket.rk_bound w Q y)
    (fun l => UGapMark.wt Q l w)
  rw [ranked w hx,ranked w hy,ulam_gap_mark_sum] at h
  simp only [code,if_pos hx,if_pos hy,charge]
  omega

lemma same {Q : Pool n} {a b : Word n} (eq : code Q a = code Q b) :
    Same a b Q := by
  intro i hi j hj
  have e (t) (ht : t ∈ Q) : rk a Q t = rk b Q t := by
    simpa only [code,if_pos ht] using congrFun eq t
  rw [← rk_lt hi hj,← rk_lt hi hj,e i hi,e j hj]

lemma charge_chunk {Q : Pool n} {x y : Fin n} (hx : x ∈ Q) (hy : y ∈ Q)
    (F : Fam n) (k : Key n) (hk : k ∈ F.image (code Q)) :
    (∑ w ∈ chunk Q F k, charge n (pos w x) (pos w y)) ≤
      charge Q.card (k x) (k y) * peak (chunk Q F k) Q := by
  have b (t) (ht : t ∈ Q) : k t ≤ Q.card := by
    obtain ⟨v,_,rfl⟩ := mem_image.mp hk
    simpa only [code,if_pos ht] using (show rk v Q t ≤ Q.card from UPacket.rk_bound v Q t)
  simp_rw [price_eq hx hy]
  rw [← unit_rate _ _ _ (b x hx) (b y hy),sum_mul,sum_comm]
  refine sum_le_sum fun l hl => ?_
  have up := le_peak (chunk Q F k) Q (i:=l) (Nat.le_of_lt_succ (mem_range.mp hl))
  refine le_trans ?_ (Nat.mul_le_mul_left _ up)
  unfold UGapMark.mass
  rw [mul_sum]
  exact sum_le_sum fun w hw => by rw [(mem_filter.mp hw).2]

end
end URankProjection

open UBound UGapMark Finset
namespace URankProjection
noncomputable section
variable {n : ℕ}

def level (Q : Pool n) (F : Fam n) (i : ℕ) :=
  F.filter fun w => i < peak (chunk Q F (code Q w)) Q

lemma belongs {Q : Pool n} {a : Word n} {F : Fam n} :
    ∀ f ∈ chunk Q F (code Q a), Same f a Q :=
  fun _f hf => same (mem_filter.mp hf).2

lemma combine {Q : Pool n} (F G : Fam n) (co : ∀ f ∈ F, ∀ g ∈ G, 3 ≤ ulam_lcs n f g)
    {i j : ℕ} (ij : (n+1).descFactorial (n-Q.card) ≤ i+j+1) :
    ∀ a ∈ level Q F i, ∀ b ∈ level Q G j, UBound.dist a b Q + 3 ≤ Q.card := by
  intro a af b bg
  by_contra! bad
  have bound := ulam_adaptive_extension (p:=1) (t:=3) (by decide) peak (ulam_peak_policy n)
    Q a b bad (chunk Q F (code Q a)) (chunk Q G (code Q b)) belongs belongs
    (fun f hf g hg => co f (mem_filter.mp hf).1 g (mem_filter.mp hg).1)
  have := (mem_filter.mp af).2
  have := (mem_filter.mp bg).2
  omega

def expense (x y : Fin n) (F : Fam n) := ∑ w ∈ F, charge n (pos w x) (pos w y)

lemma charge_sum {Q : Pool n} {x y : Fin n} (hx : x ∈ Q) (hy : y ∈ Q)
    (F : Fam n) :
    expense x y F ≤
      ∑ i ∈ range ((n+1).descFactorial (n-Q.card)), bill Q x y (level Q F i) := by
  classical
  let L := (n+1).descFactorial (n-Q.card)
  let V (k : Key n) := peak (chunk Q F k) Q
  let r (k : Key n) := charge Q.card (k x) (k y)
  have incl : Q.card ≤ n := by simpa using card_le_univ Q
  have cap (k) (hk : k ∈ F.image (code Q)) : V k ≤ L := by
    obtain ⟨w,_,rfl⟩ := mem_image.mp hk
    exact UGapMark.cap (ulam_peak_policy n) _ Q (by omega) w _ belongs
  have id (i) : (level Q F i).image (code Q) =
      (F.image (code Q)).filter fun k => i < V k := by
    ext k
    simp only [level,mem_image,mem_filter]
    constructor
    · rintro ⟨w,⟨hw,h⟩,rfl⟩
      exact ⟨⟨w,hw,rfl⟩,h⟩
    rintro ⟨⟨w,hw,rfl⟩,h⟩
    exact ⟨w,⟨hw,h⟩,rfl⟩
  have maps : Set.MapsTo (code Q) ↑F ↑(F.image (code Q)) :=
    fun w hw => mem_image_of_mem _ hw
  unfold expense
  rw [← sum_fiberwise_of_maps_to maps]
  simp only [bill,id,sum_filter]
  rw [sum_comm (s:=range L)]
  refine sum_le_sum fun k hk => ?_
  rw [← sum_filter]
  refine (charge_chunk hx hy F k hk).trans ?_
  have eq : (range L).filter (fun i => i < V k) = range (V k) := by
    ext i
    simp only [mem_range,mem_filter]
    exact and_iff_right_of_imp fun h => h.trans_le (cap k hk)
  rw [← sum_filter,eq,sum_const,card_range,smul_eq_mul,mul_comm]

lemma transfer {Q : Pool n} {x y : Fin n} (hx : x ∈ Q) (hy : y ∈ Q)
    (F G : Fam n) (co : ∀ f ∈ F, ∀ g ∈ G, 3 ≤ ulam_lcs n f g) (D : ℕ)
    (test : ∀ A ⊆ F, ∀ B ⊆ G, (∀ a ∈ A, ∀ b ∈ B, UBound.dist a b Q + 3 ≤ Q.card) →
        bill Q x y A + bill Q x y B ≤ D) :
    expense x y F + expense x y G ≤ (n+1).descFactorial (n-Q.card) * D := by
  let L := (n+1).descFactorial (n-Q.card)
  refine (Nat.add_le_add (charge_sum hx hy F) (charge_sum hx hy G)).trans ?_
  have eq : (∑ j ∈ range L, bill Q x y (level Q G j)) =
      ∑ i ∈ range L, bill Q x y (level Q G (L-1-i)) := by
    symm
    refine sum_nbij (fun i => L-1-i) ?_ ?_ ?_ fun _ _ => rfl
    · intro i hi
      simp only [mem_range] at hi ⊢
      omega
    · intro i hi j hj e
      simp only [mem_coe,mem_range] at hi hj
      change L-1-i = L-1-j at e
      omega
    intro i hi
    simp only [mem_coe,mem_range] at hi
    exact ⟨L-1-i,mem_range.mpr (by omega),by change L-1-(L-1-i) = i; omega⟩
  rw [eq,← sum_add_distrib]
  have sz : L * D = ∑ _i ∈ range L, D := by simp
  rw [sz]
  refine sum_le_sum fun i hi => test _ (filter_subset _ _) _ (filter_subset _ _) ?_
  apply combine F G co
  have li := mem_range.mp hi
  change L ≤ _
  omega

end
end URankProjection
open URankProjection

set_option maxHeartbeats 1000000

theorem ulam_rank_projection {n : ℕ} (Q : Pool n) (hq : 3 ≤ Q.card)
    (x y : Fin n) (hx : x ∈ Q) (hy : y ∈ Q) (F : Fam n) (ha : Anti F (n-3))
    (test : ∀ A ⊆ F, ∀ B ⊆ F, (∀ a ∈ A, ∀ b ∈ B, UBound.dist a b Q + 3 ≤ Q.card) →
      bill Q x y A + bill Q x y B ≤ 4*(Q.card+1)*Q.card.descFactorial (Q.card-3)) :
    3*(n+1)*F.card + 2*(∑ w ∈ F, pos w x) ≤
      2*(n+1)*n.descFactorial (n-3) + 2*(∑ w ∈ F, pos w y) := by
  have sn : Q.card ≤ n := by simpa using card_le_univ Q
  have co : ∀ f ∈ F, ∀ g ∈ F, 3 ≤ ulam_lcs n f g := by
    intro f hf g hg
    have := ha f hf g hg
    omega
  have u := transfer hx hy F F co _ test
  have fact : (Q.card+1)*Q.card.descFactorial (Q.card-3) * (n+1).descFactorial (n-Q.card) =
      (n+1)*n.descFactorial (n-3) := by
    have m := Nat.descFactorial_mul_descFactorial (n:=n+1) (m:=n-3+1) (k:=n-Q.card) (by omega)
    rw [show n+1-(n-Q.card) = Q.card+1 by omega,show n-3+1-(n-Q.card) = Q.card-3+1 by omega,
      Nat.succ_descFactorial_succ,Nat.succ_descFactorial_succ] at m
    exact m
  have total : expense x y F + 2*(∑ w ∈ F, pos w y) =
      3*(n+1)*F.card + 2*(∑ w ∈ F, pos w x) := by
    have eq : 3*(n+1)*F.card = ∑ _w ∈ F, 3*(n+1) := by simp [mul_comm]
    rw [eq,mul_sum,mul_sum,expense,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    have h : pos w y < n := (w.symm y).isLt
    unfold charge
    omega
  rw [← total]
  nlinarith only [fact,u]
