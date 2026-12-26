import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsCrossingRankBid
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsPairedStrictPrices
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeTwoTraps
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeDichotomy
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare

/-!
# epmms_paired_rank_gap

Topic: fair_division   Node: 82d02ea67673

Provenance: helper lemma. OP-3130, IN-2742. Step in the paired turn route in state/campaigns/exact_epmms_all_additive_goods.md. AFTD experiments 79306–79456. Compare arXiv:2612.06515 Section 6 on pairwise acceptance and arXiv:2612.28336 on the four-agent case.

Suppose two trapped voters have mutual demand at Y and the price conditions for X,Y. Outside Y the first draws ab,cde with X=fhik, approves bdh, ack, efi and prices ad at most at X. The only possible hard partition for the first outside Y has lows aeh and bci and favorite dfk. Assume the second voter weakly orders h,c,f,k,i,e and d,b,a from cheap to dear. Then no Y good costs between e and d inclusive to the second voter.
-/

set_option maxHeartbeats 6000000
open E3130 Finset E3130.Spare E3130.Sieve E3130.Obstacle E3130.Ordering
namespace E3130.RankBid
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {p r s t : Fin 4}
  {A B P Q R X Y : Goods m}

lemma missFirst (hu : ∀ l j, 0 ≤ u l j) (idx : indexed p r s t)
    (f : four A B X Y) (w : four P Q R Y)
    (ya : worth (u r) Y ≤ worth (u r) A) (yb : worth (u r) Y ≤ worth (u r) B)
    (yx : worth (u r) Y ≤ worth (u r) X)
    (ap : takes u p P) (aq : takes u p Q) (ar : takes u p R)
    (ry : ¬takes u r Y) (ins : insists u p r Y) (dis : Disjoint R A) :
    hardAt u r P Q R Y := by
  rcases commonForce hu idx ins ry w ap aq ar with k|k|k
  · exact k
  · exact False.elim ((crosses k hu idx f ya yb yx).1 dis)
  exact False.elim ((crosses k.flip hu idx f ya yb yx).1 dis)

lemma forceRank (hu : ∀ l j, 0 ≤ u l j) (idx : indexed p r s t)
    (f : four A B X Y) (xa : worth (u r) X < worth (u r) A)
    (xb : worth (u r) X < worth (u r) B) (yx : worth (u r) Y ≤ worth (u r) X)
    (rx : ¬ takes u r X) (pyy : ¬ takes u p Y) (ins : insists u r p Y)
    (only : ∀ D E F, hardAt u p D E F Y →
      ((D = P ∧ E = Q) ∨ (D = Q ∧ E = P)) ∧ F = R) :
    worth (u r) X < worth (u r) P ∧ worth (u r) X < worth (u r) Q ∧
      worth (u r) X < worth (u r) R := by
  obtain ⟨D,E,F,h,l,_⟩ :=
    epmms_paired_strict_prices u hu r p s t (swapIndex idx) A B X Y f yx xa xb rx pyy ins
  obtain ⟨z,rfl⟩ := only _ _ _ h
  rcases z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨l.1.1,l.2.1.1,l.2.2.1⟩
  exact ⟨l.2.1.1,l.1.1,l.2.2.1⟩
end E3130.RankBid
open E3130.RankBid

theorem epmms_paired_rank_gap {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ l j, 0 ≤ u l j) (p r s t : Fin 4) (idx : indexed p r s t)
    (a b c d e f h i k : Fin m) (Y : Goods m) (dist : [a,b,c,d,e,f,h,i,k].Nodup)
    (draw : drawn u p {f,h,i,k} Y {a,b} {c,d,e})
    (tp : trapped u p {f,h,i,k} Y) (tr : trapped u r {f,h,i,k} Y)
    (pr : E3130.Obstacle.prices u p r {f,h,i,k} Y)
    (rp : E3130.Obstacle.prices u r p {f,h,i,k} Y)
    (my : mutualAt u p r Y)
    (ad : worth (u p) {a,d} ≤ worth (u p) {f,h,i,k})
    (ap : takes u p {b,d,h}) (aq : takes u p {a,c,k}) (ar : takes u p {e,f,i})
    (only : ∀ P Q R, hardAt u p P Q R Y →
      ((P = {a,e,h} ∧ Q = {b,c,i}) ∨ (P = {b,c,i} ∧ Q = {a,e,h})) ∧ R = {d,f,k})
    (hc : u r h ≤ u r c) (cf : u r c ≤ u r f) (fk : u r f ≤ u r k)
    (ki : u r k ≤ u r i) (ie : u r i ≤ u r e) (db : u r d ≤ u r b) (ba : u r b ≤ u r a) :
    ∀ g ∈ Y, u r g < u r e ∨ u r d < u r g := by
  obtain ⟨part0,aa,ab⟩ := draw
  obtain ⟨_,_,_,_,py,_⟩ := tp.1
  obtain ⟨_,_,_,rx,ry,yx,_⟩ := tr.1
  have xa := pr.1 _ _ part0 aa
  have xb := pr.1 _ _ part0.ab ab
  have force := forceRank hu idx part0 xa xb yx rx py my.2.1 only
  simp at dist
  have part1 : four {b,d,h} {a,c,k} {e,f,i} Y := by
    intro j
    have w := part0 j
    simp only [mem_insert,mem_singleton] at w ⊢
    grind
  have dis : Disjoint ({e,f,i} : Goods m) {a,b} := by
    apply disjoint_left.mpr
    intro j jm jn
    simp only [mem_insert,mem_singleton] at jm jn
    grind
  have z := missFirst hu idx part0 part1 (yx.trans xa.le) (yx.trans xb.le)
    yx ap aq ar ry my.1 dis
  have l := z.flip.low hu idx
  have no : ¬takes u r {a,d} := by
    have box : four {a,d} {b,c,e} {f,h,i,k} Y := by
      intro j
      have w := part0 j
      simp only [mem_insert,mem_singleton] at w ⊢
      grind
    exact fun yes => ad.not_gt (rp.1 _ _ box yes)
  intro g gy
  by_contra! gap
  have dg : [a,b,c,d,e,f,h,i,k,g].Nodup := by
    have w := part0 g
    simp only [mem_insert,mem_singleton,if_pos gy] at w
    simp
    grind
  have sum3' {l n o : Fin m} (h1 : l ≠ n) (h2 : l ≠ o) (h3 : n ≠ o) :
      worth (u r) {l,n,o} = u r l + u r n + u r o := by
    simp [worth,additive_valuation,h1,h2,h3,add_assoc]
  have ab' : worth (u r) {a,b} = u r a + u r b := by
    have hn : a ≠ b := by grind
    simp [worth,additive_valuation,hn]
  have xx : worth (u r) {f,h,i,k} = u r f + u r h + u r i + u r k := by
    have nx : f ∉ ({h,i,k} : Goods m) := by simp; grind
    rw [show worth (u r) {f,h,i,k} = u r f + worth (u r) {h,i,k} from sum_insert nx,
      sum3' (by grind) (by grind) (by grind)]
    ring
  obtain ⟨w1,w2,w3⟩ := force
  rw [xx,ab'] at xa
  rw [xx] at yx
  rw [xx,sum3' (by grind) (by grind) (by grind)] at w1 w2 w3
  rw [sum3' (by grind) (by grind) (by grind)] at l
  exact (epmms_crossing_rank_bid u hu r a b c d e f h i k g Y dg part0 gy
    hc cf fk ki ie gap.1 gap.2 db ba yx xa w1 w2 w3 l).elim no z.2.1
