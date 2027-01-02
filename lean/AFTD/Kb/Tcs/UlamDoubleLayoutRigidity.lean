import AFTD.Prelude
import AFTD.Kb.Tcs.UlamLayoutRigidity
import AFTD.Kb.Tcs.UlamGapRotation
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamFullLayoutRigidity
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamPacketPair
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamTransitiveChartCount

/-!
# ulam_double_layout_rigidity

Topic: combinatorics   Node: 5bebf7738242

Provenance: original. Related work: IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/rotation-3959.md

For a set S of at least five labels (Pool n), suppose F is a family of permutations of n labels (Fam n) with Anti F (n−S.card). Sum min(2,(line S F p).card) over all p in reps S. This counts each placement of labels outside S with its number of fillings in F capped at two. The sum is at most n.descFactorial (n−S.card). If n.descFactorial (n−S.card) is at most that sum, there is a Word n permutation w with F equal to cylinder w (univ ∖ S), the family with prescribed relative order on S and no restriction outside S.
-/

set_option maxHeartbeats 900000
namespace UGapSpin
open UBound UPacket UAllMarks Finset
variable {n : ℕ} {S : Pool n} {F : Fam n} {p q a b : Word n} {f : ℕ → ℕ}

lemma far_hole (ha : Anti F (n-S.card)) (d : Double S F p) (E : Pool n)
    (opp : ∀ x ∉ S, x ∉ E → ∀ y ∉ S, y ∉ E → pos p x < pos p y → pos q y < pos q x)
    (sep : ∀ x ∉ S, rk p S x + E.card + 1 < rk q S x ∨
                      rk q S x + E.card + 1 < rk p S x) : Hole S F q := by
  apply exclude d
  intro a ah b bh
  obtain ⟨af,aa⟩ := mem_line.mp ah
  obtain ⟨bf,bb⟩ := mem_line.mp bh
  apply far ha af bf E
  · intro x xs xe y ys ye
    rw [← aa x xs,← aa y ys,← bb x xs,← bb y ys]
    exact opp x xs xe y ys ye
  intro x xs
  rw [← rank_layout aa x xs,← rank_layout bb x xs]
  exact sep x xs

lemma universal (S : Pool n) : ULay.Full univ S :=
  fun w => ⟨w,mem_univ _,fun _ _ => rfl⟩

def UniformD (S : Pool n) (F : Fam n) (p : Word n) (k : ℕ) : Prop :=
  ∃ a, Double S F a ∧ Model a p S k

lemma force (ha : Anti F (n-S.card)) (sat : Saturated S F f)
    (rng : ∀ i ≤ S.card, f i ≤ S.card)
    (inj : ∀ i ≤ S.card, ∀ j ≤ S.card, f i = f j → i = j)
    (d : Double S F a) (p : Word n) (k : ℕ) (hk : k ≤ S.card) (E : Pool n)
    (opp : ∀ x ∉ S, x ∉ E → ∀ y ∉ S, y ∉ E → pos a x < pos a y → pos p x < pos p y)
    (sep : ∀ x ∉ S, rk a S x + E.card + 1 < f k ∨
                      f k + E.card + 1 < rk a S x) : UniformD S F p k := by
  obtain ⟨q,hq⟩ := UChart.realizing (fun x => n-pos p x)
  obtain ⟨w,_,wo,wr⟩ := block (universal S) q (f k) (rng _ hk)
  have back (x) (xs : x ∉ S) (y) (ys : y ∉ S) (lt : pos p x < pos p y) :
      pos w y < pos w x := by
    apply (wo y (by simp [ys]) x (by simp [xs])).mpr
    have py : pos p y < n := (p.symm y).isLt
    exact hq _ _ (by omega)
  have hole : Hole S F w := by
    apply far_hole ha d E
    · intro x xs xe y ys ye lt
      exact back x xs y ys (opp x xs xe y ys ye lt)
    intro x xs
    rw [wr x xs]
    exact sep x xs
  obtain ⟨b,db,sb⟩ := sat w hole
  have rg (x) (xs : x ∉ S) : rk b S x = k :=
    inj _ (rk_bound _ _ _) _ hk ((sb.1 x xs).symm.trans (wr x xs))
  have step (x) (xs : x ∉ S) (y) (ys : y ∉ S) (lt : pos b x < pos b y) :
      pos p x < pos p y := by
    have h := sb.2 x xs y ys ((rg _ xs).trans (rg _ ys).symm) lt
    rcases lt_trichotomy (pos p x) (pos p y) with e|e|e
    · exact e
    · exact (lt.ne (congrArg (pos b) (pos_inj p e))).elim
    exact (h.asymm (back y ys x xs e)).elim
  refine ⟨b,db,?_,rg⟩
  intro x hx y hy
  have xs := (mem_sdiff.mp hx).2
  have ys := (mem_sdiff.mp hy).2
  refine ⟨step x xs y ys,fun lt => ?_⟩
  rcases lt_trichotomy (pos b x) (pos b y) with e|e|e
  · exact e
  · exact (lt.ne (congrArg (pos p) (pos_inj b e))).elim
  exact (lt.asymm (step y ys x xs e)).elim

lemma start (ha : Anti F (n-S.card)) (sat : Saturated S F f)
    (rng : ∀ i ≤ S.card, f i ≤ S.card)
    (inj : ∀ i ≤ S.card, ∀ j ≤ S.card, f i = f j → i = j)
    (edge : ∀ i ≤ S.card, f i = 0 ∨ f i = S.card → i+2 ≤ S.card)
    (r : ℕ) (hr : r+4 ≤ S.card) (er : f r = S.card) (d : Double S F p) :
    ∃ a, UniformD S F a r := by
  obtain ⟨w,_,rev,rank⟩ := turn (universal S) p
  have hole : Hole S F w := by
    apply far_hole ha d ∅
    · exact fun x xs _ y ys _ => rev x xs y ys
    intro x xs
    rw [rank x xs,card_empty]
    split_ifs <;> omega
  obtain ⟨a,da,sa⟩ := sat w hole
  refine ⟨a,force ha sat rng inj da a r (by omega) ∅ (by intros; assumption) ?_⟩
  intro x xs
  have e : f (rk a S x) = 0 ∨ f (rk a S x) = S.card := by
    rw [← sa.1 x xs,rank x xs]
    split <;> simp
  have h := edge _ (rk_bound _ _ _) e
  rw [er,card_empty]
  omega

lemma propagate (ha : Anti F (n-S.card)) (sat : Saturated S F f)
    (rng : ∀ i ≤ S.card, f i ≤ S.card)
    (inj : ∀ i ≤ S.card, ∀ j ≤ S.card, f i = f j → i = j)
    (r : ℕ) (hr : r+4 ≤ S.card) (er : f r = S.card)
    (first : UniformD S F p r) (q : Word n) : UniformD S F q r := by
  have all (u : Word n) : UniformD S F (u * p) r := by
    induction u using Equiv.Perm.swap_induction_on with
    | one => simpa using first
    | swap_mul u x y _ ih =>
      obtain ⟨a,da,oa,ra⟩ := ih
      rw [mul_assoc]
      apply force ha sat rng inj da _ r (by omega) {x,y}
      · have keep (z) (hz : z ∉ ({x,y} : Pool n)) :
            pos (Equiv.swap x y * (u * p)) z = pos (u * p) z := by
          simp only [mem_insert,mem_singleton,not_or] at hz
          change ((Equiv.swap x y * (u * p))⁻¹ z).val = ((u * p)⁻¹ z).val
          simp [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne hz.1 hz.2]
        intro i si ie j sj je lt
        rw [keep i ie,keep j je]
        exact (oa i (by simp [si]) j (by simp [sj])).mp lt
      intro i si
      have c := card_insert_le x ({y} : Pool n)
      rw [card_singleton] at c
      rw [ra i si,er]
      omega
  simpa using all (q * p⁻¹)

lemma spread (ha : Anti F (n-S.card)) (sat : Saturated S F f)
    (rng : ∀ i ≤ S.card, f i ≤ S.card)
    (inj : ∀ i ≤ S.card, ∀ j ≤ S.card, f i = f j → i = j)
    {j k : ℕ} (hk : k ≤ S.card) (sep : f k+2 ≤ j ∨ j+2 ≤ f k)
    (first : UniformD S F p j) : UniformD S F p k := by
  obtain ⟨a,da,oa,ra⟩ := first
  apply force ha sat rng inj da _ k hk ∅
  · intro i si _ l sl _ lt
    exact (oa i (by simp [si]) l (by simp [sl])).mp lt
  intro i si
  rw [ra i si,card_empty]
  omega

lemma impossible {j k : ℕ} (ha : Anti F (n-S.card)) (jk : j+2 ≤ k)
    (left : ∀ p, UniformD S F p j) (right : ∀ p, UniformD S F p k) : False := by
  obtain ⟨a,da,_,ra⟩ := left 1
  obtain ⟨q,hq⟩ := UChart.realizing (fun x => n-pos a x)
  obtain ⟨b,db,ob,rb⟩ := right q
  have hole : Hole S F b := by
    apply far_hole ha da ∅
    · intro x xs _ y ys _ lt
      apply (ob y (by simp [ys]) x (by simp [xs])).mpr
      have ay : pos a y < n := (a.symm y).isLt
      exact hq _ _ (by omega)
    intro x xs
    rw [ra x xs,rb x xs,card_empty]
    omega
  unfold Double at db
  rw [show line S F b = ∅ from hole,card_empty] at db
  omega

end UGapSpin
open Finset UBound UPacket UGapSpin

theorem ulam_double_layout_rigidity {n : ℕ} (S : Pool n) (sc : 5 ≤ S.card)
    (F : Fam n) (ha : Anti F (n-S.card)) :
    (∑ p ∈ reps S, min 2 (line S F p).card) ≤ n.descFactorial (n-S.card) ∧
    (n.descFactorial (n-S.card) ≤ ∑ p ∈ reps S, min 2 (line S F p).card →
      ∃ w : Word n, F = cylinder w (univ \ S)) := by
  obtain ⟨f,r,j,k,rng,inj,edge,hr,er,jk,hk,hj,link,rig⟩ := ulam_gap_rotation S sc
  obtain ⟨le,sharp⟩ := ulam_double_layout_transport S F ha f rng inj rig
  refine ⟨le,fun mass => ?_⟩
  have sat := sharp mass
  have single (a) : ¬Double S F a := by
    intro d
    obtain ⟨p,first⟩ := UGapSpin.start ha sat rng inj edge r hr er d
    have all := UGapSpin.propagate ha sat rng inj r hr er first
    have left (q) : UniformD S F q j := UGapSpin.spread ha sat rng inj (by omega) hj (all q)
    exact UGapSpin.impossible ha jk left (fun q => UGapSpin.spread ha sat rng inj hk link (left q))
  apply ulam_full_layout_rigidity S (by omega) F ha
  intro p
  have ne : (line S F p).Nonempty := by
    by_contra h
    obtain ⟨a,da,_⟩ := sat p (not_nonempty_iff_eq_empty.mp h)
    exact single a da
  obtain ⟨q,hq⟩ := ne
  exact ⟨q,mem_line.mp hq⟩
