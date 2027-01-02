import AFTD.Prelude
import AFTD.Kb.Tcs.UlamUniformOrderGap
import AFTD.Kb.Tcs.UlamTwiceOrderAnticode
import AFTD.Kb.Tcs.UlamSparseOrdersStability
import AFTD.Kb.Tcs.UlamExtensionWeights
import AFTD.Kb.Tcs.UlamThreeCommonOrders
import AFTD.Kb.Tcs.UlamRelabelingAnticode
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_twice_order_stability

Topic: combinatorics   Node: fae80f055110

Provenance: original. Related work: IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Uses the two-color variance bound ulam_trace_isoperimetry, the path lemma ulam_cut_average and colored matching from ulam_peel_matching. See state/campaigns/ulam_anticode_conjecture/swap-4048.md

For every t≥3 there exists R uniform in n with the following property. Let Q be t+1 symbols out of n and F a family of permutations sharing t symbols in relative order pairwise. If there are at most 2t orders of Q in F, some x in Q and a permutation p satisfy that all but at most R times (n!/t!−|F|) members of F agree with p in relative order on Q minus x.
-/

set_option maxHeartbeats 1800000
open Finset UBound UPoint
namespace USwap

lemma stable_weights {n t L K D : ℕ} (ht : 3 ≤ t) (lp : 0 < L)
    (Q : Pool n) (size : Q.card = t+1) (T : Fam n)
    (sep : ∀ a ∈ T, ∀ b ∈ T, Same a b Q → a = b)
    (small : T.card ≤ 2*t)
    (w : Word n → ℕ) (cap : ∀ a ∈ T, w a ≤ L)
    (pair : ∀ a ∈ T, ∀ b ∈ T, 1 < UBound.dist a b Q → w a + w b < L)
    (gap : ∀ a ∈ T, ∀ b ∈ T, 1 < UBound.dist a b Q →
      min (w a) (w b) ≤ K*(L-(w a+w b)))
    (total : D + (∑ a ∈ T, w a) = (t+1)*L) :
    ∃ x ∈ Q, ∃ p : Word n, ∀ a ∈ T, (2*t*(K+1)+1)*D < w a → Same a p (Q.erase x) := by
  classical
  let q := (K+1)*D
  let X := T.filter fun a => q < w a
  have xt : X ⊆ T := filter_subset _ _
  by_cases few : X.card ≤ 3
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Q.card by omega)
    have hi : (∑ a ∈ T, w a) ≤ 2*t*q + 3*L := by
      calc
        _ ≤ ∑ a ∈ T, (q + if q < w a then L else 0) := by
          refine sum_le_sum fun a ha => ?_
          have := cap a ha
          split <;> omega
        _ = T.card*q + X.card*L := by
          rw [sum_add_distrib,← sum_filter,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul]
        _ ≤ 2*t*q + 3*L := Nat.add_le_add (Nat.mul_le_mul_right _ small) (Nat.mul_le_mul_right _ few)
    have g := Nat.mul_le_mul_right L (show 4 ≤ t+1 by omega)
    refine ⟨x,hx,1,?_⟩
    intro a ha too
    have h := cap a ha
    rw [Nat.add_mul,one_mul,Nat.mul_assoc] at too
    change 2*t*q + D < w a at too
    omega
  have close : ∀ a ∈ X, ∀ b ∈ X, UBound.dist a b Q ≤ 1 := by
    intro a ha b hb
    obtain ⟨at',ah⟩ := mem_filter.mp ha
    obtain ⟨bt,bh⟩ := mem_filter.mp hb
    by_contra! far
    have edge := pair _ at' _ bt far
    have lo : D ≤ q := Nat.le_mul_of_pos_left _ (by omega)
    have big : K*D ≤ q := Nat.mul_le_mul_right _ (by omega)
    let v (p : Word n) := w p + if p = a then D else 0
    have cap' (p) (hp : p ∈ T) : v p ≤ L := by
      by_cases eq : p = a
      · subst p
        simp only [v,if_true]
        omega
      simpa [v,eq] using cap p hp
    have spare (z) (hz : z ∈ T) (away : 1 < UBound.dist a z Q) : w a + w z + D < L := by
      have := gap _ at' _ hz away
      by_contra! short
      have vlow : K*(L-(w a+w z)) ≤ K*D := Nat.mul_le_mul_left _ (by omega)
      have qEq : q = K*D+D := Nat.succ_mul _ _
      omega
    have cross : ∀ p ∈ T, ∀ z ∈ T, 1 < UBound.dist p z Q → v p + v z < L := by
      intro p hp z hz away
      have diff : p ≠ z := by
        intro eq
        subst z
        have z : UBound.dist p p Q ≤ (∅ : Pool n).card := dist_le (by simpa using Same.refl p Q)
        simp only [card_empty] at z
        omega
      by_cases pa : p = a
      · subst p
        have := spare _ hz away
        simp only [v,if_true,if_neg diff.symm]
        omega
      by_cases za : z = a
      · subst z
        rw [dist_symm] at away
        have := spare _ hp away
        simp only [v,if_true,if_neg pa]
        omega
      simpa only [v,if_neg pa,if_neg za,add_zero] using pair p hp z hz away
    have eq : (∑ z ∈ T, v z) = (t+1)*L := by
      simp only [v,sum_add_distrib,sum_ite_eq',at',if_true]
      omega
    obtain ⟨x,xq,p,all⟩ := (ulam_extension_weights ht lp Q size T sep small v cap' cross).2 eq
    have cost : UBound.dist a b Q ≤ ({x} : Pool n).card :=
      dist_le (by rw [sdiff_singleton_eq_erase]; exact (all a at').trans (all b bt).symm)
    simp only [card_singleton] at cost
    omega
  obtain ⟨x,xq,p,all⟩ := (ulam_three_common_orders Q X X
    (fun a ha b hb => sep _ (xt ha) _ (xt hb)) (by omega) (Subset.refl _) (by omega) close).2
  refine ⟨x,xq,p,fun a ha h => all a (mem_filter.mpr ⟨ha,?_⟩)⟩
  have := Nat.le_mul_of_pos_left q (show 0 < 2*t by omega)
  rw [Nat.add_mul,one_mul,Nat.mul_assoc] at h
  change 2*t*q + D < w a at h
  omega

end USwap

theorem ulam_twice_order_stability (t : ℕ) (ht : 3 ≤ t) :
    ∃ R : ℕ, ∀ {n : ℕ} (Q : Pool n), Q.card = t+1 → ∀ F : Fam n, Anti F (n-t) →
      (F.image (fun a => UPoint.read a Q)).card ≤ 2*t →
      ∃ x ∈ Q, ∃ p : Word n, (F \ cylinder p (univ \ Q.erase x)).card ≤
        R*(n.descFactorial (n-t) - F.card) := by
  classical
  obtain ⟨K,gap⟩ := ulam_uniform_order_gap (t+1)
  refine ⟨2*t*(2*t*(K+1)+1),?_⟩
  intro n Q size F ha few
  obtain ⟨L,T,f,w,posL,total,short,maps,agrees,sep,sum,sw,cap,pair⟩ :=
    UOrderCount.slices ht Q size F ha
  let D := n.descFactorial (n-t) - F.card
  have bound := (ulam_twice_order_anticode ht Q size F ha few).1
  have mass : D + (∑ a ∈ T, w a) = (t+1)*L := by
    rw [sum,← total]
    exact Nat.sub_add_cancel bound
  have qn : Q.card ≤ n := by simpa using card_le_univ Q
  have tn : t ≤ n := by omega
  have factor : n.descFactorial (n-(t+1)) = L := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < t+1 by omega)
    rw [← total,show n-t = (n-(t+1))+1 by omega,Nat.descFactorial_succ,
      show n-(n-(t+1)) = t+1 by omega]
  have compare : ∀ a ∈ T, ∀ b ∈ T, 1 < UBound.dist a b Q →
      min (w a) (w b) ≤ K*(L-(w a+w b)) := by
    intro a _ b _ far
    have bad : ¬ ∃ S ⊆ Q, t ≤ S.card ∧ Same a b S := by
      rintro ⟨S,sq,ts,co⟩
      have h : UBound.dist a b Q ≤ (Q \ S).card := dist_le (by rwa [Finset.sdiff_sdiff_eq_self sq])
      rw [card_sdiff_of_subset sq] at h
      omega
    have slice (p) (z) (h : z ∈ F.filter fun v => f v = p) : Same z p Q := by
      obtain ⟨zf,rfl⟩ := mem_filter.mp h
      exact agrees z zf
    rw [sw a,sw b,← factor]
    apply gap ht Q size a b bad _ _ (slice a) (slice b)
    intro v hv u hu
    simpa only [Nat.sub_sub_self tn] using ha v (mem_filter.mp hv).1 u (mem_filter.mp hu).1
  obtain ⟨x,xq,p,heavy⟩ := USwap.stable_weights ht posL Q size T sep (short.trans few)
    w cap pair compare mass
  let E := F \ cylinder p (univ \ Q.erase x)
  have sub : E ⊆ F := sdiff_subset
  have light (a) (h : a ∈ T) :
      (E.filter fun b => f b = a).card ≤ (2*t*(K+1)+1)*D := by
    by_cases low : w a ≤ (2*t*(K+1)+1)*D
    · rw [sw a] at low
      exact (card_le_card (filter_subset_filter _ sub)).trans low
    have all := heavy a h (lt_of_not_ge low)
    have z : E.filter (fun b => f b = a) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro b hb eq
      have same := ((agrees b (sub hb)).mono (erase_subset x Q)).trans (eq.symm ▸ all :
        Same (f b) p (Q.erase x))
      exact (mem_sdiff.mp hb).2 (mem_cylinder.mpr (by simpa using same))
    simp [z]
  refine ⟨x,xq,p,?_⟩
  change E.card ≤ 2*t*(2*t*(K+1)+1)*D
  rw [card_eq_sum_card_fiberwise (show Set.MapsTo f ↑E ↑T from fun _ h => maps (sub h))]
  refine (sum_le_sum light).trans ?_
  rw [sum_const,Nat.nsmul_eq_mul,mul_assoc (2*t)]
  exact Nat.mul_le_mul_right _ (short.trans few)
