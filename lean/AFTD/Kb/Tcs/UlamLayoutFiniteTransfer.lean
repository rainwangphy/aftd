import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFixedCylinderStability
import AFTD.Kb.Tcs.UlamThinOrders
import AFTD.Kb.Tcs.UlamFiniteProgram
import AFTD.Kb.Tcs.UlamLayoutRateLower
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.UlamRobustPopular
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamSharedSupports

/-!
# ulam_layout_finite_transfer

Topic: combinatorics   Node: 835404808e9a

Provenance: original. Related work: IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Use the five-list result ulam_five_blocks on a triple and the colored gap matching of ulam_peel_matching on the full support. See state/campaigns/ulam_anticode_conjecture/thick-4048.md

For every natural t≥3 there exists a natural K such that for all naturals k,m with K<k and t≤m, UTest.Holds t m (2*k) and UTest.Check t m k imply ULayoutRate t (m!+2*k). Holds means that from every pairwise t-sharing family on each n≥m one may delete at most n!/(2k) rows so the remaining pairs share t labels in order within a single m-set. Check means that from every such t-sharing family on m symbols of size at least m!/t!−m!/k one may delete at most m!/k rows leaving a family prescribing a fixed order on t labels. The conclusion ULayoutRate t c asserts that every pairwise t-sharing family F on n=d+t labels admits t marks and a subfamily G with distinct layouts of positions outside these marks and (c+1)|F| ≤ c n!/t!+|G|.
-/

set_option maxHeartbeats 1800000
open UBound UTest Finset
open scoped Classical
set_option maxHeartbeats 1300000

namespace UDeepSlots
variable {n : ℕ}

private lemma carry_fact {a b : ℕ} (ab : a ≤ b) :
    a.factorial * b.descFactorial (b-a) = b.factorial := by
  have h := Nat.factorial_mul_descFactorial (Nat.sub_le b a)
  rwa [show b-(b-a) = a by omega] at h

lemma carry_near {t m k : ℕ} (hm : t ≤ m) (cover : Holds t m (2*k)) (test : Check t m k)
    (mn : m ≤ n) (F : Fam n) (anti : Anti F (n-t))
    (big : 2*k*n.descFactorial (n-t) ≤ 2*k*F.card + n.factorial) : Close t F k 2 := by
  obtain ⟨S,G,sm,gf,ga,small⟩ := cover n mn F anti
  obtain ⟨u,e,_,rel,metric,cap,onto⟩ := ULocal.project S sm
  let A := G.image u
  let M := n.descFactorial (n-m)
  have posM : 0 < M := Nat.descFactorial_pos.mpr (Nat.sub_le n m)
  have total : M*m.factorial = n.factorial :=
    (Nat.mul_comm M m.factorial).trans (carry_fact mn)
  have mult : n.descFactorial (n-t) = M*m.descFactorial (m-t) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos t)
    rw [carry_fact (hm.trans mn), Nat.mul_left_comm, carry_fact hm, total]
  have ant : Anti A (m-t) := by
    intro a ha b hb
    obtain ⟨f,hf,rfl⟩ := mem_image.mp ha
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hb
    have h := metric f g
    rw [dist_univ] at h
    have d := ga f hf g hg
    omega
  have bound : k*m.descFactorial (m-t) ≤ k*A.card + m.factorial := by
    have count : G.card ≤ M*A.card := cap G G (Subset.refl _)
    apply Nat.le_of_mul_le_mul_left _ posM
    have le := Nat.mul_le_mul_left (2*k) count
    have inc : F.card = G.card + (F.card-G.card) := (Nat.add_sub_of_le (card_le_card gf)).symm
    rw [mult,inc,Nat.mul_add,← total] at big
    rw [← total] at small
    rw [Nat.mul_add]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    nlinarith only [big,small,le]
  obtain ⟨V,v,T,vt,ta,ord,loss⟩ := test A ant bound
  obtain ⟨b,hb⟩ := onto v
  let H := G.filter fun g => u g ∈ T
  have hg : H ⊆ G := filter_subset _ _
  refine ⟨V.image e,b,H,?_,hg.trans gf,?_,?_⟩
  · rw [card_image_of_injective _ e.injective, vt]
  · intro g h
    apply (rel g b V).mp
    rw [hb]
    exact ord _ (mem_filter.mp h).2
  · have sub : (G \ H).image u ⊆ A \ T := by
      intro y hy
      obtain ⟨g,hg',rfl⟩ := mem_image.mp hy
      obtain ⟨gin,gout⟩ := mem_sdiff.mp hg'
      exact mem_sdiff.mpr ⟨mem_image_of_mem u gin,
        fun h => gout (mem_filter.mpr ⟨gin,h⟩)⟩
    have count : (G \ H).card ≤ M*(A \ T).card :=
      (cap (G \ H) (G \ H) (Subset.refl _)).trans
        (Nat.mul_le_mul_left M (card_le_card sub))
    rw [card_sdiff_of_subset hg, card_sdiff_of_subset ta] at count
    rw [one_mul] at loss
    have tail : k*(G.card-H.card) ≤ n.factorial := by
      calc
        _ ≤ k*(M*(A.card-T.card)) := Nat.mul_le_mul_left k count
        _ = M*(k*(A.card-T.card)) := Nat.mul_left_comm _ _ _
        _ ≤ M*m.factorial := Nat.mul_le_mul_left M loss
        _ = n.factorial := total
    have cut : F.card-H.card = (F.card-G.card) + (G.card-H.card) := by
      have h₁ := card_le_card hg
      have h₂ := card_le_card gf
      omega
    rw [cut, Nat.mul_add, two_mul]
    have le : k*(F.card-G.card) ≤ n.factorial := by rw [Nat.mul_assoc] at small; omega
    exact Nat.add_le_add le tail

end UDeepSlots

open UDeepSlots

theorem ulam_layout_finite_transfer (t : ℕ) (ht : 3 ≤ t) :
    ∃ K : ℕ, ∀ k m : ℕ, K < k → t ≤ m → UTest.Holds t m (2*k) →
      UTest.Check t m k → ULayoutRate t (m.factorial+2*k) := by
  obtain ⟨L,_,thin⟩ := ulam_thin_orders t (t.factorial+1) ht (Nat.succ_pos _)
  obtain ⟨M,mp,localRule⟩ := ulam_fixed_cylinder_stability t 2 ht (by decide)
  refine ⟨2*t.factorial*L + 3*M,?_⟩
  intro k m high tm cover test
  have weak : UTest.Holds t m k := by
    intro n mn F hf
    obtain ⟨S,G,sz,sub,cond,le⟩ := cover n mn F hf
    rw [Nat.mul_assoc] at le
    exact ⟨S,G,sz,sub,cond,by omega⟩
  have exactRule := UTest.covered ht tm weak test (UTest.utest_rigid thin (by omega))
  intro n d eq F ha
  have tn : t ≤ n := by omega
  have a : Anti F (n-t) := by rwa [show n-t = d by omega]
  let c := m.factorial+2*k
  let r := n.descFactorial d
  let lonely (S : Pool n) (w : Word n) := F ∩ cylinder w (univ \ S)
  by_cases small : (c+1)*F.card ≤ c*r
  · obtain ⟨S,_,st⟩ := exists_subset_card_eq (show t ≤ (univ : Pool n).card by simpa using tn)
    exact ⟨S,∅,st,empty_subset _,by simp,small.trans (Nat.le_add_right _ _)⟩
  have near : ∃ (S : Pool n) (w : Word n), S.card = t ∧ 2*F.card ≤ r + (lonely S w).card := by
    by_cases mn : m ≤ n
    swap
    · have upper : F.card ≤ c := by
        have le : F.card ≤ n.factorial := by
          simpa only [Word,Fintype.card_perm,Fintype.card_fin] using card_le_univ F
        exact (le.trans (Nat.factorial_le (le_of_not_ge mn))).trans (Nat.le_add_right _ _)
      have big : r ≤ F.card := by
        by_contra! h
        have le := Nat.mul_le_mul_left c h
        rw [Nat.add_mul,one_mul] at small
        rw [Nat.mul_succ] at le
        omega
      obtain ⟨Q,w,qd,form⟩ := exactRule n tn F a (by rwa [show n-t = d by omega])
      refine ⟨univ \ Q,w,?_,?_⟩
      · rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,qd]
        omega
      unfold lonely
      rw [Finset.sdiff_sdiff_eq_self (subset_univ Q),← form,inter_self]
      have sz : F.card = r := by rw [form,card_cylinder,qd,show n-t = d by omega]
      omega
    have upper : F.card ≤ n.factorial := by
      simpa only [Word,Fintype.card_perm,Fintype.card_fin] using card_le_univ F
    have big : 2*k*n.descFactorial (n-t) ≤ 2*k*F.card + n.factorial := by
      rw [show n-t = d by omega]
      change 2*k*r ≤ _
      by_cases good : r ≤ F.card
      · exact (Nat.mul_le_mul_left (2*k) good).trans (Nat.le_add_right _ _)
      have le := Nat.mul_le_mul_left m.factorial (le_of_not_ge good)
      unfold c at small
      simp only [Nat.add_mul,one_mul] at small
      omega
    obtain ⟨S,w,G,st,gf,co,pay⟩ := carry_near tm cover test mn F a big
    let P := cylinder w (univ \ S)
    have sub : G ⊆ F ∩ P := fun b h =>
      mem_inter.mpr ⟨gf h,mem_cylinder.mpr (by simpa using co _ h)⟩
    have sz : P.card = r := by
      unfold P r
      rw [card_cylinder,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,st,
        show n-t = d by omega]
    have inc := card_le_card sub
    have e := card_sdiff_add_card_inter F P
    have f := card_sdiff_add_card_inter P F
    rw [inter_comm] at f
    have h : k*(P \ F).card ≤ 3*n.factorial := by
      have gap : (P \ F).card ≤ (r-F.card) + (F.card-G.card) := by omega
      have left : k*(r-F.card) ≤ n.factorial := by
        rw [show n-t = d by omega, Nat.mul_assoc] at big
        change 2*(k*r) ≤ 2*k*F.card+n.factorial at big
        rw [Nat.mul_assoc] at big
        rw [Nat.mul_sub]
        omega
      calc
        _ ≤ k*((r-F.card)+(F.card-G.card)) := Nat.mul_le_mul_left _ gap
        _ ≤ 3*n.factorial := by rw [Nat.mul_add]; omega
    have few : M*(P \ F).card < n.factorial := by
      rcases Nat.eq_zero_or_pos (P \ F).card with zero|pos
      · rw [zero,mul_zero]
        exact Nat.factorial_pos _
      have strict := Nat.mul_lt_mul_of_pos_right (by omega : 3*M < k) pos
      rw [Nat.mul_assoc] at strict
      omega
    have paid : 2*(F \ P).card ≤ (P \ F).card := by
      have eqp : ((univ : Fam n).filter fun b => Same b w S) = P := by
        ext b
        simp [P,mem_cylinder]
      have rule := localRule S st F w a
      dsimp only at rule
      rw [eqp] at rule
      exact rule few
    exact ⟨S,w,st,show 2*F.card ≤ r + (F ∩ P).card from by omega⟩
  obtain ⟨S,w,st,le⟩ := near
  refine ⟨S,lonely S w,st,inter_subset_left,?_,?_⟩
  · intro b hb u hu same
    exact fill b u (univ \ S) ((mem_cylinder.mp (mem_inter.mp hb).2).trans
      (mem_cylinder.mp (mem_inter.mp hu).2).symm) (fun i hi => same i (mem_sdiff.mp hi).2)
  have sz : (lonely S w).card ≤ F.card := card_le_card inter_subset_left
  have high' : F.card ≤ r := by omega
  have step := Nat.mul_le_mul_left (c-1) high'
  have cpos : 0 < c := by unfold c; positivity
  change (c+1)*F.card ≤ c*r+(lonely S w).card
  calc
    _ = (c-1)*F.card+2*F.card := by rw [← Nat.add_mul,show c-1+2 = c+1 by omega]
    _ ≤ (c-1)*r + (r+(lonely S w).card) := Nat.add_le_add step le
    _ = _ := by rw [← Nat.add_assoc,← Nat.succ_mul, show (c-1).succ = c by omega]
