import AFTD.Prelude
import AFTD.Kb.Tcs.UlamLayoutDoubleSlack
import AFTD.Kb.Tcs.UlamLayoutUniformExpansion
import AFTD.Kb.Tcs.UlamLayoutOrderApproximation
import AFTD.Kb.Tcs.UlamCanonicalLayoutDensity
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamFewHolesLayoutRate
import AFTD.Kb.Tcs.UlamLayoutExpansionThin
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamDoubleLayoutRigidity

/-!
# ulam_capped_layout_stability

Topic: combinatorics   Node: 575137e0a3a5

Provenance: original. Related work: IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/powers-3959.md

For each natural t≥39 there is a positive natural C uniform in n such that for any set S of t marks and any family F satisfying Anti F (n−t), there is a word w for which the symmetric difference between F and cylinder w (univ ∖ S) has size at most C times the deficit of the two-filling count. This deficit is n.descFactorial (n−t) minus the sum over p in UGapSpin.reps S of min 2 (UGapSpin.line S F p).card. The symmetric difference is counted by adding the two set differences.
-/

set_option maxHeartbeats 1200000
namespace UGapSlack
open UBound UGapSpin UGapMass UGapNeighbors UGapOrbit Finset
open scoped Classical
variable {n t K : ℕ} {S : Pool n} {G : Fam n}

def Margin (S : Pool n) (K : ℕ) : Prop :=
  ∀ A B : Fam n, UGapOrbit.Forces S A B → 2*A.card ≤ (reps S).card →
    (K+1)*A.card ≤ K*B.card

def Unique (S : Pool n) (G : Fam n) :=
  ∀ a ∈ G, ∀ b ∈ G, Agree S a b → a = b

lemma cut (sp : Margin S K) (ha : Anti G (n-S.card)) (one : Unique S G)
    (A B : Fam n) (ag : A ⊆ G) (bg : B ⊆ G)
    (diff : ∀ p ∈ A, ∀ q ∈ B, ¬ Same p q S)
    (small : 2*A.card ≤ (reps S).card) :
    (K+1)*A.card ≤ K*((reps S).card-B.card) := by
  let f := UGapMass.canon S
  have cnt (Y : Fam n) (ys : Y ⊆ G) : (Y.image f).card = Y.card := by
    apply card_image_of_injOn
    intro p hp q hq e
    have r : Agree S (f p) p := UGapMass.agree _ _
    rw [e] at r
    exact one p (ys hp) q (ys hq) (r.symm.trans (UGapMass.agree _ _))
  have cover (Y : Fam n) : Y.image f ⊆ reps S :=
    image_subset_iff.mpr fun _ _ => UGapMass.mem _ _
  have edge : UGapOrbit.Forces S (A.image f) (reps S \ B.image f) := by
    refine ⟨cover _,sdiff_subset,?_⟩
    intro p hp q hq link
    obtain ⟨a,ap,rfl⟩ := mem_image.mp hp
    refine mem_sdiff.mpr ⟨hq,fun sub => ?_⟩
    obtain ⟨b,bq,rfl⟩ := mem_image.mp sub
    apply diff a ap b bq
    have h := ha a (ag ap) b (bg bq)
    have sn : S.card ≤ n := by simpa using card_le_univ S
    exact link a b (UGapMass.agree _ _) (UGapMass.agree _ _) (by omega)
  have h := sp _ _ edge (by rwa [cnt _ ag])
  rwa [card_sdiff_of_subset (cover B),cnt _ ag,cnt _ bg] at h

lemma bin (sp : Margin S K) (ha : Anti G (n-S.card)) (one : Unique S G)
    {h : ℕ} (gh : G.card+h = (reps S).card) (x y : Fin n) (xs : x ∈ S) (ys : y ∈ S) :
    ∃ D : Fam n, D.card ≤ K*h ∧ ∀ p ∈ G \ D, ∀ q ∈ G \ D,
      pos p x < pos p y ↔ pos q x < pos q y := by
  let A := G.filter (fun p => pos p x < pos p y)
  let B := G.filter (fun p => ¬ pos p x < pos p y)
  have ab : A.card+B.card = G.card := card_filter_add_card_filter_not (s:=G) _
  have apart (p) (hp : p ∈ A) (q) (hq : q ∈ B) : ¬ Same p q S :=
    fun e => (mem_filter.mp hq).2 ((e x xs y ys).mp (mem_filter.mp hp).2)
  rcases le_total A.card B.card with small|small
  · have r := cut sp ha one A B (filter_subset _ _) (filter_subset _ _) apart (by omega)
    rw [show (reps S).card - B.card = A.card+h by omega,add_mul,one_mul,mul_add] at r
    refine ⟨A,by omega,?_⟩
    have no (p) (hp : p ∈ G \ A) : ¬pos p x < pos p y :=
      fun e => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,e⟩)
    intro p hp q hq
    simp [no p hp,no q hq]
  have r := cut sp ha one B A (filter_subset _ _) (filter_subset _ _)
    (fun q hq p hp e => apart p hp q hq e.symm) (by omega)
  rw [show (reps S).card - A.card = B.card+h by omega,add_mul,one_mul,mul_add] at r
  refine ⟨B,by omega,?_⟩
  have yes (p) (hp : p ∈ G \ B) : pos p x < pos p y :=
    Classical.byContradiction fun e => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,e⟩)
  intro p hp q hq
  simp [yes p hp,yes q hq]

lemma core (sp : Margin S K) (ha : Anti G (n-S.card)) (one : Unique S G)
    {h : ℕ} (gh : G.card+h = (reps S).card) :
    ∃ w : Word n, G.card ≤ (G ∩ cylinder w (univ \ S)).card + S.card*S.card*(K*h) := by
  let P := S ×ˢ S
  choose D bound agree using fun z : ↥P => bin sp ha one gh z.val.1 z.val.2
    (mem_product.mp z.property).1 (mem_product.mp z.property).2
  let U := univ.biUnion D
  have cost : U.card ≤ S.card*S.card*(K*h) := by
    have v := card_biUnion_le (s:=univ) (t:=D)
    refine v.trans ((sum_le_sum (fun z _ => bound z)).trans ?_)
    simp [P]
  let L := G \ U
  have all (p) (hp : p ∈ L) (z : ↥P) : p ∈ G \ D z :=
    mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1,fun he =>
      (mem_sdiff.mp hp).2 (mem_biUnion.mpr ⟨z,mem_univ _,he⟩)⟩
  have pick : ∃ w : Word n, L ⊆ G ∩ cylinder w (univ \ S) := by
    by_cases ne : L.Nonempty
    · obtain ⟨w,hw⟩ := ne
      refine ⟨w,fun p hp => mem_inter.mpr ⟨(mem_sdiff.mp hp).1,mem_cylinder.mpr ?_⟩⟩
      rw [show univ \ (univ \ S) = S by ext; simp]
      intro x hx y hy
      let z : ↥P := ⟨(x,y),mem_product.mpr ⟨hx,hy⟩⟩
      exact agree z _ (all p hp z) _ (all w hw z)
    exact ⟨1,(not_nonempty_iff_eq_empty.mp ne) ▸ empty_subset _⟩
  obtain ⟨w,hw⟩ := pick
  have v : G.card ≤ L.card + U.card := by
    have k := card_sdiff_add_card_inter G U
    have h := card_le_card (show G ∩ U ⊆ U from inter_subset_right)
    unfold L
    omega
  exact ⟨w,v.trans (Nat.add_le_add (card_le_card hw) cost)⟩
end UGapSlack

open Finset UBound UGapSpin UGapNeighbors UGapSlack
open scoped Classical

theorem ulam_capped_layout_stability (t : ℕ) (ht : 39 ≤ t) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, ∀ S : Pool n, S.card = t → ∀ F : Fam n,
      Anti F (n-t) → ∃ w : Word n,
      (F \ cylinder w (univ \ S)).card + (cylinder w (univ \ S) \ F).card ≤
        C * (n.descFactorial (n-t) - ∑ p ∈ reps S, min 2 (UGapSpin.line S F p).card) := by
  obtain ⟨L,lp,slack⟩ := ulam_layout_double_slack t ht
  obtain ⟨K,kp,expand⟩ := ulam_layout_uniform_expansion t ht
  let R := t.factorial + 2 + 2*(t*t*K)
  refine ⟨R*L,by unfold R; positivity,?_⟩
  intro n S st F ha
  have sp : UGapSlack.Margin S K := by
    unfold UGapSlack.Margin
    rw [size_reps,st]
    exact expand n S st
  let H := (UGapNeighbors.holes S F).card
  let M := n.descFactorial (n-t)
  obtain ⟨G,gf,gh,one⟩ := UGapNeighbors.select S F
  have ganti : Anti G (n-S.card) := by
    rw [st]
    exact fun a h b k => ha a (gf h) b (gf k)
  have sum : G.card+H = (reps S).card := by rw [size_reps]; exact gh
  obtain ⟨w,lim⟩ := UGapSlack.core sp ganti one sum
  let P := cylinder w (univ \ S)
  have cl : P.card = M := by
    rw [show P = cylinder w (univ \ S) from rfl,card_cylinder,
      card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,st]
  have inside : G.card ≤ (F ∩ P).card + (t*t*K)*H := by
    rw [st,← mul_assoc] at lim
    exact lim.trans (Nat.add_le_add_right (card_le_card (inter_subset_inter_right gf)) _)
  have extra := UGapSlack.excess S F
  have cnt := UGapSlack.total S F
  have capped : UGapSlack.mass S F ≤ M := by
    unfold M
    rw [← st]
    exact (ulam_double_layout_rigidity S (by omega) F (by rwa [st])).1
  have hs : (reps S).card = M := by rw [size_reps,st]
  rw [hs,st] at extra
  rw [hs] at cnt sum
  have ds : (UGapSlack.doubles S F).card ≤ H := by unfold H; omega
  have pay := extra.trans (Nat.add_le_add_left (Nat.mul_le_mul_left t.factorial ds) _)
  have bound := slack n S st F ha
  change L * UGapSlack.mass S F + H ≤ L*M at bound
  have bills : H ≤ L*(M-UGapSlack.mass S F) := by rw [Nat.mul_sub]; omega
  refine ⟨w,?_⟩
  rw [mul_assoc R L]
  refine le_trans (b:=R*H) ?_ (Nat.mul_le_mul_left R bills)
  change (F \ P).card + (P \ F).card ≤ _
  have b := card_sdiff_add_card_inter F P
  have c := card_sdiff_add_card_inter P F
  rw [inter_comm P F] at c
  unfold R
  rw [add_mul,add_mul,mul_assoc 2]
  omega
