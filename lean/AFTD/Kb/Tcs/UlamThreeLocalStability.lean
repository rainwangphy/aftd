import AFTD.Prelude
import AFTD.Kb.Tcs.UlamThreeAnchoredExpansion
import AFTD.Kb.Tcs.UlamThreeRigidityReduction
import AFTD.Kb.Tcs.UlamThreeShadowHoles
import AFTD.Kb.Tcs.UlamThreeMissingTraces
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.UlamThreePivots
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.UlamLiftedBallStrict

/-!
# ulam_three_local_stability

Topic: combinatorics   Node: 570fde981ae7

Provenance: original. Related work: IN-3904, OP-4544. Uniform stability for triple-sharing permutations, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Theorem 1.2 and Section 6. See state/campaigns/ulam_three_anticode/stability.md and mixing.md. Uses the two-list argument in the same campaign.

For each natural k there is a positive integer M independent of n such that the following holds. For n at least three, take any family F of permutations satisfying the numerical two-list cap. This means that for every split of the labels into a subset and its complement, the union, over members of F, of all interleavings of their restrictions to the two parts has size at most n!/2. Fix a set V of three labels and a permutation d, and let C be all permutations inducing the order of d on V. If M times the number of rows of C outside F is strictly less than the size of C, then the size of F plus k times the number of its rows outside C is at most n!/6.
-/

open Finset UBound UCutRank UAlts
open scoped Classical
namespace UCharge
variable {n : ℕ}
lemma miss {k M : ℕ} (rule : Expansion k M)
    (F : Fam n) (hf : Cap F) (x y z : Fin n) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (small : M * (tri x y z \ F).card < (tri x y z).card) :
    k * (wrong F y z).card ≤ 12 * (tri x y z \ F).card := by
  have h := ulam_three_missing_traces F hf x y z xy xz yz
  have inH (u) (hu : u ∈ alt F x y z false) : Anchor (tri x y z \ F) x y z u := by
    obtain ⟨a,b,c,d,e,f⟩ := (mem_filter.mp hu).2
    refine ⟨a,b,c,d,e,?_⟩
    intro w hw p q
    exact mem_sdiff.mpr ⟨hw,fun wf => f ⟨_,wf,p.symm,q.symm⟩⟩
  have bound := rule _ _ _ xy xz yz _ sdiff_subset small _ inH
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
  linarith only [Nat.mul_le_mul_left k h,bound]


lemma charge {M k : ℕ} (rule : Expansion (24*(k+1)) M) (hn : 3 ≤ n)
    (F : Fam n) (cap : Cap F) (a b c : Fin n) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (small : M * (tri a b c \ F).card < (tri a b c).card) :
    F.card + k * (F \ tri a b c).card ≤ n.descFactorial (n-3) := by
  let C := tri a b c
  have r := miss rule F cap a b c ab ac bc small
  have eq : (tri c b a).card = C.card :=
    (tri_size c b a bc.symm ac.symm ab.symm hn).trans (tri_size a b c ab ac bc hn).symm
  have l := miss rule _ (cap_back F cap) c b a bc.symm ac.symm ab.symm (by
    rw [holes_back,eq]; exact small)
  rw [holes_back,wrong_back] at l
  have sub : F \ C ⊆ wrong F a b ∪ wrong F b c := by
    intro w hw
    obtain ⟨fw,no⟩ := mem_sdiff.mp hw
    have p : pos w a ≠ pos w b := fun h => ab (pos_inj w h)
    have q : pos w b ≠ pos w c := fun h => bc (pos_inj w h)
    simp only [wrong,mem_union,mem_filter,fw,true_and]
    change w ∉ tri a b c at no
    simp only [tri,mem_filter,mem_univ,true_and] at no
    omega
  have out := (card_le_card sub).trans (card_union_le _ _)
  change 24 * (k+1) * _ ≤ 12 * (C \ F).card at l r
  have step : (k+1)*(F \ C).card ≤ (C \ F).card := by
    have t := Nat.mul_le_mul_left (24*(k+1)) out
    linarith only [t,l,r]
  have eqc : C.card = n.descFactorial (n-3) := tri_size a b c ab ac bc hn
  have f := card_sdiff_add_card_inter F C
  have g := card_sdiff_add_card_inter C F
  rw [inter_comm] at g
  rw [add_mul,one_mul] at step
  change F.card + k * (F \ C).card ≤ _
  omega

lemma describe (V : Pool n) (v3 : V.card = 3) (d : Word n) :
    ∃ x y z : Fin n, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ cylinder d (univ \ V) = tri x y z := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp v3
  have step (x y z : Fin n) (u : pos d x < pos d y) (v : pos d y < pos d z)
      (q : ({a,b,c} : Pool n) = {x,y,z}) :
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ cylinder d (univ \ {a,b,c}) = tri x y z := by
    refine ⟨fun e => u.ne (congrArg (pos d) e),fun e => (u.trans v).ne (congrArg (pos d) e),
      fun e => v.ne (congrArg (pos d) e),?_⟩
    ext w
    rw [q,mem_cylinder,show (univ : Pool n) \ (univ \ {x,y,z}) = {x,y,z} by ext; simp,tri,mem_filter]
    constructor
    · intro h
      exact ⟨mem_univ _,(h x (by simp) y (by simp)).mpr u,(h y (by simp) z (by simp)).mpr v⟩
    rintro ⟨_,wx,wy⟩ i hi j hj
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> omega
  have x : pos d a ≠ pos d b := fun e => ab (pos_inj d e)
  have y : pos d a ≠ pos d c := fun e => ac (pos_inj d e)
  have z : pos d b ≠ pos d c := fun e => bc (pos_inj d e)
  by_cases u : pos d a < pos d b
  · by_cases v : pos d b < pos d c
    · exact ⟨a,b,c,step a b c u v rfl⟩
    by_cases w : pos d a < pos d c
    · exact ⟨a,c,b,step a c b w (by omega) (by ext; simp; tauto)⟩
    exact ⟨c,a,b,step c a b (by omega) u (by ext; simp; tauto)⟩
  by_cases v : pos d a < pos d c
  · exact ⟨b,a,c,step b a c (by omega) v (by ext; simp; tauto)⟩
  by_cases w : pos d b < pos d c
  · exact ⟨b,c,a,step b c a w (by omega) (by ext; simp; tauto)⟩
  exact ⟨c,b,a,step c b a (by omega) (by omega) (by ext; simp; tauto)⟩

end UCharge

theorem ulam_three_local_stability (k : ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∀ (n : ℕ) (_ : 3 ≤ n) (F : UBound.Fam n),
      UCutRank.Cap F → ∀ (V : UBound.Pool n), V.card = 3 → ∀ d : UBound.Word n,
        let C := UBound.cylinder d (Finset.univ \ V)
        M * (C \ F).card < C.card →
        F.card + k * (F \ C).card ≤ n.descFactorial (n-3) := by
  obtain ⟨M,mp,h⟩ := ulam_three_anchored_expansion (24*(k+1)) (by positivity)
  refine ⟨M,mp,?_⟩
  intro n hn F cap V v3 d C small
  obtain ⟨x,y,z,xy,xz,yz,ec⟩ := UCharge.describe V v3 d
  unfold C at *
  rw [ec] at small ⊢
  exact UCharge.charge h hn F cap x y z xy xz yz small
