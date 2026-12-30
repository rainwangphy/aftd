import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidReduction
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidStrip
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_prepaid_spare_glue

Topic: social_choice   Node: 5bee837e11c2

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. A sufficient condition for ejr_prepaid_schemes_exist based on a choice between extra revenue and saturating seeds in a disjoint family. Motivation from the balanced grid and experiments 94942 and 94948.

A set U can be removed while transferring credit to or from the outside scheme. Claims meeting U may also be settled by outside seeds when fewer than z units of seed weight remain below t+1 and each such claim contains at least z units of seed weight outside U.
-/

namespace EJRFork
open Finset EJRPrepaid EJRThree
variable {n : ℕ}
def spare (D : Finset (Fin n)) (L : Blocks n) (t : ℕ) :=
  D.filter fun i => initial D L i ≤ t
def account (S D : Finset (Fin n)) (F : Finset (Finset (Fin n))) (a t u v z : ℕ) : Prop :=
  ∃ (Q : Finset (Finset (Fin n))) (K : ℕ) (L : Blocks n) (c r : Fin n → ℕ),
    0<K ∧ Q ⊆ F ∧ afford S D a Q ∧ inside F L ∧ (∀ G ∈ Q, G ∈ L) ∧
    (∀ i ∈ S, let h := initial D L i
              let b := jr (rest S D Q) i
              c i≤K ∧ r i≤K*(1+h) ∧ r i+c i*(t+1-h-b)+K*b≤K*(1+t)) ∧
    K*(t*(L.length*n+(D.card+S.card)*a)+u) ≤ t*(∑ i ∈ S, r i)*a+K*v ∧
    (∀ G ∈ F, (∀ i ∈ G, initial D L i ≤ t) → K*n ≤ (∑ i ∈ G, c i)*a) ∧
    (0 < z → (spare D L t).card*a < z)
def choice (S D : Finset (Fin n)) (F : Finset (Finset (Fin n))) (a t w : ℕ) : Prop :=
  account S D F a t (t*w) 0 0 ∨ account S D F a t 0 ((t-1)*n) w
end EJRFork
open EJRStrip EJRFork EJRThree EJRPrepaid Finset

theorem ejr_prepaid_spare_glue {n a t u v z : ℕ} (ht : 4 ≤ t) {S D U : Finset (Fin n)}
    {F P : Finset (Finset (Fin n))} {M : Blocks n}
    (us : U ⊆ S) (pf : P ⊆ F) (mm : inside F M) (pm : ∀ G ∈ P, G ∈ M)
    (aff : afford U (D ∩ U) a P)
    (settled : ∀ G ∈ F, ¬Disjoint G U →
      (∃ i ∈ G, t+1 ≤ initial D M i) ∨ (0<z ∧ z ≤ (G ∩ D).card*a ∧ Disjoint G (D ∩ U)))
    (b : Fin n → ℕ)
    (loc : ∀ i ∈ U, b i ≤ 1+initial D M i ∧ b i + jr (rest U (D ∩ U) P) i ≤ 1+t)
    (bal : t*(M.length*n+((D ∩ U).card+U.card)*a)+v ≤ t*(∑ i ∈ U, b i)*a+u)
    (ok : account (S \ U) (D \ U) (avoid F U) a t u v z) :
    possible S D F a t := by
  obtain ⟨Q,K,L,c,r,k,q,af,l,rateL,rate,cash,fee,sp⟩ := ok
  have grow (i) : initial D (M++L) i = initial D M i + deg L i := by
    rw [initial,initial,plus,add_assoc]
  have same (i) (hi : i ∉ U) : initial D (M++L) i = initial (D \ U) L i + deg M i := by
    simp only [initial,bonus,mem_sdiff,hi,not_false_eq_true,and_true,plus]; omega
  let C := fun i => if i ∈ U then 0 else c i
  let R := fun i => if i ∈ U then K*b i else r i
  refine ⟨P ∪ Q,K,M++L,C,R,k,union_subset pf (fun G g => (mem_filter.mp (q g)).1),
    trim us aff af,?_,?_,?_,?_,?_⟩
  · intro G g
    rcases List.mem_append.mp g with h|h
    · exact mm G h
    exact (mem_filter.mp (l G h)).1
  · intro G g
    exact List.mem_append.mpr ((mem_union.mp g).imp (pm G) (rateL G))
  · intro i hi
    have el (V W : Finset (Fin n)) (iv : i ∈ V) (wd : W ⊆ D)
        (A : Finset (Finset (Fin n))) (a' : A ⊆ P ∪ Q) :
        jr (rest S D (P ∪ Q)) i ≤ jr (rest V W A) i := by
      unfold jr
      split_ifs with x y
      · exact le_rfl
      · have h := mem_sdiff.mp x
        exact (y (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨iv,fun e => (mem_sdiff.mp h.1).2 (wd e)⟩,
          fun e => by obtain ⟨G,g,z⟩ := mem_biUnion.mp e; exact h.2 (mem_biUnion.mpr ⟨G,a' g,z⟩)⟩)).elim
      all_goals omega
    dsimp only [C,R]
    by_cases iu : i ∈ U
    · simp only [if_pos iu,zero_mul,add_zero,grow]
      have d := el U (D ∩ U) iu inter_subset_left P subset_union_left
      have w := loc i iu
      refine ⟨Nat.zero_le _, Nat.mul_le_mul_left _ (by omega),?_⟩
      rw [← mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
    simp only [if_neg iu]
    have is' : i ∈ S \ U := mem_sdiff.mpr ⟨hi,iu⟩
    obtain ⟨y,x,z⟩ := rate i is'
    rw [same i iu]
    exact ⟨y,local_mono y x z (Nat.le_add_right _ _) (el _ _ is' sdiff_subset Q subset_union_right)⟩
  · have f : (∑ i ∈ S, R i) = K*(∑ i ∈ U, b i) + ∑ i ∈ S \ U, r i := by
      rw [partition_sum us,mul_sum]
      exact congrArg₂ (· + ·) (sum_congr rfl fun i hi => if_pos hi)
        (sum_congr rfl fun i hi => if_neg (mem_sdiff.mp hi).2)
    have du := card_sdiff_add_card_inter D U
    have su := card_sdiff_add_card_eq_card us
    rw [f,List.length_append]
    apply Nat.le_of_mul_le_mul_left _ (show 0<t by omega)
    linarith only [cash,Nat.mul_le_mul_left K bal,congrArg (fun j => K*t*j*a) du,
      congrArg (fun j => K*t*j*a) su]
  intro G g low
  by_cases h : Disjoint G U
  · have gg : G ∈ avoid F U := mem_filter.mpr ⟨g,h⟩
    have e : (∑ i ∈ G, C i) = ∑ i ∈ G, c i :=
      sum_congr rfl fun i ig => if_neg (disjoint_left.mp h ig)
    rw [e]
    apply fee G gg
    intro i ig
    have v := low i ig
    rw [same i (disjoint_left.mp h ig)] at v
    omega
  rcases settled G g h with ⟨i,ig,w⟩ | ⟨pos,much,skip⟩
  · have x := low i ig
    rw [grow] at x
    omega
  have sub : G ∩ D ⊆ spare (D \ U) L t := by
    intro i e
    obtain ⟨ig,id⟩ := mem_inter.mp e
    have out : i ∉ U := fun iu => disjoint_left.mp skip ig (mem_inter.mpr ⟨id,iu⟩)
    have x := low i ig
    rw [same i out] at x
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨id,out⟩,by omega⟩
  exact ((sp pos).not_ge (much.trans (Nat.mul_le_mul_right a (card_le_card sub)))).elim
