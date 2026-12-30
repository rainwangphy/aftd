import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ejr_prepaid_strip

Topic: social_choice   Node: 95c51ec76b8a

Provenance: helper lemma. IN-3549, OP-22, approval rankings arXiv:2007.01795 §7.1 Q2. Reduction of ejr_prepaid_schemes_exist for the integral ratio high-demand problem. Uses the prices and list operations of ejr_prepaid_adaptive.

Consider a prepaid price instance on S with seed set D and demands F. Let U be a subset of S. Suppose a list of demands contains its promotions, funded by fresh voters in U, and gives every demand meeting U a voter with at least t+1 hits, including the two initial seed hits. Suppose U alone pays for this list and its baseline balance with integer balances at scale one and zero further prices, satisfying the two individual upper bounds on U. Then a price scheme on S minus U, with remaining seeds and demands disjoint from U, implies one on S.
-/

namespace EJRStrip
open Finset EJRPrepaid EJRThree
set_option maxHeartbeats 1200000
variable {n a t : ℕ} {S D U : Finset (Fin n)} {F : Finset (Finset (Fin n))}

def possible (S D : Finset (Fin n)) (F : Finset (Finset (Fin n))) (a t : ℕ) :=
  ∃ (P : Finset (Finset (Fin n))) (K : ℕ) (M : Blocks n) (c r : Fin n → ℕ),
    scheme S D F P a t K M c r

def avoid (F : Finset (Finset (Fin n))) (U : Finset (Fin n)) :=
  F.filter (fun G => Disjoint G U)

lemma local_mono {K c r t u v h b : ℕ} (cp : c≤K) (lo : r≤K*(1+h))
    (up : r+c*(t+1-h-u)+K*u ≤ K*(1+t)) (hb : h≤b) (vu : v≤u) :
    r≤K*(1+b) ∧ r+c*(t+1-b-v)+K*v ≤ K*(1+t) := by
  refine ⟨lo.trans (Nat.mul_le_mul_left _ (by omega)),?_⟩
  have d := Nat.mul_le_mul_left c (show t+1-b-v ≤ t+1-h-u+(u-v) by omega)
  have e := Nat.mul_le_mul_right (u-v) cp
  have f := congrArg (K * ·) (Nat.sub_add_cancel vu)
  linarith only [d,e,f,up]

lemma partition_sum {f : Fin n → ℕ} (us : U ⊆ S) :
    (∑ i ∈ S, f i) = (∑ i ∈ U, f i) + ∑ i ∈ S \ U, f i := by
  rw [add_comm,sum_sdiff us]

lemma trim {P Q : Finset (Finset (Fin n))}
    (us : U ⊆ S) (p : afford U (D ∩ U) a P) (q : afford (S \ U) (D \ U) a Q) :
    afford S D a (P ∪ Q) := by
  have r : rest S D (P ∪ Q) ⊆ rest U (D ∩ U) P ∪ rest (S \ U) (D \ U) Q := by
    intro i hi
    simp only [rest,mem_sdiff,mem_union,mem_inter,mem_biUnion] at hi ⊢
    by_cases x : i ∈ U
    · exact Or.inl ⟨⟨x,fun h => hi.1.2 h.1⟩,fun ⟨G,h,b⟩ => hi.2 ⟨G,.inl h,b⟩⟩
    exact Or.inr ⟨⟨⟨hi.1.1,x⟩,fun h => hi.1.2 h.1⟩,fun ⟨G,h,b⟩ => hi.2 ⟨G,.inr h,b⟩⟩
  have e : (U \ (D ∩ U)).card + ((S \ U) \ (D \ U)).card = (S \ D).card := by
    have x : U \ (D ∩ U) = U \ D := by ext; simp
    have y : (S \ U) \ (D \ U) = (S \ D) \ (U \ D) := by ext; simp; tauto
    rw [x,y,add_comm,card_sdiff_add_card_eq_card (sdiff_subset_sdiff us (Subset.refl _))]
  unfold afford at *
  exact (Nat.add_le_add (Nat.mul_le_mul_right n (card_union_le P Q))
    (Nat.mul_le_mul_right a ((card_le_card r).trans (card_union_le _ _)))).trans
       (by rw [add_mul,add_mul,← e,add_mul]; omega)

end EJRStrip
open EJRStrip EJRThree EJRPrepaid Finset

theorem ejr_prepaid_strip {n a t : ℕ} {S D U : Finset (Fin n)}
    {F P : Finset (Finset (Fin n))} {M : Blocks n}
    (us : U ⊆ S) (pf : P ⊆ F) (mm : inside F M) (pm : ∀ G ∈ P, G ∈ M)
    (aff : afford U (D ∩ U) a P)
    (settled : ∀ G ∈ F, ¬Disjoint G U → ∃ i ∈ G, t+1 ≤ initial D M i)
    (b : Fin n → ℕ)
    (loc : ∀ i ∈ U, b i ≤ 1+initial D M i ∧ b i + jr (rest U (D ∩ U) P) i ≤ 1+t)
    (bal : M.length*n+((D ∩ U).card+U.card)*a ≤ (∑ i ∈ U, b i)*a)
    (ok : possible (S \ U) (D \ U) (avoid F U) a t) :
    possible S D F a t := by
  obtain ⟨Q,K,L,c,r,k,q,af,l,rateL,rate,cash,fee⟩ := ok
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
    linarith only [cash,Nat.mul_le_mul_left K bal,congrArg (fun j => K*j*a) du,
      congrArg (fun j => K*j*a) su]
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
  obtain ⟨i,ig,z⟩ := settled G g h
  have v := low i ig
  rw [grow] at v
  omega
