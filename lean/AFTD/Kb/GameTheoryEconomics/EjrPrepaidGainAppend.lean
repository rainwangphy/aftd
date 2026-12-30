import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrBoostAfford
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ejr_prepaid_gain_append

Topic: social_choice   Node: 3df188e12bee

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. Constructing a zero-price solution to the prepaid high-demand test using seed surplus.

A zero-price completion away from K with surplus at least z plus its seed count extends to a completion of surplus z if K has a fresh quota.
-/

open Finset EJRPrepaid EJRThree EJRBoost

theorem ejr_prepaid_gain_append {n a t z : ℕ} {S D K : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} (ht : 4 ≤ t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a)) (b : K ∈ F)
    (hw : n ≤ a*(K \ D).card)
    (old : EJRBoost.surplus (S \ K) (D \ K) (F.filter fun G => Disjoint G K)
      a t ((K ∩ D).card+z)) : EJRBoost.surplus S D F a t z := by
  obtain ⟨P,L,pf,af,lf,pl,hit,cash⟩ := old
  obtain ⟨ks,hk⟩ := h K b
  let M : Blocks n := copies [K] (t+1)
  have lm : M.length = t+1 := by simp [M,long]
  have mm (G : Finset (Fin n)) : G ∈ M ↔ G = K := by simp [M,EJRThree.mem]
  have full (i : Fin n) (ik : i ∈ K) : t+1 ≤ initial D (L++M) i := by
    have dm : deg M i = t+1 := by rw [show M = copies [K] (t+1) from rfl,often]; simp [deg,ik]
    rw [initial,plus,dm]
    omega
  have same (i : Fin n) (ik : i ∉ K) : initial D (L++M) i = initial (D \ K) L i := by
    have dm : deg M i = 0 := by rw [show M = copies [K] (t+1) from rfl,often]; simp [deg,ik]
    simp [initial,bonus,plus,dm,ik]
  refine ⟨insert K P,L++M,?_,?_,?_,?_,?_,?_⟩
  · intro G g
    rcases mem_insert.mp g with rfl|p
    · exact b
    exact (mem_filter.mp (pf p)).1
  · have r : rest S D (insert K P) ⊆ rest (S \ K) (D \ K) P := by
      intro i hi
      simp only [rest,biUnion_insert,id_eq,mem_sdiff,mem_union,not_or] at hi ⊢
      exact ⟨⟨⟨hi.1.1,hi.2.1⟩,fun v => hi.1.2 v.1⟩,hi.2.2⟩
    have e : ((S \ K) \ (D \ K)).card + (K \ D).card = (S \ D).card := by
      have y : (S \ K) \ (D \ K) = (S \ D) \ (K \ D) := by ext; simp; tauto
      rw [y,card_sdiff_add_card_eq_card (sdiff_subset_sdiff ks (Subset.refl _))]
    unfold afford at af ⊢
    refine (Nat.add_le_add (Nat.mul_le_mul_right n (card_insert_le K P))
      (Nat.mul_le_mul_right a (card_le_card r))).trans ?_
    rw [← e]
    linarith only [af,hw]
  · intro G g
    rcases List.mem_append.mp g with x|x
    · exact (mem_filter.mp (lf G x)).1
    rw [(mm G).mp x]
    exact b
  · intro G g
    apply List.mem_append.mpr
    rcases mem_insert.mp g with x|x
    · exact Or.inr ((mm G).mpr x)
    exact Or.inl (pl G x)
  · intro G g
    by_cases d : Disjoint G K
    · obtain ⟨i,ig,hi⟩ := hit G (mem_filter.mpr ⟨g,d⟩)
      exact ⟨i,ig,by rw [same i (disjoint_left.mp d ig)]; exact hi⟩
    obtain ⟨i,ig,ik⟩ := not_disjoint_iff.mp d
    exact ⟨i,ig,full i ik⟩
  · let f := net D (insert K P) (L++M) t
    have pay (i : Fin n) (ik : i ∈ K) : f i + jr D i = t := by
      have v : jr (rest univ D (insert K P)) i = 0 := by
        simp [jr,rest,biUnion_insert,ik]
      have w : jr D i ≤ t := by unfold jr; split <;> omega
      have q := full i ik
      dsimp only [f,net]
      rw [v]
      omega
    have tot : (∑ i ∈ K, f i) + (K ∩ D).card = K.card*t := by
      have e : (∑ i ∈ K, (f i + jr D i)) = ∑ _i ∈ K, t := sum_congr rfl pay
      rw [sum_add_distrib,sum_const,smul_eq_mul] at e
      unfold jr at e
      rw [← card_filter,filter_mem_eq_inter] at e
      exact e
    have out : (∑ i ∈ S \ K, f i) = ∑ i ∈ S \ K, net (D \ K) P L t i := by
      refine sum_congr rfl ?_
      intro i hi
      have ik := (mem_sdiff.mp hi).2
      simp only [f,net,same i ik,jr,rest,mem_sdiff,biUnion_insert,id_eq,mem_union,
        ik,not_false_eq_true,and_true,false_or]
    change n*(L++M).length + a*z ≤ a * ∑ i ∈ S, f i
    rw [List.length_append,lm,← sum_sdiff ks,out]
    linarith only [cash,hk,congrArg (a * ·) tot]
