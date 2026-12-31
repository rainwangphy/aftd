import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidCoveredBySeeds
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidExchange
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidReduction
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrAdaptiveLinkedRepairs
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidStrip

/-!
# ejr_prepaid_outside_quota

Topic: social_choice   Node: 12819400c33f

Provenance: helper lemma. OP-22, IN-3649. Prepaid purchases for the two-size approach to arXiv:2007.01795, Section 7.1, Question 2. Reuses the incidence and endpoint lemmas of ejr_prepaid_adaptive and the earlier reduction via removal of voters. Experiment 95548 tested overlapping outside claims and the effect of buying a whole mark. If all large demands touch the marked seeds, apply the seed cover. Otherwise promote one large demand avoiding those seeds and buy it once along with t unpromoted copies of H. All remaining fees pass unless more than a fresh quota lies outside H.

Use voter mass a/n, seeds D, voters S, integral t at least four and demands in F contained in S of mass at least 1+1/t. Call a demand large if its mass outside D exceeds one. If there is no scheme, then for every H in F with at least one fresh quota some demand avoiding the seeds of H has strictly more than one quota outside both H and D.
-/

namespace EJRExchange
open EJRStrip EJRPrepaid EJRThree Finset
set_option maxHeartbeats 1300000
variable {n a t : ℕ} {S D H G : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} {P : Finset (Finset (Fin n))}

lemma promote {Q : Finset (Finset (Fin n))} (af : afford S D a Q)
    (outside : n ≤ (H ∩ rest S D Q).card*a) :
    afford S D a (insert H Q) := by
  have e : rest S D (insert H Q) = rest S D Q \ H := by
    ext i
    simp only [rest,mem_sdiff,biUnion_insert,mem_union,id_eq]
    tauto
  have v := card_sdiff_add_card_inter (rest S D Q) H
  rw [inter_comm] at v
  unfold afford at af ⊢
  rw [e]
  linarith only [af,outside,congrArg (· * a) v,
    Nat.mul_le_mul_right n (card_insert_le H Q)]

lemma single (hs : H ⊆ S) (big : n ≤ (H \ D).card*a) :
    afford S D a {H} := by
  have e : H ∩ rest S D ∅ = H \ D := by
    ext i
    simp [rest]
    exact fun hi => fun _ => hs hi
  apply promote (Q:=∅) (by simp [afford,rest])
  rwa [e]

lemma oneSum (hs : H ⊆ S) : (∑ i ∈ S, deg [H] i) = H.card := by
  simp only [more,nil,zero_add]
  exact sumJ hs

lemma incidence (hs : H ⊆ S) :
    (∑ i ∈ S, surcharge D [H] [G] i) = (H ∩ D).card+(H ∩ G).card := by
  change (∑ i ∈ S, deg [H] i*(jr D i + deg [G] i)) = _
  have e : S.filter (fun i => i ∈ H) = H := by
    ext i
    exact mem_filter.trans ⟨And.right,fun x => ⟨hs x,x⟩⟩
  have h₁ : H.filter (fun i => i ∈ D) = H ∩ D := by ext; simp
  have h₂ : H.filter (fun i => i ∈ G) = H ∩ G := by ext; simp
  simp only [more,nil,zero_add,ite_mul,one_mul,zero_mul,← sum_filter,e,
    sum_add_distrib,jr,h₁,h₂,sum_const,smul_eq_mul,mul_one]

lemma offOne (ht : 4≤t) (G : Finset (Fin n)) (i : Fin n) :
    1+deg [G] i ≤ t ∧ deg [G] i+t≤t+1 := by
  simp only [more,nil,zero_add]
  split <;> omega

lemma oneTest (hs : H ⊆ S) (gs : G ⊆ S) (ht : 4≤t)
    (h : (t+1)*n ≤ H.card*(t*a)) (g : (t+1)*n ≤ G.card*(t*a)) :
    (t*[H].length+([] : Blocks n).length+[G].length)*n+
      (∑ i ∈ S, surcharge D [] [G] i)*a ≤
      ((t-1)*(∑ i ∈ S, deg [H] i)+(∑ i ∈ S, deg [] i)+(∑ i ∈ S, deg [G] i))*a := by
  rw [oneSum hs,oneSum gs]
  simp only [List.length_singleton,List.length_nil,surcharge,nil,mul_one,zero_mul,
    sum_const_zero,add_zero]
  apply Nat.le_of_mul_le_mul_left _ (show 0<t by omega)
  linarith only [Nat.mul_le_mul_left (t-1) h,g,
    congrArg (fun k => k*(t+1)*n) (Nat.sub_add_cancel (show 1≤t by omega))]

end EJRExchange
open EJRExchange EJRStrip EJRPrepaid EJRThree Finset
set_option maxHeartbeats 1400000

theorem ejr_prepaid_outside_quota {n a t : ℕ} {S D H : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} (ht : 4≤t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (f : H ∈ F) (big : n ≤ (H \ D).card*a)
    (fail : ¬possible S D F a t) :
    ∃ G ∈ F, Disjoint G (H ∩ D) ∧ n < ((G \ D) \ H).card*a := by
  have hs := (h H f).1
  have b : inside F [H] := by simpa [inside] using f
  have e : ∃ G ∈ F, Disjoint G (H ∩ D) ∧ n < (G \ D).card*a := by
    by_contra! no
    apply fail
    refine ejr_prepaid_covered_by_seeds (B:=[H]) ht ds h b
      (by simpa using single hs big) ?_ ?_
    · intro i _
      simp only [more,nil,zero_add]
      split <;> omega
    intro G g y
    have nd : ¬Disjoint G (H ∩ D) := fun d => y.not_ge (no G g d)
    obtain ⟨i,ig,both⟩ := not_disjoint_iff.mp nd
    exact ⟨i,ig,(mem_inter.mp both).2,by simp [more,nil,(mem_inter.mp both).1]⟩
  obtain ⟨G,g,d,y⟩ := e
  by_contra! no
  apply fail
  refine ejr_prepaid_exchange (Z:=[]) (Q:=[G]) ht (by omega : 0<t) le_rfl ds h
    b (by simp [inside]) (by simpa [inside] using g) ?_ ?_ ?_ ?_
    (oneTest hs (h G g).1 ht (h H f).2 (h G g).2) ?_
  · simpa [promotions] using single (h G g).1 y.le
  · intro i _
    simp only [more,nil,zero_add]
    split <;> omega
  · exact fun i _ _ => ⟨fun _ => (offOne ht G i).1,fun _ => (offOne ht G i).2⟩
  · intro i _ m _
    have l : i ∈ H := by by_contra p; simp [more,nil,p] at m
    by_cases dx : i ∈ D
    · have ng : i ∉ G := fun ig => disjoint_left.mp d ig (mem_inter.mpr ⟨l,dx⟩)
      simp [jr,more,nil,dx,ng]
    simp [jr,more,nil,dx]
    split <;> omega
  intro J j miss
  have s : Disjoint J (H ∩ D) := by
    apply disjoint_left.mpr
    intro i ij m
    have v := miss i ij
    simp [initial,occ,bonus,more,nil,(mem_inter.mp m).1,(mem_inter.mp m).2] at v
    omega
  have sub : J ∩ rest S D [H].toFinset ⊆ (J \ D) \ H := by
    intro i m
    simp only [rest,List.toFinset_cons,List.toFinset_nil,biUnion_insert,id_eq,
      mem_union,mem_inter,mem_sdiff] at m ⊢
    exact ⟨⟨m.1,m.2.1.2⟩,fun u => m.2.2 (.inl u)⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right a (card_le_card sub)).trans (no J j s))
