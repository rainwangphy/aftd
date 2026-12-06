import AFTD.Prelude

/-!
# early_single_hub_rows_count_late_sibling_moments

Topic: graphs   Node: 43ab0266f92d

Provenance: helper lemma. arXiv:2612.02091v1, Conjecture 4.4, Corollary 4.6 and Appendix G. The known core has unit edges.

The signed incidence of early k-sets of terminals all situated at one hub, within an arbitrary distribution of later supersets, is k times the sum of each signed hub weight times the kth binomial moment of the late occupancy in that hub. This holds for every positive k and every rational test of the late set.
-/

open Finset
namespace SingleSiblingMoment
variable {I V : Type*} [Fintype V] [DecidableEq I] [DecidableEq V]
def groupAt (f : I → V) (c : V) (T : Finset I) := T.filter (fun i => f i=c)
private theorem row (f : I → V) (a : V → ℚ) (T : Finset I) (k : ℕ) (hk : 0<k) :
    (∑ S∈T.powersetCard k,if ∃ c,∀ i∈S,f i=c then ∑ i∈S,a (f i) else 0)=
    (k : ℚ)*∑ c,a c*((groupAt f c T).card.choose k : ℚ) := by
  classical
  have split (S : Finset I) (hs : S∈T.powersetCard k) :
     (if ∃ c,∀ i∈S,f i=c then ∑ i∈S,a (f i) else 0)=
       ∑ c,if S⊆groupAt f c T then (k : ℚ)*a c else 0 := by
    have st: S⊆T:=(mem_powersetCard.mp hs).1
    have sz:S.card=k:=(mem_powersetCard.mp hs).2
    obtain ⟨i,ii⟩:=card_pos.mp (by simpa only [sz] using hk : 0<S.card)
    by_cases one:∃ c,∀ i∈S,f i=c
    · obtain ⟨c,h⟩:=one
      rw [if_pos ⟨c,h⟩,sum_eq_single c]
      · have in_ : S⊆groupAt f c T := fun j hj => mem_filter.mpr ⟨st hj,h j hj⟩
        rw [if_pos in_,sum_congr rfl (fun j hj => congrArg a (h j hj)),sum_const,nsmul_eq_mul,sz]
      · intro y _ yc; apply if_neg
        intro sub; exact yc (((mem_filter.mp (sub ii)).2).symm.trans (h i ii))
      · simp
    · rw [if_neg one]; symm
      apply sum_eq_zero
      intro c _; exact if_neg (fun sub => one ⟨c,fun j hj => (mem_filter.mp (show j∈T.filter (fun u => f u=c) from sub hj)).2⟩)
  rw [sum_congr rfl split,sum_comm,mul_sum]; apply sum_congr rfl; intro c _
  rw [←sum_filter]
  have eq : (T.powersetCard k).filter (fun S => S⊆groupAt f c T)=(groupAt f c T).powersetCard k := by
    ext S; simp only [mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (filter_subset ..),h.2⟩,h.1⟩⟩
  rw [eq,sum_const,nsmul_eq_mul,card_powersetCard]
  ring
end SingleSiblingMoment
set_option maxHeartbeats 1000000 in

open Finset SingleSiblingMoment in
theorem early_single_hub_rows_count_late_sibling_moments
    {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    (f : I → V) (a : V → ℚ) (k : ℕ) (hk : 0<k) (F : Finset I → ℚ) :
    (∑ T : Finset I,F T*(∑ S∈T.powersetCard k,if ∃ c,∀ i∈S,f i=c then ∑ i∈S,a (f i) else 0)) =
    ∑ c,a c*(∑ T : Finset I,(k : ℚ)*((groupAt f c T).card.choose k : ℚ)*F T) := by
  classical
  calc
    _ = ∑ T : Finset I,F T*((k : ℚ)*∑ c,a c*((groupAt f c T).card.choose k : ℚ)) := by
      apply sum_congr rfl
      intro T _
      apply congrArg (fun z : ℚ => F T*z)
      refine Eq.trans ?_ (row f a T k hk)
      apply sum_congr rfl; intro S _
      by_cases h : ∃ c,∀ i∈S,f i=c <;> simp [h]
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl; intro c _
      apply sum_congr rfl; intro T _
      ring
