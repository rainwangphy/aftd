import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidReduction
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_prepaid_spare_threshold

Topic: social_choice   Node: a2f89ecafe87

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. A sufficient condition for ejr_prepaid_schemes_exist based on a choice between extra revenue and saturating seeds in a disjoint family. Motivation from the balanced grid and experiments 94942 and 94948.

In the smallest-obstruction conditions of ejr_prepaid_reduction, one can find a demand with over a fresh quota and positive full-purchase shortfall w at most both n/t and the seed weight of every demand.
-/

open EJRStrip Finset

theorem ejr_prepaid_spare_threshold {n a t : ℕ} {S D : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} (ht : 4≤t)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a)) (hard : tough D F a t) :
    ∃ H ∈ F, ∃ w : ℕ, 0 < w ∧ t*w ≤ n ∧ n < (H \ D).card*a ∧
      (∀ G ∈ F, w ≤ (G ∩ D).card*a) ∧
      (t+1)*n + (D ∩ H).card*a ≤ t*H.card*a + w := by
  obtain ⟨⟨J,j,u⟩,_,heavy⟩ := hard
  let A := F.filter fun H => n < (H \ D).card*a
  obtain ⟨H,f,low⟩ := A.exists_min_image (fun G => (G ∩ D).card)
    ⟨J,mem_filter.mpr ⟨j,u⟩⟩
  obtain ⟨b,big⟩ := mem_filter.mp f
  have short := heavy H b big.le
  let w := (t+1)*n+(D ∩ H).card*a - t*H.card*a
  have pos : 0<w := Nat.sub_pos_of_lt (by
    apply lt_of_le_of_lt _ short
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have eq := Nat.sub_add_cancel (show t*H.card*a ≤ (t+1)*n+(D ∩ H).card*a by
    unfold w at pos
    omega)
  change w+t*H.card*a = _ at eq
  have sz := (h H b).2
  have s : w ≤ (H ∩ D).card*a := by
    rw [inter_comm H D]
    linarith only [eq,sz]
  have total := congrArg (fun x => x*a) (card_sdiff_add_card_inter H D)
  have bound : t*w ≤ n := by
    rw [inter_comm D H] at eq
    have v := Nat.mul_le_mul_left (t-1) s
    have id1 := congrArg (fun k : ℕ => k*w) (show t-1+1=t by omega)
    have id2 := congrArg (fun k : ℕ => k*(H ∩ D).card*a) (show t-1+1=t by omega)
    linarith only [v,id1,id2,eq,Nat.mul_le_mul_left t big.le,congrArg (t * ·) total]
  refine ⟨H,b,w,pos,bound,big,?_,by omega⟩
  intro G g
  by_cases x : n < (G \ D).card*a
  · exact s.trans (Nat.mul_le_mul_right a (low G (mem_filter.mpr ⟨g,x⟩)))
  have e := congrArg (fun j => t*j*a) (card_sdiff_add_card_inter G D)
  apply Nat.le_of_mul_le_mul_left _ (show 0<t by omega)
  linarith only [bound,e,(h G g).2,Nat.mul_le_mul_left t (le_of_not_gt x)]
