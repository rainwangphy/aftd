import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidReduction
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidStrip
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ejr_prepaid_seed_crossing

Topic: social_choice   Node: df5553d5b46a

Provenance: helper lemma. IN-3549, OP-22, approval rankings arXiv:2007.01795 §7.1 Q2. Reduction of ejr_prepaid_schemes_exist for the integral ratio high-demand problem. Uses the prices and list operations of ejr_prepaid_adaptive.

At ratio t at least four give each voter mass a/n. If every demand has mass at least 1+1/t and the restrictions in ejr_prepaid_reduction hold, there is a demand H of fresh mass over one with the following properties. The part of H covered by demands avoiding its seeds has mass greater than 1/t. Each demand G avoiding the seeds of H shares a seed with a demand K disjoint from H.
-/

open EJRStrip Finset

theorem ejr_prepaid_seed_crossing {n a t : ℕ} {S D : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} (ht : 4≤t)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (hard : tough D F a t) :
    ∃ H ∈ F, n < (H \ D).card*a ∧
      n < (H \ exposed D F H).card*(t*a) ∧
      ∀ G ∈ F, Disjoint G (H ∩ D) →
        ∃ K ∈ F, Disjoint K H ∧ ¬Disjoint K (G ∩ D) := by
  classical
  obtain ⟨⟨J,j,z⟩,light,heavy⟩ := hard
  let L := F.filter (fun H => n < (H \ D).card*a)
  obtain ⟨H,y,best⟩ := exists_min_image L (fun H => (D ∩ H).card)
    (show L.Nonempty from ⟨J,mem_filter.mpr ⟨j,z⟩⟩)
  obtain ⟨f,big⟩ := mem_filter.mp y
  have size := (h H f).2
  have bill := heavy H f big.le
  refine ⟨H,f,big,?_,?_⟩
  · have e := card_sdiff_add_card_eq_card (show exposed D F H ⊆ H from sdiff_subset)
    linarith only [size,congrArg (fun k => k*(t*a)) e,
      Nat.mul_lt_mul_of_pos_left (light H f) (show 0<t by omega)]
  intro G g s
  by_contra! no
  have sub : D ∩ G ⊆ freeSeeds D F H := by
    intro i u
    obtain ⟨d,w⟩ := mem_inter.mp u
    have v : i ∉ H := fun x => disjoint_left.mp s w (mem_inter.mpr ⟨x,d⟩)
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨d,v⟩,?_⟩
    intro bad
    obtain ⟨K,k,r⟩ := mem_biUnion.mp bad
    obtain ⟨q,l⟩ := mem_filter.mp k
    exact disjoint_left.mp (no K q l) r (mem_inter.mpr ⟨w,d⟩)
  have u := Nat.mul_le_mul_right a (card_le_card sub)
  by_cases r : n < (G \ D).card*a
  · have e := best G (mem_filter.mpr ⟨g,r⟩)
    linarith only [u,size,bill,Nat.mul_le_mul_right a e]
  have g' : n ≤ t*(D ∩ G).card*a := by
    have e := card_sdiff_add_card_inter G D
    rw [inter_comm G D] at e
    linarith only [(h G g).2,congrArg (fun k => k*(t*a)) e,
      Nat.mul_le_mul_left t (le_of_not_gt r)]
  have e := card_sdiff_add_card_inter H D
  rw [inter_comm H D] at e
  have m := congrArg (fun k => k*(t+1)*n) (Nat.sub_add_cancel (show 1 ≤ t by omega))
  have m' := congrArg (fun k => k*H.card*(t*a)) (Nat.sub_add_cancel (show 1 ≤ t by omega))
  have z' := Nat.mul_le_mul_left (t-1) size
  linarith only [Nat.mul_lt_mul_of_pos_left bill (show 0<t by omega),g',
    Nat.mul_le_mul_left t u,congrArg (fun k => k*(t*a)) e,
    Nat.mul_lt_mul_of_pos_left big (show 0<t by omega),m,m',z']
