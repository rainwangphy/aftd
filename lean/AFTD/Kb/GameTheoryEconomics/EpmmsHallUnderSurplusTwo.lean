import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsCandidateRedivide
import AFTD.Kb.GameTheoryEconomics.EpmmsHallWithRetainedPairs
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.Tcs.G

/-!
# epmms_hall_under_surplus_two

Topic: fair_division   Node: dcefea52350f

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515, Section 6. Compare arXiv:2612.28336, Sections 2–4.

With at most two goods beyond twice the number of agents and no acceptable bundle of size less than two, some candidate partition satisfies Hall's condition for the acceptability relation.
-/

set_option maxHeartbeats 2000000
open E3130 Finset
namespace E3130
variable {m n : ℕ}
lemma sizes (u : Fin n → Fin m → ℝ) (hs : ∀ i b, takes u i b → 2 ≤ b.card)
    (P : Finset (Goods m)) (hp : P ∈ choices u) :
    P.card = n ∧ 2 * P.card + (P \ regular m).card ≤ m := by
  obtain ⟨⟨x,hx,rfl⟩,a⟩ := chosen.mp hp
  have lo (b) (hb : b ∈ univ.image x) : 2 ≤ b.card := by
    obtain ⟨i,hi⟩ := a b hb
    exact hs i b (voter.mp hi)
  have inj : Function.Injective x := by
    intro j k e
    by_contra ne
    have h := lo _ (mem_image_of_mem x (mem_univ j))
    obtain ⟨g,hg⟩ := card_pos.mp (show 0 < (x j).card by omega)
    exact disjoint_left.mp (hx.1 _ _ ne) hg (e ▸ hg)
  constructor
  · rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  let P := univ.image x
  have sm : (∑ b ∈ P, b.card) = m := by
    unfold P
    rw [sum_image inj.injOn]
    have dis : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint x :=
      fun _ _ _ _ e => hx.1 _ _ e
    change (∑ j, (x j).card) = m
    rw [← card_biUnion dis,hx.2,card_univ,Fintype.card_fin]
  calc
    _ = ∑ b ∈ P, (2 + if b ∉ regular m then 1 else 0) := by
      have f : P.filter (fun b => b ∉ regular m) = P \ regular m := by ext; simp
      rw [sum_add_distrib,sum_boole,f]
      simp [P,mul_comm]
    _ ≤ ∑ b ∈ P, b.card := by
      apply sum_le_sum
      intro b hb
      have h := lo b hb
      by_cases e : b ∈ regular m
      · simpa [e] using h
      have w := mt (reg (b:=b)).mpr e
      simp only [e,not_false_eq_true,if_true]
      omega
    _ = m := sm
end E3130

theorem epmms_hall_under_surplus_two {m n : ℕ} (hn : 1 ≤ n) (hm : m ≤ 2*n+2)
    (u : Fin n → Fin m → ℝ) (hu : ∀ i j, 0 ≤ u i j)
    (hs : ∀ i b, takes u i b → 2 ≤ b.card) :
    ∃ P ∈ choices u, halls (voters u) P := by
  classical
  apply epmms_hall_with_retained_pairs (regular m) (voters u) (choices u) (start u hu hn)
  · intro P hp
    rw [Fintype.card_fin]
    exact (sizes u hs P hp).1
  · intro P hp
    obtain ⟨h,k⟩ := sizes u hs P hp
    omega
  · intro P hp F fp fr i ni
    exact epmms_candidate_redivide u hu P hp F fr i ni F fp (Subset.refl _) 0
      (fun _ b h => (h b).elim) (fun b _ _ => by exact sum_nonneg fun _ _ => hu i _)
  intro P hp two S sp sr i ni
  obtain ⟨z,hz,minz⟩ := exists_min_image (P \ regular m) (worth (u i))
    (card_pos.mp (by omega))
  let L := S ∪ {z} ∪ P.filter fun b => worth (u i) b < worth (u i) z
  have mem (b) : b ∈ L ↔ (b ∈ S ∨ b=z) ∨ (b ∈ P ∧ worth (u i) b < worth (u i) z) := by
    simp only [L,mem_union,mem_filter,mem_singleton]
  have lp : L ⊆ P := by
    intro b h
    rcases (mem _).mp h with (bs|rfl)|h'
    · exact sp bs
    · exact (mem_sdiff.mp hz).1
    · exact h'.1
  have sl : S ⊆ L := fun b h => (mem b).mpr (Or.inl (Or.inl h))
  have lo (b) (bl : b ∈ L) (bn : b ∉ S) : worth (u i) b ≤ worth (u i) z := by
    rcases (mem _).mp bl with (bs|rfl)|h
    · contradiction
    · exact le_rfl
    exact h.2.le
  have hi (b) (bp : b ∈ P) (bn : b ∉ L) : worth (u i) z ≤ worth (u i) b :=
    le_of_not_gt fun h => bn ((mem _).mpr (Or.inr ⟨bp,h⟩))
  obtain ⟨Q,hQ,lq,new⟩ := epmms_candidate_redivide u hu P hp S sr i ni L lp sl _ lo hi
  refine ⟨z,hz,Q,hQ,sl.trans lq,lq ((mem _).mpr (Or.inl (Or.inr rfl))),?_⟩
  intro b hb ne
  by_cases bl : b ∈ L
  · left
    refine mem_inter.mpr ⟨lp bl,?_⟩
    rcases (mem _).mp bl with (bs|e)|h
    · exact sr bs
    · contradiction
    by_contra bn
    exact h.2.not_ge (minz b (mem_sdiff.mpr ⟨h.1,bn⟩))
  exact Or.inr (new b hb bl)
