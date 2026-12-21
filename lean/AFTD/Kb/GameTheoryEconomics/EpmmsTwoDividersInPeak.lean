import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsLastMatchablePrefix
import AFTD.Kb.GameTheoryEconomics.EpmmsPeakForcesHighFailure
import AFTD.Kb.GameTheoryEconomics.EpmmsEquivOfTakes
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.EpmmsCandidateRedivide
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# epmms_two_dividers_in_peak

Topic: fair_division   Node: eb95363ed129

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515, Section 6. Compare arXiv:2612.28336, Sections 2–4.

If no solution exists, then for any two specified voters there is a supported partition with a peak whose neighborhood includes both voters. Slots keep their indices so repeated empty parts are accounted for.
-/

set_option maxHeartbeats 2000000
open E3130 Finset
namespace E3130
variable {n m : ℕ}
lemma nohall {u : Fin n → Fin m → ℝ} (bad : ¬ Sol u)
    (P) (hp : P ∈ pool u) : ¬ halls (votes u) P := by
  obtain ⟨⟨x,hx,rfl⟩,_⟩ := member_pool.mp hp
  intro h
  let d := fun a => voters u (x a)
  have sub (S : Finset (Fin n)) : S.card ≤ (S.biUnion d).card := by
    have s := h (S.image (tag x)) (image_subset_image (subset_univ _))
    have e : nb (votes u) (S.image (tag x)) = S.biUnion d := by
      ext i
      simp [nb,d,votes,tag]
    rwa [card_image_of_injective _ (tag_inj _),e] at s
  obtain ⟨f,hf,w⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective d).mp sub
  exact bad (epmms_equiv_of_takes u x hx
    (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,rfl⟩)) (fun a => voter.mp (w a)))

lemma posgap {I B : Type} [DecidableEq I] [DecidableEq B] {d : B → Finset I}
    {P U : Finset B} (h : peak d P U) (bad : ¬ halls d P) : 0 < gap d U := by
  by_contra! l
  apply bad
  intro S hs
  have e := (h.2 _ hs).trans l
  unfold gap at e
  omega
end E3130

theorem epmms_two_dividers_in_peak {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (bad : ¬ Sol u) (i j : Fin n) :
    ∃ Q ∈ pool u, ∃ V, peak (votes u) Q V ∧ {i,j} ⊆ nb (votes u) V := by
  classical
  obtain ⟨x,hx,w⟩ := divider u hu i
  let P := univ.image (tag x)
  have acc (b) (hb : b ∈ P) : i ∈ votes u b := by
    obtain ⟨k,_,rfl⟩ := mem_image.mp hb
    exact voter.mpr (w k)
  have ne (b) (hb : b ∈ P) : (votes u b).Nonempty := ⟨i,acc b hb⟩
  have hp : P ∈ pool u := member_pool.mpr ⟨⟨x,hx,rfl⟩,ne⟩
  obtain ⟨F,fp,hF,low,T,tf,nt,eq⟩ := epmms_last_matchable_prefix (votes u)
    (fun b => worth (u j) b.2) P ne (nohall bad P hp)
  let G := univ.filter fun k => tag x k ∈ F
  have g (k) : k ∈ G ↔ tag x k ∈ F := by simp [G]
  obtain ⟨y,hy,fy,l⟩ := upper u hu x hx j G
    (fun a ha b hb => low _ ((g a).mp ha) _ (mem_image_of_mem _ (mem_univ b))
      (mt (g b).mpr hb))
  let Q := univ.image (tag y)
  have fq : F ⊆ Q := by
    intro b hb
    obtain ⟨k,hk,rfl⟩ := mem_image.mp (fp hb)
    exact mem_image.mpr ⟨k,hk,tag_eq (fy k ((g k).mpr hb))⟩
  have revote (b) (hb : b ∈ Q) (bf : b ∉ F) : j ∈ votes u b := by
    obtain ⟨k,_,rfl⟩ := mem_image.mp hb
    apply voter.mpr
    apply l
    intro h
    rw [tag_eq (fy k h)] at bf
    exact bf ((g k).mp h)
  have hq : Q ∈ pool u := by
    refine member_pool.mpr ⟨⟨y,hy,rfl⟩,?_⟩
    intro b hb
    by_cases bf : b ∈ F
    · exact ne b (fp bf)
    exact ⟨j,revote _ hb bf⟩
  obtain ⟨U,pu⟩ := has_peak (votes u) Q
  have notsub : ¬ U ⊆ F := by
    intro uf
    have h := posgap pu (nohall bad Q hq)
    have a := hF _ uf
    unfold gap at h
    omega
  obtain ⟨b,hb,bf⟩ := not_subset.mp notsub
  obtain ⟨a,ha⟩ := nt
  refine ⟨Q,hq,T ∪ U,⟨union_subset (tf.trans fq) pu.1,?_⟩,?_⟩
  · intro Z hz
    have s := supergap (votes u) T U
    have z := pu.2 _ hz
    have h := hF (T ∩ U) (inter_subset_left.trans tf)
    unfold gap at s z ⊢
    omega
  · have ia := incl (mem_union_left U ha) (acc _ (fp (tf ha)))
    have jb := incl (mem_union_right T hb) (revote b (pu.1 hb) bf)
    exact insert_subset ia (singleton_subset_iff.mpr jb)
