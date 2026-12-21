import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsFirstFailingExtension
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoDividersInPeak
import AFTD.Kb.GameTheoryEconomics.EpmmsCandidateRedivide
import AFTD.Kb.GameTheoryEconomics.EpmmsPeakForcesHighFailure
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.EpmmsEquivOfTakes

/-!
# epmms_upper_recut_system

Topic: fair_division   Node: a55eb0e4f40e

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515, Section 6. Compare arXiv:2612.28336, Sections 2–4.

If there is no exact solution, the family of supported tagged partitions is nonempty, always fails Hall and permits each voter to redraw above a lower segment. One may also choose a lower segment just among rejected slots, allowing other retained bundles already accepted by this voter.
-/

set_option maxHeartbeats 2000000
open E3130 Finset
namespace E3130
variable {I B : Type} [DecidableEq I] [DecidableEq B]
structure recuts (d : B → Finset I) (v : I → B → ℝ) (C : Finset (Finset B)) : Prop where
  exists_family : C.Nonempty
  supported : ∀ P ∈ C, ∀ b ∈ P, (d b).Nonempty
  fails : ∀ P ∈ C, ¬ halls d P
  cut : ∀ P ∈ C, ∀ i, ∀ F ⊆ P,
    (∀ a ∈ F, ∀ b ∈ P, b ∉ F → i ∉ d b → v i a ≤ v i b) →
      ∃ Q ∈ C, F ⊆ Q ∧ ∀ b ∈ Q, b ∉ F → i ∈ d b

lemma redraw {d : B → Finset I} {v : I → B → ℝ} {C : Finset (Finset B)}
    (g : recuts d v C) {P : Finset B} (p : P ∈ C) (i : I)
    (F : Finset B) (fp : F ⊆ P) (lo : lowerBlock (v i) P F) :
    ∃ Q ∈ C, F ⊆ Q ∧ ∀ b ∈ Q, b ∉ F → i ∈ d b :=
  g.cut P p i F fp (fun a ha b hb bf _ => lo _ ha _ hb bf)
noncomputable abbrev slotWorth {n m : ℕ} (u : Fin n → Fin m → ℝ) (i : Fin n)
    (b : Slot n m) := worth (u i) b.2
end E3130

theorem epmms_upper_recut_system {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (bad : ¬ Sol u) (r : Fin n) :
    recuts (votes u) (slotWorth u) (pool u) := by
  classical
  refine ⟨?_,fun _ h => (member_pool.mp h).2,nohall bad,?_⟩
  · obtain ⟨x,hx,h⟩ := divider u hu r
    refine ⟨_,member_pool.mpr ⟨⟨x,hx,rfl⟩,?_⟩⟩
    intro b hb
    obtain ⟨k,_,rfl⟩ := mem_image.mp hb
    exact ⟨r,voter.mpr (h k)⟩
  intro P hp i F fp lo
  obtain ⟨⟨x,hx,rfl⟩,acc⟩ := member_pool.mp hp
  let G := univ.filter fun k => tag x k ∈ F ∨ ∃ a ∈ F, vslot u x i k < slotWorth u i a
  have g (k) : k ∈ G ↔ tag x k ∈ F ∨ ∃ a ∈ F, vslot u x i k < slotWorth u i a := by simp [G]
  have up (a) (af : a ∈ F) (b) (bg : b ∉ G) : slotWorth u i a ≤ vslot u x i b :=
    le_of_not_gt fun e => bg ((g b).mpr (.inr ⟨a,af,e⟩))
  obtain ⟨y,hy,fy,l⟩ := upper u hu x hx i G (by
    intro a ha b hb
    rcases (g a).mp ha with h|⟨c,hc,lt⟩
    · exact up _ h b hb
    exact lt.le.trans (up _ hc b hb))
  have keep : F ⊆ univ.image (tag y) := by
    intro b hb
    obtain ⟨k,hk,rfl⟩ := mem_image.mp (fp hb)
    exact mem_image.mpr ⟨k,hk,tag_eq (fy k ((g k).mpr (.inl hb)))⟩
  have accept (b) (hb : b ∈ univ.image (tag y)) (bf : b ∉ F) : i ∈ votes u b := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
    by_cases kg : k ∈ G
    · rw [tag_eq (fy k kg)] at bf ⊢
      obtain ⟨a,af,lt⟩ := ((g k).mp kg).resolve_left bf
      by_contra no
      exact lt.not_ge (lo a af _ (mem_image_of_mem _ hk) bf no)
    exact voter.mpr (l k kg)
  refine ⟨_,member_pool.mpr ⟨⟨y,hy,rfl⟩,?_⟩,keep,accept⟩
  intro b hb
  by_cases bf : b ∈ F
  · exact acc _ (fp bf)
  exact ⟨i,accept _ hb bf⟩
