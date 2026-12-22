import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440CommonTrackModel
import AFTD.Kb.Tcs.Op3440SwitchingIncidenceTest
import AFTD.Kb.Tcs.Op3440ComponentSignatureObstruction
import AFTD.Kb.Tcs.Op3440PinnedTourParity

/-!
# op3440_forced_opposite_incident_turn

Topic: graphs   Node: e8b8c982eb52

Provenance: helper lemma. OP-3440, helper for not_op3440_positive_rank_simple_forced. The four incident pairs in experiment 73406 suggest swapping their two colors at the shared site.

In two cyclic orders, any two tracks that share a site and are forced opposite in every complementary pair admit a turn. Consequently any blocked forced pair has four distinct ends.
-/

open Finset OP3440.Cord OP3440.Sig in
theorem op3440_forced_opposite_incident_turn {V : Type*} [Fintype V] [DecidableEq V]
    {s : Bool → V → V} (ho : Orders s) {x y : Bool × V}
    (opp : ∀ A, valid s A → A x ≠ A y) {r : V} (hx : x ∈ stars s r) (hy : y ∈ stars s r) :
    ∃ H, OP3440.Flag.Turn (stars s) {(x,y)} Prod.fst Prod.snd H := by
  have diff : x.1 ≠ y.1 :=
    opp Prod.fst ⟨r, pin r, fun d => first s r d, original ho r⟩
  let τ := Equiv.swap x y
  let H (v : V) (e : Bool × V) := if v = r then (τ e).1 else e.1
  have ordinary (v : V) (e : Bool × V) (he : ¬OP3440.Flag.used {(x,y)} Prod.fst Prod.snd e) :
      H v e = e.1 := by
    simp only [OP3440.Flag.used,mem_singleton,exists_eq_left] at he
    simp [H,τ,Equiv.swap_apply_of_ne_of_ne (fun h => he (.inl h)) (fun h => he (.inr h))]
  refine ⟨H,?_,?_,?_,?_⟩
  · intro v d
    have bal := (original ho r).1.2 v d
    by_cases h : v=r
    swap
    · simpa [H,h] using bal
    subst v
    have step (e : Bool × V) (he : e ∈ stars s r) : τ e ∈ stars s r := by
      by_cases a : e=x
      · simpa [τ,a] using hy
      by_cases b : e=y
      · simpa [τ,b] using hx
      rwa [show τ e = e from Equiv.swap_apply_of_ne_of_ne a b]
    rw [← bal]
    apply card_bij' (fun e _ => τ e) (fun e _ => τ e)
    · intro e he
      obtain ⟨hem,hc⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨step _ hem,by simpa [H] using hc⟩
    · intro e he
      obtain ⟨hem,hc⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨step _ hem,by simpa [H,τ] using hc⟩
    · intros; simp [τ]
    · intros; simp [τ]
  · intro e he v w _ _
    exact (ordinary v e he).trans (ordinary w e he).symm
  · intro e he d
    have other : ∃ v, e ∈ stars s v ∧ v ≠ r := by
      by_cases h : e.2=r
      · exact ⟨s e.1 e.2,second s _ _,fun t => ho.ne _ _ (h.trans t.symm)⟩
      exact ⟨e.2,first s _ _,h⟩
    obtain ⟨v,hv,ne⟩ := other
    by_cases a : e.1=d
    · exact ⟨v,hv,by simp [H,ne,a]⟩
    simp only [OP3440.Flag.used,mem_singleton,exists_eq_left] at he
    rcases he with rfl|rfl
    · exact ⟨r,hx,by simp [H,τ]; exact (by decide : ∀ i j k : Bool, i≠j → i≠k → j=k) _ _ _ diff a⟩
    · exact ⟨r,hy,by simp [H,τ]; exact (by decide : ∀ i j k : Bool, i≠j → i≠k → j=k) _ _ _ diff.symm a⟩
  · intro d Z agree _ v w
    let b := if d = x.1 then x.2 else y.2
    have eq := ho.all d Z b
    have rest : ∀ u, u ≠ b → Z u = Z (s d u) := by
      intro u ne
      have free : ¬OP3440.Flag.used {(x,y)} Prod.fst Prod.snd (d,u) := by
        simp only [OP3440.Flag.used,mem_singleton,exists_eq_left]
        rintro (h|h)
        · apply ne
          simp [b,show d=x.1 from congrArg Prod.fst h,show u=x.2 from congrArg Prod.snd h]
        · apply ne
          simp [b,show d=y.1 from congrArg Prod.fst h,show u=y.2 from congrArg Prod.snd h,diff.symm]
      exact agree (d,u) free _ _ (first s u d) (second s u d) (ordinary _ _ free)
    exact (eq rest v).trans (eq rest w).symm
