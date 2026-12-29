import AFTD.Prelude
import AFTD.Kb.Tcs.CarouselTournament
import AFTD.Kb.Tcs.DigraphInducedCopyCount
import AFTD.Kb.Tcs.DigraphHasInducedCopy
import AFTD.Kb.Tcs.DigraphInduce
import AFTD.Kb.Tcs.RegularSubtournamentSets
import AFTD.Kb.Tcs.TournamentInDegree
import AFTD.Kb.Tcs.DigraphIsTournament

/-!
# carousel_induced_copy_count_le_regular

Topic: combinatorics   Node: 6780dfe9c7d8

Provenance: helper lemma. step towards odd_carousel_regular_extremum

For any tournament T on Fin n and k ≥ 1, the number of m-element vertex subsets inducing the carousel tournament carousel_tournament k is at most the number of regular m-element subtournaments of T, because the carousel tournament is regular of degree k.
-/

/-- For any tournament T on Fin n and k ≥ 1, the number of m-element vertex subsets inducing the carousel tournament carousel_tournament k is at most the number of regular m-element subtournaments of T. -/
theorem carousel_induced_copy_count_le_regular (k : ℕ) (hk : 1 ≤ k) (n : ℕ)
    (T : Digraph (Fin n)) (hT : digraph_is_tournament T) :
    let m := 2 * k + 1
    digraph_induced_copy_count (carousel_tournament k) T ≤
      ((regular_subtournament_sets T).filter (fun X => X.card = m)).card := by
  classical
  intro m
  unfold digraph_induced_copy_count
  apply Finset.card_le_card
  intro X hx
  obtain ⟨hX,hcopy⟩ := Finset.mem_filter.mp hx
  obtain ⟨f,hf⟩ := hcopy
  have hsize := (Finset.mem_powersetCard.mp hX).2
  have hcard : X.card = 2 * k + 1 := hsize.trans (ZMod.card _)
  have onto : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).2
      ⟨f.injective, hsize.symm.trans (Fintype.card_coe X).symm⟩).2
  have adj (a b : ZMod (2*k+1)) :
      T.Adj (f a).val (f b).val ↔ (b-a).val ∈ Finset.Icc 1 k := hf a b
  refine Finset.mem_filter.mpr ⟨?_, hcard⟩
  simp only [regular_subtournament_sets, Finset.mem_filter]
  refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ X),
    Finset.card_pos.mp (by omega), ?_⟩
  intro v hv
  obtain ⟨a,ha⟩ := onto ⟨v,hv⟩
  have hva : (f a).val = v := congrArg Subtype.val ha
  rw [← hva]
  have degree : (Finset.Icc 1 k).card = tournament_in_degree T X (f a).val := by
    unfold tournament_in_degree
    apply Finset.card_bij (fun (d : ℕ) _ => (f (a - (d : ZMod (2*k+1)))).val)
    · intro d hd
      have hd' : d < 2*k+1 := by have := (Finset.mem_Icc.mp hd).2; omega
      refine Finset.mem_filter.mpr ⟨(f _).property, (adj _ _).mpr ?_⟩
      rwa [sub_sub_cancel, ZMod.val_natCast_of_lt hd']
    · intro d hd e he h
      have hd' : d < 2*k+1 := by have := (Finset.mem_Icc.mp hd).2; omega
      have he' : e < 2*k+1 := by have := (Finset.mem_Icc.mp he).2; omega
      have heq : a - (d : ZMod (2*k+1)) = a - (e : ZMod (2*k+1)) :=
        f.injective (Subtype.ext h)
      have hval := congrArg (fun z : ZMod (2*k+1) => (a-z).val) heq
      simpa only [sub_sub_cancel, ZMod.val_natCast_of_lt hd', ZMod.val_natCast_of_lt he'] using hval
    · intro w hw
      obtain ⟨hwX,hwv⟩ := Finset.mem_filter.mp hw
      obtain ⟨b,hb⟩ := onto ⟨w,hwX⟩
      have hwb : (f b).val = w := congrArg Subtype.val hb
      rw [← hwb] at hwv
      refine ⟨(a-b).val, (adj b a).mp hwv, ?_⟩
      rwa [ZMod.natCast_zmod_val, sub_sub_cancel]
  rw [← degree, Nat.card_Icc, hcard]
  omega
