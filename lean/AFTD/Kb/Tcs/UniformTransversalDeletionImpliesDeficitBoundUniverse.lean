import AFTD.Prelude
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.FinsetTransversalNumber

/-!
# uniform_transversal_deletion_implies_deficit_bound_universe

Topic: combinatorics   Node: 80c0df2f11ff

Provenance: helper lemma. Universe-polymorphic conditional reduction of arXiv:2612.00371, Conjecture 8.2, to a two-list deletion rule.

In each Lean universe, if every nonempty uniform finite family in that universe admits a one- or two-list deletion with nonincreasing deficit and the asserted deficit-scaled weight inequality, then every indexed uniform family in that universe satisfies the conjectured minimal-transversal weight lower bound, including repeated lists.
-/

universe u

private theorem transversal_weight_empty_universe {V : Type u} [Fintype V] [DecidableEq V] (s : ℕ) :
    uniform_minimal_transversal_weight s (∅ : Finset (Finset V)) = 1 := by
  classical
  unfold uniform_minimal_transversal_weight
  have hfilter : (Finset.univ.filter (fun T : Finset V =>
      (∀ B ∈ (∅ : Finset (Finset V)), (T ∩ B).Nonempty) ∧
      ∀ U ⊂ T, ¬ (∀ B ∈ (∅ : Finset (Finset V)), (U ∩ B).Nonempty))) = {∅} := by
    ext T
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · rintro ⟨_, hmin⟩
      by_contra ht
      have hsub : (∅ : Finset V) ⊂ T := Finset.empty_ssubset.mpr (Finset.nonempty_iff_ne_empty.mpr ht)
      exact hmin ∅ hsub (by simp)
    · rintro rfl
      simp
  dsimp only
  rw [hfilter]
  simp

theorem uniform_transversal_deletion_implies_deficit_bound_universe
    (hdel : ∀ {V : Type u} [Fintype V] [DecidableEq V] (s : ℕ), 0<s →
      ∀ F : Finset (Finset V), F.Nonempty → (∀ E∈F, E.card=s) →
      ∃ B : Finset (Finset V), B⊆F ∧ B.Nonempty ∧ B.card≤2 ∧
        ((F\B).card-finset_transversal_number (F\B)) ≤ (F.card-finset_transversal_number F) ∧
        (1-Real.exp (-1)) ^ ((F.card-finset_transversal_number F)-
          ((F\B).card-finset_transversal_number (F\B))) *
          uniform_minimal_transversal_weight s (F\B) ≤ uniform_minimal_transversal_weight s F)
    {V : Type u} [Fintype V] [DecidableEq V] (m s : ℕ) (hm : 0 < m) (hs : 0 < s)
    (A : Fin m → Finset V) (hu : ∀ i, (A i).card=s) :
    (1-Real.exp (-1))^(m-finset_transversal_number (Finset.univ.image A)) ≤
      uniform_minimal_transversal_weight s (Finset.univ.image A) := by
  classical
  let p : ℝ := 1-Real.exp (-1)
  have hexp : Real.exp (-1) ≤ 1 := by
    have h := Real.exp_le_exp.mpr (show (-1:ℝ) ≤ 0 by norm_num)
    simpa using h
  have hp0 : 0≤p := by dsimp [p]; linarith
  have hp1 : p≤1 := by dsimp [p]; have := Real.exp_pos (-1); linarith
  have hmain : ∀ F : Finset (Finset V), (∀ E∈F, E.card=s) →
      p^(F.card-finset_transversal_number F) ≤ uniform_minimal_transversal_weight s F := by
    intro F
    induction F using Finset.strongInductionOn with
    | _ F ih =>
      intro hF
      by_cases he : F=∅
      · subst F
        simp [transversal_weight_empty_universe]
      · have hn : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
        obtain ⟨B,hsub,hne,hsize,hd,hbound⟩ := hdel s hs F hn hF
        have hlt : F\B ⊂ F := Finset.sdiff_ssubset hsub hne
        have hsubuniform : ∀ E∈F\B, E.card=s := by
          intro E hE
          exact hF E (Finset.mem_sdiff.mp hE).1
        have hsmall := ih (F\B) hlt hsubuniform
        change p^((F.card-finset_transversal_number F)-
          ((F\B).card-finset_transversal_number (F\B))) *
          uniform_minimal_transversal_weight s (F\B) ≤ uniform_minimal_transversal_weight s F at hbound
        calc
          p^(F.card-finset_transversal_number F) =
              p^((F.card-finset_transversal_number F)-((F\B).card-finset_transversal_number (F\B))) *
                p^((F\B).card-finset_transversal_number (F\B)) := by
            rw [←pow_add,Nat.sub_add_cancel hd]
          _ ≤ _ := mul_le_mul_of_nonneg_left hsmall (pow_nonneg hp0 _)
          _ ≤ _ := hbound
  let F : Finset (Finset V) := Finset.univ.image A
  have hFu : ∀ E∈F, E.card=s := by
    intro E hE
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hE
    exact hu i
  have hcard : F.card ≤ m := by
    calc F.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
         _ = m := by simp
  have hexp' : F.card-finset_transversal_number F ≤ m-finset_transversal_number F :=
    Nat.sub_le_sub_right hcard _
  change p^(m-finset_transversal_number F) ≤ uniform_minimal_transversal_weight s F
  exact (pow_le_pow_of_le_one hp0 hp1 hexp').trans (hmain F hFu)
