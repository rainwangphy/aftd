import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeMassSplitGame
import AFTD.Kb.GameTheoryEconomics.CakeMassStop
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cake_mass_split_game_drop_zero

Topic: fair_division   Node: 4c81676ff9a2

Provenance: helper lemma. OP-4379, auxiliary step for cake_cut_minimax_threshold. Uses the mass game and the finite table method of cake_finite_query_game_criterion.

Deleting a zero column from any winning mass list preserves the win with the same budget, cap and tolerance.
-/

set_option maxHeartbeats 800000
namespace CakeSkip
variable {n : ℕ} {ε : ℝ} {C : WithTop ℕ} {s : List (Fin n → ℝ)}

lemma raise (b : ℕ) (h : cake_mass_split_game ε C b s) :
    cake_mass_split_game ε C (b+1) s := by
  induction b generalizing s with
  | zero => exact Or.inl h
  | succ b ih =>
    rcases h with h|⟨l,u,r,e,i,x,p,q,w⟩
    · exact Or.inl h
    exact Or.inr ⟨l,u,r,e,i,x,p,q,fun v a d => ih (w v a d)⟩

lemma consMono {m k : ℕ} {g : Fin m → Fin k} (hg : Monotone g) :
    Monotone (Fin.cons (0 : Fin (k+1)) (fun j => (g j).succ) : Fin (m+1) → Fin (k+1)) := by
  intro a b
  refine Fin.cases ?_ (fun i => ?_) a
  · simp
  refine Fin.cases ?_ (fun j => ?_) b
  · simp
  simpa using fun h => hg (show i ≤ j from h)

lemma skip (l r : List (Fin n → ℝ)) :
    ∃ d : Fin (l ++ r).length → Fin (l ++ 0 :: r).length, Monotone d ∧
    ∀ F : Fin (l ++ 0 :: r).length → (Fin n → ℝ) → ℝ, (∀ j, F j 0 = 0) →
      (∑ j, F (d j) ((l ++ r).get j)) = ∑ j, F j ((l ++ 0 :: r).get j) := by
  induction l with
  | nil =>
    refine ⟨Fin.succ,fun i j h => Fin.succ_le_succ_iff.mpr h,?_⟩
    intro F z
    simp only [List.nil_append,List.length_cons] at *
    rw [Fin.sum_univ_succ]
    simp [z,List.get_eq_getElem]
  | cons a l ih =>
    obtain ⟨d,hd,w⟩ := ih
    simp only [List.cons_append,List.length_cons]
    refine ⟨Fin.cons 0 (fun j => (d j).succ),consMono hd,?_⟩
    intro F z
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ (f := fun j => F j ((a :: (l ++ 0 :: r)).get j))]
    simpa [List.get_eq_getElem] using congrArg (F 0 a + ·) (w (fun j => F j.succ) (fun _ => z _))

lemma stop (l r : List (Fin n → ℝ)) (h : cake_mass_stop ε C (l ++ 0 :: r)) :
    cake_mass_stop ε C (l ++ r) := by
  obtain ⟨d,hd,w⟩ := skip l r
  obtain ⟨k,g,o,hg,c,p⟩ := h
  refine ⟨k,g ∘ d,o,hg.comp hd,c,fun i j => ?_⟩
  have eq (a : Fin n) := w (fun t v => if o (g t) = a then v i else 0) (by simp)
  simp only [Function.comp_apply]
  rw [eq j,eq i]
  exact p i j

end CakeSkip

theorem cake_mass_split_game_drop_zero {n : ℕ} {ε : ℝ} {C : WithTop ℕ}
    (B : ℕ) (L R : List (Fin n → ℝ))
    (h : cake_mass_split_game ε C B (L ++ 0 :: R)) :
    cake_mass_split_game ε C B (L ++ R) := by
  induction B generalizing L R with
  | zero => exact CakeSkip.stop _ _ h
  | succ b ih =>
    rcases h with h|⟨l,u,r,e,i,x,p,q,w⟩
    · exact Or.inl (CakeSkip.stop _ _ h)
    rcases List.append_eq_append_iff.mp e with ⟨_|⟨a,t⟩,hl,hr⟩|⟨_|⟨a,t⟩,hl,hr⟩
    · simp only [List.append_nil,List.nil_append,List.cons.injEq] at hl hr
      obtain ⟨hu,hr⟩ := hr
      subst l u r
      have hx : x = 0 := le_antisymm q p
      have hw := w 0 hx.symm (by simp)
      rw [sub_zero] at hw
      exact CakeSkip.raise b (ih _ _ (ih _ _ hw))
    · simp only [List.cons_append,List.cons.injEq] at hr
      obtain ⟨rfl,rfl⟩ := hr
      subst l
      refine Or.inr ⟨L ++ t,u,r,by simp,i,x,p,q,fun v hv bd => ?_⟩
      simpa only [cake_mass_split_game,List.append_assoc] using ih L (t ++ v :: (u-v) :: r)
        (by simpa [cake_mass_split_game] using w v hv bd)
    · simp only [List.append_nil,List.nil_append,List.cons.injEq] at hl hr
      obtain ⟨hu,hr⟩ := hr
      subst L u r
      have hx : x = 0 := le_antisymm q p
      have hw := w 0 hx.symm (by simp)
      rw [sub_zero] at hw
      exact CakeSkip.raise b (ih _ _ (ih _ _ hw))
    · simp only [List.cons_append,List.cons.injEq] at hr
      obtain ⟨rfl,rfl⟩ := hr
      subst L
      refine Or.inr ⟨l,u,t ++ R,by simp,i,x,p,q,fun v hv bd => ?_⟩
      simpa only [cake_mass_split_game,List.append_assoc,List.cons_append] using ih (l ++ v :: (u-v) :: t) R
        (by simpa [cake_mass_split_game] using w v hv bd)
