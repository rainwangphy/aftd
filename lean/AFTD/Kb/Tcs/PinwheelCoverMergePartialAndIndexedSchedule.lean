import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelCoverSchedulable

/-!
# pinwheel_cover_merge_partial_and_indexed_schedule

Topic: algorithms   Node: d9a3ff2f6fce

Provenance: helper lemma. Abstract schedule-transfer step underlying the folding argument of arXiv:2612.00099, Lemma 5.1.

Merge a partial schedule with an increasing enumeration of its unassigned slots and a compressed schedule whose assigned agents are sufficiently spaced when mapped back to original time.
-/

theorem pinwheel_cover_merge_partial_and_indexed_schedule {m n : ℕ} (a : Fin m → ℕ) (q b : Fin n → ℕ) (e : ℕ → ℕ) (he : StrictMono e) (s : ℕ → Option (Fin m)) (hnone : ∀ t, s t = none ↔ ∃ j, e j = t) (hsep : ∀ t u i, t < u → s t = some i → s u = some i → a i ≤ u - t) (hspace : ∀ i j l, j < l → q i ≤ l - j → b i ≤ e l - e j) (hfold : pinwheel_cover_schedulable q) : pinwheel_cover_schedulable (Fin.append a b) := by
  classical
  obtain ⟨f,hf⟩ := hfold
  let ix (t : ℕ) : ℕ := if h : s t = none then Classical.choose ((hnone t).mp h) else 0
  let g (t : ℕ) : Fin (m+n) := match s t with
    | some i => Fin.castAdd n i
    | none => Fin.natAdd m (f (ix t))
  have ga (t : ℕ) (i : Fin m) (hs : s t = some i) : g t = Fin.castAdd n i := by simp [g,hs]
  have gb (j : ℕ) : g (e j) = Fin.natAdd m (f j) := by
    have hs : s (e j) = none := (hnone (e j)).mpr ⟨j,rfl⟩
    have hi : ix (e j) = j := by
      apply he.injective
      simpa [ix,hs] using (Classical.choose_spec ((hnone (e j)).mp hs))
    simp [g,hs,hi]
  refine ⟨g, ?_⟩
  intro t u htu hgu
  cases ht : s t with
  | none =>
    obtain ⟨j,hj⟩ := (hnone t).mp ht
    cases hu : s u with
    | none =>
      obtain ⟨l,hl⟩ := (hnone u).mp hu
      have hjl : j < l := he.lt_iff_lt.mp (by simpa [hj,hl] using htu)
      have hfl : f j = f l := (Fin.natAdd_injective n m) (by simpa [← hj,← hl,gb] using hgu)
      have hq : q (f j) ≤ l-j := hf j l hjl hfl
      have h := hspace (f j) j l hjl hq
      simpa [← hj,← hl,gb,Fin.append_right] using h
    | some i =>
      have H : (Fin.natAdd m (f j)).val = (Fin.castAdd n i).val :=
        congrArg Fin.val (by simpa [← hj,gb,ga u i hu] using hgu)
      simp only [Fin.coe_natAdd,Fin.coe_castAdd] at H
      have := i.isLt
      omega
  | some i =>
    cases hu : s u with
    | none =>
      obtain ⟨l,hl⟩ := (hnone u).mp hu
      have H : (Fin.castAdd n i).val = (Fin.natAdd m (f l)).val :=
        congrArg Fin.val (by simpa [ga t i ht,← hl,gb] using hgu)
      simp only [Fin.coe_natAdd,Fin.coe_castAdd] at H
      have := i.isLt
      omega
    | some j =>
      have hij : i = j := (Fin.castAdd_injective m n) (by simpa [ga t i ht,ga u j hu] using hgu)
      subst j
      have h := hsep t u i htu ht hu
      simpa [ga t i ht,Fin.append_left] using h
