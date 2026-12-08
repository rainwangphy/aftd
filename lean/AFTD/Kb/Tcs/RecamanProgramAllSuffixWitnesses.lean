import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanWordDisplacementArea

/-!
# recaman_program_all_suffix_witnesses

Topic: combinatorics   Node: b51fbbe8444b

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1 §7; finite sign walks and exact witness windows.

Every sign word has a single prefix such that for each initial segment of the word some suffix of that prefix followed by the segment has displacement one and signed departure-height sum minus one.
-/

namespace RecamanProgram
abbrev sig := recaman_word_displacement_area

theorem append (x y : List Bool) : sig (x++y) =
    ((sig x).1+(sig y).1,(sig x).2+(sig y).2+(y.length:ℤ)*(sig x).1) := by
  induction x with
  | nil => simp [sig,recaman_word_displacement_area]
  | cons b x ih =>
    change sig (b::(x++y)) = _
    unfold sig at ih ⊢
    simp only [recaman_word_displacement_area, ih, List.length_append, Nat.cast_add]
    apply Prod.ext <;> simp only <;> ring

theorem displacement (b : Bool) (n : ℕ) :
    (sig (List.replicate n b)).1 = (n:ℤ)*(if b then (1:ℤ) else -1) := by
  induction n with
  | zero => simp [sig,recaman_word_displacement_area]
  | succ n ih =>
    rw [List.replicate_succ]
    change (if b then (1:ℤ) else -1) + (sig (List.replicate n b)).1 = _
    rw [ih, Nat.cast_succ]
    ring

def loops (b : Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => [b,!b] ++ loops b n

theorem loop_value (b : Bool) (n : ℕ) :
    sig (loops b n) = (0,(n:ℤ)*(if b then (1:ℤ) else -1)) := by
  induction n with
  | zero => simp [loops,sig,recaman_word_displacement_area]
  | succ n ih =>
    rw [loops, append, ih]
    cases b <;> simp [sig,recaman_word_displacement_area] <;> ring

theorem attain (d a : ℤ) : ∃ x : List Bool, sig x=(d,a) := by
  have hd : ∃ y : List Bool, (sig y).1=d := by
    cases d with
    | ofNat n => exact ⟨List.replicate n true,by simpa using displacement true n⟩
    | negSucc n => exact ⟨List.replicate (n+1) false,by
        have h := displacement false (n+1)
        simpa [Int.negSucc_eq, add_comm] using h⟩
  obtain ⟨y,hy⟩ := hd
  have loop (z : ℤ) : ∃ x : List Bool, sig x=(0,z) := by
    cases z with
    | ofNat n => exact ⟨loops true n,by simpa using loop_value true n⟩
    | negSucc n => exact ⟨loops false (n+1),by simpa [Int.negSucc_eq, add_comm] using loop_value false (n+1)⟩
  obtain ⟨l,hl⟩ := loop (a-(sig y).2)
  refine ⟨l++y,?_⟩
  rw [append,hl,hy]
  simp

theorem left_complete (w : List Bool) : ∃ p : List Bool, sig (p++w)=(1,-1) := by
  obtain ⟨p,hp⟩ := attain (1-(sig w).1) (-1-(sig w).2-(w.length:ℤ)*(1-(sig w).1))
  refine ⟨p,?_⟩
  rw [append,hp]
  apply Prod.ext <;> simp only <;> ring

theorem simultaneous (goals : List (List Bool)) :
    ∃ p : List Bool, ∀ x∈goals, ∃ l r : List Bool, p=l++r ∧ sig (r++x)=(1,-1) := by
  induction goals with
  | nil => exact ⟨[],by simp⟩
  | cons x xs ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨v,hv⟩ := left_complete (p++x)
    refine ⟨v++p,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with e | hy
    · subst y
      exact ⟨[],v++p,by simp,by simpa only [List.append_assoc] using hv⟩
    · obtain ⟨l,r,e,h⟩ := hp y hy
      exact ⟨v++l,r,by simp only [e,List.append_assoc],h⟩

end RecamanProgram

namespace RecamanProgram

theorem step_values (w : List Bool) (i : Fin w.length) :
    sig (w.take (i.val+1)) =
      ((sig (w.take i.val)).1 + (if w[i.val] then (1:ℤ) else -1),
       (sig (w.take i.val)).2 + (sig (w.take i.val)).1) := by
  rw [List.take_succ_eq_append_getElem i.isLt,append]
  simp [sig,recaman_word_displacement_area]

end RecamanProgram

theorem recaman_program_all_suffix_witnesses (w : List Bool) :
    ∃ p : List Bool, ∀ t : Fin (w.length+1), ∃ l r : List Bool,
      p=l++r ∧ recaman_word_displacement_area (r++w.take t.val)=(1,-1) := by
  let goals := (List.range (w.length+1)).map (fun t => w.take t)
  obtain ⟨p,hp⟩ := RecamanProgram.simultaneous goals
  refine ⟨p,fun i => hp (w.take i.val) ?_⟩
  exact List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩
