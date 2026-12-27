import AFTD.Prelude
import AFTD.Kb.Tcs.IsCompositeLanguage
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.IsLanguageDecomposition

/-!
# op_3013_progress_composite_obstructions

Topic: automata   Node: 67b173e75058

Provenance: helper lemma. Helper for OP-3013 based on arXiv:2612.05989 Appendix D.1, especially the compression criterion in D.1.3, using arbitrary advancing counters.

For a composite language of index n+2 recognized by an advancing counter with maximum accepting state n, each letter misses some unit step before n. If all states through n accept, there is an i<n where every letter taking the unit step has a transition from some k<i reaching at least i+1.
-/

namespace GateWidth

variable {α : Type}

private lemma prefix_collision (K : Language α) (n : ℕ) (reg : K.IsRegular)
    (small : myhill_nerode_index K < n+2) (v : ℕ → List α) :
    ∃ i j : ℕ, i < j ∧ j ≤ n+1 ∧ K.leftQuotient (v i) = K.leftQuotient (v j) := by
  by_contra miss
  letI : Finite (Set.range K.leftQuotient) := reg.finite_range_leftQuotient
  let g := fun i : Fin (n+2) => Set.rangeFactorization K.leftQuotient (v i.val)
  have inj : Function.Injective g := by
    intro i j he
    have h : K.leftQuotient (v i.val) = K.leftQuotient (v j.val) := congrArg Subtype.val he
    rcases lt_trichotomy i.val j.val with l | l | l
    · exact (miss ⟨_,_,l,by omega,h⟩).elim
    · exact Fin.ext l
    · exact (miss ⟨_,_,l,by omega,h.symm⟩).elim
  apply (not_le.mpr small)
  simpa only [Nat.card_fin,myhill_nerode_index] using Nat.card_le_card_of_injective g inj

-- A common multiple of every possible period gives the same word in every factor.
private lemma unary_factor (K : Language α) (n : ℕ) (reg : K.IsRegular)
    (small : myhill_nerode_index K < n+2) (a : α) (ha : List.replicate n a ∈ K) :
    List.replicate (n + Nat.factorial (n+1)) a ∈ K := by
  obtain ⟨i,j,hij,hj,e⟩ := prefix_collision K n reg small (fun p => List.replicate p a)
  change K.leftQuotient (List.replicate i a) = K.leftQuotient (List.replicate j a) at e
  have one (p : ℕ) (hp : i ≤ p) (hw : List.replicate p a ∈ K) :
      List.replicate (p+(j-i)) a ∈ K := by
    have h : List.replicate (p-i) a ∈ K.leftQuotient (List.replicate i a) := by
      rw [Language.mem_leftQuotient, ← List.replicate_add, show i+(p-i) = p by omega]
      exact hw
    rw [e, Language.mem_leftQuotient, ← List.replicate_add] at h
    rw [show p+(j-i) = j+(p-i) by omega]
    exact h
  have pump (k : ℕ) : List.replicate (n+(j-i)*k) a ∈ K := by
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact one _ (by omega) ih
  obtain ⟨k,hk⟩ := Nat.dvd_factorial (show 0 < j-i by omega) (show j-i ≤ n+1 by omega)
  rw [hk]
  exact pump k

-- Delete the block between two equal quotients. Each further letter keeps the
-- shortened run strictly behind the original position.
private lemma compressed_prefix (K : Language α) (n : ℕ) (reg : K.IsRegular)
    (small : myhill_nerode_index K < n+2) (f : ℕ → α → ℕ)
    (v : ℕ → List α) (g : ℕ → α) (hs : ∀ p, v (p+1) = v p ++ [g p])
    (hr : ∀ p ≤ n, (v p).foldl f 0 = p)
    (hb : ∀ p ≤ n, ∀ q < p, f q (g p) ≤ p) :
    ∃ u : List α, u.foldl f 0 ≤ n ∧ K.leftQuotient u = K.leftQuotient (v (n+1)) := by
  obtain ⟨i,j,hij,hj,e⟩ := prefix_collision K n reg small v
  have aux (p : ℕ) (hjp : j ≤ p) (hp : p ≤ n+1) :
      ∃ u : List α, u.foldl f 0 < p ∧ K.leftQuotient u = K.leftQuotient (v p) := by
    induction p, hjp using Nat.le_induction with
    | base => exact ⟨v i,by rw [hr i (by omega)]; exact hij,e⟩
    | succ p _ ih =>
      obtain ⟨u,hu,he⟩ := ih (by omega)
      refine ⟨u ++ [g p],?_,?_⟩
      · rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact Nat.lt_succ_of_le (hb p (by omega) _ hu)
      · rw [hs p, Language.leftQuotient_append, Language.leftQuotient_append, he]
  obtain ⟨u,hu,he⟩ := aux (n+1) hj le_rfl
  exact ⟨u,by omega,he⟩

end GateWidth

theorem op_3013_progress_composite_obstructions {α : Type} (L : Language α)
    (f : ℕ → α → ℕ) (F : Set ℕ) (n : ℕ)
    (hL : ∀ w : List α, w ∈ L ↔ w.foldl f 0 ∈ F)
    (hf : ∀ q a, q+1 ≤ f q a) (hn : n ∈ F) (hF : ∀ q ∈ F, q ≤ n)
    (hi : myhill_nerode_index L = n+2) (comp : is_composite_language L) :
    (∀ a, ∃ i < n, f i a ≠ i+1) ∧
      ((∀ i < n, i ∈ F) → ∃ i < n, ∀ a, f i a = i+1 → ∃ k < i, i+1 ≤ f k a) := by
  classical
  obtain ⟨S,_,good,same⟩ := comp.2
  rw [hi] at good
  have short (w : List α) (hw : w ∈ L) : w.length ≤ n := by
    have growth : w.length ≤ w.foldl f 0 := by
      clear hw
      induction w using List.reverseRecOn with
      | nil => exact le_rfl
      | append_singleton w a ih =>
        simp only [List.length_append, List.length_singleton, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
        exact (Nat.succ_le_succ ih).trans (hf _ _)
    exact growth.trans (hF _ ((hL w).mp hw))
  have skip : ∀ a, ∃ i < n, f i a ≠ i+1 := by
    intro a
    by_contra bad
    have run (p : ℕ) (hp : p ≤ n) : (List.replicate p a).foldl f 0 = p := by
      induction p with
      | zero => rfl
      | succ p ih =>
        rw [List.replicate_add, List.foldl_append, ih (by omega)]
        change f p a = p+1
        by_contra h
        exact bad ⟨p,by omega,h⟩
    have ha : List.replicate n a ∈ L := by
      rw [hL, run n le_rfl]
      exact hn
    have huge : List.replicate (n + Nat.factorial (n+1)) a ∈ L := by
      apply (same _).mpr
      intro K hK
      exact GateWidth.unary_factor K n (good K hK).1 (good K hK).2 a
        ((same _).mp ha K hK)
    have len := short _ huge
    rw [List.length_replicate] at len
    have := Nat.factorial_pos (n+1)
    omega
  refine ⟨skip,?_⟩
  intro safe
  have hα : Nonempty α := by
    by_contra no
    have emp (w : List α) : w = [] := by
      cases w with
      | nil => rfl
      | cons a _ => exact (no ⟨a⟩).elim
    have low : myhill_nerode_index L ≤ 1 := by
      letI : Finite (Set.range L.leftQuotient) := comp.1.finite_range_leftQuotient
      unfold myhill_nerode_index
      refine Finite.card_le_one_iff_subsingleton.mpr ⟨?_⟩
      intro x y
      obtain ⟨u,hu⟩ := x.property
      obtain ⟨v,hv⟩ := y.property
      exact Subtype.ext (hu.symm.trans ((congrArg L.leftQuotient
        ((emp u).trans (emp v).symm)).trans hv))
    omega
  obtain ⟨a₀⟩ := hα
  obtain ⟨i₀,hi₀,_⟩ := skip a₀
  by_contra bad
  have letter (p : ℕ) (hp : p < n) :
      ∃ a, f p a = p+1 ∧ ∀ q < p, f q a ≤ p := by
    by_contra miss
    refine bad ⟨p,hp,?_⟩
    intro a ha
    by_contra no
    exact miss ⟨a,ha,fun q hq => le_of_not_gt (fun e => no ⟨q,hq,e⟩)⟩
  have letters (p : ℕ) :
      ∃ a, (p < n → f p a = p+1) ∧ (p ≤ n → ∀ q < p, f q a ≤ p) := by
    by_cases hp : p < n
    · obtain ⟨a,he,hs⟩ := letter p hp
      exact ⟨a,fun _ => he,fun _ => hs⟩
    obtain ⟨a,he,hs⟩ := letter (n-1) (by omega)
    refine ⟨a,fun h => (hp h).elim,?_⟩
    intro h q hq
    by_cases hlast : q = n-1
    · rw [hlast, he]
      omega
    · have := hs q (by omega)
      omega
  choose g hg using letters
  let v : ℕ → List α := fun p => (List.range p).map g
  have hs (p : ℕ) : v (p+1) = v p ++ [g p] := by
    simp [v,List.range_succ]
  have hr (p : ℕ) (hp : p ≤ n) : (v p).foldl f 0 = p := by
    induction p with
    | zero => rfl
    | succ p ih =>
      rw [hs, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
      exact (hg p).1 (by omega)
  have huge : v (n+1) ∈ L := by
    apply (same _).mpr
    intro K hK
    obtain ⟨u,hu,he⟩ := GateWidth.compressed_prefix K n (good K hK).1 (good K hK).2
      f v g hs hr (fun p => (hg p).2)
    have huL : u ∈ L := by
      apply (hL u).mpr
      rcases lt_or_eq_of_le hu with lt|eq
      · exact safe _ lt
      · exact eq.symm ▸ hn
    have huK := (same _).mp huL K hK
    have hq : [] ∈ K.leftQuotient u := by
      rw [Language.mem_leftQuotient,List.append_nil]
      exact huK
    rw [he,Language.mem_leftQuotient,List.append_nil] at hq
    exact hq
  have len := short _ huge
  simp only [v,List.length_map,List.length_range] at len
  omega
