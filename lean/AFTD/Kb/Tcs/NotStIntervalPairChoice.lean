import AFTD.Prelude

/-!
# not_st_interval_pair_choice

Topic: graphs   Node: 8111844d67c3

Provenance: original. Related work: IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md.

It is false that for every list R of triples of natural numbers with STBlock.valid R there are natural numbers l and r with l+2 ≤ r and r < 48 and a set E of natural numbers with STBlock.admissible R l r E. Validity is a partition of 0 through 47 into sorted triples with no consecutive elements. Admissibility asks for incidences on the interval, some internal, meeting each triple evenly, covering each consecutive interior pair, and including the middle whenever both flanks in a common triple were selected.
-/

namespace STBlock

abbrev Triple := ℕ × ℕ × ℕ

def valid (R : List Triple) : Prop :=
  (∀ t ∈ R, t.1+1 < t.2.1 ∧ t.2.1+1 < t.2.2 ∧ t.2.2 < 48) ∧
  (R.flatMap (fun t => [t.1,t.2.1,t.2.2])).Nodup ∧
  ∀ i : Fin 48, i.val ∈ R.flatMap (fun t => [t.1,t.2.1,t.2.2])

def pair (E : Set ℕ) (a b c : ℕ) : Prop :=
  (a ∈ E → b ∈ E ∨ c ∈ E) ∧ (b ∈ E → a ∈ E ∨ c ∈ E) ∧
  (c ∈ E → a ∈ E ∨ b ∈ E) ∧ ¬(a ∈ E ∧ b ∈ E ∧ c ∈ E)

def admissible (R : List Triple) (l r : ℕ) (E : Set ℕ) : Prop :=
  (∀ i ∈ E, l ≤ i ∧ i ≤ r) ∧
  (∃ i ∈ E, l < i ∧ i < r) ∧
  (∀ i, l < i → i+1 < r → i ∈ E ∨ i+1 ∈ E) ∧
  (∀ t ∈ R, pair E t.1 t.2.1 t.2.2) ∧
  ∀ t ∈ R, ∀ i, i ∈ [t.1,t.2.1,t.2.2] → i+2 ∈ [t.1,t.2.1,t.2.2] →
    i ∈ E → i+2 ∈ E → i+1 ∈ E

def exampleRows : List Triple :=
  [(13,28,34),(1,7,22),(4,16,31),(10,19,25),(0,2,36),(3,5,45),(6,8,40),(9,11,37),
   (12,14,46),(15,17,38),(18,20,43),(21,23,42),(24,26,41),(27,29,39),(30,32,47),(33,35,44)]

def isolated (l r : ℕ) (t : Triple) : List ℕ :=
  let a := t.1
  let b := t.2.1
  let c := t.2.2
  if l < a ∧ a < r ∧ r < b then [a]
  else if a < l ∧ l < b ∧ b < r ∧ r < c then [b]
  else if b < l ∧ l < c ∧ c < r then [c]
  else []

def middle (l r : ℕ) (t : Triple) : List ℕ :=
  let a := t.1
  if a+2 = t.2.1 ∧ l ≤ a ∧ a+2 ≤ r ∧ ((l < a ∧ a+2 < r) ∨ r < t.2.2)
  then [a+1] else []

def bad (l r : ℕ) : Bool :=
  let X := exampleRows.flatMap (isolated l r)
  let Y := exampleRows.flatMap (middle l r)
  X.any (fun i => decide (r = l+2) || X.contains (i+1) || Y.contains i) ||
    exampleRows.any (fun t => Y.contains t.1 && Y.contains t.2.1 && Y.contains t.2.2)

private lemma rowsOK : valid exampleRows := by unfold valid; decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private lemma allBad : ∀ l r : Fin 48, l.val+2 ≤ r.val → bad l r = true := by
  decide +kernel

variable {l r : ℕ} {E : Set ℕ}

private lemma absent (h : admissible exampleRows l r E) (i : ℕ)
    (hi : i ∈ exampleRows.flatMap (isolated l r)) : l < i ∧ i < r ∧ i ∉ E := by
  obtain ⟨t,ht,hh⟩ := List.mem_flatMap.mp hi
  obtain ⟨ab,bc,_⟩ := rowsOK.1 t ht
  obtain ⟨ha,hb,hc,_⟩ := h.2.2.2.1 t ht
  have lim := h.1
  simp only [isolated] at hh
  split_ifs at hh <;> simp only [List.mem_singleton,List.not_mem_nil] at hh <;> grind

private lemma present (h : admissible exampleRows l r E) (i : ℕ)
    (hi : i ∈ exampleRows.flatMap (middle l r)) : i ∈ E := by
  obtain ⟨t,ht,hh⟩ := List.mem_flatMap.mp hi
  simp only [middle] at hh
  split at hh
  next cond =>
    obtain ⟨eq,la,ar,dc⟩ := cond
    obtain rfl := List.mem_singleton.mp hh
    by_contra ha
    have e := h.2.2.1
    have got : t.1 ∈ E ∧ t.1+2 ∈ E := by
      obtain ⟨y,hy,yl,yr⟩ := h.2.1
      have can := h.2.2.2.1 _ ht
      have lim := h.1
      have caseA : l < t.1 → t.1 ∈ E := fun lt => (e _ lt (by omega)).resolve_right ha
      have caseB : t.1+2 < r → t.1+2 ∈ E := fun lt =>
        (e (t.1+1) (by omega) lt).resolve_left ha
      rcases dc with ⟨hl,hr⟩ | hr
      · exact ⟨caseA hl,caseB hr⟩
      · have nc : t.2.2 ∉ E := fun hc => hr.not_ge (lim _ hc).2
        have one : l < t.1 ∨ t.1+2 < r := by
          by_contra! hh
          have ey : y = t.1+1 := by omega
          exact ha (ey ▸ hy)
        rcases one with hl | hu
        · have he := caseA hl
          exact ⟨he,by rw [eq]; exact (can.1 he).resolve_right nc⟩
        · have he := caseB hu
          exact ⟨(can.2.1 (eq ▸ he)).resolve_right nc,he⟩
    exact ha (h.2.2.2.2 t ht t.1 (by simp) (by simp [eq]) got.1 got.2)
  next => simp at hh

end STBlock

open STBlock

theorem not_st_interval_pair_choice :
    ¬ (∀ R : List STBlock.Triple, STBlock.valid R →
       ∃ l r : ℕ, l+2 ≤ r ∧ r < 48 ∧ ∃ E, STBlock.admissible R l r E) := by
  intro universal
  obtain ⟨l,r,lr,lim,E,h⟩ := universal exampleRows STBlock.rowsOK
  have hbad := STBlock.allBad ⟨l,by omega⟩ ⟨r,lim⟩ lr
  simp only [bad,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq,
    List.contains_iff_mem] at hbad
  rcases hbad with ⟨i,hi,hh⟩|⟨t,ht,⟨a,b⟩,c⟩
  · obtain ⟨li,ir,n⟩ := STBlock.absent h i hi
    rcases hh with (eq|hc)|hc
    · obtain ⟨j,hj,lj,jr⟩ := h.2.1
      exact n ((show j = i by omega) ▸ hj)
    · obtain ⟨_,lt,n'⟩ := STBlock.absent h (i+1) hc
      exact n' ((h.2.2.1 i li lt).resolve_left n)
    · exact n (STBlock.present h _ hc)
  · exact (h.2.2.2.1 t ht).2.2.2
      ⟨STBlock.present h _ a,STBlock.present h _ b,STBlock.present h _ c⟩
