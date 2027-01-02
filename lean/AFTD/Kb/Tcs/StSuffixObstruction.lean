import AFTD.Prelude

/-!
# st_suffix_obstruction

Topic: graphs   Node: f1ec054d1bb0

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. Experiments 103260 and 103266. Tests for combining the two sufficient conditions.

The explicit list STSuffix.exampleRows satisfies STSuffix.valid and STSuffix.noReversal. There are no natural numbers l,r and set E of naturals with l+2 ≤ r and r < 54 for which STSuffix.admissible STSuffix.exampleRows l r E holds or there is a set F of triples satisfying STSuffix.exchange STSuffix.exampleRows l r E F.
-/

set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

namespace STSuffix

abbrev Triple := ℕ × ℕ × ℕ

def valid (R : List Triple) : Prop :=
  (∀ t ∈ R, t.1+1 < t.2.1 ∧ t.2.1+1 < t.2.2 ∧ t.2.2 < 54) ∧
  (R.flatMap (fun t => [t.1,t.2.1,t.2.2])).Nodup ∧
  ∀ i : Fin 54, i.val ∈ R.flatMap (fun t => [t.1,t.2.1,t.2.2])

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

-- Any two ordered contacts at distance one must coincide, and an
-- ordered contact at distance one precludes another at distance two.
def noReversal (R : List Triple) : Prop :=
  ∀ t ∈ R, ∀ u ∈ R, t ≠ u →
    ∀ i ∈ [t.1,t.2.1,t.2.2], i+1 ∈ [u.1,u.2.1,u.2.2] →
      ∀ j ∈ [t.1,t.2.1,t.2.2],
        (j+1 ∈ [u.1,u.2.1,u.2.2] → i = j) ∧ j+2 ∉ [u.1,u.2.1,u.2.2]

def tight (t : Triple) : Prop :=
  t.1+2 = t.2.1 ∨ t.2.1+2 = t.2.2

def zone (t : Triple) (i : ℕ) : Prop :=
  (t.1+2 = t.2.1 ∧ t.1 ≤ i ∧ i ≤ t.2.1) ∨
  (t.2.1+2 = t.2.2 ∧ t.2.1 ≤ i ∧ i ≤ t.2.2)

-- Necessary conditions for a center exchange. A switched triple needs
-- both borders and a third contact inside the interval. Unswitched
-- triples retain zero or two contacts. Every internal position outside
-- the switch blocks needs a contact, since each belongs to just one row.
def exchange (R : List Triple) (l r : ℕ) (E : Set ℕ) (F : Set Triple) : Prop :=
  (∀ i ∈ E, l ≤ i ∧ i ≤ r) ∧
  (∀ t ∈ F, t ∈ R ∧ l ≤ t.1 ∧ t.2.2 ≤ r ∧ tight t) ∧
  (∀ t ∈ R, t ∉ F → pair E t.1 t.2.1 t.2.2) ∧
  ∀ i, l < i → i < r → i ∉ E → ∃ t ∈ F, zone t i

def exampleRows : List Triple :=
  [(13,28,34),(1,7,22),(4,16,31),(10,19,25),
   (3,5,38),(0,2,39),(30,32,40),(27,29,42),(24,26,43),(21,23,44),
   (18,20,46),(15,17,47),(12,14,48),(9,11,50),(6,8,51),(33,35,53),
   (36,41,45),(37,49,52)]

-- The same isolated positions and forced middle positions as in STBlock.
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

private lemma localOK : noReversal exampleRows := by unfold noReversal; decide +kernel

private lemma allBad : ∀ l r : Fin 54, l.val+2 ≤ r.val → bad l r = true := by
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

private lemma noPairs (lr : l+2 ≤ r) (lim : r < 54)
    (h : admissible exampleRows l r E) : False := by
  have hbad := allBad ⟨l,by omega⟩ ⟨r,lim⟩ lr
  simp only [bad,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq,
    List.contains_iff_mem] at hbad
  rcases hbad with ⟨i,hi,hh⟩|⟨t,ht,⟨a,b⟩,c⟩
  · obtain ⟨li,ir,n⟩ := absent h i hi
    rcases hh with (eq|hc)|hc
    · obtain ⟨j,hj,lj,jr⟩ := h.2.1
      exact n ((show j = i by omega) ▸ hj)
    · obtain ⟨_,lt,n'⟩ := absent h (i+1) hc
      exact n' ((h.2.2.1 i li lt).resolve_left n)
    · exact n (present h _ hc)
  · exact (h.2.2.2.1 t ht).2.2.2
      ⟨present h _ a,present h _ b,present h _ c⟩

private lemma switch_bounds : ∀ t ∈ exampleRows, tight t →
    t.1 ≤ 33 ∧ 38 ≤ t.2.2 ∧ t.2.1 ≤ 35 ∧ t.2.1+2 ≠ t.2.2 := by
  unfold tight
  decide +kernel

private lemma noExchange (lr : l+2 ≤ r) (top : r < 54) {F : Set Triple}
    (h : exchange exampleRows l r E F) : False := by
  obtain ⟨lim,flips,unswitched,outside⟩ := h
  by_cases used : F.Nonempty
  · -- A switch puts 36 and 37 inside the interval beyond all switch blocks.
    obtain ⟨t,ht⟩ := used
    obtain ⟨row,lt,tr,sw⟩ := flips t ht
    obtain ⟨lo,hi,_,_⟩ := switch_bounds t row sw
    have left : l ≤ 33 := lt.trans lo
    have right : 38 ≤ r := hi.trans tr
    have must (i : ℕ) (ge : 36 ≤ i) (ir : i < r) : i ∈ E := by
      by_contra miss
      obtain ⟨u,hu,inZone⟩ := outside i (by omega) ir miss
      obtain ⟨ur,_,_,us⟩ := flips u hu
      obtain ⟨_,_,small,ne⟩ := switch_bounds u ur us
      rcases inZone with ⟨_,_,le⟩ | ⟨eq,_,_⟩
      · omega
      exact ne eq
    have nz : ¬ tight (36,41,45) := by unfold tight; decide
    have nw : ¬ tight (37,49,52) := by unfold tight; decide
    have z : pair E 36 41 45 :=
      unswitched (36,41,45) (by decide +kernel) (fun hz => nz (flips _ hz).2.2.2)
    have w : pair E 37 49 52 :=
      unswitched (37,49,52) (by decide +kernel) (fun hw => nw (flips _ hw).2.2.2)
    -- Pairing 37 requires reaching 49. This forces the entire other row.
    have reach : 49 ≤ r := by
      rcases w.1 (must 37 (by omega) (by omega)) with p | p
      · exact (lim _ p).2
      have := (lim _ p).2
      omega
    exact z.2.2.2 ⟨must 36 (by omega) (by omega),
      must 41 (by omega) (by omega), must 45 (by omega) (by omega)⟩
  · -- With no switches, every internal position is selected.
    have all (i : ℕ) (li : l < i) (ir : i < r) : i ∈ E := by
      by_contra miss
      obtain ⟨t,ht,_⟩ := outside i li ir miss
      exact used ⟨t,ht⟩
    apply noPairs (E := E) lr top
    refine ⟨lim, ⟨l+1,all _ (by omega) (by omega),by omega,by omega⟩,
      fun i li ir => Or.inl (all _ li (by omega)),
      fun t ht => unswitched _ ht (fun hf => used ⟨t,hf⟩), ?_⟩
    intro t _ i _ _ hi hj
    have lo := (lim _ hi).1
    have up := (lim _ hj).2
    exact all _ (by omega) (by omega)

end STSuffix

theorem st_suffix_obstruction :
    STSuffix.valid STSuffix.exampleRows ∧ STSuffix.noReversal STSuffix.exampleRows ∧
      ¬ ∃ (l r : ℕ) (E : Set ℕ), l+2 ≤ r ∧ r < 54 ∧
        (STSuffix.admissible STSuffix.exampleRows l r E ∨
          ∃ F : Set STSuffix.Triple, STSuffix.exchange STSuffix.exampleRows l r E F) := by
  refine ⟨STSuffix.rowsOK,STSuffix.localOK,?_⟩
  rintro ⟨l,r,E,lr,top,h | ⟨F,h⟩⟩
  · exact STSuffix.noPairs lr top h
  exact STSuffix.noExchange lr top h
