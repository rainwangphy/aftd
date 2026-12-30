import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.SplitSidesProjectionLossAndSquares
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# two_weakly_compatible_aligned_triangle_loss

Topic: combinatorics   Node: aecfdc34d1ae

Provenance: original. Related work: OP-3554. A special case of equality in the triangle projection method of AFTD. See arXiv:2612.01710 §2 and Appendix A for the split obstruction and projection method. Uses the four-witness argument of AFTD 2026-12-13-op-2807-3. AFTD experiments 79689, 93800, 93820 and 93824 guided the endpoint count.

For n ≥ 8 consider a 2-weakly compatible family S of subsets of Fin n all omitting y=4. A side means a member or its complement. Label 0,1,2,3 as a,b,c,d respectively, and call 5 through n−1 the ordered outsiders, with first outsider x=5. Assume the six triples made of y and two distinct labels among a,b,c,d are sides. For each t among b,c, every initial segment of the outsiders together with a,t is a side both with and without y, and every final segment together with d,t is a side both with and without y. Empty and whole segments are included. Then there are at most 3n−7 members V of S missing x such that V with x added belongs to S.
-/

namespace SplitAlign
open Finset SplitPuncture OP2807.Bridge

variable {n : ℕ} {S : Finset (Finset (Fin n))} {a b c d y x : Fin n}
  {V : Finset (Fin n)}

def pre (n j : ℕ) := (univ : Finset (Fin n)).filter fun i => 5 ≤ i.val ∧ i.val ≤ j
def post (n j : ℕ) := (univ : Finset (Fin n)).filter fun i => j ≤ i.val
def seg (n j : ℕ) := (univ : Finset (Fin n)).filter fun i => 6 ≤ i.val ∧ i.val ≤ j
def atRow (t : Fin n) (j : ℕ) := insert t (seg n j)

structure Frame (S : Finset (Finset (Fin n))) (a b c d y x : Fin n) : Prop where
  hn : 8 ≤ n
  ha : a.val = 0
  hb : b.val = 1
  hc : c.val = 2
  hd : d.val = 3
  hy : y.val = 4
  hx : x.val = 5
  ok : split_sides_two_weakly_compatible S
  root : ∀ V ∈ S, y ∉ V
  tri : ∀ t ∈ ({a,b,c,d} : Finset (Fin n)), ∀ u ∈ ({a,b,c,d} : Finset (Fin n)),
    t ≠ u → Side S {y,t,u}
  left : ∀ t ∈ ({b,c} : Finset (Fin n)), ∀ j, 4 ≤ j → j < n →
    Side S (insert a (insert t (pre n j))) ∧ Side S (insert y (insert a (insert t (pre n j))))
  right : ∀ t ∈ ({b,c} : Finset (Fin n)), ∀ j, 5 ≤ j → j ≤ n →
    Side S (insert d (insert t (post n j))) ∧ Side S (insert y (insert d (insert t (post n j))))

def Layer (a b c d : Fin n) (j : ℕ) : Finset (Finset (Fin n)) :=
  {atRow b j, atRow c j} ∪ (if j = 6 then {atRow a 6} else {seg n j}) ∪
    (if j = n-1 then {atRow d (n-1)} else ∅)

def Low (a b c d y x : Fin n) : Finset (Finset (Fin n)) :=
  {∅, ({x,y} : Finset (Fin n))ᶜ, {a,b}, {a,c}, insert d (atRow b (n-1)), insert d (atRow c (n-1))} ∪
    ((univ \ {x,y}).image fun t => ({t} : Finset (Fin n)))


section LowTag
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false
variable {l j i u t : Fin n}

lemma Frame.gapLeft (f : Frame S a b c d y x) (h : V ∈ face S x)
    (hl : l ∈ V) (hi : i ∈ V) (ix : i = a ∨ 6 ≤ i.val)
    (hj : 6 ≤ j.val) (ij : i.val < j.val) (jl : j.val < l.val)
    (nb : b ∉ V) : j ∈ V := by
  by_contra nj
  have ha := f.ha
  have hb := f.hb
  have hc := f.hc
  have hd := f.hd
  have hx := f.hx
  have hy := f.hy
  have ij' : i = a ∨ 5 ≤ i.val ∧ i.val ≤ max 5 i.val := by omega
  obtain ⟨hv,_,hw⟩ := mem_face.mp h
  have ny := f.root V hv
  have w : Side S (insert x V) := Or.inl hw
  have yb := f.left c (by simp) j.val (by omega) j.isLt
  have bb := f.left b (by simp) (max 5 i.val) (by omega) (by omega)
  have cc := f.left c (by simp) (max 5 i.val) (by omega) (by omega)
  refine four (p := x) (q := i) (a := l) (b := j) (c := b) (d := y)
    f.ok (by omega) w yb.1 bb.1 cc.2
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [ha, hb, hc, hd, hx, hy, mem_insert, mem_singleton, pre, mem_filter, mem_univ,
    hi, hl, ny, nb, nj, Fin.ext_iff] <;> omega

lemma Frame.gapRight (f : Frame S a b c d y x) (h : V ∈ face S x)
    (hl : l ∈ V) (hi : i ∈ V) (ix : i = d ∨ j.val < i.val ∧ i.val < l.val)
    (hj : 6 ≤ j.val) (jl : j.val < l.val) (nb : b ∉ V) : j ∈ V := by
  by_contra nj
  have ha := f.ha
  have hb := f.hb
  have hc := f.hc
  have hd := f.hd
  have hx := f.hx
  have hy := f.hy
  obtain ⟨hv,_,hw⟩ := mem_face.mp h
  have ny := f.root V hv
  have w : Side S (insert x V) := Or.inl hw
  have yb := f.right c (by simp) j.val (by omega) (by omega)
  have bb := f.right b (by simp) (j.val+1) (by omega) (by omega)
  have cc := f.right c (by simp) (j.val+1) (by omega) (by omega)
  refine four (p := l) (q := i) (a := x) (b := j) (c := b) (d := y)
    f.ok (by omega) w yb.1 bb.1 cc.2
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [ha, hb, hc, hd, hx, hy, mem_insert, mem_singleton, post, mem_filter, mem_univ,
    hi, hl, ny, nb, nj, Fin.ext_iff] <;> omega

lemma Frame.gapMid (f : Frame S a b c d y x) (h : V ∈ face S x) (hl : l ∈ V)
    (hj : 6 ≤ j.val) (jl : j.val < l.val)
    (hu : u ∈ ({b,c} : Finset (Fin n))) (ht : t ∈ ({b,c} : Finset (Fin n)))
    (un : u ∉ V) (tv : t ∈ V) : j ∈ V := by
  by_contra nj
  have ha := f.ha
  have hb := f.hb
  have hc := f.hc
  have hd := f.hd
  have hx := f.hx
  have hy := f.hy
  obtain ⟨hv,_,hw⟩ := mem_face.mp h
  have ny := f.root V hv
  have w : Side S (insert x V) := Or.inl hw
  have ut : u ≠ t := (ne_of_mem_of_not_mem tv un).symm
  have yb := f.left u hu 5 (by omega) (by omega)
  have bb := f.right u hu l.val (by omega) (by omega)
  have tt := f.tri u (by simp at hu ⊢; tauto) t (by simp at ht ⊢; tauto) ut
  simp only [mem_insert, mem_singleton] at hu ht
  refine four (p := y) (q := u) (a := t) (b := x) (c := l) (d := j)
    f.ok (by omega) tt yb.2 bb.2 w.flip
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [ha, hb, hc, hd, hx, hy, mem_insert, mem_singleton, mem_compl, pre, post, mem_filter,
    mem_univ, hl, ny, un, tv, nj, Fin.ext_iff] <;> omega

lemma Frame.firstOnly (f : Frame S a b c d y x) (h : V ∈ face S x)
    (hl : l ∈ V) (hi : i ∈ V) (lo : 6 ≤ i.val) (il : i.val < l.val)
    (av : a ∈ V) (nb : b ∉ V) : False := by
  have ha := f.ha
  have hb := f.hb
  have hc := f.hc
  have hd := f.hd
  have hx := f.hx
  have hy := f.hy
  obtain ⟨hv,nx,_⟩ := mem_face.mp h
  have ny := f.root V hv
  have w : Side S V := Or.inl hv
  have yb := f.right b (by simp) 6 (by omega) (by omega)
  have bb := f.right c (by simp) 5 (by omega) (by omega)
  have cc := f.right c (by simp) 6 (by omega) (by omega)
  refine four (p := i) (q := l) (a := a) (b := b) (c := x) (d := y)
    f.ok (by omega) w yb.1 bb.1 cc.2
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | assumption | simp [ha, hb, hc, hd, hx, hy, mem_insert, mem_singleton, post, mem_filter,
    mem_univ, Fin.ext_iff] <;> omega

lemma Frame.lastAll (f : Frame S a b c d y x) (h : V ∈ face S x)
    (hl : l ∈ V) (lo : 6 ≤ l.val) (lj : l.val < j.val)
    (dv : d ∈ V) (nb : b ∉ V) : j ∈ V := by
  by_contra nj
  have ha := f.ha
  have hb := f.hb
  have hc := f.hc
  have hd := f.hd
  have hx := f.hx
  have hy := f.hy
  obtain ⟨hv,_,hw⟩ := mem_face.mp h
  have ny := f.root V hv
  have w : Side S (insert x V) := Or.inl hw
  have yb := f.left b (by simp) l.val (by omega) (by omega)
  have bb := f.left c (by simp) j.val (by omega) (by omega)
  have cc := f.left c (by simp) l.val (by omega) (by omega)
  refine four (p := x) (q := l) (a := d) (b := b) (c := j) (d := y)
    f.ok (by omega) w yb.1 bb.1 cc.2
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [ha, hb, hc, hd, hx, hy, mem_insert, mem_singleton, pre, mem_filter, mem_univ,
    dv, hl, ny, nb, nj, Fin.ext_iff] <;> omega
end LowTag


set_option maxHeartbeats 1200000 in
lemma Frame.smallLayer (f : Frame S a b c d y x) (h : V ∈ face S x)
    (big : 2 ≤ V.card) (ht : (V ∩ {a,b,c,d}).card < 2) :
    ∃ j, 6 ≤ j ∧ j < n ∧ V ∈ Layer a b c d j := by
  classical
  have ha := f.ha
  have hb := f.hb
  have hc := f.hc
  have hd := f.hd
  have hx := f.hx
  have hy := f.hy
  have hn := f.hn
  obtain ⟨hv,nx,_⟩ := mem_face.mp h
  have ny := f.root V hv
  let D := V.filter fun i => 6 ≤ i.val
  let T : Finset (Fin n) := {a,b,c,d}
  have dis : ∀ i ∈ V, i ∈ T ∨ 6 ≤ i.val := by
    intro i hi
    have e := ne_of_mem_of_not_mem hi ny
    have z := ne_of_mem_of_not_mem hi nx
    simp only [T,mem_insert,mem_singleton,Fin.ext_iff]
    omega
  have count : ∀ u ∈ T, u ∈ V → ∀ t ∈ T, t ≠ u → t ∉ V := by
    intro u hu uv t tt tu tv
    exact (not_le.mpr ht) (one_lt_card.mpr
      ⟨t,mem_inter.mpr ⟨tv,tt⟩,u,mem_inter.mpr ⟨uv,hu⟩,tu⟩)
  have ene : D.Nonempty := by
    by_contra emp
    have sub : V ⊆ V ∩ T := by
      intro i hi
      exact mem_inter.mpr ⟨hi,(dis i hi).resolve_right fun e => emp ⟨i,mem_filter.mpr ⟨hi,e⟩⟩⟩
    exact (not_le.mpr ht) (big.trans (card_le_card sub))
  let l := D.max' ene
  obtain ⟨hl,lo⟩ := mem_filter.mp (show l ∈ D from max'_mem D ene)
  have bound : ∀ i ∈ V, 6 ≤ i.val → i.val ≤ l.val :=
    fun i hi e => le_max' D i (mem_filter.mpr ⟨hi,e⟩)
  have core : ∀ u ∈ T, u ∈ V → (∀ j : Fin n, 6 ≤ j.val → j.val < l.val → j ∈ V) →
      V = atRow u l.val := by
    intro u hu uv all
    ext i
    simp only [atRow,mem_insert,seg,mem_filter,mem_univ,true_and]
    constructor
    · intro hi
      rcases dis i hi with e|e
      · exact Or.inl (Classical.byContradiction fun ne => count u hu uv i e ne hi)
      · exact Or.inr ⟨e,bound i hi e⟩
    · rintro (rfl|⟨e,e'⟩)
      · exact uv
      · rcases e'.eq_or_lt with z|lt
        · exact (Fin.ext z).symm ▸ hl
        exact all i e lt
  refine ⟨l.val,lo,l.isLt,?_⟩
  by_cases av : a ∈ V
  · have nb := count a (by simp [T]) av b (by simp [T]) (by omega)
    have full : ∀ j : Fin n, 6 ≤ j.val → j.val < l.val → j ∈ V :=
      fun _ hj jl => f.gapLeft h hl av (Or.inl rfl) hj (by omega) jl nb
    have eq : l.val = 6 := by
      by_contra ne
      let i : Fin n := ⟨6,by omega⟩
      have il : i.val < l.val := by dsimp [i]; omega
      exact f.firstOnly h hl (full i le_rfl il) le_rfl il av nb
    rw [core a (by simp [T]) av full,eq]
    simp [Layer]
  by_cases dv : d ∈ V
  · have nb := count d (by simp [T]) dv b (by simp [T]) (by omega)
    have full : ∀ j : Fin n, 6 ≤ j.val → j.val < l.val → j ∈ V :=
      fun _ hj jl => f.gapRight h hl dv (Or.inl rfl) hj jl nb
    have eq : l.val = n-1 := by
      by_contra ne
      let j : Fin n := ⟨n-1,by omega⟩
      have lj : l.val < j.val := by dsimp [j]; omega
      exact (not_le.mpr lj) (bound j (f.lastAll h hl lo lj dv nb) (by omega))
    rw [core d (by simp [T]) dv full,eq]
    simp [Layer]
  by_cases bv : b ∈ V
  · have nc := count b (by simp [T]) bv c (by simp [T]) (by omega)
    have full : ∀ j : Fin n, 6 ≤ j.val → j.val < l.val → j ∈ V :=
      fun _ hj jl => f.gapMid h hl hj jl (by simp) (by simp) nc bv
    rw [core b (by simp [T]) bv full]
    simp [Layer]
  by_cases cv : c ∈ V
  · have nb := count c (by simp [T]) cv b (by simp [T]) (by omega)
    have full : ∀ j : Fin n, 6 ≤ j.val → j.val < l.val → j ∈ V :=
      fun _ hj jl => f.gapMid h hl hj jl (by simp) (by simp) nb cv
    rw [core c (by simp [T]) cv full]
    simp [Layer]
  have valid : ∀ i ∈ V, 6 ≤ i.val := by
    intro i hi
    rcases dis i hi with e|e
    · simp only [T,mem_insert,mem_singleton] at e
      rcases e with rfl|rfl|rfl|rfl <;> contradiction
    exact e
  obtain ⟨i,hi,ne⟩ : ∃ i ∈ V, i ≠ l := by
    obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp big
    by_cases e : i = l
    · exact ⟨j,hj,e ▸ ij.symm⟩
    exact ⟨i,hi,e⟩
  have hi6 := valid i hi
  have hi' := bound i hi hi6
  have eq : V = seg n l.val := by
    ext j
    simp only [seg,mem_filter,mem_univ,true_and]
    constructor
    · exact fun hj => ⟨valid j hj,bound j hj (valid j hj)⟩
    rintro ⟨hj,jl⟩
    by_cases e : j = l
    · exact e.symm ▸ hl
    rcases lt_trichotomy j.val i.val with lt|eq|gt
    · exact f.gapRight h hl hi (Or.inr ⟨lt,by omega⟩) hj (by omega) bv
    · exact (Fin.ext eq).symm ▸ hi
    exact f.gapLeft h hl hi (Or.inr hi6) hj gt (by omega) bv
  have gt : l.val ≠ 6 := by omega
  rw [eq]
  simp [Layer,gt]


section HighTag
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

/-- Bundle the six tests for each side so the four witnesses can be checked separately. -/
private lemma highFour {A B C D : Finset (Fin n)} (p q i j k l : Fin n)
    (ok : split_sides_two_weakly_compatible S) (ne : p ≠ q)
    (hA : Side S A) (hB : Side S B) (hC : Side S C) (hD : Side S D)
    (wa : p ∈ A ∧ q ∈ A ∧ i ∈ A ∧ j ∉ A ∧ k ∉ A ∧ l ∉ A)
    (wb : p ∈ B ∧ q ∈ B ∧ i ∉ B ∧ j ∈ B ∧ k ∉ B ∧ l ∉ B)
    (wc : p ∈ C ∧ q ∈ C ∧ i ∉ C ∧ j ∉ C ∧ k ∈ C ∧ l ∉ C)
    (wd : p ∈ D ∧ q ∈ D ∧ i ∉ D ∧ j ∉ D ∧ k ∉ D ∧ l ∈ D) : False := by
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆⟩ := wa
  obtain ⟨b₁,b₂,b₃,b₄,b₅,b₆⟩ := wb
  obtain ⟨c₁,c₂,c₃,c₄,c₅,c₆⟩ := wc
  obtain ⟨d₁,d₂,d₃,d₄,d₅,d₆⟩ := wd
  exact four ok ne hA hB hC hD a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃
    a₄ b₄ c₄ d₄ a₅ b₅ c₅ d₅ a₆ b₆ c₆ d₆

private lemma Frame.highExt (f : Frame S a b c d y x) {W : Finset (Fin n)}
    (outside : ∀ i : Fin n, 6 ≤ i.val → (i ∈ V ↔ i ∈ W))
    (ha : a ∈ V ↔ a ∈ W) (hb : b ∈ V ↔ b ∈ W) (hc : c ∈ V ↔ c ∈ W)
    (hd : d ∈ V ↔ d ∈ W) (hy : y ∈ V ↔ y ∈ W) (hx : x ∈ V ↔ x ∈ W) :
    V = W := by
  apply Finset.ext
  intro i
  have cut : i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = y ∨ i = x ∨ 6 ≤ i.val := by
    simp only [Fin.ext_iff, f.ha, f.hb, f.hc, f.hd, f.hy, f.hx]
    omega
  rcases cut with h|h|h|h|h|h|h
  · rwa [h]
  · rwa [h]
  · rwa [h]
  · rwa [h]
  · rwa [h]
  · rwa [h]
  · exact outside i h

/-- Four tags force all labels except the two omitted by the base. -/
private lemma Frame.highAll (f : Frame S a b c d y x) (h : V ∈ face S x)
    (av : a ∈ V) (bv : b ∈ V) (cv : c ∈ V) (dv : d ∈ V) :
    V = ({x,y} : Finset (Fin n))ᶜ := by
  obtain ⟨hv,nx,_⟩ := mem_face.mp h
  have ny := f.root V hv
  have u : Side S V := Or.inl hv
  have full : ∀ i : Fin n, 6 ≤ i.val → i ∈ V := by
    intro i hi
    by_contra ni
    refine highFour x i y a b c f.ok (by simp [Fin.ext_iff,f.hx] <;> omega) u.flip
      (f.tri b (by simp) c (by simp) (by simp [Fin.ext_iff,f.hb,f.hc])).flip
      (f.tri a (by simp) c (by simp) (by simp [Fin.ext_iff,f.ha,f.hc])).flip
      (f.tri a (by simp) b (by simp) (by simp [Fin.ext_iff,f.ha,f.hb])).flip ?_ ?_ ?_ ?_
    all_goals simp [Fin.ext_iff,f.ha,f.hb,f.hc,f.hy,f.hx,nx,ny,ni,av,bv,cv] <;> omega
  apply f.highExt
  · intro i hi
    simp [full i hi,Fin.ext_iff,f.hx,f.hy] <;> omega
  all_goals simp [Fin.ext_iff,f.ha,f.hb,f.hc,f.hd,f.hy,f.hx,av,bv,cv,dv,ny,nx]

/-- In a three-tag base the missing outsider x and the missing tag give a conflict. -/
private lemma Frame.highThree (f : Frame S a b c d y x) (h : V ∈ face S x)
    (t p q r : Fin n) (nt : t ∉ V) (pv : p ∈ V) (qv : q ∈ V) (rv : r ∈ V)
    (ht : t ∈ ({a,b,c,d} : Finset (Fin n))) (hp : p ∈ ({a,b,c,d} : Finset (Fin n)))
    (hq : q ∈ ({a,b,c,d} : Finset (Fin n))) (hr : r ∈ ({a,b,c,d} : Finset (Fin n)))
    (dis : y ≠ t ∧ x ≠ t ∧ x ≠ y ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r) : False := by
  obtain ⟨hv,nx,_⟩ := mem_face.mp h
  have ny := f.root V hv
  have u : Side S V := Or.inl hv
  refine highFour y t p q r x f.ok dis.1
    (f.tri t ht p hp (ne_of_mem_of_not_mem pv nt).symm)
    (f.tri t ht q hq (ne_of_mem_of_not_mem qv nt).symm)
    (f.tri t ht r hr (ne_of_mem_of_not_mem rv nt).symm) u.flip ?_ ?_ ?_ ?_
  all_goals simp only [mem_insert,mem_singleton,mem_compl] <;> grind only

/-- An initial segment omitting x is empty. -/
private lemma Frame.highLeft (f : Frame S a b c d y x) (h : V ∈ face S x)
    {t u : Fin n} (order : (t = b ∧ u = c) ∨ (t = c ∧ u = b))
    (av : a ∈ V) (tv : t ∈ V) (nu : u ∉ V) (nd : d ∉ V) :
    V = {a,t} := by
  obtain ⟨hv,nx,_⟩ := mem_face.mp h
  have ny := f.root V hv
  have w : Side S V := Or.inl hv
  have ht : t ∈ ({a,b,c,d} : Finset (Fin n)) := by
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  have hu : u ∈ ({b,c} : Finset (Fin n)) := by
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  have val : 1 ≤ t.val ∧ t.val ≤ 2 ∧ 1 ≤ u.val ∧ u.val ≤ 2 ∧ t.val ≠ u.val := by
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [f.hb,f.hc]
  have empty : ∀ i : Fin n, 6 ≤ i.val → i ∉ V := by
    intro i hi iv
    have va := f.ha
    have vd := f.hd
    have vy := f.hy
    have vx := f.hx
    refine highFour y d a t x i f.ok (by simp [Fin.ext_iff,f.hy,f.hd])
      (f.tri a (by simp) d (by simp) (ne_of_mem_of_not_mem av nd))
      (f.tri t ht d (by simp) (ne_of_mem_of_not_mem tv nd)) w.flip
      (f.right u hu i.val (by omega) i.isLt.le).2 ?_ ?_ ?_ ?_
    all_goals simp [post,Fin.ext_iff,f.ha,f.hd,f.hy,f.hx,av,tv,nd,nx,ny,iv] <;> omega
  apply f.highExt
  · intro i hi
    simp [empty i hi,Fin.ext_iff,f.ha] <;> omega
  all_goals
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [Fin.ext_iff,f.ha,f.hb,f.hc,f.hd,f.hy,f.hx,av,tv,nu,nd,ny,nx]

/-- A final segment containing x is the whole outsider set. -/
private lemma Frame.highRight (f : Frame S a b c d y x) (h : V ∈ face S x)
    {t u : Fin n} (order : (t = b ∧ u = c) ∨ (t = c ∧ u = b))
    (na : a ∉ V) (tv : t ∈ V) (nu : u ∉ V) (dv : d ∈ V) :
    V = insert d (atRow t (n-1)) := by
  obtain ⟨hv,nx,hw⟩ := mem_face.mp h
  have ny := f.root V hv
  have w : Side S (insert x V) := Or.inl hw
  have ht : t ∈ ({a,b,c,d} : Finset (Fin n)) := by
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  have hu : u ∈ ({b,c} : Finset (Fin n)) := by
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  have val : 1 ≤ t.val ∧ t.val ≤ 2 ∧ 1 ≤ u.val ∧ u.val ≤ 2 ∧ t.val ≠ u.val := by
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [f.hb,f.hc]
  have hn := f.hn
  have full : ∀ i : Fin n, 6 ≤ i.val → i ∈ V := by
    intro i hi
    by_contra ni
    refine highFour y a d t i x f.ok (by simp [Fin.ext_iff,f.hy,f.ha])
      (f.tri d (by simp) a (by simp) (ne_of_mem_of_not_mem dv na))
      (f.tri t ht a (by simp) (ne_of_mem_of_not_mem tv na)) w.flip
      (f.left u hu 5 (by omega) (by omega)).2 ?_ ?_ ?_ ?_
    all_goals simp [pre,Fin.ext_iff,f.ha,f.hd,f.hy,f.hx,dv,tv,na,nx,ny,ni] <;> omega
  apply f.highExt
  · intro i hi
    have ilt := i.isLt
    simp [full i hi,atRow,seg,Fin.ext_iff,f.hd] <;> omega
  all_goals
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [atRow,seg,Fin.ext_iff,f.ha,f.hb,f.hc,f.hd,f.hy,f.hx,na,tv,nu,dv,ny,nx]

/-- For the two remaining tag pairs, contrast the next outsider with x. -/
private lemma Frame.highAD (f : Frame S a b c d y x) (h : V ∈ face S x)
    (av : a ∈ V) (nc : c ∉ V) (dv : d ∈ V) : False := by
  obtain ⟨hv,nx,hw⟩ := mem_face.mp h
  have ny := f.root V hv
  have hn := f.hn
  let i : Fin n := ⟨6,by omega⟩
  have hi : i.val = 6 := rfl
  by_cases iv : i ∈ V
  · have w : Side S V := Or.inl hv
    refine highFour d i a c y x f.ok (by simp [Fin.ext_iff,f.hd,hi]) w
      (f.right c (by simp) 6 (by omega) (by omega)).1
      (f.right b (by simp) 6 (by omega) (by omega)).2
      (f.tri a (by simp) c (by simp) (by simp [Fin.ext_iff,f.ha,f.hc])).flip ?_ ?_ ?_ ?_
    all_goals simp [post,Fin.ext_iff,f.ha,f.hb,f.hc,f.hd,f.hy,f.hx,hi,av,nc,dv,ny,nx,iv]
  · have w : Side S (insert x V) := Or.inl hw
    refine highFour a x d c y i f.ok (by simp [Fin.ext_iff,f.ha,f.hx]) w
      (f.left c (by simp) 5 (by omega) (by omega)).1
      (f.left b (by simp) 5 (by omega) (by omega)).2
      (f.tri c (by simp) d (by simp) (by simp [Fin.ext_iff,f.hc,f.hd])).flip ?_ ?_ ?_ ?_
    all_goals simp [pre,Fin.ext_iff,f.ha,f.hb,f.hc,f.hd,f.hy,f.hx,hi,av,nc,dv,ny,nx,iv]

private lemma Frame.highBC (f : Frame S a b c d y x) (h : V ∈ face S x)
    (na : a ∉ V) (bv : b ∈ V) (cv : c ∈ V) (nd : d ∉ V) : False := by
  obtain ⟨hv,nx,hw⟩ := mem_face.mp h
  have ny := f.root V hv
  have hn := f.hn
  let i : Fin n := ⟨6,by omega⟩
  have hi : i.val = 6 := rfl
  have ad := (f.tri b (by simp) c (by simp) (by simp [Fin.ext_iff,f.hb,f.hc])).flip
  by_cases iv : i ∈ V
  · have w : Side S V := Or.inl hv
    refine highFour a x b c i y f.ok (by simp [Fin.ext_iff,f.ha,f.hx])
      (f.left b (by simp) 5 (by omega) (by omega)).1
      (f.left c (by simp) 5 (by omega) (by omega)).1 ad w.flip ?_ ?_ ?_ ?_
    all_goals simp [pre,Fin.ext_iff,f.ha,f.hb,f.hc,f.hy,f.hx,hi,na,bv,cv,ny,nx,iv]
  · have w : Side S (insert x V) := Or.inl hw
    refine highFour d i b c x y f.ok (by simp [Fin.ext_iff,f.hd,hi])
      (f.right b (by simp) 6 (by omega) (by omega)).1
      (f.right c (by simp) 6 (by omega) (by omega)).1 ad w.flip ?_ ?_ ?_ ?_
    all_goals simp [post,Fin.ext_iff,f.hb,f.hc,f.hd,f.hy,f.hx,hi,nd,bv,cv,ny,nx,iv]

private lemma highCases (ht : 2 ≤ (V ∩ {a,b,c,d}).card) :
    (a ∈ V ∧ b ∈ V ∧ c ∈ V ∧ d ∈ V) ∨
    (a ∉ V ∧ b ∈ V ∧ c ∈ V ∧ d ∈ V) ∨
    (a ∈ V ∧ b ∉ V ∧ c ∈ V ∧ d ∈ V) ∨
    (a ∈ V ∧ b ∈ V ∧ c ∉ V ∧ d ∈ V) ∨
    (a ∈ V ∧ b ∈ V ∧ c ∈ V ∧ d ∉ V) ∨
    (a ∈ V ∧ b ∈ V ∧ c ∉ V ∧ d ∉ V) ∨
    (a ∈ V ∧ b ∉ V ∧ c ∈ V ∧ d ∉ V) ∨
    (a ∉ V ∧ b ∈ V ∧ c ∉ V ∧ d ∈ V) ∨
    (a ∉ V ∧ b ∉ V ∧ c ∈ V ∧ d ∈ V) ∨
    (a ∈ V ∧ b ∉ V ∧ c ∉ V ∧ d ∈ V) ∨
    (a ∉ V ∧ b ∈ V ∧ c ∈ V ∧ d ∉ V) := by
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp ht
  simp only [mem_inter,mem_insert,mem_singleton] at hi hj
  grind (splits := 32)

lemma Frame.high (f : Frame S a b c d y x) (h : V ∈ face S x)
    (ht : 2 ≤ (V ∩ {a,b,c,d}).card) : V ∈ Low a b c d y x := by
  rw [Low,mem_union]
  left
  rcases highCases ht with
    ⟨ha,hb,hc,hd⟩|⟨ha,hb,hc,hd⟩|⟨ha,hb,hc,hd⟩|⟨ha,hb,hc,hd⟩|⟨ha,hb,hc,hd⟩|
    ⟨ha,hb,hc,hd⟩|⟨ha,hb,hc,hd⟩|⟨ha,hb,hc,hd⟩|⟨ha,hb,hc,hd⟩|⟨ha,hb,hc,hd⟩|⟨ha,hb,hc,hd⟩
  · rw [f.highAll h ha hb hc hd]
    simp
  · exfalso
    apply f.highThree h a b c d ha hb hc hd <;> simp [Fin.ext_iff,f.ha,f.hb,f.hc,f.hd,f.hy,f.hx]
  · exfalso
    apply f.highThree h b a c d hb ha hc hd <;> simp [Fin.ext_iff,f.ha,f.hb,f.hc,f.hd,f.hy,f.hx]
  · exfalso
    apply f.highThree h c a b d hc ha hb hd <;> simp [Fin.ext_iff,f.ha,f.hb,f.hc,f.hd,f.hy,f.hx]
  · exfalso
    apply f.highThree h d a b c hd ha hb hc <;> simp [Fin.ext_iff,f.ha,f.hb,f.hc,f.hd,f.hy,f.hx]
  · rw [f.highLeft h (t := b) (u := c) (.inl ⟨rfl,rfl⟩) ha hb hc hd]
    simp
  · rw [f.highLeft h (t := c) (u := b) (.inr ⟨rfl,rfl⟩) ha hc hb hd]
    simp
  · rw [f.highRight h (t := b) (u := c) (.inl ⟨rfl,rfl⟩) ha hb hc hd]
    simp
  · rw [f.highRight h (t := c) (u := b) (.inr ⟨rfl,rfl⟩) ha hc hb hd]
    simp
  · exact (f.highAD h ha hc hd).elim
  · exact (f.highBC h ha hb hc hd).elim

end HighTag

section AlignedLayers
set_option maxHeartbeats 1000000

/-- The third base in a layer is tagged only at its first index. -/
def layerThird (a : Fin n) (j : ℕ) := if j = 6 then atRow a 6 else seg n j

lemma layer_cases {j : ℕ} (m : V ∈ Layer a b c d j) :
    V = atRow b j ∨ V = atRow c j ∨ V = layerThird a j ∨
      j = n - 1 ∧ V = atRow d j := by
  unfold Layer at m
  unfold layerThird
  split_ifs at m ⊢ <;>
    simp only [mem_union,mem_insert,mem_singleton,notMem_empty] at m <;> grind

lemma layer_base (h : V ∈ face S x) : Side S V :=
  Or.inl (mem_face.mp h).1

lemma layer_raised (h : V ∈ face S x) : Side S (insert x V) :=
  Or.inl (mem_face.mp h).2.2

/-- Three bases together exclude any further base covering their segment,
avoiding the first three tags and going past its end or containing d. -/
lemma Frame.layer_block (f : Frame S a b c d y x) {j k : ℕ} (hj : 6 ≤ j)
    (hb : atRow b j ∈ face S x) (hc : atRow c j ∈ face S x)
    (he : layerThird a j ∈ face S x) (hw : V ∈ face S x)
    (sw : seg n j ⊆ V) (ws : V ⊆ atRow d k)
    {t : Fin n} (wt : t ∈ V) (ht : t.val = 3 ∨ j < t.val) : False := by
  have hn := f.hn
  have avoid (i : Fin n) (hi : i.val ≤ 2) : i ∉ V := by
    intro h
    have m := ws h
    simp only [atRow,mem_insert,Fin.ext_iff,f.hd,seg,mem_filter,mem_univ,true_and] at m
    omega
  have wa := avoid a (by simp [f.ha])
  have wb := avoid b (by simp [f.hb])
  have wc := avoid c (by simp [f.hc])
  have wx := (mem_face.mp hw).2.1
  let u : Fin n := ⟨6,by omega⟩
  have u6 : u.val = 6 := rfl
  have wu : u ∈ V := sw (by simp [seg,u6,hj])
  by_cases first : j = 6
  · rw [layerThird,if_pos first] at he
    apply four (a := a) (b := b) (c := c) (d := t) f.ok
      (show x ≠ u by simp [Fin.ext_iff,f.hx,u6])
      (layer_raised he) (layer_raised hb) (layer_raised hc) (layer_raised hw)
    all_goals
      simp [atRow,seg,Fin.ext_iff,f.ha,f.hb,f.hc,f.hx,u6,wu,wa,wb,wc,wt] <;> omega
  · rw [layerThird,if_neg first] at he
    let v : Fin n := ⟨7,by omega⟩
    have v7 : v.val = 7 := rfl
    have wv : v ∈ V := sw (by simp [seg,v7,show 7 ≤ j by omega])
    apply four (a := b) (b := c) (c := x) (d := t) f.ok
      (show u ≠ v by simp [Fin.ext_iff,u6,v7])
      (layer_base hb) (layer_base hc) (layer_raised he) (layer_base hw)
    all_goals
      simp [atRow,seg,Fin.ext_iff,f.hb,f.hc,f.hx,u6,v7,wu,wv,wb,wc,wx,wt] <;> omega

lemma layer_pair_bound {α : Type} [DecidableEq α] (p q : α) :
    ({p,q} : Finset α).card ≤ 2 :=
  (card_insert_le p {q}).trans (by simp)

lemma layer_triple_bound {α : Type} [DecidableEq α] (p q r : α) :
    ({p,q,r} : Finset α).card ≤ 3 :=
  (card_insert_le p {q,r}).trans (Nat.succ_le_succ (layer_pair_bound q r))

/-- Even at the last index, all four bases cannot occur together. -/
lemma Frame.layer_three (f : Frame S a b c d y x) {j : ℕ} (hj : 6 ≤ j) :
    (face S x ∩ Layer a b c d j).card ≤ 3 := by
  by_contra! large
  let L : Finset (Finset (Fin n)) :=
    {atRow b j,atRow c j,layerThird a j,atRow d j}
  have sub : face S x ∩ Layer a b c d j ⊆ L := by
    intro U hU
    have h := layer_cases (mem_inter.mp hU).2
    simp only [L,mem_insert,mem_singleton]
    tauto
  have small : L.card ≤ 4 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ (layer_triple_bound _ _ _))
  have eq := eq_of_subset_of_card_le sub (small.trans large)
  have put : L ⊆ face S x := by rw [← eq]; exact inter_subset_left
  exact f.layer_block hj (put (by simp [L])) (put (by simp [L])) (put (by simp [L]))
    (show atRow d j ∈ face S x from put (by simp [L])) (subset_insert _ _)
    (show atRow d j ⊆ atRow d j from Subset.rfl)
    (mem_insert_self d (seg n j)) (Or.inl f.hd)

/-- Two different layers cannot both contribute more than two bases. -/
lemma Frame.layer_unique (f : Frame S a b c d y x) {j k : ℕ}
    (hj : 6 ≤ j) (lt : j < k) (kn : k < n)
    (lo : 2 < (face S x ∩ Layer a b c d j).card)
    (hi : 2 < (face S x ∩ Layer a b c d k).card) : False := by
  let L : Finset (Finset (Fin n)) := {atRow b j,atRow c j,layerThird a j}
  have sub : face S x ∩ Layer a b c d j ⊆ L := by
    intro U hU
    have h := layer_cases (mem_inter.mp hU).2
    have ne : j ≠ n - 1 := by omega
    simpa only [L,mem_insert,mem_singleton,ne,false_and,or_false] using h
  have small : L.card ≤ 3 := layer_triple_bound _ _ _
  have eq := eq_of_subset_of_card_le sub (small.trans lo)
  have put : L ⊆ face S x := by rw [← eq]; exact inter_subset_left
  obtain ⟨W,w,nw⟩ := exists_mem_notMem_of_card_lt_card
    ((layer_pair_bound (atRow b k) (atRow c k)).trans_lt hi)
  obtain ⟨hw,mw⟩ := mem_inter.mp w
  have opts : W = seg n k ∨ W = atRow d k := by
    have h := layer_cases mw
    rw [layerThird,if_neg (show k ≠ 6 by omega)] at h
    simp only [mem_insert,mem_singleton] at nw
    tauto
  have incl : seg n k ⊆ W ∧ W ⊆ atRow d k := by
    rcases opts with e|e
    · rw [e]
      exact ⟨Subset.rfl,subset_insert _ _⟩
    · rw [e]
      exact ⟨subset_insert _ _,Subset.rfl⟩
  have inc : seg n j ⊆ seg n k := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1,
      (mem_filter.mp hi).2.2.trans lt.le⟩
  let t : Fin n := ⟨k,kn⟩
  have ht : t ∈ seg n k := by simp [seg,t,show 6 ≤ k by omega]
  exact f.layer_block hj (put (by simp [L])) (put (by simp [L])) (put (by simp [L]))
    hw (inc.trans incl.1) incl.2 (incl.1 ht) (Or.inr lt)

lemma Frame.layers (f : Frame S a b c d y x) : ∃ J : ℕ, ∀ j, 6 ≤ j → j < n →
    (face S x ∩ Layer a b c d j).card ≤ 2 + if j = J then 1 else 0 := by
  by_cases h : ∃ J, 6 ≤ J ∧ J < n ∧ 2 < (face S x ∩ Layer a b c d J).card
  · obtain ⟨J,hJ,jn,big⟩ := h
    refine ⟨J,?_⟩
    intro j hj hn
    by_cases e : j = J
    · rw [if_pos e]
      exact f.layer_three hj
    rw [if_neg e,Nat.add_zero]
    by_contra! many
    rcases lt_or_gt_of_ne e with lt|gt
    · exact f.layer_unique hj lt jn many big
    · exact f.layer_unique hJ gt hn big many
  refine ⟨6,?_⟩
  intro j hj hn
  have small : (face S x ∩ Layer a b c d j).card ≤ 2 :=
    le_of_not_gt (fun big => h ⟨j,hj,hn,big⟩)
  exact small.trans (Nat.le_add_right _ _)

end AlignedLayers

lemma Frame.trivialBase (f : Frame S a b c d y x) (h : V ∈ face S x)
    (sm : V.card < 2) : V ∈ Low a b c d y x := by
  rcases Nat.eq_zero_or_pos V.card with e|e
  · rw [card_eq_zero.mp e]
    simp [Low]
  obtain ⟨u,rfl⟩ := card_eq_one.mp (show V.card = 1 by omega)
  obtain ⟨hv,nx,_⟩ := mem_face.mp h
  have ny := f.root _ hv
  apply mem_union_right
  refine mem_image.mpr ⟨u,?_,rfl⟩
  simp only [mem_singleton] at nx ny
  simp only [mem_sdiff,mem_univ,mem_insert,mem_singleton,true_and,not_or]
  exact ⟨Ne.symm nx,Ne.symm ny⟩

lemma Frame.lowSize (f : Frame S a b c d y x) : (Low a b c d y x).card ≤ n + 4 := by
  have ne : x ≠ y := by have := f.hx; have := f.hy; omega
  have sub : ({x,y} : Finset (Fin n)) ⊆ univ := subset_univ _
  have sz : (univ \ {x,y}).card = n-2 := by
    rw [card_sdiff_of_subset sub]
    simp [ne]
  have six (u v w t r s : Finset (Fin n)) :
      ({u,v,w,t,r,s} : Finset (Finset (Fin n))).card ≤ 6 := by
    have h1 := card_insert_le u ({v,w,t,r,s} : Finset (Finset (Fin n)))
    have h2 := card_insert_le v ({w,t,r,s} : Finset (Finset (Fin n)))
    have h3 := card_insert_le w ({t,r,s} : Finset (Finset (Fin n)))
    have h4 := card_insert_le t ({r,s} : Finset (Finset (Fin n)))
    have h5 := card_insert_le r ({s} : Finset (Finset (Fin n)))
    rw [card_singleton] at h5
    omega
  unfold Low
  refine (card_union_le _ _).trans ((Nat.add_le_add (six _ _ _ _ _ _) card_image_le).trans ?_)
  have := f.hn
  omega

lemma Frame.bound (f : Frame S a b c d y x) : (face S x).card ≤ 3*n-7 := by
  let I := Ico 6 n
  let R := fun j => face S x ∩ Layer a b c d j
  have sub : face S x ⊆ Low a b c d y x ∪ I.biUnion R := by
    intro V h
    rcases lt_or_ge V.card 2 with e|e
    · exact mem_union_left _ (f.trivialBase h e)
    rcases lt_or_ge (V ∩ {a,b,c,d}).card 2 with ht|ht
    · obtain ⟨j,hj,jn,hv⟩ := f.smallLayer h e ht
      exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_Ico.mpr ⟨hj,jn⟩,mem_inter.mpr ⟨h,hv⟩⟩)
    exact mem_union_left _ (f.high h ht)
  obtain ⟨J,limit⟩ := f.layers
  have us : (I.biUnion R).card ≤ ∑ j ∈ I, (2 + if j = J then 1 else 0 : ℕ) := by
    refine card_biUnion_le.trans (sum_le_sum ?_)
    intro j hj
    exact limit j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2
  rw [sum_add_distrib,sum_const,sum_ite_eq',smul_eq_mul] at us
  have count : I.card = n-6 := Nat.card_Ico _ _
  have left := f.lowSize
  have link := (card_le_card sub).trans (card_union_le _ _)
  have hn := f.hn
  split_ifs at us <;> omega
end SplitAlign

theorem two_weakly_compatible_aligned_triangle_loss {n : ℕ} (hn : 8 ≤ n)
    (S : Finset (Finset (Fin n))) (a b c d y x : Fin n)
    (ha : a.val = 0) (hb : b.val = 1) (hc : c.val = 2) (hd : d.val = 3)
    (hy : y.val = 4) (hx : x.val = 5)
    (ok : split_sides_two_weakly_compatible S) (root : ∀ V ∈ S, y ∉ V)
    (tri : ∀ t ∈ ({a,b,c,d} : Finset (Fin n)), ∀ u ∈ ({a,b,c,d} : Finset (Fin n)),
      t ≠ u → OP2807.Bridge.Side S {y,t,u})
    (left : ∀ t ∈ ({b,c} : Finset (Fin n)), ∀ j, 4 ≤ j → j < n →
      let U := insert a (insert t ((Finset.univ : Finset (Fin n)).filter
        fun i => 5 ≤ i.val ∧ i.val ≤ j))
      OP2807.Bridge.Side S U ∧ OP2807.Bridge.Side S (insert y U))
    (right : ∀ t ∈ ({b,c} : Finset (Fin n)), ∀ j, 5 ≤ j → j ≤ n →
      let U := insert d (insert t ((Finset.univ : Finset (Fin n)).filter fun i => j ≤ i.val))
      OP2807.Bridge.Side S U ∧ OP2807.Bridge.Side S (insert y U)) :
    (S.filter fun V => x ∉ V ∧ insert x V ∈ S).card ≤ 3*n-7 := by
  exact SplitAlign.Frame.bound
    (show SplitAlign.Frame S a b c d y x from
      ⟨hn,ha,hb,hc,hd,hy,hx,ok,root,tri,left,right⟩)
