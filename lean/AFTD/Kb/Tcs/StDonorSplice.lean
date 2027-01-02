import AFTD.Prelude
import AFTD.Kb.Tcs.StOrderedCutGain

/-!
# st_donor_splice

Topic: graphs   Node: b0f362727207

Provenance: helper lemma. IN-4065, OP-3769, Conjecture 4 of arXiv:2612.21926. Reduction for st_crowded_triples in state/campaigns/revised_st_conjecture/ordered-cuts-4065.md. The fixed-end construction reuses the method in state/techniques/2026-12-29-op-4398-5.md.

Let D,f be a Good selection on positions zero through N. Assume x+1 < y < N and no position from x through y+1 inclusive is incident to a cut. Let a,b,c be distinct labels, and let g relabel positions, avoiding c on cut ends. On cut ends equality under f is precisely equality under g after identifying a and b. Then there exists a Good selection whose cuts are old cuts labelled by g, a possible new cut at x carrying c then a, and a possible new cut at y carrying b then c.
-/

open STJoin

namespace STSplice

variable {N : ℕ} {α β : Type} {D : ℕ → ℕ → Prop} {f : ℕ → β} {g : ℕ → α}
  {x y : ℕ} {a b c : α}

def Span (x y u : ℕ) : Prop := u = x ∨ u = x+1 ∨ u = y ∨ u = y+1

def label (x y : ℕ) (a b c : α) (g : ℕ → α) (u : ℕ) :=
  if u = x ∨ u = y+1 then c else if u = x+1 then a else if u = y then b else g u

theorem split_twice (ok : Good N D f) (gap : x+1 < y)
    (free : ∀ u, Hit D u → u < x ∨ y+1 < u)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (fresh : ∀ u, Hit D u → g u ≠ c)
    (eqv : ∀ u v, Hit D u → Hit D v →
      (f u = f v ↔ g u = g v ∨ (g u = a ∧ g v = b) ∨ (g u = b ∧ g v = a)))
    (both : ∃ i j, Hit D i ∧ Hit D j ∧ g i = a ∧ g j = b)
    (u : ℕ) (hu : Hit D u ∨ Span x y u) :
    {w | (Hit D w ∨ Span x y w) ∧ label x y a b c g w = label x y a b c g u}.ncard = 2 := by
  obtain ⟨i, j, hi, hj, gi, gj⟩ := both
  have ij : i ≠ j := fun e => ab (gi.symm.trans ((congrArg g e).trans gj))
  have pair : {w | Hit D w ∧ f w = f i} = {i, j} := by
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ ?_
    · intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · exact ⟨hi, rfl⟩
      · rw [Set.mem_singleton_iff] at hw
        subst w
        exact ⟨hj, (eqv j i hj hi).mpr (.inr (.inr ⟨gj, gi⟩))⟩
    · rw [ok.twice i hi, Set.ncard_pair ij]
    · exact Set.finite_of_ncard_ne_zero (by rw [ok.twice i hi]; decide)
  have inPair (w : ℕ) (hw : Hit D w) (h : g w = a ∨ g w = b) : w = i ∨ w = j := by
    have fw : f w = f i := by
      apply (eqv w i hw hi).mpr
      rcases h with h | h
      · exact .inl (h.trans gi.symm)
      · exact .inr (.inr ⟨h, gi⟩)
    have hm : w ∈ {z | Hit D z ∧ f z = f i} := ⟨hw, fw⟩
    rw [pair] at hm
    simpa using hm
  have olda (w : ℕ) : (Hit D w ∧ g w = a) ↔ w = i := by
    constructor
    · rintro ⟨hw, h⟩
      exact (inPair w hw (.inl h)).resolve_right fun e =>
        ab (h.symm.trans ((congrArg g e).trans gj))
    · intro he
      subst w
      exact ⟨hi, gi⟩
  have oldb (w : ℕ) : (Hit D w ∧ g w = b) ↔ w = j := by
    constructor
    · rintro ⟨hw, h⟩
      exact (inPair w hw (.inr h)).resolve_left fun e =>
        ab (gi.symm.trans ((congrArg g e.symm).trans h))
    · intro he
      subst w
      exact ⟨hj, gj⟩
  let T (z : α) := {w | (Hit D w ∨ Span x y w) ∧ label x y a b c g w = z}
  have parts (z : α) (w : ℕ) : w ∈ T z ↔ (Hit D w ∧ g w = z) ∨
      ((w = x ∨ w = y+1) ∧ c = z) ∨ (w = x+1 ∧ a = z) ∨ (w = y ∧ b = z) := by
    have old (hw : Hit D w) : label x y a b c g w = g w := by
      have := free w hw
      unfold label
      split_ifs <;> first | rfl | omega
    constructor
    · rintro ⟨hw | hw, h⟩
      · exact .inl ⟨hw, (old hw).symm.trans h⟩
      · unfold Span at hw
        unfold label at h
        split_ifs at h with h₁ h₂ h₃
        · exact .inr (.inl ⟨h₁, h⟩)
        · exact .inr (.inr (.inl ⟨h₂, h⟩))
        · exact .inr (.inr (.inr ⟨h₃, h⟩))
        · omega
    · rintro (⟨hw, h⟩ | ⟨hw, h⟩ | ⟨hw, h⟩ | ⟨hw, h⟩)
      · exact ⟨.inl hw, (old hw).trans h⟩
      · exact ⟨.inr (by unfold Span; omega), by rw [label, if_pos hw, h]⟩
      · refine ⟨.inr (.inr (.inl hw)), ?_⟩
        rw [label, if_neg (by omega), if_pos hw, h]
      · refine ⟨.inr (.inr (.inr (.inl hw))), ?_⟩
        rw [label, if_neg (by omega), if_neg (by omega), if_pos hw, h]
  let q := label x y a b c g u
  change (T q).ncard = 2
  by_cases ha : q = a
  · have ta : T a = {i, x+1} := by
      ext w
      rw [parts, olda]
      simp [ac.symm, ab.symm]
    rw [ha, ta]
    exact Set.ncard_pair (by have := free i hi; omega)
  by_cases hb : q = b
  · have tb : T b = {j, y} := by
      ext w
      rw [parts, oldb]
      simp [bc.symm, ab]
    rw [hb, tb]
    exact Set.ncard_pair (by have := free j hj; omega)
  by_cases hc : q = c
  · have tc : T c = {x, y+1} := by
      ext w
      have no : ¬ (Hit D w ∧ g w = c) := fun h => fresh w h.1 h.2
      rw [parts]
      simp [no, ac, bc]
    rw [hc, tc]
    exact Set.ncard_pair (by omega)
  have rest (w : ℕ) : w ∈ T q ↔ Hit D w ∧ g w = q := by
    rw [parts]
    simp [Ne.symm ha, Ne.symm hb, Ne.symm hc]
  obtain ⟨hu', gu⟩ := (rest u).mp ⟨hu, rfl⟩
  have tu : T q = {w | Hit D w ∧ f w = f u} := by
    ext w
    rw [rest, Set.mem_ofPred_eq]
    refine and_congr_right fun hw => ?_
    rw [eqv w u hw hu', gu]
    simp [ha, hb]
  rw [tu, ok.twice u hu']

end STSplice

namespace STSplice


variable {N : ℕ} {α β : Type} {D : ℕ → ℕ → Prop} {f : ℕ → β}
  {g : ℕ → α} {x y : ℕ} {a b c : α}


def addCuts (D : ℕ → ℕ → Prop) (x y u v : ℕ) : Prop :=
  D u v ∨ ((u = x ∨ u = y) ∧ v = u+1) ∨ ((v = x ∨ v = y) ∧ u = v+1)

lemma hit_iff (u : ℕ) :
    Hit (addCuts D x y) u ↔ Hit D u ∨ Span x y u := by
  unfold Hit addCuts Span
  constructor
  · rintro ⟨v, hv | hv | hv⟩
    · exact Or.inl ⟨v,hv⟩
    · right; omega
    · right; omega
  · rintro (⟨v,hv⟩ | h)
    · exact ⟨v,Or.inl hv⟩
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨u+1,Or.inr (by omega)⟩
    · exact ⟨x,Or.inr (by omega)⟩
    · exact ⟨u+1,Or.inr (by omega)⟩
    · exact ⟨y,Or.inr (by omega)⟩

lemma prior (free : ∀ u, Hit D u → u < x ∨ y+1 < u) (gap : x+1 < y)
    {u} (hu : Hit D u) : label x y a b c g u = g u := by
  have := free u hu
  unfold label
  split_ifs <;> first | rfl | omega

lemma splice_connected (ok : Good N D f) (gap : x+1 < y) (bound : y < N)
    (free : ∀ u, Hit D u → u < x ∨ y+1 < u)
    (eqv : ∀ u v, Hit D u → Hit D v → (f u = f v ↔ g u = g v ∨
      (g u = a ∧ g v = b) ∨ (g u = b ∧ g v = a)))
    (both : ∃ i j, Hit D i ∧ Hit D j ∧ g i = a ∧ g j = b)
    (A : Set ℕ) (start : 0 ∈ A)
    (step : ∀ i < N, ¬ addCuts D x y i (i+1) → (i ∈ A ↔ i+1 ∈ A))
    (cross : ∀ i ∈ A, Hit (addCuts D x y) i → ∀ j, Hit (addCuts D x y) j →
        label x y a b c g i = label x y a b c g j → j ∈ A) :
    ∀ i ≤ N, i ∈ A := by
  have pass {i j} (hi : Hit D i ∨ Span x y i) (hj : Hit D j ∨ Span x y j)
      (e : label x y a b c g i = label x y a b c g j) : i ∈ A ↔ j ∈ A :=
    ⟨fun t => cross _ t ((hit_iff _).2 hi) _ ((hit_iff _).2 hj) e,
     fun t => cross _ t ((hit_iff _).2 hj) _ ((hit_iff _).2 hi) e.symm⟩
  have ends : x ∈ A ↔ y+1 ∈ A := by
    apply pass (Or.inr (by unfold Span; omega)) (Or.inr (by unfold Span; omega))
    simp [label]
  have inner (i) (lo : x+1 ≤ i) (hi : i ≤ y) : x+1 ∈ A ↔ i ∈ A := by
    induction i, lo using Nat.le_induction with
    | base => rfl
    | succ i lo ih =>
      refine (ih (by omega)).trans (step i (by omega) ?_)
      rintro (h|h|h)
      · have := free i ⟨_,h⟩; omega
      · omega
      · omega
  have left {i} (hi : Hit D i) (v : g i = a) : i ∈ A ↔ x+1 ∈ A := by
    apply pass (Or.inl hi) (Or.inr (by unfold Span; omega))
    rw [prior free gap hi,v]
    unfold label
    split_ifs <;> first | rfl | omega
  have right {i} (hi : Hit D i) (v : g i = b) : i ∈ A ↔ y ∈ A := by
    apply pass (Or.inl hi) (Or.inr (by unfold Span; omega))
    rw [prior free gap hi,v]
    unfold label
    split_ifs <;> first | rfl | omega
  let B : Set ℕ := {i | if x < i ∧ i ≤ y then x ∈ A else i ∈ A}
  have out {i} (h : i ≤ x ∨ y < i) : i ∈ B ↔ i ∈ A := by
    change (if x < i ∧ i ≤ y then x ∈ A else i ∈ A) ↔ _
    rw [if_neg (by omega)]
  have old {i} (h : Hit D i) : i ∈ B ↔ i ∈ A := out (by have := free i h; omega)
  have cov : ∀ i ≤ N, i ∈ B := by
    apply ok.connected B ((out (by omega)).2 start)
    · intro i hi no
      by_cases lo : i < x ∨ y < i
      · rw [out (by omega),out (by omega)]
        apply step i hi
        unfold addCuts
        exact fun h => h.elim no (by omega)
      change (if x < i ∧ i ≤ y then x ∈ A else i ∈ A) ↔
        (if x < i+1 ∧ i+1 ≤ y then x ∈ A else i+1 ∈ A)
      by_cases e : i = x
      · subst i; simp [show x+1 ≤ y by omega]
      by_cases e' : i = y
      · subst i; simpa [show x < y by omega] using ends
      rw [if_pos (by omega), if_pos (by omega)]
    · intro i ai hi j hj e
      rw [old hj]
      rw [old hi] at ai
      rcases (eqv i j hi hj).mp e with h|⟨a',b'⟩|⟨b',a'⟩
      · exact (pass (Or.inl hi) (Or.inl hj) (by rw [prior free gap hi,prior free gap hj,h])).mp ai
      · exact (right hj b').mpr ((inner y (by omega) le_rfl).mp ((left hi a').mp ai))
      · exact (left hj a').mpr ((inner y (by omega) le_rfl).mpr ((right hi b').mp ai))
  obtain ⟨i,j,hi,hj,ai,bj⟩ := both
  obtain ⟨k,hk⟩ := hi
  have hi' : Hit D i := ⟨_,hk⟩
  have src := (left hi' ai).mp ((old hi').mp (cov i (ok.edge hk).1))
  intro v hv
  by_cases h : v ≤ x ∨ y < v
  · exact (out h).mp (cov v hv)
  · exact (inner v (by omega) (by omega)).mp src

end STSplice


open STJoin STSplice
open scoped Classical

theorem st_donor_splice {N : ℕ} {α β : Type} {D : ℕ → ℕ → Prop} {f : ℕ → β}
    {g : ℕ → α} {x y : ℕ} {a b c : α}
    (ok : Good N D f) (gap : x+1 < y) (bound : y < N)
    (free : ∀ u, Hit D u → u < x ∨ y+1 < u)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (fresh : ∀ u, Hit D u → g u ≠ c)
    (eqv : ∀ u v, Hit D u → Hit D v → (f u = f v ↔ g u = g v ∨
      (g u = a ∧ g v = b) ∨ (g u = b ∧ g v = a))) :
    ∃ (E : ℕ → ℕ → Prop) (h : ℕ → α), Good N E h ∧ ∀ u, E u (u+1) →
      (D u (u+1) ∧ h u = g u ∧ h (u+1) = g (u+1)) ∨
      (u = x ∧ h u = c ∧ h (u+1) = a) ∨ (u = y ∧ h u = b ∧ h (u+1) = c) := by
  by_cases both : ∃ i j, Hit D i ∧ Hit D j ∧ g i = a ∧ g j = b
  · refine ⟨addCuts D x y,label x y a b c g,?_,?_⟩
    · refine ⟨?_,?_,?_,⟨x,x+1,Or.inr (Or.inl ⟨Or.inl rfl,rfl⟩)⟩,?_,
        splice_connected ok gap bound free eqv both⟩
      · intro u v h
        rcases h with h|h|h
        · exact Or.inl (ok.sym h)
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      · intro u v h
        rcases h with h|h|h
        · exact ok.edge h
        · omega
        · omega
      · intro u v w h k
        rcases h with h|h
        · rcases k with k|k
          · exact ok.single h k
          · have := free _ ⟨_,h⟩; omega
        rcases k with k|k
        · have := free _ ⟨_,k⟩; omega
        · omega
      · intro u hu
        simp only [hit_iff] at hu ⊢
        exact split_twice ok gap free ab ac bc fresh eqv both u hu
    · intro u d
      rcases d with d|d|d
      · exact Or.inl ⟨d,prior free gap ⟨_,d⟩,prior free gap ⟨_,ok.sym d⟩⟩
      · rcases d.1 with e|e
        · subst u
          refine Or.inr (Or.inl ⟨rfl,?_,?_⟩) <;> unfold label <;> split_ifs <;> first | rfl | omega
        · subst u
          refine Or.inr (Or.inr ⟨rfl,?_,?_⟩) <;> unfold label <;> split_ifs <;> first | rfl | omega
      · omega
  have eg {u v} (hu : Hit D u) (hv : Hit D v) : f u = f v ↔ g u = g v := by
    rw [eqv _ _ hu hv]
    exact or_iff_left (fun h => both (h.elim (fun e => ⟨u,v,hu,hv,e⟩)
      (fun e => ⟨v,u,hv,hu,e.2,e.1⟩)))
  refine ⟨D,g,⟨ok.sym,ok.edge,ok.single,ok.used,?_,?_⟩,fun _ h => Or.inl ⟨h,rfl,rfl⟩⟩
  · intro u hu
    have h : {w | Hit D w ∧ g w = g u} = {w | Hit D w ∧ f w = f u} := by
      ext w
      exact and_congr_right (fun hw => (eg hw hu).symm)
    rw [h,ok.twice u hu]
  · intro A start step join
    exact ok.connected A start step (fun i m hi j hj e => join i m hi j hj ((eg hi hj).mp e))
