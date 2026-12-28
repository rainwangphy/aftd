import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers

/-!
# ef1_two_arrivals_exchange

Topic: fair_division   Node: 3942e4ed340b

Provenance: original. Related work: Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. The source treats three agents and asks about four or more. The two covered seats test is an intermediate step toward ef1_four_vacancy_second_round with three independent observers. A fixed partial allocation and two arriving items, with unrestricted one-item deletions. Related work on restoring fairness after changes https://arxiv.org/abs/2410.14421 and fixed allocations https://arxiv.org/pdf/2511.03629#page=24. Experiments 86980.

For n ≥ 3 observers with arbitrary real set valuations, start with n+1 fixed bundles, one vacant and the rest each a raw favorite of its observer. Two further items remain. Suppose each initially occupied label can separately be spared in an EF1 completion of these bases, allowing all items to be erased in comparisons. Then some completion seating the observers has two different occupied slots that each share a shortening with a spare on that same label in another completion. Different witnesses are allowed and the original matching may change.
-/

namespace EfArrivingPair
open EfVacant Function Finset
abbrev Slot (n : ℕ) := Option (Fin n)

/-- Slot none starts spare. Each observer has a raw favorite.
There are two distinct unplaced items and no constraint on subsequent values. -/
structure Frame (n m : ℕ) where
  A : Slot n → Bag m
  x : Fin m
  y : Fin m
  ne : x ≠ y
  hx : ∀ s, x ∉ A s
  hy : ∀ s, y ∉ A s
  part : ∀ g, g ≠ x → g ≠ y → ∃! s, g ∈ A s
  v : Fin n → Bag m → ℝ
  top : ∀ i s, v i (A s) ≤ v i (A (some i))

namespace Frame
variable {n m : ℕ} (F : Frame n m)

def one (s : Slot n) (b : Bool) := insert (if b then F.x else F.y) (F.A s)
def pile (s : Slot n) := insert F.x (insert F.y (F.A s))
def put (a b s : Slot n) :=
  if s = a then if s = b then F.pile s else F.one s true
  else if s = b then F.one s false else F.A s

def accepts (a b : Slot n) (i : Fin n) (s : Slot n) :=
  ∀ t, Test (F.v i) (F.put a b s) (F.put a b t)

def spare (a b d : Slot n) :=
  ∃ f : Fin n → Slot n, Injective f ∧ (∀ i, f i ≠ d) ∧ ∀ i, F.accepts a b i (f i)

def exposed (s : Slot n) := ∃ a b, F.spare a b s
def light (s : Slot n) := ∃ a b, F.spare a b s ∧ (s ≠ a ∨ s ≠ b)
def covered (a b s : Slot n) :=
  ∃ r t, F.spare r t s ∧ ∃ Z, Short Z (F.put a b s) ∧ Short Z (F.put r t s)

def two := ∃ a b d s t, F.spare a b d ∧ s ≠ d ∧ t ≠ d ∧ s ≠ t ∧
    F.covered a b s ∧ F.covered a b t

variable {F} {a b c s t d : Slot n} {i j k : Fin n}

lemma bare (ha : s ≠ a) (hb : s ≠ b) : F.put a b s = F.A s := by
  simp [put,ha,hb]

lemma eraseX (F : Frame n m) (s : Slot n) : (F.pile s).erase F.x = F.one s false := by
  simp [pile,one,F.ne,F.hx]

lemma eraseY (F : Frame n m) (s : Slot n) : (F.pile s).erase F.y = F.one s true := by
  unfold pile
  rw [insert_comm]
  simp [one,Ne.symm F.ne,F.hy]

lemma hides (F : Frame n m) (a b s : Slot n) (e : s ≠ a ∨ s ≠ b) :
    Short (F.A s) (F.put a b s) ∧
    (∀ t, t ≠ s → F.A s = F.put a b s ∨
      ∃ g ∈ F.put a b s, g ∉ F.put a b t ∧ F.A s = (F.put a b s).erase g) := by
  suffices h : F.A s = F.put a b s ∨ ∃ g ∈ F.put a b s,
      (∀ t, t ≠ s → g ∉ F.put a b t) ∧ F.A s = (F.put a b s).erase g by
    rcases h with h|⟨g,hg,w,h⟩
    · exact ⟨.inl h,fun _ _ => .inl h⟩
    exact ⟨.inr ⟨g,hg,h⟩,fun t ne => .inr ⟨g,hg,w t ne,h⟩⟩
  by_cases sa : s = a
  · subst a
    have sb : s ≠ b := by grind
    right
    refine ⟨F.x,by simp [put,sb,one],?_,by simp [put,sb,one,F.hx]⟩
    intro t ne
    by_cases h : t = b <;> simp [put,ne,h,one,F.ne,F.hx,sb.symm]
  by_cases sb : s = b
  · subst b
    right
    refine ⟨F.y,by simp [put,sa,one],?_,by simp [put,sa,one,F.hy]⟩
    intro t ne
    by_cases h : t = a <;> simp [put,ne,h,one,F.ne.symm,F.hy,Ne.symm sa]
  exact .inl (bare sa sb).symm

lemma admits (ab : a ≠ b)
    (w : ∀ t, F.v i (F.put a b t) ≤ F.v i (F.A s) ∨
      F.v i (F.A t) ≤ F.v i (F.put a b s) ∨
      F.v i (F.put a b t) ≤ F.v i (F.put a b s)) :
    F.accepts a b i s := by
  intro t
  by_cases ne : t = s
  · subst t
    exact .inl le_rfl
  rcases w t with left|right|raw
  · rcases (F.hides a b s (by grind)).2 t ne with h|⟨g,hg,nt,h⟩
    · rw [h] at left
      exact .inl left
    right
    refine ⟨g,mem_union_left _ hg,?_⟩
    rw [erase_eq_of_notMem nt,← h]
    exact left
  · rcases (F.hides a b t (by grind)).2 s (Ne.symm ne) with h|⟨g,hg,ns,h⟩
    · rw [h] at right
      exact .inl right
    right
    refine ⟨g,mem_union_right _ hg,?_⟩
    rw [erase_eq_of_notMem ns,← h]
    exact right
  exact .inl raw

lemma promoted (ab : a ≠ b) (h : F.v i (F.A (some i)) ≤ F.v i (F.put a b s)) :
    F.accepts a b i s :=
  admits ab fun t => .inr (.inl ((F.top i t).trans h))

lemma stays (F : Frame n m) (ab : a ≠ b) (u : some i ≠ a) (w : some i ≠ b) :
    F.accepts a b i (some i) :=
  promoted ab (by rw [bare u w])

lemma flank (hi : some i = a ∨ some i = b) (he : s = a ∨ s = b)
    (ab : a ≠ b) (ne : some i ≠ s)
    (w : F.v i (F.put a b s) ≤ F.v i (F.A (some i)) ∨
       F.v i (F.A s) ≤ F.v i (F.put a b (some i))) :
    F.accepts a b i (some i) := by
  apply admits ab
  intro z
  by_cases q : z = some i
  · subst z
    exact .inr (.inr le_rfl)
  by_cases qs : z = s
  · subst z
    exact w.imp_right Or.inl
  left
  rw [bare (show z ≠ a by grind) (show z ≠ b by grind)]
  exact F.top i z

lemma step (F : Frame n m) (i : Fin n) :
    F.spare (some i) none none ∨ F.spare (some i) none (some i) := by
  have ne : some i ≠ (none : Slot n) := by simp
  by_cases q : F.v i (F.put (some i) none none) ≤ F.v i (F.A (some i))
  · left
    refine ⟨some,Option.some_injective _,by simp,?_⟩
    intro j
    by_cases e : j = i
    · subst j
      exact flank (.inl rfl) (.inr rfl) ne ne (.inl q)
    exact F.stays ne (by grind) (by simp)
  right
  refine ⟨fun j => if j = i then none else some j,?_,?_,?_⟩
  · intro j k e
    dsimp only at e
    split_ifs at e <;> grind
  · intro j
    dsimp only
    split <;> grind
  intro j
  dsimp only
  split
  · subst j
    exact promoted ne (le_of_not_ge q)
  next e => exact F.stays ne (by grind) (by simp)

lemma lightCover (h : F.light s) (ab : a ≠ b) : F.covered a b s := by
  obtain ⟨p,q,w,e⟩ := h
  exact ⟨p,q,w,F.A s,(F.hides _ _ _ (by grind)).1,(F.hides _ _ _ e).1⟩

lemma hitCover (h : F.exposed s) (ab : a ≠ b) (hs : s = a ∨ s = b) :
    F.covered a b s := by
  obtain ⟨p,q,w⟩ := h
  by_cases e : s ≠ p ∨ s ≠ q
  · exact lightCover ⟨p,q,w,e⟩ ab
  push Not at e
  obtain ⟨rfl,rfl⟩ := e
  refine ⟨_,_,w,_,.inl rfl,.inr ?_⟩
  rcases hs with rfl|rfl
  · exact ⟨F.y,by simp [put,pile],by simp only [put,if_true,ab,if_false,eraseY]⟩
  exact ⟨F.x,by simp [put,pile],by simp only [put,if_true,ab.symm,if_false,eraseX]⟩

lemma coveredTriple (w : F.spare a b d)
    (st : s ≠ t) (sc : s ≠ c) (tc : t ≠ c)
    (A : F.covered a b s) (B : F.covered a b t) (C : F.covered a b c) : F.two := by
  by_cases sd : s = d
  · exact ⟨a,b,d,t,c,w,by grind,by grind,tc,B,C⟩
  by_cases td : t = d
  · exact ⟨a,b,d,s,c,w,sd,by grind,sc,A,C⟩
  exact ⟨a,b,d,s,t,w,sd,td,st,A,B⟩

lemma doubled (h : F.exposed s) (bad : ¬ F.light s) : F.spare s s s := by
  obtain ⟨p,q,w⟩ := h
  have a : s = p := by by_contra ne; exact bad ⟨p,q,w,.inl ne⟩
  have b : s = q := by by_contra ne; exact bad ⟨p,q,w,.inr ne⟩
  subst p q
  exact w

lemma stackCover (h : F.light s) (e : s ≠ t) : F.covered t t s := by
  obtain ⟨p,q,w,m⟩ := h
  exact ⟨p,q,w,F.A s,.inl (bare e e).symm,(F.hides _ _ _ m).1⟩

/-- Consequences of failure. Only labels occupied in the initial assignment
are required to be exposed after the arrivals. -/
structure Bad (F : Frame n m) : Prop where
  many : ∃ i j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k
  exp : ∀ i, F.exposed (some i)
  fail : ¬ F.two

namespace Bad

lemma atMost (h : Bad F) (A : F.light s) (B : F.light t) : s = t := by
  by_contra ne
  apply h.fail
  by_cases u : ∀ r, F.light (some r)
  · obtain ⟨i,j,k,ij,ik,jk⟩ := h.many
    have e : some i ≠ (none : Slot n) := by simp
    rcases F.step i with w|w <;>
      exact coveredTriple w (by grind) (by grind) (by grind)
        (lightCover (u i) e) (lightCover (u j) e) (lightCover (u k) e)
  push Not at u
  obtain ⟨r,v⟩ := u
  have sr : s ≠ some r := by grind
  have tr : t ≠ some r := by grind
  exact ⟨_,_,_,s,t,doubled (h.exp r) v,sr,tr,ne,stackCover A sr,stackCover B tr⟩

lemma vacant (h : Bad F) : F.light none := by
  by_contra no
  have all (r : Fin n) : F.light (some r) := by
    rcases F.step r with q|q
    · exact (no ⟨_,_,q,.inl (by simp)⟩).elim
    exact ⟨_,_,q,.inr (by simp)⟩
  obtain ⟨i,j,_,ij,_⟩ := h.many
  exact ij (Option.some.inj (h.atMost (all i) (all j)))

lemma dark (h : Bad F) (r : Fin n) : ¬ F.light (some r) := by
  intro u
  have := h.atMost u h.vacant
  contradiction

lemma impossible (h : Bad F) (ij : i ≠ j)
    (w : F.spare (some i) (some j) d) : False := by
  have e : some i ≠ some j := by grind
  exact h.fail (coveredTriple w e (by simp) (by simp)
    (hitCover (h.exp i) e (.inl rfl)) (hitCover (h.exp j) e (.inr rfl))
    (lightCover h.vacant e))

end Bad

def up (F : Frame n m) (i j : Fin n) :=
  i ≠ j ∧ ∃ z, F.v i (F.A (some i)) < F.v i (F.one (some j) z)

lemma up.doubledVote (h : F.up i j) :
    F.accepts (some j) (some j) i (some j) := by
  intro t
  by_cases tj : t = some j
  · subst t
    exact .inl le_rfl
  rw [bare tj tj]
  simp only [put,if_true]
  obtain ⟨_,z,w⟩ := h
  have e := ((F.top i t).trans w.le)
  right
  cases z
  · refine ⟨F.x,by simp [pile],?_⟩
    rw [erase_eq_of_notMem (F.hx t),eraseX]
    exact e
  refine ⟨F.y,by simp [pile],?_⟩
  rw [erase_eq_of_notMem (F.hy t),eraseY]
  exact e

namespace Bad

lemma unique (h : Bad F) (x : F.up i j) (y : F.up k j) : i = k := by
  obtain ⟨f,hf,avoid,ok⟩ := doubled (h.exp j) (h.dark j)
  have only (r : Fin n) (z : F.up r j) : f r = none := by
    by_contra e
    obtain ⟨s,hs⟩ : ∃ s, f r = some s := by cases q : f r <;> grind
    apply h.dark s
    refine ⟨some j,some j,⟨fun a => if a = r then some j else f a,?_,?_,?_⟩,.inl (by grind)⟩
    · intro a b u
      dsimp only at u
      split_ifs at u <;> grind [Injective]
    · intro a
      dsimp only
      split <;> grind [Injective]
    intro a
    dsimp only
    split
    · subst a
      exact z.doubledVote
    exact ok a
  exact hf ((only i x).trans (only k y).symm)

lemma block (h : Bad F) (ij : i ≠ j) :
    (F.v i (F.A (some i)) < F.v i (F.one (some j) false) ∧
     F.v i (F.one (some i) true) < F.v i (F.A (some j))) ∨
    (F.v j (F.A (some j)) < F.v j (F.one (some i) true) ∧
     F.v j (F.one (some j) false) < F.v j (F.A (some i))) := by
  by_contra! u
  have e : some i ≠ some j := by grind
  apply h.impossible (d := none) ij
  refine ⟨some,Option.some_injective _,by simp,?_⟩
  intro r
  by_cases ri : r = i
  · subst r
    apply flank (.inl rfl) (.inr rfl) e e
    simp only [put,if_true,e,e.symm,if_false]
    exact (le_or_gt _ _).imp_right u.1
  by_cases rj : r = j
  · subst r
    apply flank (.inr rfl) (.inl rfl) e e.symm
    simp only [put,if_true,e,e.symm,if_false]
    exact (le_or_gt _ _).imp_right u.2
  exact F.stays e (by grind) (by grind)

lemma arrow (h : Bad F) (ij : i ≠ j) : F.up i j ∨ F.up j i := by
  rcases h.block ij with x|x
  · exact .inl ⟨ij,false,x.1⟩
  exact .inr ⟨ij.symm,true,x.1⟩

lemma around (h : Bad F) (x : F.up i j) (ik : i ≠ k) (jk : j ≠ k) :
    F.up j k ∧ F.up k i := by
  have y : F.up j k := (h.arrow jk).resolve_right fun v => ik (h.unique x v)
  exact ⟨y,(h.arrow ik).resolve_left fun v => x.1 ((h.unique y v).symm)⟩

lemma rotate (h : Bad F) (x : F.up i j) (ik : i ≠ k) (jk : j ≠ k) : False := by
  have ij := x.1
  have e : some i ≠ some j := by grind
  obtain ⟨y,z⟩ := h.around x ik jk
  have all (r : Fin n) : r = i ∨ r = j ∨ r = k := by
    by_contra! eq
    exact eq.2.2 (h.unique (h.around x eq.1.symm eq.2.1.symm).2 z)
  have bi := (h.block ij).resolve_right fun w =>
    jk (h.unique (show F.up j i from ⟨ij.symm,true,w.1⟩) z)
  have bk := (h.block ik).resolve_left fun w =>
    ij (h.unique (show F.up i k from ⟨ik,false,w.1⟩) y)
  have bj := (h.block jk.symm).resolve_left fun w =>
    ik (h.unique x (show F.up k j from ⟨jk.symm,false,w.1⟩))
  have ai : F.accepts (some i) (some j) i (some j) :=
    promoted e (by simpa only [put,e.symm,if_true,if_false] using bi.1.le)
  have ak : F.accepts (some i) (some j) k (some i) :=
    promoted e (by simpa only [put,e,if_true,if_false] using bk.1.le)
  let U : Slot n → ℝ := fun t => F.v j (F.put (some i) (some j) t)
  obtain ⟨s,_,maxi⟩ := exists_max_image (univ : Finset (Slot n)) U (by simp)
  have sj : s ≠ some j := by
    rintro rfl
    have v := maxi (some k) (mem_univ _)
    have aux : F.put (some i) (some j) (some k) = F.A (some k) :=
      bare (by grind) (by grind)
    exact bj.2.not_ge (by simpa only [U,aux,put,e.symm,if_true,if_false,
      (show some k ≠ some i by grind),(show some k ≠ some j by grind)] using v)
  have aj : F.accepts (some i) (some j) j s := fun t => .inl (maxi t (mem_univ _))
  let f := fun r : Fin n => if r = i then some j else if r = j then s else
    if s = some i then some k else some i
  have hf : Injective f := by
    intro a b eq
    have ha := all a
    have hb := all b
    unfold f at eq
    split_ifs at eq <;> grind
  have pass : ∀ r, F.accepts (some i) (some j) r (f r) := by
    intro r
    rcases all r with ar|ar|ar <;> subst r
    · simpa [f] using ai
    · simpa [f,ij.symm] using aj
    simp only [f,ik.symm,jk.symm,if_false]
    split
    · exact F.stays e (by grind) (by grind)
    exact ak
  obtain ⟨d,hd⟩ : ∃ d, ∀ r, f r ≠ d := by
    by_contra! hs
    have card := Fintype.card_le_of_surjective f (show Surjective f from hs)
    simp at card
  exact h.impossible ij ⟨f,hf,hd,pass⟩

end Bad
end Frame
end EfArrivingPair

open EfArrivingPair in
theorem ef1_two_arrivals_exchange {n m : ℕ} (F : Frame n m) (hn : 3 ≤ n)
    (avail : ∀ i, F.exposed (some i)) : F.two := by
  by_contra w
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let k : Fin n := ⟨2,by omega⟩
  have ij : i ≠ j := by simp [i,j]
  have ik : i ≠ k := by simp [i,k]
  have jk : j ≠ k := by simp [j,k]
  have h : F.Bad := ⟨⟨i,j,k,ij,ik,jk⟩,avail,w⟩
  rcases h.arrow ij with v|v
  · exact h.rotate v ik jk
  exact h.rotate v jk ik
