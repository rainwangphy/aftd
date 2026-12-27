import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1PairObstructionForcesStar

/-!
# ef1_two_extra_runner

Topic: fair_division   Node: a7b3110cee3a

Provenance: helper lemma. For OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Compare Theorem 2 of https://hexagonmath.org/2612.03439v2 at n+2 items. The singleton matching and comparison conditions are additional hypotheses here.

With n positive and n+2 items, take an efficient assignment of distinct singleton marks with d,e left over. Each agent ranks its mark at least as high as either extra, and either at least as high as empty or ranks all marks weakly below empty. Suppose that for each agent a best rival mark weakly beats both ways of adding one extra to its own mark. Then a complete EF1 allocation exists, with one deletion total per comparison.
-/

namespace EfMarks
open Finset Ef1SmallPairs
abbrev Val (n : ℕ) := Fin n → Finset (Fin (n+2)) → ℝ
variable {n : ℕ}
local notation "I" => Fin n
local notation "G" => Fin (n+2)
abbrev Marks (n : ℕ) := Fin n → Fin (n+2)

def Efficient (v : Val n) (q : Marks n) : Prop :=
  ∀ p : Marks n, Function.Injective p → (∀ a, v a {q a} ≤ v a {p a}) →
    ∀ i, v i {p i} ≤ v i {q i}

theorem improve (v : Val n) (q : Marks n) (hq : Function.Injective q) :
    ∃ p : Marks n, Function.Injective p ∧ (∀ a, v a {q a} ≤ v a {p a}) ∧ Efficient v p := by
  classical
  let T := univ.filter (fun p : Marks n => Function.Injective p ∧ ∀ a, v a {q a} ≤ v a {p a})
  obtain ⟨p,hp,hm⟩ := T.exists_max_image (fun p => ∑ a, v a {p a})
    ⟨q,mem_filter.mpr ⟨mem_univ _,hq,fun _ => le_rfl⟩⟩
  obtain ⟨_,hin,he⟩ := mem_filter.mp hp
  refine ⟨p,hin,he,fun r hr hl i => le_of_not_gt fun hi => ?_⟩
  have hrt : r ∈ T := mem_filter.mpr ⟨mem_univ _,hr,fun a => (he a).trans (hl a)⟩
  exact (sum_lt_sum (s:=univ) (fun a _ => hl a) ⟨i,mem_univ _,hi⟩).not_ge (hm r hrt)

lemma sink (v : Val n) (q : Marks n) (hq : Function.Injective q) (he : Efficient v q)
    (S : Finset I) (hs : S.Nonempty) : ∃ i ∈ S, ∀ j ∈ S, v i {q j} ≤ v i {q i} := by
  classical
  by_contra! h
  let T := S.powerset.filter (fun U => U.Nonempty ∧ ∀ i ∈ U, ∃ j ∈ U, v i {q i} < v i {q j})
  obtain ⟨U,hu,hmin⟩ := T.exists_min_image Finset.card
    ⟨S,mem_filter.mpr ⟨mem_powerset_self _,hs,h⟩⟩
  obtain ⟨hus,hne,hbad⟩ := mem_filter.mp hu
  choose! f hf hf' using hbad
  let g (i : I) := if i ∈ U then f i else i
  have gin (i) (hi : i ∈ U) : g i ∈ U := by simpa [g,hi] using hf i hi
  have up (i) (hi : i ∈ U) : v i {q i} < v i {q (g i)} := by simpa [g,hi] using hf' i hi
  have sub : U.image g ⊆ U := by
    simpa only [image_subset_iff] using gin
  have ht : U.image g ∈ T := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (sub.trans (mem_powerset.mp hus)),hne.image g,?_⟩
    exact fun i hi => ⟨g i,mem_image_of_mem g (sub hi),up i (sub hi)⟩
  have eq := eq_of_subset_of_card_le sub (hmin _ ht)
  have sur : Function.Surjective g := by
    intro i
    by_cases hi : i ∈ U
    · obtain ⟨j,_,e⟩ := mem_image.mp (show i ∈ U.image g by rw [eq]; exact hi)
      exact ⟨j,e⟩
    exact ⟨i,by simp [g,hi]⟩
  have mono (i) : v i {q i} ≤ v i {q (g i)} := by
    by_cases hi : i ∈ U
    · exact (up i hi).le
    simp [g,hi]
  obtain ⟨i,hi⟩ := hne
  exact (up i hi).not_ge (he (q ∘ g) (hq.comp (Finite.injective_iff_surjective.mpr sur)) mono i)

def Top (v : Val n) (q : Marks n) (a : I) := ∀ b, v a {q b} ≤ v a {q a}

inductive Route (v : Val n) (q : Marks n) (k r : I) : I → Equiv.Perm I → Prop
  | start (hne : r ≠ k) : Route v q k r r (Equiv.swap k r)
  | step {i j : I} {σ : Equiv.Perm I} (hr : Route v q k r i σ) (hj : j ≠ k)
      (ha : v i {q i} < v i {q j}) (hf : σ j = j) :
      Route v q k r j ((Equiv.swap i j).trans σ)

variable {v : Val n} {q : Marks n} {k r i j : (Fin n)} {σ : Equiv.Perm (Fin n)}

lemma Route.info (h : Route v q k r i σ) : i ≠ k ∧ σ k = r ∧ σ i = k ∧
    ∀ a, a ≠ k → a ≠ i → σ a = a ∨ v a {q a} < v a {q (σ a)} := by
  induction h with
  | start h =>
    refine ⟨h,Equiv.swap_apply_left _ _,Equiv.swap_apply_right _ _,fun a hak har => ?_⟩
    exact Or.inl (Equiv.swap_apply_of_ne_of_ne hak har)
  | @step i j σ h hj ha hf ih =>
    obtain ⟨hik,hk,hi,hg⟩ := ih
    simp only [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne hik.symm hj.symm,
      Equiv.swap_apply_right,hk,hi]
    refine ⟨hj,trivial,trivial,fun a hak haj => ?_⟩
    by_cases e : a = i
    · subst a
      right
      rwa [Equiv.swap_apply_left,hf]
    rw [Equiv.swap_apply_of_ne_of_ne e haj]
    exact hg _ hak e

lemma Route.reach (h : Route v q k r i σ) (j : I) (hj : j ≠ k) (hmove : σ j ≠ j) :
    ∃ τ, Route v q k r j τ := by
  induction h with
  | start h =>
    by_cases e : j = r
    · subst j; exact ⟨_,.start h⟩
    exact (hmove (Equiv.swap_apply_of_ne_of_ne hj e)).elim
  | @step i l σ h hl ha hf ih =>
    by_cases e : j = l
    · subst j; exact ⟨_,.step h hl ha hf⟩
    by_cases e' : j = i
    · subst j; exact ⟨_,h⟩
    apply ih
    simpa only [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne e' e] using hmove

lemma endRoute (hq : Function.Injective q) (he : Efficient v q) (hr : r ≠ k) :
    ∃ i σ, Route v q k r i σ ∧ ∀ j, j ≠ k → v i {q j} ≤ v i {q i} := by
  classical
  let S := univ.filter (fun i => ∃ σ, Route v q k r i σ)
  obtain ⟨i,hi,ht⟩ := sink v q hq he S
    ⟨r,mem_filter.mpr ⟨mem_univ _,_,Route.start hr⟩⟩
  obtain ⟨σ,hσ⟩ := (mem_filter.mp hi).2
  refine ⟨i,σ,hσ,fun j hj => le_of_not_gt fun hu => ?_⟩
  apply hu.not_ge
  apply ht
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_cases e : σ j = j
  · exact ⟨_,.step hσ hj hu e⟩
  exact hσ.reach j hj e

variable {d e : Fin (n+2)}

structure Board (q : Marks n) (d e : G) : Prop where
  inj : Function.Injective q
  left : ∀ i, q i ≠ d
  right : ∀ i, q i ≠ e
  ne : d ≠ e

lemma Board.flip (b : Board q d e) : Board q e d := ⟨b.inj,b.right,b.left,b.ne.symm⟩

lemma Board.perm (b : Board q d e) (σ : Equiv.Perm I) : Board (q ∘ σ) d e :=
  ⟨b.inj.comp σ.injective,fun _ => b.left _,fun _ => b.right _,b.ne⟩

lemma Board.full (b : Board q d e) (i j : I) (X : I → Finset G)
    (hx : ∀ a g, g ∈ X a ↔ g = q a ∨ (g = d ∧ a = i) ∨ (g = e ∧ a = j)) :
    ∀ g, ∃! a, g ∈ X a := by
  have hd : d ∉ univ.image q := by simpa [mem_image] using b.left
  have he : e ∉ univ.image q := by simpa [mem_image] using b.right
  have cov : insert e (insert d (univ.image q)) = univ := by
    apply eq_univ_of_card
    rw [card_insert_of_notMem (by simp [b.ne.symm,he]),card_insert_of_notMem hd,
      card_image_of_injective _ b.inj,card_univ,Fintype.card_fin,Fintype.card_fin]
  intro g
  have hg : g ∈ insert e (insert d (univ.image q)) := cov.symm ▸ mem_univ _
  simp only [mem_insert,mem_image] at hg
  rcases hg with rfl|rfl|⟨a,_,rfl⟩
  · exact ⟨j,(hx j _).mpr (.inr (.inr ⟨rfl,rfl⟩)),fun l hl => by
      simpa [hx,b.ne.symm, (b.right l).symm] using hl⟩
  · exact ⟨i,(hx i _).mpr (.inr (.inl ⟨rfl,rfl⟩)),fun l hl => by
      simpa [hx,b.ne, (b.left l).symm] using hl⟩
  exact ⟨a,(hx a _).mpr (.inl rfl),fun l hl => by
    simpa [hx,b.left a,b.right a,b.inj.eq_iff,eq_comm] using hl⟩

def PairOK (v : Val n) (p : Marks n) (d e : G) (i j : I) :=
  Pass (v i) {p i,d} {p j,e} ∧ ∀ a, a ≠ i → a ≠ j → Pass (v i) {p i,d} {p a}

def SingleOK (v : Val n) (p : Marks n) (d e : G) (i j a : I) :=
  Pass (v a) {p a} {p i,d} ∧ Pass (v a) {p a} {p j,e} ∧
    ∀ b, b ≠ i → b ≠ j → Pass (v a) {p a} {p b}

lemma two (b : Board q d e) (hij : i ≠ j) (hi : PairOK v q d e i j)
    (hj : PairOK v q e d j i) (hs : ∀ a, a ≠ i → a ≠ j → SingleOK v q d e i j a) :
    Solution v := by
  let X (a) := if a = i then ({q i,d} : Finset G) else if a = j then {q j,e} else {q a}
  apply realize X
  · apply b.full i j
    intro a g
    by_cases h : a = i
    · subst a; simp [X,hij]
    by_cases l : a = j
    · subst a; simp [X,h]
    simp [X,h,l]
  have xi : X i = {q i,d} := by simp [X]
  have xj : X j = {q j,e} := by simp [X,hij.symm]
  have xs (a) (h : a ≠ i) (l : a ≠ j) : X a = {q a} := by simp [X,h,l]
  intro a c
  by_cases ai : a = i
  · subst a; rw [xi]
    by_cases ci : c = i
    · rw [ci,xi]; exact .inl le_rfl
    by_cases cj : c = j
    · rw [cj,xj]; exact hi.1
    rw [xs c ci cj]; exact hi.2 c ci cj
  by_cases aj : a = j
  · subst a; rw [xj]
    by_cases ci : c = i
    · rw [ci,xi]; exact hj.1
    by_cases cj : c = j
    · rw [cj,xj]; exact .inl le_rfl
    rw [xs c ci cj]; exact hj.2 c cj ci
  rw [xs _ ai aj]
  by_cases ci : c = i
  · rw [ci,xi]; exact (hs a ai aj).1
  by_cases cj : c = j
  · rw [cj,xj]; exact (hs a ai aj).2.1
  rw [xs _ ci cj]; exact (hs a ai aj).2.2 c ci cj

lemma ownPair {u : Finset G → ℝ} {x y : G} {S : Finset G}
    (hne : x ≠ y) (h : u S ≤ u {x}) : Pass u {x,y} S :=
  .inr (.inl ⟨y,by simp,by simpa [erase_insert_of_ne hne, erase_insert_of_ne hne.symm] using h⟩)

lemma dropLeft {u : Finset G → ℝ} {x y : G} {S : Finset G}
    (hne : x ≠ y) (h : u {y} ≤ u S) : Pass u S {x,y} :=
  .inr (.inr ⟨x,by simp,by simpa [hne] using h⟩)

lemma dropRight {u : Finset G → ℝ} {x y : G} {S : Finset G}
    (hne : x ≠ y) (h : u {x} ≤ u S) : Pass u S {x,y} :=
  .inr (.inr ⟨y,by simp,by simpa [erase_insert_of_ne hne, erase_insert_of_ne hne.symm] using h⟩)

lemma againstSingle {u : Finset G → ℝ} {S : Finset G} {x : G} (h : u ∅ ≤ u S) :
    Pass u S {x} := .inr (.inr ⟨x,by simp,by simpa⟩)

structure Start (v : Val n) (q : Marks n) (d e : G) : Prop extends Board q d e where
  eff : Efficient v q
  sd : ∀ i, v i {d} ≤ v i {q i}
  se : ∀ i, v i {e} ≤ v i {q i}
  sg : ∀ i, v i ∅ ≤ v i {q i} ∨ ∀ l, v i {q l} ≤ v i ∅

lemma Start.flip (b : Start v q d e) : Start v q e d :=
  ⟨b.toBoard.flip,b.eff,b.se,b.sd,b.sg⟩

lemma Start.single (b : Start v q d e) {a x : I} (h : v a {q a} ≤ v a {q x}) (y : I) :
    Pass (v a) {q x} {q y} := by
  rcases b.sg a with hg|hg
  · exact againstSingle (hg.trans h)
  exact Ef1SmallPairs.single _ (hg y)

lemma Start.keep (b : Start v q d e) {a : I} (h : v a {q a} ≤ v a {q (σ a)}) :
    SingleOK v (q ∘ σ) d e i j a :=
  ⟨dropLeft (b.left _) ((b.sd a).trans h),dropLeft (b.right _) ((b.se a).trans h),
    fun _ _ _ => b.single h _⟩

lemma Start.swapIn (b : Start v q d e) (σ : Equiv.Perm I) (i j : I)
    (h : v i {q i} < v i {q (σ i),d}) (ht : ∀ a, a ≠ σ i → v i {q a} ≤ v i {q i}) :
    PairOK v (q ∘ σ) d e i j :=
  ⟨dropLeft (b.right _) ((b.se _).trans h.le),fun _ ha _ =>
    .inl ((ht _ (σ.injective.ne ha)).trans h.le)⟩

lemma Start.retain (b : Start v q d e) (σ : Equiv.Perm I) (i j : I)
    (h : v i {q (σ j),e} ≤ v i {q (σ i)})
    (ht : ∀ a, a ≠ σ j → v i {q a} ≤ v i {q (σ i)}) :
    PairOK v (q ∘ σ) d e i j :=
  ⟨ownPair (b.left _) h,fun _ _ ha => ownPair (b.left _) (ht _ (σ.injective.ne ha))⟩

def Out (v : Val n) (q : Marks n) (d : G) (i j : I) :=
  v i {q i} < v i {q j,d}

def Except (v : Val n) (q : Marks n) (i j : I) :=
  ∀ a, a ≠ j → v i {q a} ≤ v i {q i}

lemma forced (b : Start v q d e) (hn : ¬ Solution v) (hij : i ≠ j)
    (hi : Except v q i j) (hj : Except v q j i) :
    Out v q d i j ↔ ¬ Out v q e j i := by
  constructor
  · intro ha hb
    let τ := Equiv.swap i j
    apply hn
    apply two (b.perm τ) hij
    · apply b.swapIn
      · simpa [τ] using (show v i {q i} < v i {q j,d} from ha)
      simpa [τ] using (show ∀ a, a ≠ j → v i {q a} ≤ v i {q i} from hi)
    · apply b.flip.swapIn
      · simpa [τ] using (show v j {q j} < v j {q i,e} from hb)
      simpa [τ] using (show ∀ a, a ≠ i → v j {q a} ≤ v j {q j} from hj)
    intro a hai haj
    apply b.keep
    rw [show τ a = a from Equiv.swap_apply_of_ne_of_ne hai haj]
  intro hb
  by_contra ha
  apply hn
  let τ := Equiv.refl I
  apply two (b.flip.toBoard.perm τ) hij
  · exact b.flip.retain τ i j (le_of_not_gt ha) hi
  · exact b.retain τ j i (le_of_not_gt hb) hj
  exact fun _ _ _ => b.flip.keep le_rfl

structure Runner (v : Val n) (q : Marks n) (d e : G) (k r : I) : Prop where
  ne : r ≠ k
  best : ∀ l, l ≠ k → v k {q l} ≤ v k {q r}
  one : v k {q k,d} ≤ v k {q r}
  other : v k {q k,e} ≤ v k {q r}

lemma Runner.flip (h : Runner v q d e k r) : Runner v q e d k r :=
  ⟨h.ne,h.best,h.other,h.one⟩

lemma exclude (b : Start v q d e) (hn : ¬ Solution v)
    (hr : Runner v q d e k r) (h : Route v q k r i σ) (hi : Except v q i k) :
    ¬ Out v q d i k := by
  obtain ⟨hik,hk,hi',hg⟩ := h.info
  intro bad
  apply hn
  apply two (b.toBoard.perm σ) hik
  · apply b.swapIn
    · rw [hi']; exact bad
    rw [hi']; exact hi
  · apply b.flip.retain
    · rw [hi',hk]; exact hr.one
    rw [hi',hk]; exact hr.best
  intro a hai hak
  apply b.keep
  rcases hg a hak hai with he|he
  · rw [he]
  exact he.le

lemma nextTop (b : Start v q d e) (hn : ¬ Solution v)
    (hr : ∀ a, ∃ r, Runner v q d e a r) (hk : Top v q k) :
    ∃ i r σ, Top v q i ∧ Runner v q d e k r ∧ Route v q k r i σ ∧
      Out v q d k i ∧ ¬ Out v q d i k := by
  obtain ⟨r,hl⟩ := hr k
  obtain ⟨i,σ,hσ,hi⟩ := endRoute b.inj b.eff hl.ne
  have hik := hσ.info.1
  have hki : Except v q k i := fun a _ => hk a
  have ha := (forced b hn hik.symm hki hi).mpr (exclude b.flip hn hl.flip hσ hi)
  refine ⟨i,r,σ,?_,hl,hσ,ha,exclude b hn hl hσ hi⟩
  intro l
  by_cases el : l = k
  · subst l
    by_contra! h
    obtain ⟨s,hs⟩ := hr i
    have es : v i {q s} ≤ v i {q k} := by
      by_cases se : s = k
      · rw [se]
      exact (hi s se).trans h.le
    have hr' : Runner v q d e i k :=
      ⟨hik.symm,fun a hne => (hs.best a hne).trans es,hs.one.trans es,hs.other.trans es⟩
    exact exclude b hn hr' (Route.start hik.symm) hki ha
  exact hi l el

lemma inheritOut (b : Start v q d e) (hn : ¬ Solution v) (hr : Runner v q d e k r)
    (hσ : Route v q k r i σ) (hi : Top v q i) (hk : Top v q k) (hj : Top v q j)
    (hji : j ≠ i) (hjk : j ≠ k) (ha : Out v q d i j) : Out v q d k j := by
  rw [forced b hn hjk.symm (fun a _ => hk a) (fun a _ => hj a)]
  intro hc
  obtain ⟨hik,hkr,hik',hg⟩ := hσ.info
  have hj' : σ j = j := (hg j hjk hji).resolve_right (not_lt.mpr (hj _))
  let τ := (Equiv.swap i j).trans σ
  have ti : τ i = j := by simp [τ,hj']
  have tj : τ j = k := by simp [τ,hik']
  have ta (a) (hai : a ≠ i) (haj : a ≠ j) : τ a = σ a := by
    simp only [τ,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne hai haj]
  apply hn
  apply two (b.toBoard.perm τ) hji.symm
  · apply b.swapIn
    · rw [ti]; exact ha
    exact fun a _ => hi a
  · apply b.flip.swapIn
    · rw [tj]; exact hc
    exact fun a _ => hj a
  intro a hai haj
  by_cases hak : a = k
  · subst a
    unfold SingleOK
    simp only [Function.comp_apply, ta k hai haj,hkr,ti,tj]
    refine ⟨dropRight (b.left _) (hr.best j hjk),.inl hr.other,fun l _ hlj => ?_⟩
    exact .inl (hr.best _ (by rw [← tj]; exact τ.injective.ne hlj))
  apply b.keep
  rw [ta _ hai haj]
  rcases hg a hak hai with h|h
  · rw [h]
  exact h.le

lemma solve (b : Start v q d e) (hne : 0 < n)
    (hr : ∀ a, ∃ r, Runner v q d e a r) : Solution v := by
  classical
  by_contra hn
  let T := univ.filter (Top v q)
  obtain ⟨l,_,hl⟩ := sink v q b.inj b.eff univ ⟨⟨0,hne⟩,mem_univ _⟩
  have ht : T.Nonempty := ⟨l,mem_filter.mpr ⟨mem_univ _,fun a => hl a (mem_univ _)⟩⟩
  let target (a : I) := T.filter fun c => c ≠ a ∧ Out v q d a c
  obtain ⟨k,hk',hm⟩ := T.exists_min_image (fun a => (target a).card) ht
  have hk := (mem_filter.mp hk').2
  obtain ⟨i,r,σ,hi,hs,hσ,ha,hno⟩ := nextTop b hn hr hk
  have hit : i ∈ T := mem_filter.mpr ⟨mem_univ _,hi⟩
  have sub : target i ⊆ target k := by
    intro j hj
    obtain ⟨hj,hji,hij⟩ := mem_filter.mp hj
    have hjk : j ≠ k := by rintro rfl; exact hno hij
    exact mem_filter.mpr ⟨hj,hjk,inheritOut b hn hs hσ hi hk (mem_filter.mp hj).2 hji hjk hij⟩
  have eq := eq_of_subset_of_card_le sub (hm _ hit)
  have hmem : i ∈ target k := mem_filter.mpr ⟨hit,hσ.info.1,ha⟩
  rw [← eq] at hmem
  exact (mem_filter.mp hmem).2.1 rfl

end EfMarks

open EfMarks Ef1SmallPairs in
theorem ef1_two_extra_runner {n : ℕ} {v : Val n} {q : Marks n} {d e : Fin (n+2)}
    (b : Start v q d e) (hne : 0 < n)
    (hr : ∀ a, ∃ r, Runner v q d e a r) : Solution v := by
  exact solve b hne hr
