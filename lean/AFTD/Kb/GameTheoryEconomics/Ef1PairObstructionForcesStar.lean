import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FillSingletons

/-!
# ef1_pair_obstruction_forces_star

Topic: fair_division   Node: 729339f51426

Provenance: helper lemma. Helper for OP-4560. Analyze the assumptions on bundles of size at most two in Table 2 of https://hexagonmath.org/2612.03439v2.

Let n ≥ 4 and let each agent have a real valuation on bundles of n+2 items, with every bundle of size at most two weakly below the empty bundle. Suppose there is no complete allocation satisfying EF1, where each ordered comparison is allowed at most one deletion in total from the union of the two bundles. There exists an item q such that for every t different from q and every agent i, the pair {q,t} strictly beats every singleton outside it. Moreover for any two-element P avoiding q and t, if every singleton other than q is weakly below {t} or weakly below some singleton in P for i, then i strictly prefers {t} to P.
-/

namespace Ef1SmallPairs
open Finset
variable {n : ℕ}

def Pass (u : Finset (Fin (n + 2)) → ℝ) (A B : Finset (Fin (n + 2))) : Prop :=
  u B ≤ u A ∨ (∃ x ∈ A, u B ≤ u (A.erase x)) ∨ (∃ y ∈ B, u (B.erase y) ≤ u A)

def Solution (v : (Fin n) → Finset (Fin (n + 2)) → ℝ) : Prop :=
  ∃ a : (Fin (n + 2)) → (Fin n), ∀ i j : (Fin n),
    let A : (Fin n) → Finset (Fin (n + 2)) := fun k => univ.filter (fun g => a g = k)
    v i (A j) ≤ v i (A i) ∨
      ∃ g ∈ A i ∪ A j, v i ((A j).erase g) ≤ v i ((A i).erase g)

theorem realize {v : (Fin n) → Finset (Fin (n + 2)) → ℝ} (X : (Fin n) → Finset (Fin (n + 2)))
    (hc : ∀ g, ∃! i, g ∈ X i) (hp : ∀ i j, Pass (v i) (X i) (X j)) : Solution v := by
  choose a ha using fun g => (hc g).exists
  have hb (i : (Fin n)) : univ.filter (fun g => a g = i) = X i := by
    ext g
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun e => e ▸ ha g, fun hg => (hc g).unique (ha g) hg⟩
  refine ⟨a, fun i j => ?_⟩
  dsimp only
  rw [hb, hb]
  by_cases hij : i = j
  · subst j
    exact Or.inl le_rfl
  rcases hp i j with h|⟨x,hx,h⟩|⟨y,hy,h⟩
  · exact Or.inl h
  · have he : x ∉ X j := fun hj => hij ((hc x).unique hx hj)
    exact Or.inr ⟨x, mem_union_left _ hx, by rwa [erase_eq_of_notMem he]⟩
  · have he : y ∉ X i := fun hi => hij ((hc y).unique hi hy)
    exact Or.inr ⟨y, mem_union_right _ hy, by rwa [erase_eq_of_notMem he]⟩

theorem single {u : Finset (Fin (n + 2)) → ℝ} {B : Finset (Fin (n + 2))} (x : (Fin (n + 2))) (h : u B ≤ u ∅) :
    Pass u {x} B := Or.inr (Or.inl ⟨x, by simp, by simpa⟩)

def Ready (u : Finset (Fin (n + 2)) → ℝ) (P R : Finset (Fin (n + 2))) : Prop :=
  Pass u P R ∧ ∀ z ∉ P, z ∉ R → Pass u P {z}

theorem pairs {v : (Fin n) → Finset (Fin (n + 2)) → ℝ}
    (hs : ∀ i (P : Finset (Fin (n + 2))), P.card ≤ 2 → v i P ≤ v i ∅)
    {i j : (Fin n)} (hij : i ≠ j) {P R : Finset (Fin (n + 2))}
    (hp : P.card = 2) (hr : R.card = 2) (hd : Disjoint P R)
    (hi : Ready (v i) P R) (hj : Ready (v j) R P) : Solution v := by
  let F := (univ.erase i).erase j
  let E := univ \ (P ∪ R)
  have hc : F.card = E.card := by
    unfold F E
    rw [card_erase_of_mem (by simp [hij.symm]), card_erase_of_mem (mem_univ _),
        card_sdiff_of_subset (subset_univ _), card_union_of_disjoint hd,
        card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨f,hf,_,hin,hsu⟩ := ef1_fill_singletons F E hc ∅ (empty_subset _) (fun _ => 0)
    (by simp) (by simp)
  have hf' (k : (Fin n)) (hk : k ∈ F) : f k ∉ P ∧ f k ∉ R := by simpa [E] using hf k hk
  let X (k : (Fin n)) := if k = i then P else if k = j then R else {f k}
  have xi : X i = P := by simp [X]
  have xj : X j = R := by simp [X,hij.symm]
  have xs (k : (Fin n)) (hk : k ∈ F) : X k = {f k} := by
    simp only [F,mem_erase] at hk
    simp [X,hk.1,hk.2.1]
  have casesX (k : (Fin n)) : k = i ∨ k = j ∨ k ∈ F := by
    by_cases e : k = i
    · exact Or.inl e
    by_cases d : k = j
    · exact Or.inr (Or.inl d)
    exact Or.inr (Or.inr (by simp [F,e,d]))
  apply realize X
  · intro g
    by_cases gp : g ∈ P
    · refine ⟨i, by simpa [xi] using gp, fun k hk => ?_⟩
      dsimp only at hk
      rcases casesX k with e|e|h
      · exact e
      · rw [e,xj] at hk
        exact (disjoint_left.mp hd gp hk).elim
      rw [xs k h,mem_singleton] at hk
      exact ((hf' k h).1 (hk ▸ gp)).elim
    by_cases gr : g ∈ R
    · refine ⟨j, by simpa [xj] using gr, fun k hk => ?_⟩
      dsimp only at hk
      rcases casesX k with e|e|h
      · rw [e,xi] at hk
        exact (gp hk).elim
      · exact e
      rw [xs k h,mem_singleton] at hk
      exact ((hf' k h).2 (hk ▸ gr)).elim
    obtain ⟨a,ha,he⟩ := hsu g (by simp [E,gp,gr])
    refine ⟨a, by simp [xs a ha,he], fun k hk => ?_⟩
    dsimp only at hk
    rcases casesX k with e|e|h
    · rw [e,xi] at hk
      exact (gp hk).elim
    · rw [e,xj] at hk
      exact (gr hk).elim
    rw [xs k h,mem_singleton] at hk
    exact hin k h a ha (hk.symm.trans he.symm)
  intro a b
  rcases casesX a with e|e|ha
  · rw [e,xi]
    rcases casesX b with d|d|hb
    · rw [d,xi]; exact Or.inl le_rfl
    · rw [d,xj]; exact hi.1
    rw [xs b hb]
    exact hi.2 _ (hf' b hb).1 (hf' b hb).2
  · rw [e,xj]
    rcases casesX b with d|d|hb
    · rw [d,xi]; exact hj.1
    · rw [d,xj]; exact Or.inl le_rfl
    rw [xs b hb]
    exact hj.2 _ (hf' b hb).2 (hf' b hb).1
  rw [xs a ha]
  apply single
  apply hs
  rcases casesX b with d|d|hb
  · rw [d,xi,hp]
  · rw [d,xj,hr]
  · rw [xs b hb]; simp

def Tall (u : Finset (Fin (n + 2)) → ℝ) (P : Finset (Fin (n + 2))) : Prop := ∀ x ∉ P, u {x} < u P

theorem retain {P : Finset (Fin (n + 2))} (hp : P.card = 2) {x : (Fin (n + 2))} (hx : x ∈ P) :
    ∃ y ∈ P, P.erase y = {x} := by
  obtain ⟨a,b,h,rfl⟩ := card_eq_two.mp hp
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact ⟨b,by simp,by rw [erase_insert_of_ne h]; simp⟩
  · exact ⟨a,by simp,by simp [h]⟩

theorem readyTall {u : Finset (Fin (n + 2)) → ℝ} {P R : Finset (Fin (n + 2))}
    (ht : Tall u P) (hr : R.card = 2) (hd : Disjoint P R) : Ready u P R := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < R.card by omega)
  obtain ⟨y,hy,he⟩ := retain hr hx
  have h := ht x (disjoint_right.mp hd hx)
  exact ⟨Or.inr (Or.inr ⟨y,hy,by rw [he]; exact h.le⟩),
    fun z hz _ => Or.inl (ht z hz).le⟩

theorem readyTop {u : Finset (Fin (n + 2)) → ℝ} {P R : Finset (Fin (n + 2))}
    (hp : P.card = 2) {x : (Fin (n + 2))} (hx : x ∈ P)
    (hmax : ∀ z ∉ R, u {z} ≤ u {x}) (hweak : ¬Tall u R) : Ready u P R := by
  unfold Tall at hweak
  push Not at hweak
  obtain ⟨z,hz,hz'⟩ := hweak
  obtain ⟨y,hy,he⟩ := retain hp hx
  exact ⟨Or.inr (Or.inl ⟨y,hy,by rw [he]; exact hz'.trans (hmax z hz)⟩),
    fun t _ ht => Or.inr (Or.inl ⟨y,hy,by rw [he]; exact hmax t ht⟩)⟩

end Ef1SmallPairs

namespace Ef1SmallPairs
open Finset
variable {n : ℕ}

def Strong (v : (Fin n) → Finset (Fin (n + 2)) → ℝ) (P : Finset (Fin (n + 2))) : Prop := ∃ i, Tall (v i) P

theorem fresh (hn : 4 ≤ n) (S : Finset (Fin (n + 2))) (h : S.card ≤ 5) : ∃ x, x ∉ S := by
  by_contra! he
  have := card_le_card (show univ ⊆ S from fun x _ => he x)
  rw [card_univ,Fintype.card_fin] at this
  omega

theorem other (hn : 4 ≤ n) (i : (Fin n)) : ∃ j : (Fin n), j ≠ i := by
  let a : (Fin n) := ⟨0, by omega⟩
  let b : (Fin n) := ⟨1, by omega⟩
  by_cases h : a = i
  · exact ⟨b, h ▸ (show b ≠ a by simp [a,b])⟩
  exact ⟨a,h⟩

theorem best (hn : 4 ≤ n) (u : Finset (Fin (n + 2)) → ℝ) (P : Finset (Fin (n + 2))) (hp : P.card ≤ 5) :
    ∃ z ∉ P, ∀ w ∉ P, u {w} ≤ u {z} := by
  obtain ⟨x,hx⟩ := fresh hn P hp
  obtain ⟨z,hz,hh⟩ := exists_max_image (univ \ P) (fun y => u {y})
    ⟨x,by simp [hx]⟩
  exact ⟨z, (mem_sdiff.mp hz).2, fun w hw => hh w (by simp [hw])⟩

theorem away {P : Finset (Fin (n + 2))} {z w : (Fin (n + 2))} (hz : z ∉ P) (hw : w ∉ P) :
    Disjoint P {z,w} := by
  apply disjoint_right.mpr
  intro x hx
  rw [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl <;> assumption

variable {v : (Fin n) → Finset (Fin (n + 2)) → ℝ}

theorem unanimous (hn : 4 ≤ n)
    (hs : ∀ i (P : Finset (Fin (n + 2))), P.card ≤ 2 → v i P ≤ v i ∅)
    (hno : ¬ Solution v) {P : Finset (Fin (n + 2))} (hp : P.card = 2) (h : Strong v P)
    (j : (Fin n)) : Tall (v j) P := by
  obtain ⟨i,hi⟩ := h
  by_contra hj
  have hij : i ≠ j := by rintro rfl; exact hj hi
  obtain ⟨z,hz,hmax⟩ := best hn (v j) P (by omega)
  obtain ⟨w,hw⟩ := fresh hn (insert z P) (by have := card_insert_le z P; omega)
  rw [mem_insert,not_or] at hw
  have hr : ({z,w} : Finset (Fin (n + 2))).card = 2 := card_eq_two.mpr ⟨z,w,(Ne.symm hw.1),rfl⟩
  have hd := away hz hw.2
  exact hno (pairs hs hij hp hr hd (readyTall hi hr hd)
    (readyTop hr (by simp : z ∈ ({z,w} : Finset (Fin (n + 2)))) hmax hj))

theorem intersecting (hn : 4 ≤ n)
    (hs : ∀ i (P : Finset (Fin (n + 2))), P.card ≤ 2 → v i P ≤ v i ∅)
    (hno : ¬ Solution v) {P R : Finset (Fin (n + 2))} (hp : P.card = 2) (hr : R.card = 2)
    (h : Strong v P) (g : Strong v R) : ¬ Disjoint P R := by
  intro hd
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := other hn i
  exact hno (pairs hs hj.symm hp hr hd (readyTall hi hr hd)
    (readyTall (unanimous hn hs hno hr g j) hp hd.symm))

theorem star (hn : 4 ≤ n)
    (hs : ∀ i (P : Finset (Fin (n + 2))), P.card ≤ 2 → v i P ≤ v i ∅)
    (hno : ¬ Solution v) :
    ∃ q : (Fin (n + 2)), ∀ t ≠ q, Strong v {q,t} := by
  let i : (Fin n) := ⟨0,by omega⟩
  obtain ⟨j,hj⟩ := other hn i
  obtain ⟨x,_,hx⟩ := best hn (v i) ∅ (by simp)
  have spokes (P : Finset (Fin (n + 2))) (hp : P.card = 2) (hxp : x ∈ P) (h : ¬Strong v P) :
      ∃ z ∉ P, ∀ w ∉ P, w ≠ z → Strong v {z,w} := by
    obtain ⟨z,hz,hmax⟩ := best hn (v j) P (by omega)
    refine ⟨z,hz,fun w hw hwz => ?_⟩
    by_contra h'
    have hr : ({z,w} : Finset (Fin (n + 2))).card = 2 := card_eq_two.mpr ⟨z,w,hwz.symm,rfl⟩
    exact hno (pairs hs hj.symm hp hr (away hz hw)
      (readyTop hp hxp (fun u _ => hx u (by simp)) (fun g => h' ⟨i,g⟩))
      (readyTop hr (by simp : z ∈ ({z,w} : Finset (Fin (n + 2)))) hmax (fun g => h ⟨j,g⟩)))
  by_cases hall : ∀ t ≠ x, Strong v {x,t}
  · exact ⟨x,hall⟩
  push Not at hall
  obtain ⟨y,hy,hxy⟩ := hall
  let P : Finset (Fin (n + 2)) := {x,y}
  have hp : P.card = 2 := card_eq_two.mpr ⟨x,y,hy.symm,rfl⟩
  obtain ⟨q,hq,hsp⟩ := spokes P hp (by simp [P]) hxy
  have onlyQ (R : Finset (Fin (n + 2))) (hr : R.card = 2) (hqr : q ∉ R) : ¬Strong v R := by
    intro hr'
    obtain ⟨w,hw⟩ := fresh hn (insert q (P ∪ R)) (by
      have := card_insert_le q (P ∪ R)
      have := card_union_le P R
      omega)
    simp only [mem_insert,mem_union,not_or] at hw
    have hw' : ({q,w} : Finset (Fin (n + 2))).card = 2 := card_eq_two.mpr ⟨q,w,(Ne.symm hw.1),rfl⟩
    exact intersecting hn hs hno hr hw' hr' (hsp w hw.2.1 hw.1) (away hqr hw.2.2)
  have force (R : Finset (Fin (n + 2))) (hr : R.card = 2) (hxr : x ∈ R) (h : ¬Strong v R) :
      q ∉ R ∧ ∀ w ∉ R, w ≠ q → Strong v {q,w} := by
    obtain ⟨z,hz,hz'⟩ := spokes R hr hxr h
    have ez : z = q := by
      by_contra hne
      obtain ⟨w,hw⟩ := fresh hn (insert q (insert z R)) (by
        have := card_insert_le q (insert z R)
        have := card_insert_le z R
        omega)
      simp only [mem_insert,not_or] at hw
      exact onlyQ {z,w} (card_eq_two.mpr ⟨z,w,(Ne.symm hw.2.1),rfl⟩)
        (by simp [(Ne.symm hne),(Ne.symm hw.1)]) (hz' w hw.2.2 hw.2.1)
    exact ez ▸ And.intro hz hz'
  have hqx : q ≠ x := by intro e; exact hq (by simp [P,e])
  refine ⟨q,fun t ht => ?_⟩
  by_cases htx : t = x
  · subst t
    by_contra h
    exact (force {q,x} (card_eq_two.mpr ⟨q,x,hqx,rfl⟩) (by simp) h).1 (by simp)
  obtain ⟨w,hw⟩ := fresh hn (insert t (insert q P)) (by
    have := card_insert_le t (insert q P)
    have := card_insert_le q P
    omega)
  simp only [P,mem_insert,mem_singleton,not_or] at hw
  have hw' : ({x,w} : Finset (Fin (n + 2))).card = 2 := card_eq_two.mpr ⟨x,w,(Ne.symm hw.2.2.1),rfl⟩
  exact (force {x,w} hw' (by simp) (onlyQ _ hw' (by simp [hqx,(Ne.symm hw.2.1)]))).2
    t (by simp [htx,(Ne.symm hw.1)]) ht

end Ef1SmallPairs

theorem ef1_pair_obstruction_forces_star {n : ℕ} (hn : 4 ≤ n)
    (v : (Fin n) → Finset (Fin (n + 2)) → ℝ)
    (hs : ∀ i (P : Finset (Fin (n + 2))), P.card ≤ 2 → v i P ≤ v i ∅)
    (hno : ¬ ∃ a : (Fin (n + 2)) → (Fin n), ∀ i j : (Fin n),
      let A : (Fin n) → Finset (Fin (n + 2)) := fun k => Finset.univ.filter (fun g => a g = k)
      v i (A j) ≤ v i (A i) ∨
        ∃ g ∈ A i ∪ A j, v i ((A j).erase g) ≤ v i ((A i).erase g)) :
    ∃ q : (Fin (n + 2)), ∀ t ≠ q, ∀ i : (Fin n),
      (∀ z ∉ ({q,t} : Finset (Fin (n + 2))), v i {z} < v i {q,t}) ∧
      ∀ P : Finset (Fin (n + 2)), P.card = 2 → q ∉ P → t ∉ P →
        (∀ z ≠ q, v i {z} ≤ v i {t} ∨ ∃ w ∈ P, v i {z} ≤ v i {w}) → v i P < v i {t} := by
  obtain ⟨q,hq⟩ := Ef1SmallPairs.star hn hs hno
  refine ⟨q,fun t ht i => ?_⟩
  have hr : ({q,t} : Finset (Fin (n + 2))).card = 2 := Finset.card_eq_two.mpr ⟨q,t,ht.symm,rfl⟩
  have tall := Ef1SmallPairs.unanimous hn hs hno hr (hq t ht)
  refine ⟨tall i,?_⟩
  intro P hp hqp htp hbest
  by_contra! h
  obtain ⟨j,hj⟩ := Ef1SmallPairs.other hn i
  have hd := Ef1SmallPairs.away hqp htp
  apply hno
  apply Ef1SmallPairs.pairs hs hj.symm hp hr hd _ (Ef1SmallPairs.readyTall (tall j) hp hd.symm)
  refine ⟨Or.inr (Or.inr ⟨q,by simp,by simpa [ht.symm] using h⟩),?_⟩
  intro z _ hz
  rcases hbest z (by intro e; exact hz (by simp [e])) with h'|⟨w,hw,h'⟩
  · exact Or.inl (h'.trans h)
  obtain ⟨y,hy,he⟩ := Ef1SmallPairs.retain hp hw
  exact Or.inr (Or.inl ⟨y,hy,by rwa [he]⟩)
