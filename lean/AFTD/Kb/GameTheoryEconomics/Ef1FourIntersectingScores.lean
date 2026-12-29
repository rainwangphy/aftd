import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.Ef1FourCommonThreeBinary
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ef1_four_intersecting_scores

Topic: fair_division   Node: 3a203e5f61df

Provenance: original. Related work: Original. Related work: OP-4560, Open Question 1 in https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. The paper proves EF1 for three arbitrary agents. For four agents see also https://rainwangphy.github.io/aftd-platform/blog/2026-12-27-op-4560-9/ for three agreeing rankings and a binary fourth.

Fix any finite item set. Three real set valuations agree outside a pairwise intersecting family, with arbitrary disagreement inside it. A fourth valuation takes at most two values. Impose the following condition for every pair of ordinary agents i and j and item x in G. If j scores G below i, but scores G without x above both the score of i at G and that of i at G without x, then adding x to any bundle cannot lower the fourth valuation. An EF1 allocation exists with at most one erasure total per comparison. In particular the condition holds if the fourth valuation is nondecreasing, or if deleting an item never takes one disagreement to another.
-/

namespace EfMed
open Finset EfVacant
abbrev Idx := Fin 4
variable {m : ℕ}

def loss (u : Bag m → ℝ) (X Y : Bag m) : Prop :=
  (∀ T, Short T X → u T < u Y) ∧ (∀ T, Short T Y → u X < u T)

lemma loss.raw {u : Bag m → ℝ} {X Y} (h : loss u X Y) : u X < u Y :=
  h.1 _ (.inl rfl)

lemma loss.trans {u : Bag m → ℝ} {X Y Z} (h : loss u X Y) (e : loss u Y Z) :
    loss u X Z := ⟨fun _ t => (h.1 _ t).trans e.raw,fun _ t => h.raw.trans (e.2 _ t)⟩

lemma passing {u : Bag m → ℝ} {X Y} (d : Disjoint X Y) :
    Test u X Y ↔ ¬loss u X Y := by
  rw [test_iff d,loss,not_and_or]
  push Not
  exact or_comm

def accept (u : Bag m → ℝ) (A : Idx → Bag m) (s : Idx) :=
  ∀ t, ¬loss u (A s) (A t)

def Full (A : Idx → Bag m) := ∀ x, ∃! j, x ∈ A j

lemma Full.dis {A : Idx → Bag m} (ha : Full A) {s t} (ne : s ≠ t) :
    Disjoint (A s) (A t) := disjoint_left.mpr fun x i j => ne ((ha x).unique i j)

def Goal (v : Idx → Bag m → ℝ) :=
  ∃ A : Idx → Bag m, Full A ∧ ∀ i j, Test (v i) (A i) (A j)

lemma apply_perm {v : Idx → Bag m → ℝ} {A : Idx → Bag m} (ha : Full A)
    (p : Equiv.Perm Idx) (ok : ∀ i, accept (v i) A (p i)) : Goal v := by
  refine ⟨A ∘ p,?_,?_⟩
  · intro x
    obtain ⟨j,hj,h⟩ := ha x
    refine ⟨p.symm j,by simpa using hj,fun k hk => ?_⟩
    exact p.injective (by rw [p.apply_symm_apply]; exact h _ hk)
  intro i j
  by_cases e : i = j
  · subst j
    exact .inl le_rfl
  exact (passing (ha.dis (p.injective.ne e))).mpr (ok i _)

structure Scale (v : Idx → Bag m → ℝ) (w : Bag m → ℝ) (b : ℝ) : Prop where
  below : ∀ X i j, i ≠ 3 → j ≠ 3 → i ≠ j → v i X ≤ w X ∨ v j X ≤ w X
  above : ∀ X, v 3 X ≠ b → ∀ i j, i ≠ 3 → j ≠ 3 → i ≠ j → w X ≤ v i X ∨ w X ≤ v j X
  high : ∀ X, v 3 X = b → ∀ i, i ≠ 3 → v i X ≤ w X
  cap : ∀ X, ∃ i, i ≠ 3 ∧ w X ≤ v i X

lemma scale_exists (v : Idx → Bag m → ℝ) (b : ℝ) : ∃ w, Scale v w b := by
  classical
  let p (X : Bag m) := max (v 0 X) (max (v 1 X) (v 2 X))
  let r (X : Bag m) := max (min (v 0 X) (v 1 X)) (min (max (v 0 X) (v 1 X)) (v 2 X))
  let w (X : Bag m) := if v 3 X = b then p X else r X
  have top (X) (e : v 3 X = b) (i : Idx) (i3 : i ≠ 3) : v i X ≤ w X := by
    simp only [w,if_pos e,p,le_max_iff]
    fin_cases i <;> simp_all only [Fin.reduceFinMk, ne_eq, le_refl, true_or, or_true, not_true_eq_false]
  refine ⟨w,?_,?_,top,?_⟩
  · intro X i j i3 j3 ij
    by_cases e : v 3 X = b
    · exact .inl (top _ e _ i3)
    simp only [w,if_neg e,r,le_max_iff,le_min_iff]
    fin_cases i <;> fin_cases j <;> simp_all <;> grind
  · intro X e i j i3 j3 ij
    simp only [w,if_neg e,r,max_le_iff,min_le_iff]
    fin_cases i <;> fin_cases j <;> simp_all <;> grind
  intro X
  have h : w X ≤ v 0 X ∨ w X ≤ v 1 X ∨ w X ≤ v 2 X := by
    rw [← le_max_iff,← le_max_iff]
    simp only [w,r,p]
    split <;> grind
  rcases h with h|h|h
  · exact ⟨0,by decide,h⟩
  · exact ⟨1,by decide,h⟩
  exact ⟨2,by decide,h⟩

end EfMed

namespace EfMed

/- After assigning o to the outsider, columns a and b each have at least
   two neighbors. The remaining column q has a neighbor, and no row can
   miss both a and q. These are the three-row marriage conditions. -/
private lemma arrange (R : Fin 4 → Fin 4 → Prop) (q a b o : Fin 4)
    (qa : q ≠ a) (qb : q ≠ b) (qo : q ≠ o)
    (ab : a ≠ b) (ao : a ≠ o) (bo : b ≠ o) (out : R 3 o)
    (hq : R 0 q ∨ R 1 q ∨ R 2 q)
    (ha : ∀ i k, i ≠ 3 → k ≠ 3 → i ≠ k → R i a ∨ R k a)
    (hb : ∀ i k, i ≠ 3 → k ≠ 3 → i ≠ k → R i b ∨ R k b)
    (turn : ∀ i, i ≠ 3 → ¬ R i a → R i q) :
    ∃ p : Equiv.Perm (Fin 4), ∀ i, R i (p i) := by
  by_contra bad
  have veto (x y z : Fin 4) (xy : x ≠ y) (xz : x ≠ z) (xo : x ≠ o)
      (yz : y ≠ z) (yo : y ≠ o) (zo : z ≠ o) :
      R 0 x → R 1 y → R 2 z → False := by
    intro h₀ h₁ h₂
    let f : Fin 4 → Fin 4 := ![x,y,z,o]
    have inj : Function.Injective f := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [f,xy,xz,xo,yz,yo,zo,xy.symm,xz.symm,xo.symm,yz.symm,yo.symm,zo.symm]
    apply bad
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), ?_⟩
    intro i
    change R i (f i)
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact out
  have n₁ := veto q a b qa qb qo ab ao bo
  have n₂ := veto q b a qb qa qo ab.symm bo ao
  have n₃ := veto a q b qa.symm ab ao qb qo bo
  have n₄ := veto b q a qb.symm ab.symm bo qa qo ao
  have n₅ := veto a b q ab qa.symm ao qb.symm bo qo
  have n₆ := veto b a q ab.symm qb.symm bo qa.symm ao qo
  have a₀ := ha 1 2 (by decide) (by decide) (by decide)
  have a₁ := ha 0 2 (by decide) (by decide) (by decide)
  have a₂ := ha 0 1 (by decide) (by decide) (by decide)
  have b₀ := hb 1 2 (by decide) (by decide) (by decide)
  have b₁ := hb 0 2 (by decide) (by decide) (by decide)
  have b₂ := hb 0 1 (by decide) (by decide) (by decide)
  have t₀ := turn 0 (by decide)
  have t₁ := turn 1 (by decide)
  have t₂ := turn 2 (by decide)
  clear veto bad ha hb turn
  rcases hq with h | h | h <;> grind only

lemma seat (R : Fin 4 → Fin 4 → Prop) (q : Fin 4) (out : R 3 3)
    (plenty : ∀ j, j ≠ q → j ≠ 3 → ∀ i k, i ≠ 3 → k ≠ 3 → i ≠ k → R i j ∨ R k j)
    (turn : ∀ j, j ≠ q → j ≠ 3 → ∀ i, i ≠ 3 → ¬ R i j → R i q)
    (ifspare : q = 3 → (∀ i j, i ≠ 3 → j ≠ 3 → R i j) ∨ ∃ t, t ≠ 3 ∧ R 3 t)
    (ifheld : q ≠ 3 → ∃ i, i ≠ 3 ∧ R i q) :
    ∃ p : Equiv.Perm (Fin 4), ∀ i, R i (p i) := by
  by_cases full : ∀ i j, i ≠ 3 → j ≠ 3 → R i j
  · refine ⟨Equiv.refl _, fun i => ?_⟩
    change R i i
    by_cases hi : i = 3
    · subst i
      exact out
    exact full i i hi hi
  have held : ∃ i, i ≠ 3 ∧ R i q := by
    by_cases e : q = 3
    · push Not at full
      obtain ⟨i,j,hi,hj,hij⟩ := full
      exact ⟨i,hi,turn j (by rwa [e]) hj i hi hij⟩
    exact ifheld e
  have hq : R 0 q ∨ R 1 q ∨ R 2 q := by
    obtain ⟨i,hi,h⟩ := held
    fin_cases i
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact (hi rfl).elim
  have outside : ∃ o, q ≠ o ∧ (q = 3 ∨ o = 3) ∧ R 3 o := by
    by_cases e : q = 3
    · obtain ⟨o,ho,ro⟩ := (ifspare e).resolve_left full
      exact ⟨o,by rw [e]; exact ho.symm,.inl e,ro⟩
    exact ⟨3,e,.inr rfl,out⟩
  obtain ⟨o,qo,h3,ro⟩ := outside
  have rest : ∀ x y : Fin 4, x ≠ y → ∃ a b : Fin 4,
      a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ a ≠ b := by decide
  obtain ⟨a,b,aq,ao,bq,bo,ab⟩ := rest q o qo
  have a3 : a ≠ 3 := h3.elim (fun e => e ▸ aq) (fun e => e ▸ ao)
  have b3 : b ≠ 3 := h3.elim (fun e => e ▸ bq) (fun e => e ▸ bo)
  exact arrange R q a b o aq.symm bq.symm qo ab ao bo ro hq
    (plenty a aq a3) (plenty b bq b3) (turn a aq a3)

end EfMed

namespace EfMed
open Finset EfVacant

/-- Transfer x from G to U, assigning Y, G minus x, and Z to i, j, and k. -/
lemma repair {m : ℕ} (i j k h : Bag m → ℝ) (G Y Z U : Bag m) (x : Fin m)
    (hx : x ∈ G) (gy : Disjoint G Y) (gz : Disjoint G Z) (gu : Disjoint G U)
    (mono : ∀ W, h W ≤ h (insert x W)) (hG : Test h U G) (hY : Test h U Y) (hZ : Test h U Z)
    (iT : i (G.erase x) ≤ i Y) (iZ : Test i Y Z) (iU : i U ≤ i Y)
    (jY : j Y ≤ j (G.erase x)) (jZ : ∃ L, Short L Z ∧ j L ≤ j (G.erase x))
    (jU : j U ≤ j (G.erase x)) (kT : k (G.erase x) ≤ k Z)
    (kY : k Y ≤ k Z) (kU : k U ≤ k Z) :
    ∀ X ∈ ([G.erase x, Y, Z, insert x U] : List (Bag m)),
      Test i Y X ∧ Test j (G.erase x) X ∧ Test k Z X ∧ Test h (insert x U) X := by
  -- A former erasure for h still works if its item is present.
  have shrink (W : Bag m) : h (W.erase x) ≤ h W := by
    by_cases e : x ∈ W
    · simpa [insert_erase e] using mono (W.erase x)
    rw [erase_eq_of_notMem e]
  have grow (B B' : Bag m) (sub : B' = B ∨ B' = B.erase x) (ok : Test h U B) :
      Test h (insert x U) B' := by
    have le (g : Fin m) : h (U.erase g) ≤ h ((insert x U).erase g) := by
      by_cases e : g = x
      · subst g
        rw [erase_insert (disjoint_left.mp gu hx),erase_eq_of_notMem (disjoint_left.mp gu hx)]
      rw [erase_insert_of_ne (Ne.symm e)]
      exact mono _
    rcases ok with raw | ⟨g, _, e⟩
    · apply Or.inl
      rcases sub with a|a
      · rw [a]; exact raw.trans (mono _)
      rw [a]; exact (shrink B).trans (raw.trans (mono _))
    have l : h (B'.erase g) ≤ h ((insert x U).erase g) := by
      rcases sub with a|a
      · rw [a]; exact e.trans (le _)
      rw [a,erase_right_comm]
      exact (shrink _).trans (e.trans (le _))
    by_cases hg : g ∈ insert x U ∪ B'
    · exact .inr ⟨g, hg, l⟩
    simp only [mem_union, not_or] at hg
    rw [erase_eq_of_notMem hg.1, erase_eq_of_notMem hg.2] at l
    exact .inl l
  -- The other three observers can erase the newly arrived item.
  have drop (v : Bag m → ℝ) (A : Bag m) (ha : x ∉ A) (le : v U ≤ v A) :
      Test v A (insert x U) := by
    refine .inr ⟨x, mem_union_right _ (mem_insert_self _ _), ?_⟩
    rwa [erase_insert (disjoint_left.mp gu hx), erase_eq_of_notMem ha]
  have tz : Disjoint (G.erase x) Z := gz.mono_left (erase_subset _ _)
  have jPass : Test j (G.erase x) Z := (test_iff tz).mpr (.inl jZ)
  intro X hX
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
  rcases hX with a | a | a | a <;> rw [a]
  · exact ⟨.inl iT, .inl le_rfl, .inl kT, grow G (G.erase x) (.inr rfl) hG⟩
  · exact ⟨.inl le_rfl, .inl jY, .inl kY, grow Y Y (.inl rfl) hY⟩
  · exact ⟨iZ, jPass, .inl le_rfl, grow Z Z (.inl rfl) hZ⟩
  exact ⟨drop i Y (disjoint_left.mp gy hx) iU, drop j (G.erase x) (by simp) jU,
    drop k Z (disjoint_left.mp gz hx) kU, .inl le_rfl⟩

end EfMed

namespace EfMed
open Finset EfVacant

/-- Transfer x from G to U and seat the four observers on the tested bundles. -/
lemma rebuild {m : ℕ} (v : Fin 4 → Bag m → ℝ) (i j k : Fin 4)
    (ine : i ≠ 3) (jne : j ≠ 3) (kne : k ≠ 3)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (G Y Z U : Bag m) (x : Fin m) (hx : x ∈ G)
    (gy : Disjoint G Y) (gz : Disjoint G Z) (gu : Disjoint G U)
    (yz : Disjoint Y Z) (yu : Disjoint Y U) (zu : Disjoint Z U)
    (cov : ∀ a, a ∈ G ∨ a ∈ Y ∨ a ∈ Z ∨ a ∈ U)
    (ok : ∀ X ∈ ([G.erase x, Y, Z, insert x U] : List (Bag m)),
      Test (v i) Y X ∧ Test (v j) (G.erase x) X ∧
      Test (v k) Z X ∧ Test (v 3) (insert x U) X) :
    ∃ A : Fin 4 → Bag m, (∀ a, ∃! s, a ∈ A s) ∧ ∀ p r, Test (v p) (A p) (A r) := by
  have slots : ∀ s : Fin 4, s = i ∨ s = j ∨ s = k ∨ s = 3 :=
    (show ∀ a b c : Fin 4, a ≠ 3 → b ≠ 3 → c ≠ 3 → a ≠ b → a ≠ c → b ≠ c →
      ∀ s : Fin 4, s = a ∨ s = b ∨ s = c ∨ s = 3 by decide) i j k ine jne kne ij ik jk
  let A (s : Fin 4) : Bag m :=
    if s = i then Y else if s = j then G.erase x else if s = k then Z else insert x U
  have Ai : A i = Y := by simp [A]
  have Aj : A j = G.erase x := by simp [A, ij.symm]
  have Ak : A k = Z := by simp [A, ik.symm, jk.symm]
  have At : A 3 = insert x U := by simp [A, ine.symm, jne.symm, kne.symm]
  refine ⟨A, ?_, ?_⟩
  · let owner (a : Fin m) : Fin 4 :=
      if a ∈ Y then i else if a ∈ Z then k else if a ∈ G.erase x then j else 3
    have owns (a : Fin m) (s : Fin 4) (ha : a ∈ A s) : s = owner a := by
      rcases slots s with h | h | h | h
      · rw [h, Ai] at ha
        simp only [h, owner, if_pos ha]
      · rw [h, Aj] at ha
        have hg := (mem_erase.mp ha).2
        simp only [h, owner, if_neg (disjoint_left.mp gy hg),
          if_neg (disjoint_left.mp gz hg), if_pos ha]
      · rw [h, Ak] at ha
        simp only [h, owner, if_neg (disjoint_right.mp yz ha), if_pos ha]
      · rw [h, At] at ha
        rcases mem_insert.mp ha with rfl | hu
        · simp [h, owner, disjoint_left.mp gy hx, disjoint_left.mp gz hx]
        · have ng : a ∉ G.erase x := fun he => disjoint_left.mp gu (mem_erase.mp he).2 hu
          simp only [h, owner, if_neg (disjoint_right.mp yu hu),
            if_neg (disjoint_right.mp zu hu), if_neg ng]
    intro a
    have placed : ∃ s, a ∈ A s := by
      by_cases h : a = x
      · exact ⟨3, by rw [At, h]; exact mem_insert_self _ _⟩
      rcases cov a with hg | hy | hz | hu
      · exact ⟨j, by rw [Aj]; exact mem_erase.mpr ⟨h, hg⟩⟩
      · exact ⟨i, by rwa [Ai]⟩
      · exact ⟨k, by rwa [Ak]⟩
      · exact ⟨3, by rw [At]; exact mem_insert.mpr (.inr hu)⟩
    obtain ⟨s, hs⟩ := placed
    exact ⟨s, hs, fun t ht => (owns a t ht).trans (owns a s hs).symm⟩
  · intro p r
    have hr : A r ∈ ([G.erase x, Y, Z, insert x U] : List (Bag m)) := by
      rcases slots r with h | h | h | h
      · simp [h, Ai]
      · simp [h, Aj]
      · simp [h, Ak]
      · simp [h, At]
    obtain ⟨hi, hj, hk, ht⟩ := ok _ hr
    rcases slots p with h | h | h | h
    · rwa [h, Ai]
    · rwa [h, Aj]
    · rwa [h, Ak]
    · rwa [h, At]

end EfMed

namespace EfMed
open Finset EfVacant
variable {m : ℕ} {v : Idx → Bag m → ℝ} {w : Bag m → ℝ} {A : Idx → Bag m}
  {q : Idx} {b : ℝ} {D : Set (Bag m)}

def Regular (A : Idx → Bag m) (q : Idx) (v : Idx → Bag m → ℝ) (w : Bag m → ℝ) :=
  ∀ s, s ≠ q → ∀ i, i ≠ 3 → ∀ T, Short T (A s) → v i T = w T

def Common (v : Idx → Bag m → ℝ) (D : Set (Bag m)) :=
  ∀ X, X ∉ D → ∀ i j, i ≠ 3 → j ≠ 3 → v i X = v j X

lemma agree (sc : Scale v w b) (share : Common v D) {T} (free : T ∉ D)
    (i) (hi : i ≠ 3) : v i T = w T := by
  obtain ⟨j,hj,cap⟩ := sc.cap T
  apply le_antisymm _ (cap.trans (share _ free _ _ hj hi).le)
  rcases sc.below T 0 1 (by decide) (by decide) (by decide) with e|e
  · exact (share _ free _ _ hi (show (0 : Idx) ≠ 3 by decide)).le.trans e
  exact (share _ free _ _ hi (show (1 : Idx) ≠ 3 by decide)).le.trans e

lemma short_sub {X T : Bag m} (s : Short T X) : T ⊆ X := by
  rcases s with rfl|⟨x,hx,rfl⟩
  · exact Subset.rfl
  exact erase_subset _ _

lemma single (sc : Scale v w b) (share : Common v D)
    (meet : ∀ X ∈ D, ∀ Y ∈ D, ¬ Disjoint X Y) (ha : Full A) :
    ∃ q, Regular A q v w := by
  by_cases h : ∃ q T, Short T (A q) ∧ T ∈ D
  · obtain ⟨q,T,st,td⟩ := h
    refine ⟨q,fun s hs i hi U su => agree sc share (fun ud => ?_) i hi⟩
    exact meet U ud T td ((ha.dis hs).mono (short_sub su) (short_sub st))
  exact ⟨3,fun s _ i hi U su => agree sc share (fun ud => h ⟨s,U,su,ud⟩) i hi⟩

lemma best (f : Idx → ℝ) : ∃ i, i ≠ (3 : Idx) ∧ ∀ j, j ≠ (3 : Idx) → f j ≤ f i := by
  obtain ⟨i,hi,h⟩ := exists_max_image (univ.erase 3) f
    ⟨0,by simp⟩
  exact ⟨i,(mem_erase.mp hi).1,fun j e => h j (by simp [e])⟩

lemma regular_loss (reg : Regular A q v w) {s t i} (sq : s ≠ q) (tq : t ≠ q)
    (hi : i ≠ 3) : loss (v i) (A s) (A t) ↔ loss w (A s) (A t) := by
  have rs := reg s sq i hi
  have rt := reg t tq i hi
  constructor
  · intro h
    refine ⟨fun X hx => ?_,fun X hx => ?_⟩
    · rw [← rs _ hx,← rt _ (.inl rfl)]
      exact h.1 _ hx
    rw [← rt _ hx,← rs _ (.inl rfl)]
    exact h.2 _ hx
  intro h
  refine ⟨fun X hx => ?_,fun X hx => ?_⟩
  · rw [rs _ hx,rt _ (.inl rfl)]
    exact h.1 _ hx
  rw [rt _ hx,rs _ (.inl rfl)]
  exact h.2 _ hx

lemma rejected {s} (reg : Regular A q v w) (sq : s ≠ q) (ok : accept w A s)
    {i} (hi : i ≠ 3) (h : ¬accept (v i) A s) : loss (v i) (A s) (A q) := by
  by_contra no
  apply h
  intro t e
  by_cases tq : t = q
  · exact no (tq ▸ e)
  exact ok t ((regular_loss reg sq tq hi).mp e)

lemma initial (sc : Scale v w b) (reg : Regular A q v w)
    (bottom : ∀ X, v 3 X ≠ b → ∀ Y, v 3 X ≤ v 3 Y)
    (good : ∀ s, s ≠ 3 → accept w A s) (out : accept (v 3) A 3)
    (ha : Full A) (bad : ¬Goal v) :
    q ≠ 3 ∧ (∀ i, i ≠ 3 → ¬accept (v i) A q) ∧
      ∀ s, s ≠ q → s ≠ 3 → ∀ i, i ≠ 3 → accept (v i) A s := by
  have turn (s) (sq : s ≠ q) (s3 : s ≠ 3) (i) (hi : i ≠ 3)
      (h : ¬accept (v i) A s) : accept (v i) A q := by
    have r := rejected reg sq (good s s3) hi h
    intro t e
    by_cases tq : t = q
    · subst t
      exact lt_irrefl _ e.raw
    exact good s s3 t ((regular_loss reg sq tq hi).mp (r.trans e))
  have must (ifheld : q ≠ 3 → ∃ i, i ≠ 3 ∧ accept (v i) A q) : False := by
    apply bad
    suffices ∃ p : Equiv.Perm Idx, ∀ i, accept (v i) A (p i) by
      obtain ⟨p,hp⟩ := this
      exact apply_perm ha p hp
    apply seat (fun i s => accept (v i) A s) q out _ turn _ ifheld
    · intro s sq s3 i j hi hj ij
      by_contra! e
      have ri := rejected reg sq (good s s3) hi e.1
      have rj := rejected reg sq (good s s3) hj e.2
      apply good s s3 q
      refine ⟨fun T hT => ?_,fun T hT => ?_⟩
      · rcases sc.below (A q) i j hi hj ij with le|le
        · rw [← reg s sq i hi _ hT]
          exact (ri.1 _ hT).trans_le le
        rw [← reg s sq j hj _ hT]
        exact (rj.1 _ hT).trans_le le
      rcases sc.below T i j hi hj ij with le|le
      · rw [← reg s sq i hi _ (.inl rfl)]
        exact (ri.2 _ hT).trans_le le
      rw [← reg s sq j hj _ (.inl rfl)]
      exact (rj.2 _ hT).trans_le le
    intro e
    by_cases h : ∃ T, Short T (A q) ∧ v 3 T ≠ b
    · obtain ⟨T,st,lt⟩ := h
      obtain ⟨i,hi,f⟩ := best (fun i => v 3 (A i))
      right
      refine ⟨i,hi,fun j r => ?_⟩
      by_cases j3 : j = 3
      · subst j
        rw [e] at st
        exact (r.2 T st).not_ge (bottom T lt _)
      exact r.raw.not_ge (f _ j3)
    left
    intro i s hi s3
    have sq : s ≠ q := by rwa [e]
    by_contra n
    have r := rejected reg sq (good s s3) hi n
    have le (T) (ht : Short T (A q)) : v i T ≤ w T :=
      sc.high _ (by by_contra a; exact h ⟨T,ht,a⟩) i hi
    apply good s s3 q
    refine ⟨fun T ht => ?_, fun T ht => ?_⟩
    · rw [← reg s sq i hi _ ht]
      exact (r.1 T ht).trans_le (le _ (.inl rfl))
    rw [← reg s sq i hi _ (.inl rfl)]
    exact (r.2 T ht).trans_le (le T ht)
  have ne : q ≠ 3 := fun e => must (fun h => (h e).elim)
  have none (i) (hi : i ≠ 3) : ¬accept (v i) A q :=
    fun f => must (fun _ => ⟨i,hi,f⟩)
  exact ⟨ne,none,fun s sq s3 i hi => by
    by_contra n
    exact none i hi (turn s sq s3 i hi n)⟩
end EfMed

namespace EfMed
open Finset EfVacant
variable {m : ℕ} {v : Idx → Bag m → ℝ} {w : Bag m → ℝ} {A : Idx → Bag m}
  {q : Idx} {b : ℝ}

lemma short_max (X : Bag m) (f : Bag m → ℝ) :
    ∃ T, Short T X ∧ ∀ Z, Short Z X → f Z ≤ f T := by
  classical
  let C := insert X (X.image fun g => X.erase g)
  have cm (Z) : Z ∈ C ↔ Short Z X := by
    simp only [C,mem_insert,mem_image,Short]
    simp [eq_comm]
  obtain ⟨T,t,le⟩ := exists_max_image C f (insert_nonempty ..)
  exact ⟨T,(cm _).mp t,fun Z s => le Z ((cm _).mpr s)⟩

lemma dual (P Q : Idx → Prop)
    (a : ∀ i j, i ≠ 3 → j ≠ 3 → i ≠ j → P i ∨ P j)
    (c : ∀ i j, i ≠ 3 → j ≠ 3 → i ≠ j → Q i ∨ Q j) :
    ∃ i, i ≠ 3 ∧ P i ∧ Q i := by
  by_contra! h
  have p01 := a 0 1 (by decide) (by decide) (by decide)
  have p12 := a 1 2 (by decide) (by decide) (by decide)
  have p02 := a 0 2 (by decide) (by decide) (by decide)
  have q01 := c 0 1 (by decide) (by decide) (by decide)
  have q12 := c 1 2 (by decide) (by decide) (by decide)
  have q02 := c 0 2 (by decide) (by decide) (by decide)
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  clear a c h
  grind only

lemma crown (sc : Scale v w b) (reg : Regular A q v w)
    (bound : ∀ X, v 3 X ≤ b) (gq : accept w A q)
    (none : ∀ i, i ≠ 3 → ¬accept (v i) A q) : accept (v 3) A q := by
  obtain ⟨T,st,le⟩ := short_max (A q) w
  intro s r
  have low (X) (sx : Short X (A q)) : v 3 X ≠ b :=
    (lt_of_lt_of_le (r.1 _ sx) (bound _)).ne
  obtain ⟨i,hi,raw,short⟩ := dual (fun i => w (A q) ≤ v i (A q)) (fun i => w T ≤ v i T)
    (sc.above _ (low _ (.inl rfl))) (sc.above _ (low _ st))
  apply none i hi
  intro j e
  by_cases jq : j = q
  · subst j
    exact lt_irrefl _ e.raw
  have a := reg j jq i hi
  apply gq j
  refine ⟨fun X sx => ?_,fun X sx => ?_⟩
  · rw [← a _ (.inl rfl)]
    exact ((le X sx).trans short).trans_lt (e.1 _ st)
  rw [← a _ sx]
  exact raw.trans_lt (e.2 _ sx)

lemma weak_spare (reg : Regular A q v w) (q3 : q ≠ 3) (pass : accept (v 3) A q)
    (none : ∀ i, i ≠ 3 → ¬accept (v i) A q)
    (yes : ∀ s, s ≠ q → s ≠ 3 → ∀ i, i ≠ 3 → accept (v i) A s)
    (ha : Full A) (bad : ¬Goal v) : ∃ r, r ≠ q ∧ r ≠ 3 ∧ loss w (A 3) (A r) := by
  have n : ¬accept (v q) A 3 := by
    intro h
    apply bad
    apply apply_perm ha (Equiv.swap q 3)
    intro i
    by_cases i3 : i = 3
    · subst i
      rwa [Equiv.swap_apply_right]
    by_cases iq : i = q
    · subst i
      rwa [Equiv.swap_apply_left]
    rw [Equiv.swap_apply_of_ne_of_ne iq i3]
    exact yes i iq i3 i i3
  unfold accept at n
  push Not at n
  obtain ⟨r,er⟩ := n
  have ext (s) (sq : s ≠ q) (e : loss (v q) (A 3) (A s)) :
      ∃ r, r ≠ q ∧ r ≠ 3 ∧ loss w (A 3) (A r) := by
    refine ⟨s,sq,?_,(regular_loss reg q3.symm sq q3).mp e⟩
    rintro rfl
    exact lt_irrefl _ e.raw
  by_cases rq : r = q
  · subst r
    have f := none q q3
    unfold accept at f
    push Not at f
    obtain ⟨t,et⟩ := f
    apply ext t _ (er.trans et)
    rintro rfl
    exact lt_irrefl _ et.raw
  exact ext r rq er

lemma defeat (reg : Regular A q v w) (q3 : q ≠ 3)
    (none : ∀ i, i ≠ 3 → ¬accept (v i) A q)
    {r} (rq : r ≠ q) (r3 : r ≠ 3) (h : loss w (A 3) (A r))
    (i : Idx) (hi : i ≠ 3) :
    ∃ s, s ≠ q ∧ s ≠ 3 ∧ (∀ X, Short X (A q) → v i X < w (A s)) ∧
      ∀ X, Short X (A s) → v i (A q) < w X := by
  have f := none i hi
  unfold accept at f
  push Not at f
  obtain ⟨t,et⟩ := f
  have ext : ∃ s, s ≠ q ∧ s ≠ 3 ∧ loss (v i) (A q) (A s) := by
    by_cases t3 : t = 3
    · subst t
      exact ⟨r,rq,r3,et.trans ((regular_loss reg q3.symm rq hi).mpr h)⟩
    refine ⟨t,?_,t3,et⟩
    rintro rfl
    exact lt_irrefl _ et.raw
  obtain ⟨s,sq,s3,e⟩ := ext
  refine ⟨s,sq,s3,fun X st => ?_,fun X st => ?_⟩
  · rw [← reg s sq i hi _ (.inl rfl)]
    exact e.1 _ st
  rw [← reg s sq i hi _ st]
  exact e.2 _ st
end EfMed

namespace EfMed
open Finset EfVacant
variable {m : ℕ} {v : Idx → Bag m → ℝ} {w : Bag m → ℝ} {A : Idx → Bag m}
  {q : Idx} {b : ℝ}

def Rising (v : Idx → Bag m → ℝ) :=
  ∀ (G : Bag m) (x : Fin m), x ∈ G → ∀ i j, i ≠ 3 → j ≠ 3 →
    v j G < v i G → v i G < v j (G.erase x) → v i (G.erase x) < v j (G.erase x) →
    ∀ W, v 3 W ≤ v 3 (insert x W)

lemma all_slots (q y z : Idx) (q3 : q ≠ 3) (y3 : y ≠ 3) (z3 : z ≠ 3)
    (yq : y ≠ q) (zq : z ≠ q) (yz : y ≠ z) :
    ∀ s, s = q ∨ s = y ∨ s = z ∨ s = 3 :=
  (show ∀ a b c : Fin 4, a ≠ 3 → b ≠ 3 → c ≠ 3 → b ≠ a → c ≠ a → b ≠ c →
    ∀ s : Fin 4, s = a ∨ s = b ∨ s = c ∨ s = 3 by decide) q y z q3 y3 z3 yq zq yz

lemma upper (v : Idx → Bag m → ℝ) (G : Bag m) :
    ∃ j, j ≠ 3 ∧ ∃ T, Short T G ∧ ∀ k, k ≠ 3 → ∀ S, Short S G → v k S ≤ v j T := by
  choose f hf h using fun i => short_max G (v i)
  obtain ⟨j,hj,e⟩ := best fun i => v i (f i)
  exact ⟨j,hj,f j,hf j,fun k hk S hs => (h _ _ hs).trans (e _ hk)⟩

set_option maxHeartbeats 600000 in
lemma fix (sc : Scale v w b) (reg : Regular A q v w) (up : Rising v)
    (ha : Full A) (out : accept (v 3) A 3)
    (good : ∀ s, s ≠ 3 → accept w A s)
    (q3 : q ≠ 3) (none : ∀ i, i ≠ 3 → ¬accept (v i) A q)
    (yes : ∀ s, s ≠ q → s ≠ 3 → ∀ i, i ≠ 3 → accept (v i) A s)
    {r} (rq : r ≠ q) (r3 : r ≠ 3) (weak : loss w (A 3) (A r)) : Goal v := by
  obtain ⟨i,hi,maxi⟩ := best fun i => v i (A q)
  obtain ⟨j,hj,T,st,maxj⟩ := upper v (A q)
  obtain ⟨y,yq,y3,yl,yr⟩ := defeat reg q3 none rq r3 weak i hi
  obtain ⟨z,zq,z3,zl,zr⟩ := defeat reg q3 none rq r3 weak j hj
  have raw : w (A q) ≤ v i (A q) := by
    obtain ⟨a,aa,e⟩ := sc.cap (A q)
    exact e.trans (maxi a aa)
  have cap (S) (hS : Short S (A q)) : w S ≤ v j T := by
    obtain ⟨a,aa,e⟩ := sc.cap S
    exact e.trans (maxj a aa _ hS)
  have step : w (A y) ≤ v j T := by
    by_contra! e
    exact good q q3 y ⟨fun _ ss => (cap _ ss).trans_lt e,
      fun _ ss => raw.trans_lt (yr _ ss)⟩
  have peak := zl T st
  obtain ⟨L,sl,le⟩ : ∃ L, Short L (A z) ∧ w L ≤ v i (A q) := by
    by_contra! e
    exact good q q3 z ⟨fun _ ss => (cap _ ss).trans_lt peak,
      fun _ ss => raw.trans_lt (e _ ss)⟩
  have ji := (zr L sl).trans_le le
  have jump := (yr _ (.inl rfl)).trans_le step
  have flip := (yl _ st).trans_le step
  have yz : y ≠ z := by
    intro e
    rw [e] at step
    exact peak.not_ge step
  have ij : i ≠ j := by
    intro e
    rw [e] at ji
    exact lt_irrefl _ ji
  have slots := all_slots _ _ _ q3 y3 z3 yq zq yz
  have u : w (A 3) ≤ w (A y) := by
    rcases slots r with e|e|e|e
    · exact (rq e).elim
    · exact (weak.raw.trans_eq (congrArg (fun s => w (A s)) e)).le
    · subst r
      exact ((weak.2 _ sl).trans_le le).le.trans (yr _ (.inl rfl)).le
    exact (r3 e).elim
  obtain ⟨k,hk,ik,jk⟩ :=
    (show ∀ a b : Fin 4, ∃ c : Fin 4, c ≠ 3 ∧ a ≠ c ∧ b ≠ c by decide) i j
  have sep : T ≠ A q := by
    intro e
    rw [e] at jump
    exact jump.not_ge ji.le
  obtain ⟨x,hx,rfl⟩ := st.resolve_left sep
  have cov (a) : a ∈ A q ∨ a ∈ A y ∨ a ∈ A z ∨ a ∈ A 3 := by
    obtain ⟨s,h,_⟩ := ha a
    rcases slots s with e|e|e|e
    · exact .inl (e ▸ h)
    · exact .inr (.inl (e ▸ h))
    · exact .inr (.inr (.inl (e ▸ h)))
    exact .inr (.inr (.inr (e ▸ h)))
  apply rebuild v i j k hi hj hk ij ik jk (A q) (A y) (A z) (A 3) x hx
    (ha.dis yq.symm) (ha.dis zq.symm) (ha.dis q3) (ha.dis yz)
    (ha.dis y3) (ha.dis z3) cov
  have eq (s) (sq : s ≠ q) (a) (a3 : a ≠ 3) := reg s sq a a3 _ (.inl rfl)
  apply repair _ _ _ _ _ _ _ _ x hx (ha.dis yq.symm) (ha.dis zq.symm) (ha.dis q3)
    (up _ x hx i j hi hj ji jump flip)
    ((passing (ha.dis q3.symm)).mpr (out q)) ((passing (ha.dis y3.symm)).mpr (out y))
    ((passing (ha.dis z3.symm)).mpr (out z))
  · rw [eq _ yq i hi]; exact (yl _ (.inr ⟨x,hx,rfl⟩)).le
  · exact (passing (ha.dis yz)).mpr (yes y yq y3 i hi z)
  · rw [eq _ q3.symm i hi,eq _ yq i hi]; exact u
  · rw [eq _ yq j hj]; exact step
  · refine ⟨L,sl,?_⟩
    rw [reg z zq j hj L sl]
    exact le.trans jump.le
  · rw [eq _ q3.symm j hj]; exact u.trans step
  · rw [eq _ zq k hk]; exact (maxj k hk _ (.inr ⟨x,hx,rfl⟩)).trans peak.le
  · rw [eq _ yq k hk,eq _ zq k hk]; exact step.trans peak.le
  rw [eq _ q3.symm k hk,eq _ zq k hk]
  exact (u.trans step).trans peak.le

end EfMed

open Finset EfVacant EfMed in
/-- Four-agent EF1 when the first three scores can disagree on an intersecting family and the binary fourth is nondecreasing on the items where a reversal can occur. -/
theorem ef1_four_intersecting_scores {m : ℕ} (v : Fin 4 → Bag m → ℝ) (D : Set (Bag m))
    (share : ∀ X, X ∉ D → ∀ i j, i ≠ 3 → j ≠ 3 → v i X = v j X)
    (meet : ∀ X ∈ D, ∀ Y ∈ D, ¬ Disjoint X Y)
    (l b : ℝ) (two : ∀ X, v 3 X = l ∨ v 3 X = b)
    (rise : ∀ (G : Bag m) (x : Fin m), x ∈ G → ∀ i j, i ≠ 3 → j ≠ 3 →
      v j G < v i G → v i G < v j (G.erase x) → v i (G.erase x) < v j (G.erase x) →
      ∀ W, v 3 W ≤ v 3 (insert x W)) :
    ∃ a : Fin m → Fin 4, ∀ i j : Fin 4,
      let A : Fin 4 → Bag m := fun k => univ.filter (fun g => a g = k)
      Test (v i) (A i) (A j) := by
  classical
  obtain ⟨w,sc⟩ := scale_exists v (max l b)
  have bound (X) : v 3 X ≤ max l b := by
    rcases two X with h|h <;> rw [h] <;> simp
  have bottom (X) (lo : v 3 X ≠ max l b) (Y) : v 3 X ≤ v 3 Y := by
    have hx := two X
    have hy := two Y
    grind
  let V : Fin 4 → Bag m → ℝ := fun i => if i = 3 then v 3 else w
  obtain ⟨a,h⟩ := ef1_four_common_three_binary m V w
    (fun i hi X Y e => by simpa [V,hi]) l b (by simpa [V] using two)
  let A := fun j => univ.filter (fun x : Fin m => a x = j)
  have ha : Full A := by
    intro x
    exact ⟨a x,by simp [A],fun i hi => (mem_filter.mp hi).2.symm⟩
  have all (i) : accept (V i) A i := by
    intro j
    by_cases e : i = j
    · subst j
      exact fun r => lt_irrefl _ r.raw
    exact (passing (ha.dis e)).mp (h i j)
  have good (s) (s3 : s ≠ 3) : accept w A s := by simpa [V,s3] using all s
  have out : accept (v 3) A 3 := by simpa [V] using all 3
  obtain ⟨q,reg⟩ := single sc share meet ha
  have exists_goal : Goal v := by
    by_contra bad
    obtain ⟨q3,no,yes⟩ := initial sc reg bottom good out ha bad
    have pass := crown sc reg bound (good q q3) no
    obtain ⟨r,rq,r3,e⟩ := weak_spare reg q3 pass no yes ha bad
    exact bad (EfMed.fix sc reg rise ha out good q3 no yes rq r3 e)
  obtain ⟨B,hB,ok⟩ := exists_goal
  let f := fun x => (hB x).choose
  have eq (j) : univ.filter (fun x => f x = j) = B j := by
    ext x
    simp only [mem_filter,mem_univ,true_and]
    have hfx : x ∈ B (f x) := (hB x).choose_spec.1
    exact ⟨fun e => e ▸ hfx,fun e => (hB x).unique hfx e⟩
  refine ⟨f,fun i j => ?_⟩
  dsimp only
  rw [eq,eq]
  exact ok _ _
