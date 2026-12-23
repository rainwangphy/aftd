import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetFourOppositionOfDecoratedRule
import AFTD.Kb.GameTheoryEconomics.CondorcetRankLocalRadius
import AFTD.Kb.GameTheoryEconomics.CondorcetRankStrictRefinement
import AFTD.Kb.GameTheoryEconomics.CondorcetRankForcedCone

/-!
# condorcet_four_opposition_of_rank_calibration

Topic: social_choice   Node: 2f45f4339854

Provenance: original. Related work: OP-4157, IN-2610. A conditional route to a counterexample to condorcet_dimension_le_four. The transfer in https://hexagonmath.org/pdf/2611.00898v1 gives a lower bound via pairs. Here a finite election is obtained from adaptive rules on acyclic diagrams. See state/campaigns/condorcet_four_tools/forced_ranks.md.

Let a, b, l, N and n be natural numbers with 0 < a ≤ b and 0 < N. Fix a finite color type K, real r, ε, β with 0 ≤ r < 1 and ε > 0, a menu R of type RankMenu.Rules K N n r and a selector choose of type RankMenu.Selector K N. Assume RankMenu.adequate R choose (4*ε) l β. This means that on every finite acyclic RankForcing.System with these mark, rank and ratio parameters, if the root is calibrated and each vertex through depth l either has the base rule or is calibrated, then the root receives RankForcing.credit on at least a fraction β of all mark assignments. Calibration requires nonempty children and a menu entry selected from a prediction of their maximum that is wrong on at most a fraction 4*ε of assignments. If a+1 < b*(β-5*ε), there is a finite election with a positive number v of voters and m candidates represented by permutations of Fin m in which every set S of at most four candidates admits an outsider x ranked strictly above every member by at least a fraction a/b of voters.
-/

open Finset RankForcing
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 3000

namespace RankMenu
abbrev Word := List (Fin 4)
structure Rules (K : Type) (N n : ℕ) (r : ℝ) where
  base : K
  g : K → Fin N → ℕ → ℕ
  A : ℕ → K → Finset (Fin N)
  B : ℕ → K → Finset (Fin N)
  bounded : ∀ k z m, g k z m < n
  upper : ∀ j<n, ∀ k z m, max j (g k z m) = max j (g k z (max j m))
  pass : ∀ j<n, ∀ k, ∀ z ∈ A j k, g k z j = j
  force : ∀ j<n, ∀ k, ∀ z ∈ A j k, z ∉ B j k → ∀ m ≤ j, g k z m = j
  live : ∀ j<n, ∀ k, (A j k).Nonempty
  small : ∀ j<n, ∀ k, ((B j k).card : ℝ) ≤ r*(A j k).card
  changeAt : ∀ j<n, ∀ k z a b, max j a = max j b →
    g k z a < j → j ≤ g k z b → a < j ∧ b=j ∧ z ∈ A j k

variable {K X : Type} [Fintype X] [DecidableEq X] {N n : ℕ} {r : ℝ}

def matchesAt (R : Rules K N n r) (P : RankForcing.System X (Fin N) n r) (x : X) (k : K) :=
  P.g x = R.g k ∧ ∀ j, P.A j x = R.A j k

def fits (R : Rules K N n r) (P : RankForcing.System X (Fin N) n r)
    (c : Word → X) (k : Word → K) (d : ℕ) :=
  ∀ p : Word, p.length ≤ d →
    P.C (c p) = univ.image (fun i : Fin 4 => c (p ++ [i])) ∧ matchesAt R P (c p) (k p)

def compatible (c : Word → X) (k : Word → K) (d : ℕ) : Prop :=
  (∀ p q : Word, p.length ≤ d → q.length ≤ d → c p = c q →
    ∀ i, c (p ++ [i]) = c (q ++ [i])) ∧
  (∀ W : Finset X, W.Nonempty → (∀ x ∈ W, ∃ p : Word, p.length ≤ d+1 ∧ c p = x) →
    ∃ x ∈ W, ∀ p : Word, p.length ≤ d → c p ∈ W → ∀ i, c (p ++ [i]) ≠ x) ∧
  ∀ p q : Word, c p = c q → k p = k q

lemma height_exists (C : X → Finset X)
    (order : ∀ W : Finset X, W.Nonempty → ∃ z ∈ W, ∀ x ∈ W, z ∉ C x) :
    ∃ f : X → ℕ, ∀ x, ∀ y ∈ C x, f y < f x := by
  have aux (W : Finset X) : ∃ f : X → ℕ, ∀ x ∈ W, ∀ y ∈ W, y ∈ C x → f y < f x := by
    induction W using Finset.strongInductionOn with
    | _ W ih =>
      rcases W.eq_empty_or_nonempty with h|h
      · exact ⟨fun _ => 0,by simp [h]⟩
      obtain ⟨z,hz,top⟩ := order W h
      obtain ⟨f,hf⟩ := ih (W.erase z) (erase_ssubset hz)
      refine ⟨Function.update f z (W.sup f+1),?_⟩
      intro x hx y hy m
      have ne : y ≠ z := by rintro rfl; exact top x hx m
      rw [Function.update_of_ne ne]
      by_cases e : x=z
      · subst x
        rw [Function.update_self]
        exact Nat.lt_succ_of_le (le_sup hy)
      rw [Function.update_of_ne e]
      exact hf x (mem_erase.mpr ⟨e,hx⟩) y (mem_erase.mpr ⟨ne,hy⟩) m
  obtain ⟨f,h⟩ := aux univ
  exact ⟨f,fun x y hy => h x (mem_univ _) y (mem_univ _) hy⟩

def roundScore (C : X → Finset X) (g : X → Fin N → ℕ → ℕ) (u : X → Fin N) :
    ℕ → X → ℕ
  | 0, _ => 0
  | d+1, x => g x (u x) ((C x).sup (roundScore C g u d))

lemma run (C : X → Finset X) (g : X → Fin N → ℕ → ℕ)
    (f : X → ℕ) (dag : ∀ x, ∀ y ∈ C x, f y < f x) :
    ∃ S : (X → Fin N) → X → ℕ, ∀ u x, S u x = g x (u x) ((C x).sup (S u)) := by
  let S := fun (u : X → Fin N) (x : X) => roundScore C g u (f x+1) x
  have fix (u : X → Fin N) (d : ℕ) (x : X) (h : f x < d) : roundScore C g u d x = S u x := by
    induction d using Nat.strong_induction_on generalizing x with
    | h d ih =>
      cases d with
      | zero => omega
      | succ d =>
        unfold S
        rw [roundScore,roundScore]
        congr 1
        refine Finset.sup_congr rfl fun y hy => ?_
        have l := dag x y hy
        exact (ih d (by omega) y (by omega)).trans (ih (f x) h y l).symm
  refine ⟨S,?_⟩
  intro u x
  change roundScore C g u (f x+1) x = _
  rw [roundScore]
  exact congrArg (g x (u x)) (Finset.sup_congr rfl fun y hy => fix u (f x) y (dag x y hy))

lemma implement (R : Rules K N n r) (c : Word → X) (k : Word → K)
    (d : ℕ) (ok : compatible c k d) :
    ∃ P : RankForcing.System X (Fin N) n r, fits R P c k d := by
  classical
  obtain ⟨stable,dag,same⟩ := ok
  let live (x : X) := ∃ p : Word, p.length ≤ d ∧ c p = x
  let ch (x : X) : Finset X :=
    if h : live x then univ.image (fun i : Fin 4 => c (h.choose ++ [i])) else ∅
  have chp (p : Word) (hp : p.length ≤ d) :
      ch (c p) = univ.image (fun i : Fin 4 => c (p ++ [i])) := by
    have h : live (c p) := ⟨p,hp,rfl⟩
    rw [show ch (c p) = _ from dif_pos h]
    exact image_congr (fun i _ => stable h.choose p h.choose_spec.1 hp h.choose_spec.2 i)
  have deg (x : X) : (ch x).card ≤ 4 := by
    unfold ch
    split
    · exact card_image_le.trans (by simp)
    · simp
  have order (W : Finset X) (hw : W.Nonempty) :
      ∃ z ∈ W, ∀ x ∈ W, z ∉ ch x := by
    by_contra! bad
    have reach (z) (hz : z ∈ W) : ∃ p : Word, p.length ≤ d+1 ∧ c p = z := by
      obtain ⟨x,hx,hit⟩ := bad z hz
      unfold ch at hit
      split at hit
      · rename_i h
        obtain ⟨i,_,eq⟩ := mem_image.mp hit
        exact ⟨h.choose ++ [i], by simpa using h.choose_spec.1,eq⟩
      simp at hit
    obtain ⟨z,hz,top⟩ := dag W hw reach
    obtain ⟨x,hx,hit⟩ := bad z hz
    unfold ch at hit
    split at hit
    · rename_i h
      obtain ⟨i,_,eq⟩ := mem_image.mp hit
      exact top h.choose h.choose_spec.1 (h.choose_spec.2.symm ▸ hx) i eq
    simp at hit
  obtain ⟨f,hf⟩ := height_exists ch order
  let color (x : X) := if h : live x then k h.choose else R.base
  have colp (p : Word) (hp : p.length ≤ d) : color (c p) = k p := by
    have h : live (c p) := ⟨p,hp,rfl⟩
    exact (dif_pos h).trans (same h.choose p h.choose_spec.2)
  obtain ⟨S,eq⟩ := run ch (fun x => R.g (color x)) f hf
  let P : RankForcing.System X (Fin N) n r := {
    C := ch, degree := deg, height := f, dag := hf, S := S
    bounded := by intro u x; rw [eq]; exact R.bounded _ _ _
    g := fun x => R.g (color x), gate := eq
    A := fun j x => R.A j (color x), B := fun j x => R.B j (color x)
    upper := fun j h x => R.upper j h (color x)
    pass := fun j h x => R.pass j h (color x)
    force := fun j h x => R.force j h (color x)
    live := fun j h x => R.live j h (color x)
    small := fun j h x => R.small j h (color x)
    changeAt := fun j h x => R.changeAt j h (color x) }
  refine ⟨P,fun p hp => ⟨chp p hp,?_⟩⟩
  change R.g (color (c p)) = R.g (k p) ∧ ∀ j, R.A j (color (c p)) = R.A j (k p)
  rw [colp p hp]
  exact ⟨rfl,fun _ => rfl⟩

def under {V : Type} (w : Word → V) (p q : Word) := w (p ++ q)

lemma fits_under (R : Rules K N n r) (P : RankForcing.System X (Fin N) n r)
    (c : Word → X) (k : Word → K) (d m : ℕ) (p : Word)
    (hd : p.length + m ≤ d) (f : fits R P c k d) :
    fits R P (under c p) (under k p) m := by
  intro q hq
  simpa only [under,List.append_assoc] using f (p ++ q) (by simp; omega)

lemma fits_agree (R : Rules K N n r) (P Q : RankForcing.System X (Fin N) n r)
    (c : Word → X) (k : Word → K) (d : ℕ)
    (f : fits R P c k d) (g : fits R Q c k d) :
    RankForcing.agree P Q d (c []) := by
  induction d generalizing c k with
  | zero => trivial
  | succ d ih =>
    obtain ⟨u,a,b⟩ := f [] (by simp)
    obtain ⟨v,h,m⟩ := g [] (by simp)
    rw [RankForcing.agree]
    refine ⟨u.trans v.symm,⟨a.trans h.symm,fun j => (b j).trans (m j).symm⟩,?_⟩
    intro y hy
    rw [u] at hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact ih (under c [i]) (under k [i])
      (fits_under R P c k (d+1) d [i] (by simp; omega) f)
      (fits_under R Q c k (d+1) d [i] (by simp; omega) g)

noncomputable def simulate (R : Rules K N n r) (d h : ℕ) (c : Word → X) (k : Word → K)
    (u : X → Fin N) : ℕ :=
  if e : ∃ P : RankForcing.System X (Fin N) n r, fits R P c k d then
    refineScore e.choose.C e.choose.A e.choose.S h u (c [])
  else 0

lemma simulate_local (R : Rules K N n r) (d h : ℕ) (c c' : Word → X)
    (k k' : Word → K) (u : X → Fin N)
    (hc : ∀ p : Word, p.length ≤ d+1 → c p=c' p)
    (hk : ∀ p : Word, p.length ≤ d+1 → k p=k' p) :
    simulate R d h c k u = simulate R d h c' k' u := by
  have a : (fun P => fits R P c k d) = (fun P => fits R P c' k' d) := by
    funext P
    unfold fits
    exact propext (forall_congr' fun p => forall_congr' fun hp => by
      have j : (fun i : Fin 4 => c (p ++ [i])) = (fun i : Fin 4 => c' (p ++ [i])) :=
        funext fun i => hc _ (by simp; omega)
      rw [j,hc p (by omega),hk p (by omega)])
  let eval := fun (F : RankForcing.System X (Fin N) n r → Prop) (x : X) =>
    if e : ∃ P, F P then refineScore e.choose.C e.choose.A e.choose.S h u x else 0
  change eval (fun P => fits R P c k d) (c []) = eval (fun P => fits R P c' k' d) (c' [])
  rw [a,hc [] (by simp)]

def mismatch {V : Type} [DecidableEq V] (a b : (X → Fin N) → V) :=
  (univ.filter (fun u => a u ≠ b u))

def closeAt (n N : ℕ) (r ε : ℝ) (d h : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X]
    (P Q : RankForcing.System X (Fin N) n r) (x : X), RankForcing.agree P Q d x →
    ((mismatch (fun u => refineScore P.C P.A P.S h u x)
      (fun u => refineScore Q.C Q.A Q.S h u x)).card : ℝ)
      ≤ ε*Fintype.card (X → Fin N)

lemma approximates (R : Rules K N n r) (P : RankForcing.System X (Fin N) n r)
    (d m h : ℕ) (ε : ℝ) (c : Word → X) (k : Word → K)
    (hd : d ≤ m) (loc : closeAt n N r ε d h) (f : fits R P c k m) :
    ((mismatch (simulate R m h c k) (fun u => refineScore P.C P.A P.S h u (c []))).card : ℝ)
      ≤ ε*Fintype.card (X → Fin N) := by
  have ex : ∃ Q, fits R Q c k m := ⟨P,f⟩
  have eq : simulate R m h c k = fun u => refineScore ex.choose.C ex.choose.A ex.choose.S h u (c []) :=
    funext fun _ => dif_pos ex
  rw [eq]
  exact loc _ P _ (fits_agree R _ _ c k d
    (fun p hp => ex.choose_spec p (hp.trans hd)) (fun p hp => f p (hp.trans hd)))

end RankMenu

open Finset RankForcing
open scoped Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 3000
namespace RankMenu

abbrev Selector (K : Type) (N : ℕ) := ∀ (X : Type) [Fintype X] [DecidableEq X],
  ((X → Fin N) → ℕ) → K

variable {K X : Type} [Fintype X] [DecidableEq X] {N n : ℕ} {r : ℝ}
variable (R : Rules K N n r) (choose : Selector K N) (δ : ℝ)
variable (P : RankForcing.System X (Fin N) n r)

def calibrated (x : X) : Prop :=
  (P.C x).Nonempty ∧ ∃ prediction : (X → Fin N) → ℕ,
    ((mismatch prediction (fun u => (P.C x).sup (P.S u))).card:ℝ) ≤
      δ * Fintype.card (X → Fin N) ∧ matchesAt R P x (choose X prediction)

def recent : ℕ → X → Prop
  | 0, _ => True
  | l+1, x => (matchesAt R P x R.base ∨ calibrated R choose δ P x) ∧
    ∀ y ∈ P.C x, recent l y

def adequate (l : ℕ) (β : ℝ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X]
    (P : RankForcing.System X (Fin N) n r) (x : X),
      calibrated R choose δ P x → recent R choose δ P (l+1) x →
      β * Fintype.card (X → Fin N) ≤
        ((univ.filter fun u : X → Fin N => RankForcing.credit P.C P.A P.S n u x).card:ℝ)

noncomputable def predict (m : ℕ) (c : Fin 4 → Word → X) (k : Fin 4 → Word → K)
    (u : X → Fin N) := univ.sup fun i : Fin 4 => simulate R m 0 (c i) (k i) u

noncomputable def picker (m : ℕ) : RankDecor.Pick K :=
  fun X _ _ c k => choose X (predict R m c k)

lemma pick_local (m : ℕ) (c c' : Fin 4 → Word → X) (k k' : Fin 4 → Word → K)
    (hc : ∀ i, ∀ p : Word, p.length ≤ m+1 → c i p=c' i p)
    (hk : ∀ i, ∀ p : Word, p.length ≤ m+1 → k i p=k' i p) :
    picker R choose m X c k = picker R choose m X c' k' := by
  refine congrArg (choose X) ?_
  funext u
  exact Finset.sup_congr rfl fun i _ => simulate_local R m 0 _ _ _ _ u (hc i) (hk i)

lemma four_bound (E : Fin 4 → Finset (X → Fin N)) (b : ℝ)
    (pay : ∀ i, ((E i).card : ℝ) ≤ b) :
    ((univ.biUnion E).card : ℝ) ≤ 4*b := by
  calc
    _ ≤ ∑ i, ((E i).card:ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _i : Fin 4, b := sum_le_sum fun i _ => pay i
    _ = _ := by simp

lemma valid_at (c : Word → X) (k : Word → K) (p : Word)
    (d m D : ℕ) (ε : ℝ) (hd : d ≤ m) (size : p.length + m + 1 ≤ D)
    (loc : closeAt n N r ε d 0) (f : fits R P c k D)
    (node : k p = RankDecor.selection (picker R choose m) c k p) :
    calibrated R choose (4*ε) P (c p) := by
  let w := fun i : Fin 4 => p ++ [i]
  let U := fun i => simulate R m 0 (under c (w i)) (under k (w i))
  let V := fun i u => P.S u (c (w i))
  let E := fun i => mismatch (U i) (V i)
  let W := fun u => univ.sup fun i => U i u
  have z : p.length ≤ D := by omega
  obtain ⟨ch,t⟩ := f p z
  refine ⟨?_,W,?_,?_⟩
  · rw [ch]
    exact univ_nonempty.image _
  · have sub : mismatch W (fun u => (P.C (c p)).sup (P.S u)) ⊆ univ.biUnion E := by
      intro u hu
      by_contra h
      apply (mem_filter.mp hu).2
      change W u = (P.C (c p)).sup (P.S u)
      rw [ch,Finset.sup_image]
      refine Finset.sup_congr rfl fun i _ => ?_
      by_contra ne
      exact h (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,ne⟩⟩)
    rw [mul_assoc]
    apply (Nat.cast_le.mpr (card_le_card sub)).trans
    apply four_bound
    intro i
    have a := fits_under R P c k D m (w i) (by simp [w]; omega) f
    have b := approximates R P d m 0 ε _ _ hd loc a
    simpa only [E,U,V,refineScore,mismatch,under,List.append_nil,zero_add,mul_one,
      Nat.zero_min,add_zero] using b
  rw [node] at t
  have eq : RankDecor.selection (picker R choose m) c k p = choose X W := by
    unfold RankDecor.selection picker
    apply congrArg (choose X)
    funext u
    unfold predict W
    refine Finset.sup_congr rfl fun i _ => ?_
    have aa : under c (w i) = (fun q => c (p ++ i :: q)) := by
      funext q
      simp [w,under]
    have bb : under k (w i) = (fun q => k (p ++ i :: q)) := by
      funext q
      simp [w,under]
    unfold U
    rw [aa,bb]
  rw [eq] at t
  exact t

lemma preliminary (c : Word → X) (k : Word → K)
    (d m D l : ℕ) (ε : ℝ) (hd : d ≤ m) (size : l + m + 1 ≤ D)
    (loc : closeAt n N r ε d 0) (f : fits R P c k D)
    (ok : RankDecor.certified R.base (picker R choose m) c k l) :
    recent R choose (4*ε) P (l+1) (c []) := by
  have all (a : ℕ) (p : Word) (b : p.length + a ≤ l+1) :
      recent R choose (4*ε) P a (c p) := by
    induction a generalizing p with
    | zero => trivial
    | succ a ih =>
      rw [recent]
      have h : p.length ≤ l := by omega
      have z := f p (by omega)
      constructor
      · rcases ok p h with base|sel
        · exact Or.inl (base ▸ z.2)
        exact Or.inr (valid_at R choose P c k p d m D ε hd (by omega) loc f sel)
      intro y hy
      rw [z.1] at hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact ih _ (by simp; omega)
  exact all _ [] (by simp)

lemma strict_count (h : ℕ) (hr : 0 ≤ r) (hr' : r < 1) (x : X) :
    ((univ.filter fun u : X → Fin N => RankForcing.credit P.C P.A P.S n u x).card:ℝ) ≤
      ((univ.filter fun u : X → Fin N => ∀ y ∈ P.C x,
        refineScore P.C P.A P.S h u y < refineScore P.C P.A P.S h u x).card:ℝ) +
      n*(r^h*Fintype.card (X → Fin N)) :=
  condorcet_rank_strict_refinement n h P.C P.A P.B P.S P.g P.height P.dag P.gate
    P.upper P.pass P.force r hr hr'.le P.live P.small x

noncomputable def wins (c : Word → X) (k : Word → K) (m h : ℕ) :=
  univ.filter fun u : X → Fin N => ∀ i : Fin 4,
    simulate R m h (fun p => c (i::p)) (fun p => k (i::p)) u < simulate R m h c k u

lemma cost (c : Word → X) (k : Word → K) (D d m h : ℕ) (ε : ℝ)
    (hd : d ≤ m) (size : m+1 ≤ D) (loc : closeAt n N r ε d h) (f : fits R P c k D) :
    ((univ.filter fun u : X → Fin N => ∀ y ∈ P.C (c []),
        refineScore P.C P.A P.S h u y < refineScore P.C P.A P.S h u (c [])).card:ℝ) ≤
        ((wins R c k m h).card:ℝ) + 5 * (ε * Fintype.card (X → Fin N)) := by
  let E := fun p : Word => mismatch (simulate R m h (under c p) (under k p))
    (fun u => refineScore P.C P.A P.S h u (c p))
  have a (p : Word) (hp : p.length ≤ 1) :
      ((E p).card:ℝ) ≤ ε * Fintype.card (X → Fin N) := by
    have w := fits_under R P c k D m p (by omega) f
    simpa only [E,under,List.append_nil] using approximates R P d m h ε _ _ hd loc w
  let tail := fun i : Fin 4 => E [i]
  let good := univ.filter fun u : X → Fin N => ∀ y ∈ P.C (c []),
        refineScore P.C P.A P.S h u y < refineScore P.C P.A P.S h u (c [])
  have sub : good ⊆ wins R c k m h ∪ (E [] ∪ univ.biUnion tail) := by
    intro u hu
    by_cases q : u ∈ E [] ∪ univ.biUnion tail
    · exact mem_union_right _ q
    have root : simulate R m h c k u = refineScore P.C P.A P.S h u (c []) := by
      by_contra he
      exact q (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he⟩))
    refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
    intro i
    have child : simulate R m h (fun p => c (i::p)) (fun p => k (i::p)) u =
        refineScore P.C P.A P.S h u (c [i]) := by
      by_contra he
      exact q (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,he⟩⟩))
    rw [child,root]
    refine (mem_filter.mp hu).2 _ ?_
    rw [(f [] (by simp)).1]
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have h1 := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card sub).trans (card_union_le _ _))
  have h2 := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le (E []) (univ.biUnion tail))
  rw [Nat.cast_add] at h1 h2
  change (good.card:ℝ) ≤ _
  linarith only [h1,h2,a [] (by simp),four_bound tail _ (fun i => a [i] (by simp))]

lemma certified_win (a b l h m d e : ℕ) (ε β : ℝ)
    (hr : 0 ≤ r) (hr' : r < 1) (dm : d ≤ m) (em : e ≤ m)
    (loc : closeAt n N r ε d 0) (loc' : closeAt n N r ε e h)
    (suff : adequate R choose (4*ε) l β)
    (margin : (a:ℝ)+1 ≤ b*(β-n*r^h-5*ε))
    (c : Word → X) (k : Word → K) (dag : compatible c k (l+(m+1)+1))
    (ok : RankDecor.certified R.base (picker R choose m) c k l)
    (node : k [] = RankDecor.selection (picker R choose m) c k []) :
    (a+1)*Fintype.card (X → Fin N) ≤ b*(wins R c k m h).card := by
  obtain ⟨T,f⟩ := implement R c k _ dag
  have v := valid_at R choose T c k [] d m _ ε dm (by simp; omega) loc f node
  have near := preliminary R choose T c k d m _ l ε dm (by omega) loc f ok
  have first := (suff T (c []) v near).trans (strict_count T h hr hr' _)
  have second := cost R T c k _ e m h ε em (by omega) loc' f
  have bound : (β-n*r^h-5*ε) * Fintype.card (X → Fin N) ≤ ((wins R c k m h).card:ℝ) := by
    linarith only [first,second]
  have p := mul_le_mul_of_nonneg_right margin (Nat.cast_nonneg (α:=ℝ) (Fintype.card (X → Fin N)))
  rw [mul_assoc (b:ℝ)] at p
  exact_mod_cast (p.trans (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg b)))

end RankMenu

open RankMenu

theorem condorcet_four_opposition_of_rank_calibration
    (a b l N n : ℕ) (ha : 0 < a) (hab : a ≤ b) (hN : 0 < N)
    {K : Type} [Fintype K] (r ε β : ℝ)
    (hr : 0 ≤ r) (hr' : r < 1) (eps : 0 < ε)
    (R : RankMenu.Rules K N n r) (choose : RankMenu.Selector K N)
    (suff : RankMenu.adequate R choose (4*ε) l β)
    (margin : (a:ℝ)+1 < b*(β-5*ε)) :
    ∃ (v m : ℕ) (P : Fin v → Equiv.Perm (Fin m)), 0 < v ∧
      ∀ S : Finset (Fin m), S.card ≤ 4 → ∃ x, x ∉ S ∧
        a * v ≤ b * (Finset.univ.filter fun u => ∀ y ∈ S, P u x < P u y).card := by
  classical
  let gap : ℝ := b*(β-5*ε)-((a:ℝ)+1)
  have pg : 0 < gap := sub_pos.mpr margin
  have fact : (0:ℝ) < (b:ℝ)*n+1 := by positivity
  obtain ⟨h,hs⟩ := exists_pow_lt_of_lt_one (div_pos pg fact) hr'
  have mrg : (a:ℝ)+1 ≤ b*(β-n*r^h-5*ε) := by
    have z := (lt_div_iff₀ fact).mp hs
    unfold gap at z
    linarith only [z, pow_nonneg hr h]
  obtain ⟨d,hd⟩ := condorcet_rank_local_radius n 0 r ε hr hr' eps
  obtain ⟨e,he⟩ := condorcet_rank_local_radius n h r ε hr hr' eps
  let m := max d e
  apply condorcet_four_opposition_of_decorated_rule a b (m+1) l N ha hab hN R.base
    (picker R choose m) (fun _ _ _ => simulate R m h)
  · intro X _ _ c c' k k'
    exact pick_local R choose m c c' k k'
  · intro X _ _ c c' k k' u
    exact simulate_local R m h c c' k k' u
  intro X _ _ c k stable dag same ok node
  exact certified_win R choose a b l h m d e ε β hr hr' (le_max_left _ _) (le_max_right _ _)
    (fun P Q => hd P Q) (fun P Q => he P Q) suff mrg c k ⟨stable,dag,same⟩ ok node
