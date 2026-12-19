import AFTD.Prelude
import AFTD.Kb.Tcs.TraceTeachingCoordinateGrid
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.V
import AFTD.Kb.GameTheoryEconomics.PiLexFinite
import AFTD.Kb.Physics.OptionPowerset

/-!
# stable_compression_grid_lower

Topic: learning   Node: d631ad8bd08c

Provenance: formalization of a published result. Source: An Exponential Separation Between Stable and Unrestricted Sample Compression, https://hexagonmath.org/2612.04045v1 (2026-12-18), Theorem 2. Only existence of a side length is asserted here. Use the equivalent Boolean monotonicity characterization of a threshold along one coordinate, including the two constant functions for M positive.

Let M and k be natural numbers with 2k²+k < M. There is a natural number N such that G(M,N) has no stable learner of size k. The grid class G(M,N) consists of the functions f from (Fin M → Fin N) to Bool for which there exists a coordinate j such that x j ≤ y j implies f x ≤ f y for all x,y. A stable learner of size k assigns one total Boolean prediction to each finite labeled sample. On every sample S realizable by the class it agrees with S, and some C ⊆ S of size at most k keeps the entire prediction fixed on every intermediate sample R with C ⊆ R ⊆ S. Predictions need not belong to the class.
-/

set_option maxHeartbeats 3200000
set_option maxRecDepth 3600

open Filter Finset
open scoped Classical
noncomputable section

namespace GridSpread

variable {D : Type} [LinearOrder D]

/-- Successively draw larger natural numbers along a finite ordered list of slots. -/
def draw (s : Finset D) : Ultrafilter (D → ℕ) :=
  if h : s.Nonempty then
    let x := s.max' h
    (draw (s.erase x)).bind fun u =>
      (hyperfilter ℕ).map fun n => Function.update u x n
  else pure (fun _ => 0)
termination_by s.card
decreasing_by exact card_erase_lt_of_mem (max'_mem _ _)

lemma last_draw (s : Finset D) (h : s.Nonempty) (P : (D → ℕ) → Prop) :
    (∀ᶠ u in draw s, P u) ↔
      ∀ᶠ u in draw (s.erase (s.max' h)), ∀ᶠ n in hyperfilter ℕ, P (Function.update u (s.max' h) n) := by
  rw [draw, dif_pos h]
  rfl

lemma grows (s : Finset D) {x y : D} (hx : x ∈ s) (hy : y ∈ s) (lt : x < y) :
    ∀ᶠ u in (draw s).toFilter, u x < u y := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have h : s.Nonempty := ⟨y,hy⟩
    have nx : x ≠ s.max' h := (lt.trans_le (s.le_max' y hy)).ne
    rw [last_draw s h]
    by_cases e : y = s.max' h
    · apply Eventually.of_forall
      intro u
      filter_upwards [(eventually_gt_atTop (u x)).filter_mono Nat.hyperfilter_le_atTop] with n hn
      simpa only [Function.update_of_ne nx,e,Function.update_self] using hn
    have hs := ih (s.erase (s.max' h)) (erase_ssubset (max'_mem s h))
      (mem_erase.mpr ⟨nx,hx⟩) (mem_erase.mpr ⟨e,hy⟩)
    filter_upwards [hs] with u hu
    exact Eventually.of_forall fun n => by
      simpa only [Function.update_of_ne nx, Function.update_of_ne e] using hu

/-- Any order-preserving partial matching gives identical marginal ultrafilters. -/
lemma transport (s t : Finset D) (r : D → D → Prop)
    (bound : ∀ x y, r x y → x ∈ s ∧ y ∈ t)
    (ord : ∀ x y a b, r x y → r a b → (x < a ↔ y < b))
    (P Q : (D → ℕ) → Prop)
    (same : ∀ u v : D → ℕ, (∀ x y, r x y → u x = v y) → (P u ↔ Q v)) :
    (∀ᶠ u in draw s, P u) ↔ ∀ᶠ v in draw t, Q v := by
  by_cases nz : ∃ x y, r x y
  · obtain ⟨x,y,hr⟩ := nz
    have hs : s.Nonempty := ⟨x,(bound x y hr).1⟩
    have ht : t.Nonempty := ⟨y,(bound x y hr).2⟩
    let a := s.max' hs
    let b := t.max' ht
    by_cases left : ∃ w, r a w
    · by_cases right : ∃ z, r z b
      · obtain ⟨w,hw⟩ := left
        obtain ⟨z,hz⟩ := right
        have hw' : w = b := le_antisymm (t.le_max' _ (bound a w hw).2)
          (le_of_not_gt (fun l => (not_lt_of_ge (s.le_max' _ (bound z b hz).1))
            ((ord a w z b hw hz).mpr l)))
        subst w
        have eq (i j) (h : r i j) : i = a ↔ j = b := by
          have hi := s.le_max' i (bound i j h).1
          have hj := t.le_max' j (bound i j h).2
          exact ⟨fun e => le_antisymm hj (le_of_not_gt (fun l => (lt_irrefl _)
            (e ▸ (ord i j a b h hw).mpr l : a < a))),
            fun e => le_antisymm hi (le_of_not_gt (fun l => (lt_irrefl _)
            (e ▸ (ord i j a b h hw).mp l : b < b)))⟩
        rw [last_draw s hs, last_draw t ht]
        refine transport (s.erase a) (t.erase b) (fun i j => r i j ∧ i ≠ a)
          (fun i j h => ⟨mem_erase.mpr ⟨h.2,(bound i j h.1).1⟩,
            mem_erase.mpr ⟨mt (eq i j h.1).mpr h.2,(bound i j h.1).2⟩⟩)
          (fun i j k l h g => ord i j k l h.1 g.1) _ _ ?_
        intro u v hup
        apply eventually_congr
        refine Eventually.of_forall fun n => same _ _ ?_
        intro i j hij
        by_cases hi : i = a
        · have hj := (eq i j hij).mp hi
          rw [hi,hj,Function.update_self,Function.update_self]
        rw [Function.update_of_ne hi,Function.update_of_ne (mt (eq i j hij).mpr hi)]
        exact hup i j ⟨hij,hi⟩
      · have out (i j) (h : r i j) : j ≠ b := fun e => right ⟨i,e ▸ h⟩
        rw [last_draw t ht]
        refine transport s (t.erase b) r
          (fun i j h => ⟨(bound i j h).1,mem_erase.mpr ⟨out i j h,(bound i j h).2⟩⟩) ord P _ ?_
        intro u v huv
        refine (eventually_const (f := (hyperfilter ℕ).toFilter) (p := P u)).symm.trans ?_
        exact eventually_congr (Eventually.of_forall fun n => same u _ (fun i j g => by
          rw [Function.update_of_ne (out i j g), huv i j g]))
    · have out (i j) (h : r i j) : i ≠ a := fun e => left ⟨j,e ▸ h⟩
      rw [last_draw s hs]
      refine transport (s.erase a) t r
        (fun i j h => ⟨mem_erase.mpr ⟨out i j h,(bound i j h).1⟩,(bound i j h).2⟩) ord _ Q ?_
      intro u v huv
      refine Iff.trans ?_ (eventually_const (f := (hyperfilter ℕ).toFilter) (p := Q v))
      exact eventually_congr (Eventually.of_forall fun n => same _ v (fun i j g => by
        rw [Function.update_of_ne (out i j g), huv i j g]))
  push Not at nz
  have e (u v) : P u ↔ Q v := same u v (fun i j h => (nz i j h).elim)
  exact ⟨fun h => Eventually.of_forall (fun v => by
    obtain ⟨u,hu⟩ := h.exists
    exact (e u v).mp hu), fun h => Eventually.of_forall (fun u => by
    obtain ⟨v,hv⟩ := h.exists
    exact (e u v).mpr hv)⟩
termination_by s.card + t.card

decreasing_by
  all_goals
    have ha := card_erase_lt_of_mem (max'_mem s hs)
    have hb := card_erase_lt_of_mem (max'_mem t ht)
    omega

def spread (D : Type) [LinearOrder D] : Ultrafilter (D → ℕ) :=
  (Ultrafilter.of (atTop : Filter (Finset D))).bind draw

lemma up {x y : D} (lt : x < y) : ∀ᶠ u in (spread D).toFilter, u x < u y := by
  change ∀ᶠ s in (Ultrafilter.of (atTop : Filter (Finset D))).toFilter, ∀ᶠ u in (draw s).toFilter, u x < u y
  apply Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [eventually_ge_atTop ({x,y} : Finset D)] with s hs
  exact grows s (hs (by simp)) (hs (by simp)) lt

lemma equiv {I : Type} [Fintype I] (f g : I → D)
    (ho : ∀ i j, f i < f j ↔ g i < g j) (P Q : (D → ℕ) → Prop)
    (he : ∀ u v : D → ℕ, (∀ i, u (f i) = v (g i)) → (P u ↔ Q v)) :
    (∀ᶠ u in spread D, P u) ↔ ∀ᶠ v in spread D, Q v := by
  let U := Ultrafilter.of (atTop : Filter (Finset D))
  change (∀ᶠ s in U.toFilter, ∀ᶠ u in draw s, P u) ↔ (∀ᶠ s in U.toFilter, ∀ᶠ v in draw s, Q v)
  apply eventually_congr
  apply Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [eventually_ge_atTop (univ.image f),eventually_ge_atTop (univ.image g)] with s hf hg
  apply transport s s (fun x y => ∃ i, f i = x ∧ g i = y)
  · rintro _ _ ⟨i,rfl,rfl⟩
    exact ⟨hf (mem_image_of_mem _ (mem_univ i)), hg (mem_image_of_mem _ (mem_univ i))⟩
  · rintro _ _ _ _ ⟨i,rfl,rfl⟩ ⟨j,rfl,rfl⟩
    exact ho i j
  exact fun u v h => he u v (fun i => h _ _ ⟨i,rfl,rfl⟩)

abbrev Sample (X : Type) := Finset (X × Bool)
abbrev Predictor (X : Type) := Sample X → X → Prop

/-- A support for fixed predictions, with consistency required on the input. -/
def reliable {X : Type} (k : ℕ) (A : Predictor X) (S : Sample X) : Prop :=
  (∀ e ∈ S, A S e.1 ↔ e.2 = true) ∧
    ∃ C ⊆ S, C.card ≤ k ∧ ∀ R : Sample X, C ⊆ R → R ⊆ S → ∀ z, A R z ↔ A S z

def average {I X : Type} (U : Ultrafilter I) (A : I → Predictor X) : Predictor X :=
  fun S z => ∀ᶠ i in U, A i S z

/-- A fixed finite sample has finitely many possible supports. One works on an ultrafilter-large set of indices, hence also for the limiting predictor. -/
lemma preserve {I X : Type} (U : Ultrafilter I) (A : I → Predictor X)
    (S : Sample X) {k : ℕ} (h : ∀ᶠ i in U, reliable k (A i) S) :
    reliable k (average U A) S := by
  constructor
  · intro e he
    exact (eventually_congr (h.mono (fun i hi => hi.1 e he))).trans eventually_const
  have hn : ∀ᶠ i in U, ∃ C ∈ (↑S.powerset : Set (Sample X)), C.card ≤ k ∧
        ∀ R : Sample X, C ⊆ R → R ⊆ S → ∀ z, A i R z ↔ A i S z := by
    filter_upwards [h] with i hi
    obtain ⟨C,hc,w⟩ := hi.2
    exact ⟨C,mem_powerset.mpr hc,w⟩
  obtain ⟨C,hc,w⟩ := (Ultrafilter.eventually_exists_mem_iff S.powerset.finite_toSet).mp hn
  obtain ⟨i,hi⟩ := w.exists
  exact ⟨C,mem_powerset.mp hc,hi.1,fun R a b z =>
    eventually_congr (w.mono fun _ hi' => hi'.2 R a b z)⟩

def pull {X Y : Type} [DecidableEq Y] (f : X → Y) (B : Predictor Y) : Predictor X :=
  fun S z => B (S.image fun e => (f e.1,e.2)) (f z)

lemma restrict_rule {X Y : Type} [DecidableEq Y] {k : ℕ} (f : X → Y) (B : Predictor Y) (S : Sample X)
    (h : reliable k B (S.image fun e => (f e.1,e.2))) : reliable k (pull f B) S := by
  let d := fun e : X × Bool => (f e.1,e.2)
  obtain ⟨ok,K,hK,n,fix⟩ := h
  have pre (j : ↥K) : ∃ e ∈ S, d e = j.val := mem_image.mp (hK j.property)
  choose a ha he using pre
  have sub : K.attach.image a ⊆ S := image_subset_iff.mpr (fun j _ => ha j)
  refine ⟨fun e h => ok (d e) (mem_image_of_mem d h), K.attach.image a, sub,
    card_image_le.trans (by simpa using n), ?_⟩
  intro R hl hr z
  refine fix (R.image d) ?_ (image_mono d hr) (f z)
  intro e he'
  let j : ↥K := ⟨e,he'⟩
  exact mem_image.mpr ⟨a j,hl (mem_image_of_mem _ (mem_attach _ _)),he j⟩


abbrev Vec (M : ℕ) (D : Type) := Fin M → D
abbrev Slot (M : ℕ) := Lex (Fin M × ℤ)

variable {M k : ℕ}

def splitBy {A : Type} [LinearOrder A] (S : Sample (Vec M A)) : Prop :=
  ∃ j : Fin M, ∀ a ∈ S, ∀ b ∈ S, a.2 = false → b.2 = true → a.1 j < b.1 j

lemma transfer {A B I : Type} [LinearOrder A] [LinearOrder B]
    (U : Ultrafilter I) (f : I → Vec M A → Vec M B)
    (S : Sample (Vec M A)) (h : splitBy S)
    (inc : ∀ x y : Vec M A, ∀ j, x j < y j → ∀ᶠ i in U, f i x j < f i y j) :
    ∀ᶠ i in U, splitBy (S.image fun e => (f i e.1,e.2)) := by
  obtain ⟨j,hj⟩ := h
  have ht : ∀ᶠ i in U, ∀ a ∈ S, ∀ b ∈ S,
      a.2 = false → b.2 = true → f i a.1 j < f i b.1 j := by
    refine (eventually_all_finset S).mpr (fun a ha => (eventually_all_finset S).mpr (fun b hb => ?_))
    by_cases u : a.2 = false ∧ b.2 = true
    · exact (inc _ _ _ (hj a ha b hb u.1 u.2)).mono (fun _ hu _ _ => hu)
    exact Eventually.of_forall (fun _ _ _ => (u ⟨by assumption,by assumption⟩).elim)
  filter_upwards [ht] with i hi
  refine ⟨j,?_⟩
  intro a ha b hb
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
  exact hi u hu w hw

def slot (x : Vec M ℤ) (j : Fin M) : Slot M := toLex (j,x j)
def place (u : Slot M → ℕ) (x : Vec M ℤ) : Vec M ℕ := fun j => u (slot x j)

def table {I : Type} (S : Finset I) (F : I → Vec M ℤ) (b : I → Bool) : Sample (Vec M ℤ) :=
  S.image fun i => (F i,b i)

def invariant (A : Predictor (Vec M ℤ)) : Prop :=
  ∀ (I : Type) (S : Finset I) (F G : I → Vec M ℤ) (b : I → Bool) (x y : Vec M ℤ),
    (∀ i ∈ S, ∀ j ∈ S, ∀ l, F i l < F j l ↔ G i l < G j l) →
    (∀ i ∈ S, ∀ l, F i l < x l ↔ G i l < y l) →
    (∀ i ∈ S, ∀ l, x l < F i l ↔ y l < G i l) →
    (A (table S F b) x ↔ A (table S G b) y)

def symmetrize (B : Predictor (Vec M ℕ)) : Predictor (Vec M ℤ) :=
  average (spread (Slot M)) (fun u => pull (place u) B)

lemma invariant_symmetrize (B : Predictor (Vec M ℕ)) : invariant (symmetrize B) := by
  intro I S F G b x y cmp lo hi
  let J := Option (↥S)
  let f : J → Vec M ℤ := fun i => i.elim x (fun a => F a.val)
  let g : J → Vec M ℤ := fun i => i.elim y (fun a => G a.val)
  have coord : ∀ a c : J, ∀ l, f a l < f c l ↔ g a l < g c l := by
    rintro (_|a) (_|c) l
    · simp [f,g]
    · exact hi c.val c.property l
    · exact lo a.val a.property l
    · exact cmp a.val a.property c.val c.property l
  let p := fun a : J × Fin M => slot (f a.1) a.2
  let q := fun a : J × Fin M => slot (g a.1) a.2
  have ho : ∀ i j, p i < p j ↔ q i < q j := by
    rintro ⟨a,i⟩ ⟨c,j⟩
    simp only [p,q,slot,Prod.Lex.toLex_lt_toLex]
    by_cases e : i = j
    · subst j
      simp [coord a c i]
    simp [e]
  change (∀ᶠ u in spread (Slot M), pull (place u) B (table S F b) x) ↔
    ∀ᶠ v in spread (Slot M), pull (place v) B (table S G b) y
  apply equiv p q ho
  intro u v huv
  have matchPoint (z : J) : place u (f z) = place v (g z) := funext (fun i => huv (z,i))
  have hx : place u x = place v y := matchPoint none
  unfold pull table
  rw [image_image,image_image,hx]
  have hs : S.image (fun i => (place u (F i),b i)) =
      S.image (fun i => (place v (G i),b i)) :=
    image_congr fun i h => Prod.ext (matchPoint (some ⟨i,h⟩)) rfl
  exact iff_of_eq (congrArg (fun T => B T (place v y)) hs)

lemma symmetrize_works (B : Predictor (Vec M ℕ))
    (hB : ∀ S, splitBy S → reliable k B S) (S : Sample (Vec M ℤ)) (hs : splitBy S) :
    reliable k (symmetrize B) S := by
  apply preserve
  have inc (x y : Vec M ℤ) (j) (h : x j < y j) :
      ∀ᶠ u in spread (Slot M), place u x j < place u y j :=
    up (x := slot x j) (y := slot y j) (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,h⟩))
  filter_upwards [transfer (spread (Slot M)) place S hs inc] with u hu
  exact restrict_rule _ _ S (hB _ hu)

def trunc (n : ℕ) (x : Vec M ℕ) : Vec M (Fin (n+1)) :=
  fun j => ⟨min n (x j),Nat.lt_succ_of_le (min_le_left _ _)⟩

/-- First pass from finite boxes to natural coordinates by truncation. Then spread out the finitely many slots used at a time to make predictions depend only on column orders. -/
theorem reduction
    (h : ∀ N : ℕ, ∃ A : Predictor (Vec M (Fin N)), ∀ S, splitBy S → reliable k A S) :
    ∃ A : Predictor (Vec M ℤ), invariant A ∧ ∀ S, splitBy S → reliable k A S := by
  choose B hB using h
  let F := fun n => pull (trunc n) (B (n+1))
  let A := average (hyperfilter ℕ) F
  refine ⟨symmetrize A,invariant_symmetrize A,symmetrize_works A ?_⟩
  intro S hS
  obtain ⟨j,hj⟩ := hS
  apply preserve
  have bounded : ∀ᶠ n in hyperfilter ℕ, ∀ a ∈ S, a.1 j ≤ n :=
    (eventually_all_finset S).mpr (fun a _ =>
      (eventually_ge_atTop (a.1 j)).filter_mono Nat.hyperfilter_le_atTop)
  filter_upwards [bounded] with n hn
  apply restrict_rule
  apply hB
  refine ⟨j,?_⟩
  intro a ha b hb
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
  intro en ep
  change min n (u.1 j) < min n (v.1 j)
  rw [min_eq_right (hn u hu),min_eq_right (hn v hv)]
  exact hj u hu v hv en ep

end GridSpread
end

open Finset
open scoped Classical
noncomputable section
namespace GridSpread
variable {M k : ℕ}

/-- Each new linear constraint freezes at most one further coordinate. -/
lemma eliminate (D : Finset (Finset (Fin M))) :
    ∃ (B : Finset (Fin M)) (v : Fin M → Vec M ℤ), B.card ≤ D.card ∧
      ∀ j ∉ B, 0 < v j j ∧ (∀ l ∉ B, l ≠ j → v j l = 0) ∧
        ∀ s ∈ D, ∑ i ∈ s, v j i = 0 := by
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨∅,fun j l => if l = j then 1 else 0,by simp,?_⟩
    intro j _
    refine ⟨by simp, fun l _ h => by simp [h], by simp⟩
  | @insert s D hs ih =>
    obtain ⟨B,v,hB,hv⟩ := ih
    rw [card_insert_of_notMem hs]
    let c (j) := ∑ i ∈ s, v j i
    by_cases hz : ∀ j ∉ B, c j = 0
    · refine ⟨B,v,by omega,fun j hj => ⟨(hv j hj).1,(hv j hj).2.1,?_⟩⟩
      intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact hz j hj
      exact (hv j hj).2.2 _ ht
    push Not at hz
    obtain ⟨p,hp,hn⟩ := hz
    let w (j l) := c p ^ 2 * v j l - c p * c j * v p l
    refine ⟨insert p B,w,by rw [card_insert_of_notMem hp]; omega,?_⟩
    intro j hj
    have hj' := not_or.mp (mt mem_insert.mpr hj)
    obtain ⟨hpos,hd,hD⟩ := hv j hj'.2
    obtain ⟨_,hpz,hP⟩ := hv p hp
    refine ⟨?_,?_,?_⟩
    · simp only [w,hpz j hj'.2 hj'.1,mul_zero,sub_zero]
      exact mul_pos (sq_pos_of_ne_zero hn) hpos
    · intro l hl hne
      have hl' := not_or.mp (mt mem_insert.mpr hl)
      simp [w,hd l hl'.2 hne,hpz l hl'.2 hl'.1]
    intro t ht
    simp only [w,sum_sub_distrib,← mul_sum]
    rcases mem_insert.mp ht with e | ht
    · subst t; unfold c; ring
    rw [hD t ht,hP t ht]
    simp

lemma uniform (M : ℕ) :
    ∃ H : ℕ, 0 < H ∧ ∀ D : Finset (Finset (Fin M)), ∃ B : Finset (Fin M),
      B.card ≤ D.card ∧ ∀ j ∉ B, ∃ v : Vec M ℤ, 0 < v j ∧
        (∀ i, -(H:ℤ) ≤ v i ∧ v i ≤ H) ∧ ∀ s ∈ D, ∑ i ∈ s, v i = 0 := by
  choose B V hB hv using fun D : Finset (Finset (Fin M)) => eliminate D
  let c (D j i) := (V D j i).natAbs
  let q (D j) := univ.sup (c D j)
  let p (D) := univ.sup (q D)
  refine ⟨univ.sup p + 1,Nat.succ_pos _, fun D => ⟨B D,hB D,fun j hj =>
    ⟨V D j,(hv D j hj).1,?_,(hv D j hj).2.2⟩⟩⟩
  intro i
  have hi : c D j i ≤ q D j := le_sup (f := c D j) (mem_univ i)
  have hj' : q D j ≤ p D := le_sup (f := q D) (mem_univ j)
  have hD : p D ≤ univ.sup p := le_sup (f := p) (mem_univ D)
  unfold c at hi
  omega

abbrev Row (M : ℕ) := Vec M ℤ × Bool

def zeros (u : Vec M ℤ) := univ.filter fun j => u j = 0

structure Legal (k : ℕ) (L : ℤ) (u : Vec M ℤ) : Prop where
  nn : ∀ j, 0 ≤ u j
  mass : ∑ j, u j ≤ L
  size : (zeros u).card ≤ k

lemma Legal.bound {L : ℤ} {u : Vec M ℤ} (h : Legal k L u) (j) : u j ≤ L :=
  le_trans (single_le_sum (f := u) (fun i _ => h.nn i) (mem_univ j)) h.mass

def family (k : ℕ) (L : ℤ) (i : Fin M) : Finset (Row M) :=
  ((Icc (0 : Vec M ℤ) (fun _ => L)) ×ˢ (univ : Finset Bool)).filter fun r =>
    Legal k L r.1 ∧ 0 < r.1 i

lemma family_iff {L : ℤ} {i : Fin M} {r : Row M} :
    r ∈ family k L i ↔ Legal k L r.1 ∧ 0 < r.1 i := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => ?_⟩
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨h.1.nn,h.1.bound⟩,mem_univ _⟩,h⟩

def digit (L : ℤ) (b : Bool) (n : ℤ) := if n = 0 then 0 else if b then 4*L-n else n
def point (L : ℤ) (r : Row M) : Vec M ℤ := fun j => digit L r.2 (r.1 j)
def obs (L : ℤ) (S : Finset (Row M)) : Sample (Vec M ℤ) := table S (point L) Prod.snd

variable {L : ℤ} {i : Fin M} {A : Predictor (Vec M ℤ)}

lemma sep_family (_hu : 0 < L) (k : ℕ) (i : Fin M) : splitBy (obs L (family k L i)) := by
  refine ⟨i,?_⟩
  intro a ha b hb
  obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hb
  obtain ⟨lr,ar⟩ := family_iff.mp hr
  obtain ⟨ls,as'⟩ := family_iff.mp hs
  change r.2 = false → s.2 = true → digit L r.2 (r.1 i) < digit L s.2 (s.1 i)
  intro h g
  have := lr.bound i
  have := ls.bound i
  simp only [digit,h,g,ne_of_gt ar,ne_of_gt as',Bool.false_eq_true,if_false,if_true]
  omega

def tied (A : Predictor (Vec M ℤ)) (k : ℕ) (L : ℤ) (i : Fin M) (R : Finset (Row M)) :=
  R ⊆ family k L i ∧ R.card ≤ k ∧
    ∀ S, R ⊆ S → S ⊆ family k L i → A (obs L S) = A (obs L (family k L i))

lemma choose_tie (good : reliable k A (obs L (family k L i))) :
    ∃ R, tied A k L i R := by
  let d := fun r : Row M => (point L r,r.2)
  obtain ⟨C,hC,hk,hfix⟩ := good.2
  have pre (j : ↥C) : ∃ r ∈ family k L i, d r = j.val := mem_image.mp (hC j.property)
  choose a hs ha using pre
  refine ⟨C.attach.image a, image_subset_iff.mpr (fun j _ => hs j),
    card_image_le.trans (by simpa using hk),?_⟩
  intro S hlo hhi
  have sub : C ⊆ obs L S := by
    intro e he
    let j : ↥C := ⟨e,he⟩
    exact mem_image.mpr ⟨a j,hlo (mem_image_of_mem _ (mem_attach _ _)),ha j⟩
  exact funext fun z => propext (hfix _ sub (image_mono d hhi) z)

lemma low_incoming (bad : Fin M → Finset (Fin M))
    (small : ∀ i, (bad i).card ≤ k*k) (pos : 0 < M) :
    ∃ i, (univ.filter fun j => i ∈ bad j).card ≤ k*k := by
  let count (i : Fin M) := (univ.filter fun j => i ∈ bad j).card
  have eq : ∑ i, count i = ∑ j, (bad j).card := by
    calc
      _ = ∑ i, ∑ j, if i ∈ bad j then 1 else 0 := by simp [count,Finset.sum_boole]
      _ = ∑ j, ∑ i, if i ∈ bad j then 1 else 0 := sum_comm
      _ = _ := by simp
  by_contra! h
  have ne : (univ : Finset (Fin M)).Nonempty := ⟨⟨0,pos⟩,mem_univ _⟩
  exact (ne_of_lt (sum_lt_sum_of_nonempty ne (fun i _ => lt_of_le_of_lt (small i) (h i))))
    eq.symm

/-- Choose a column missed by few supports. For each legal row, a second column avoids its zeros and admits both supports. The prediction on their union identifies the two learners' outputs. -/
lemma common (hm : 2*k*k + k < M) (hl : 0 < L)
    (good : ∀ S, splitBy S → reliable k A S) :
    ∃ i R, tied A k L i R ∧ ∀ r : Row M, Legal k L r.1 →
      (A (obs L R) (point L r) ↔ r.2 = true) := by
  have fit (j : Fin M) := good _ (sep_family hl k j)
  choose R h using fun j => choose_tie (fit j)
  let bad := fun j => (R j).biUnion (fun r => zeros r.1)
  have size (j) : (bad j).card ≤ k*k := by
    calc
      _ ≤ ∑ r ∈ R j, (zeros r.1).card := card_biUnion_le
      _ ≤ ∑ _ ∈ R j, k := sum_le_sum fun r hr => (family_iff.mp ((h j).1 hr)).1.size
      _ = (R j).card * k := by simp
      _ ≤ k*k := Nat.mul_le_mul_right k (h j).2.1
  obtain ⟨i,hi⟩ := low_incoming bad size (by omega)
  refine ⟨i,R i,h i,?_⟩
  intro r hr
  let E := bad i ∪ (univ.filter fun j => i ∈ bad j) ∪ zeros r.1
  have small : E.card < M := by
    have h₁ := (card_union_le (bad i) _).trans (Nat.add_le_add (size i) hi)
    have h₂ : E.card ≤ k*k+k*k+k := (card_union_le _ _).trans (Nat.add_le_add h₁ hr.size)
    rw [show 2*k*k = k*k+k*k by ring] at hm
    omega
  have un : ¬ ∀ j, j ∈ E := by
    intro hall
    have eq : E = univ := eq_univ_of_forall hall
    simp [eq] at small
  obtain ⟨j,hj⟩ := not_forall.mp un
  simp only [E,mem_union,mem_filter,mem_univ,true_and,not_or] at hj
  have cross (a b) (no : b ∉ bad a) : R a ⊆ family k L b := by
    intro w hw
    have le := (family_iff.mp ((h a).1 hw)).1
    have nz : w.1 b ≠ 0 :=
      fun z => no (mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨mem_univ _,z⟩⟩)
    exact family_iff.mpr ⟨le,lt_of_le_of_ne (le.nn b) nz.symm⟩
  have hit : r ∈ family k L j := by
    have nz : r.1 j ≠ 0 := fun z => hj.2 (mem_filter.mpr ⟨mem_univ _,z⟩)
    exact family_iff.mpr ⟨hr,lt_of_le_of_ne (hr.nn j) nz.symm⟩
  let V := R i ∪ R j
  have ea := (h i).2.2 (R i) Subset.rfl (h i).1
  have eb := (h i).2.2 V subset_union_left (union_subset (h i).1 (cross j i hj.1.2))
  have ec := (h j).2.2 V subset_union_right (union_subset (cross i j hj.1.1) (h j).1)
  rw [ea,← eb,ec]
  exact (fit j).1 (point L r,r.2) (mem_image_of_mem _ hit)

def height (M k H : ℕ) := k*M*(2*H+1)+1

/-- A coordinate of a retained row rules out at most 2H+1 possible cut levels. -/
lemma room (H : ℕ) (R : Finset (Row M)) (hs : R.card ≤ k) :
    ∃ t : ℤ, 0 < t ∧ t ≤ height M k H ∧
      ∀ r ∈ R, ∀ j, r.1 j < t ∨ t + 2*(H:ℤ) < r.1 j := by
  let banned (r : Row M) :=
    univ.biUnion fun j => Icc (r.1 j - 2*(H:ℤ)) (r.1 j)
  have small (r : Row M) : (banned r).card ≤ M*(2*H+1) := by
    apply card_biUnion_le.trans
    apply le_trans (b := ∑ _ : Fin M, (2*H+1))
    · apply sum_le_sum
      intro j _
      rw [Int.card_Icc]
      omega
    simp
  have less : (R.biUnion banned).card < (Icc 1 (height M k H : ℤ)).card := by
    rw [Int.card_Icc]
    have hc : (R.biUnion banned).card ≤ k*(M*(2*H+1)) := by
      refine card_biUnion_le.trans ((sum_le_sum fun r _ => small r).trans ?_)
      simpa using Nat.mul_le_mul_right (M*(2*H+1)) hs
    unfold height
    rw [← Nat.mul_assoc] at hc
    omega
  obtain ⟨t,ht,free⟩ := exists_mem_notMem_of_card_lt_card less
  refine ⟨t,by have := (mem_Icc.mp ht).1; omega,(mem_Icc.mp ht).2,?_⟩
  intro r hr j
  by_contra! h
  exact free (mem_biUnion.mpr ⟨r,hr,mem_biUnion.mpr
    ⟨j,mem_univ _,mem_Icc.mpr ⟨by omega,h.1⟩⟩⟩)


/-- A high level changes by d and a low one stays in place. -/
def related (L c d p q : ℤ) : Prop :=
  0 ≤ p ∧ p < 2*L ∧ 0 ≤ q ∧ q < 2*L ∧
  ((p < c ∧ q = p) ∨ (c ≤ p ∧ c ≤ q ∧ q = p+d))

lemma order_digits {c d p p' q q' : ℤ} (hc : 0 < c)
    (h : related L c d p p') (g : related L c d q q') (b a : Bool) :
    digit L b p < digit L a q ↔ digit L b p' < digit L a q' := by
  unfold related at h g
  have e : p = 0 ↔ p' = 0 := by omega
  have f : q = 0 ↔ q' = 0 := by omega
  have lt : p < q ↔ p' < q' := by omega
  have gt : q < p ↔ q' < p' := by omega
  cases b <;> cases a <;> simp only [digit,e,f,Bool.false_eq_true,if_false,if_true] <;>
    split_ifs <;> omega

variable {t H : ℤ} {R : Finset (Row M)} {v : Vec M ℤ}

structure Clear (R : Finset (Row M)) (L t H : ℤ) : Prop where
  ht : 0 < t
  hh : 0 < H
  top : t + H < L
  outside : ∀ r ∈ R, ∀ j, r.1 j < t ∨ t+2*H < r.1 j

def high (t : ℤ) (r : Row M) := univ.filter fun j => t ≤ r.1 j

structure ShiftOK (R : Finset (Row M)) (t H : ℤ) (v : Vec M ℤ) : Prop where
  size : ∀ j, -H ≤ v j ∧ v j ≤ H
  eqn : ∀ r ∈ R, ∑ j ∈ high t r, v j = 0

def move (t : ℤ) (v : Vec M ℤ) (r : Row M) : Row M :=
  (fun j => r.1 j + if t ≤ r.1 j then v j else 0,r.2)

lemma move_closed (cl : Clear R L t H) (ok : ShiftOK R t H v)
    (inc : R ⊆ family k L i) {r : Row M} (hr : r ∈ R) :
    move t v r ∈ family k L i := by
  obtain ⟨h,hp⟩ := family_iff.mp (inc hr)
  have keep (j) : 0 ≤ (move t v r).1 j ∧ ((move t v r).1 j = 0 ↔ r.1 j = 0) := by
    have := cl.outside r hr j
    have := cl.ht
    have := cl.hh
    have := h.nn j
    have := ok.size j
    simp only [move]
    split <;> omega
  apply family_iff.mpr
  refine ⟨⟨fun j => (keep j).1,?_,?_⟩, ?_⟩
  · have s := ok.eqn r hr
    rw [high,sum_filter] at s
    simp only [move,sum_add_distrib,s,add_zero]
    exact h.mass
  · have e : zeros (move t v r).1 = zeros r.1 := by
      ext j
      simp [zeros,(keep j).2]
    rw [e]
    exact h.size
  exact lt_of_le_of_ne (keep i).1 (fun e => hp.ne' ((keep i).2.mp e.symm))

def block (R : Finset (Row M)) := R ×ˢ (univ : Finset Bool)
def leftRow (t : ℤ) (v : Vec M ℤ) (a : Row M × Bool) :=
  if a.2 then move t (-v) a.1 else a.1
def rightRow (t : ℤ) (v : Vec M ℤ) (a : Row M × Bool) :=
  if a.2 then a.1 else move t v a.1

lemma agreed {F : Row M × Bool → Row M} (s : tied A k L i R)
    (sub : ∀ a ∈ block R, F a ∈ family k L i)
    (all : ∀ r ∈ R, ∃ b, F (r,b) = r)
    (label : ∀ a, (F a).2 = a.1.2) :
    A (table (block R) (fun a => point L (F a)) (fun a => a.1.2)) = A (obs L R) := by
  have sc : R ⊆ (block R).image F := by
    intro r hr
    obtain ⟨b,hb⟩ := all r hr
    exact mem_image.mpr ⟨(r,b),mem_product.mpr ⟨hr,mem_univ _⟩,hb⟩
  have eq : obs L ((block R).image F) =
      table (block R) (fun a => point L (F a)) (fun a => a.1.2) := by
    unfold obs table
    rw [image_image]
    exact image_congr fun a _ => Prod.ext rfl (label a)
  rw [← eq,s.2.2 _ sc (image_subset_iff.mpr sub),s.2.2 R Subset.rfl s.1]

/-- Both enlarged samples contain all retained rows. Match them so the high entries move by the same column shifts as the query. Stability and order invariance then identify the predictions. -/
lemma shifted (symm : invariant A) (s : tied A k L i R)
    (cl : Clear R L t H) (ok : ShiftOK R t H v)
    (c : Fin M → ℤ) (cut : ∀ l, t ≤ c l ∧ c l ≤ t+1)
    (x y : Vec M ℤ)
    (query : ∀ l, ∃ p q b, related L (c l) (v l) p q ∧ x l = digit L b p ∧ y l = digit L b q) :
    A (obs L R) x ↔ A (obs L R) y := by
  let F := leftRow t v
  let G := rightRow t v
  have neg : ShiftOK R t H (-v) := by
    constructor
    · intro j; rw [Pi.neg_apply]; have := ok.size j; omega
    · intro r hr; simp only [Pi.neg_apply,sum_neg_distrib,ok.eqn r hr,neg_zero]
  have sf : ∀ a ∈ block R, F a ∈ family k L i := by
    intro a ha
    have hr := (mem_product.mp ha).1
    unfold F leftRow
    split
    · exact move_closed cl neg s.1 hr
    exact s.1 hr
  have sg : ∀ a ∈ block R, G a ∈ family k L i := by
    intro a ha
    have hr := (mem_product.mp ha).1
    unfold G rightRow
    split
    · exact s.1 hr
    exact move_closed cl ok s.1 hr
  have lf (a) : (F a).2 = a.1.2 := by unfold F leftRow; split <;> rfl
  have lg (a) : (G a).2 = a.1.2 := by unfold G rightRow; split <;> rfl
  have rel (a) (ha : a ∈ block R) (l) :
      related L (c l) (v l) ((F a).1 l) ((G a).1 l) := by
    have hu := (family_iff.mp (sf a ha)).1
    have hw := (family_iff.mp (sg a ha)).1
    have := hu.nn l
    have := hu.bound l
    have := hw.nn l
    have := hw.bound l
    have := cl.top
    have := cl.ht
    have := cl.hh
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    have := cl.outside _ (mem_product.mp ha).1 l
    have := ok.size l
    have := cut l
    unfold F G leftRow rightRow
    split <;> simp only [move,Pi.neg_apply] <;> split <;> omega
  have pos (l) := cl.ht.trans_le (cut l).1
  have rwF := agreed s sf (fun r _ => ⟨false,rfl⟩) lf
  have rwG := agreed s sg (fun r _ => ⟨true,rfl⟩) lg
  conv_lhs => rw [← rwF]
  conv_rhs => rw [← rwG]
  apply symm _ (block R) (fun a => point L (F a)) (fun a => point L (G a)) (fun a => a.1.2)
  · intro a ha b hb l
    simp only [point,lf,lg]
    exact order_digits (pos l) (rel a ha l) (rel b hb l) _ _
  · intro a ha l
    obtain ⟨p,q,b,r,hx,hy⟩ := query l
    simp only [point,lf,lg,hx,hy]
    exact order_digits (pos l) (rel a ha l) r _ _
  intro a ha l
  obtain ⟨p,q,b,r,hx,hy⟩ := query l
  simp only [point,lf,lg,hx,hy]
  exact order_digits (pos l) r (rel a ha l) _ _


lemma middle (symm : invariant A) (s : tied A k L i R)
    (j : Fin M) (x : Vec M ℤ) (p : ℤ) (hp : L < p) (hq : p < 2*L) :
    A (obs L R) (Function.update x j p) ↔ A (obs L R) (Function.update x j (4*L-p)) := by
  apply symm _ R (point L) (point L) Prod.snd _ _ (by intros; rfl)
  · intro r hr l
    by_cases e : l = j
    · subst l
      have := (family_iff.mp (s.1 hr)).1.bound j
      simp only [Function.update_self,point,digit]
      split_ifs <;> omega
    simp only [Function.update_of_ne e]
  intro r hr l
  by_cases e : l = j
  · subst l
    have := (family_iff.mp (s.1 hr)).1.bound j
    simp only [Function.update_self,point,digit]
    split_ifs <;> omega
  simp only [Function.update_of_ne e]

/-- Move one coordinate until it lies in the central gap, reflect there, and undo the shifts. Other coordinates of the query stay below their cuts. -/
lemma flipOne (symm : invariant A) (s : tied A k L i R)
    (cl : Clear R L t H) (ok : ShiftOK R t H v)
    (j : Fin M) (grow : 0 < v j) (x : Vec M ℤ)
    (small : ∀ l, l ≠ j → ∃ a b, 0 ≤ a ∧ a ≤ t ∧ x l = digit L b a) :
    A (obs L R) (Function.update x j t) ↔ A (obs L R) (Function.update x j (4*L-t)) := by
  have := cl.top
  have := cl.ht
  have := cl.hh
  have := ok.size j
  let w (p : ℤ) (b : Bool) := Function.update x j (digit L b p)
  have step (p : ℤ) (lo : t ≤ p) (hi : p ≤ L) (b : Bool) :
      A (obs L R) (w p b) ↔ A (obs L R) (w (p+v j) b) := by
    apply shifted symm s cl ok (fun l => if l = j then t else t+1)
      (by intro l; split <;> omega)
    intro l
    by_cases e : l = j
    · subst l
      refine ⟨p,p+v j,b,?_,Function.update_self _ _ _,Function.update_self _ _ _⟩
      rw [if_pos rfl]
      exact ⟨by omega, by omega, by omega, by omega, Or.inr ⟨lo, by omega, rfl⟩⟩
    obtain ⟨a,c,u,d,hx⟩ := small l e
    refine ⟨a,a,c,?_,?_,?_⟩
    · rw [if_neg e]
      exact ⟨u, by omega, u, by omega, Or.inl ⟨by omega,rfl⟩⟩
    · simpa only [w,Function.update_of_ne e] using hx
    · simpa only [w,Function.update_of_ne e] using hx
  have eq (n : ℕ) (p : ℤ) (lo : t ≤ p) (hi : p < 2*L) (hn : L < p+n) :
      A (obs L R) (w p false) ↔ A (obs L R) (w p true) := by
    induction n generalizing p with
    | zero =>
      simpa [w,digit,show p ≠ 0 by omega] using middle symm s j x p (by omega) hi
    | succ n ih =>
      by_cases u : p ≤ L
      · exact (step p lo u false).trans ((ih (p+v j) (by omega) (by omega) (by omega)).trans
          (step p lo u true).symm)
      simpa [w,digit,show p ≠ 0 by omega] using middle symm s j x p (by omega) hi
  simpa [w,digit,show t ≠ 0 by omega] using eq (L+1).toNat t le_rfl (by omega) (by omega)

/-- Set the exceptional coordinates to zero. Flipping the others one by one preserves the prediction but joins two legal rows with opposite labels. -/
lemma finish (symm : invariant A) (s : tied A k L i R)
    (cl : Clear R L t H) (cost : (M:ℤ)*t ≤ L)
    (pred : ∀ r : Row M, Legal k L r.1 → (A (obs L R) (point L r) ↔ r.2 = true))
    (B : Finset (Fin M)) (card : B.card ≤ k)
    (many : ∀ j ∉ B, ∃ v, ShiftOK R t H v ∧ 0 < v j) : False := by
  let u (l) := if l ∈ B then (0 : ℤ) else t
  have ht := cl.ht
  have vv (l) : 0 ≤ u l ∧ u l ≤ t := by unfold u; split <;> omega
  have ok : Legal k L u := by
    refine ⟨fun l => (vv l).1,?_,?_⟩
    · calc
        _ ≤ ∑ _ : Fin M, t := sum_le_sum (fun l _ => (vv l).2)
        _ = (M:ℤ)*t := by simp
        _ ≤ L := cost
    have ze : zeros u = B := by
      ext l
      simp [zeros,u,ht.ne']
    rwa [ze]
  let x (S : Finset (Fin M)) := fun l => digit L (decide (l ∈ S)) (u l)
  have path (S : Finset (Fin M)) : A (obs L R) (x ∅) ↔ A (obs L R) (x S) := by
    induction S using Finset.induction_on with
    | empty => rfl
    | @insert j S hj ih =>
      apply ih.trans
      have same (l) (h : l ≠ j) : x (insert j S) l = x S l := by simp [x,h]
      by_cases b : j ∈ B
      · have eq : x (insert j S) = x S := by
          funext l
          by_cases e : l = j
          · subst l; simp [x,u,b,digit]
          exact same l e
        rw [eq]
      obtain ⟨v,hv,hpos⟩ := many j b
      have lo : Function.update (x S) j t = x S := by
        funext l
        by_cases h : l = j
        · subst l; simp [x,u,hj,b,digit,ht.ne']
        rw [Function.update_of_ne h]
      have hi : Function.update (x S) j (4*L-t) = x (insert j S) := by
        funext l
        by_cases h : l = j
        · subst l; simp [x,u,b,digit,ht.ne']
        rw [Function.update_of_ne h,same l h]
      have step := flipOne symm s cl hv j hpos (x S)
        (fun l _ => ⟨u l,decide (l ∈ S),(vv l).1,(vv l).2,rfl⟩)
      rwa [lo,hi] at step
  have f : x ∅ = point L (u,false) := by funext l; simp [x,point]
  have g : x univ = point L (u,true) := by funext l; simp [x,point]
  have w := path univ
  rw [f,g,pred _ ok,pred _ ok] at w
  exact Bool.false_ne_true (w.mpr rfl)

theorem obstruction (hM : 2*k*k + k < M) (ha : invariant A)
    (hg : ∀ S, splitBy S → reliable k A S) : False := by
  obtain ⟨H,hH,moveSet⟩ := uniform M
  let T := height M k H
  let L : ℤ := ((M:ℤ)+1)*T + H + 1
  have hT : (0:ℤ) < T := by unfold T height; positivity
  have prod : 0 ≤ (M:ℤ)*T := by positivity
  have hl : (T:ℤ)+H < L := by unfold L; rw [add_mul,one_mul]; omega
  obtain ⟨i,R,s,pred⟩ := common hM (L := L) (by omega) hg
  obtain ⟨t,ht,hb,gap⟩ := room H R s.2.1
  have hc : Clear R L t H := ⟨ht,by omega,by change t ≤ T at hb; omega,gap⟩
  have cost : (M:ℤ)*t ≤ L := by
    have hp : (M:ℤ)*t ≤ (M:ℤ)*T := mul_le_mul_of_nonneg_left hb (Int.natCast_nonneg M)
    unfold L
    rw [add_mul,one_mul]
    omega
  obtain ⟨B,hB,d⟩ := moveSet (R.image (high t))
  apply finish ha s hc cost pred B (hB.trans (card_image_le.trans s.2.1))
  intro j hj
  obtain ⟨v,hv,sz,mass⟩ := d j hj
  exact ⟨v,⟨sz,fun a h => mass _ (mem_image_of_mem _ h)⟩,hv⟩

end GridSpread
end

theorem stable_compression_grid_lower {M k : ℕ} (hM : 2*k*k + k < M) :
    ∃ N : ℕ, ¬ has_stable_sample_compression (StableChains.grid M N) k := by
  classical
  by_contra! hall
  suffices h : ∀ N, ∃ A : GridSpread.Predictor (GridSpread.Vec M (Fin N)),
      ∀ S, GridSpread.splitBy S → GridSpread.reliable k A S by
    obtain ⟨A,ha,hg⟩ := GridSpread.reduction h
    exact GridSpread.obstruction hM ha hg
  intro N
  obtain ⟨A,ha⟩ := hall N
  refine ⟨fun S z => A S z = true,fun S hs => ?_⟩
  obtain ⟨fit,C,hC,hk,he⟩ := ha S (coordinate_grid_realizable_of_separated hs)
  refine ⟨fun a h => ?_,C,hC,hk,fun R u v z => ?_⟩
  · exact iff_of_eq (congrArg (· = true) (fit a h))
  exact iff_of_eq (congrArg (· = true) (congrFun (he R u v) z))
