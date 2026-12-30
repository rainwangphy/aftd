import AFTD.Prelude
import AFTD.Kb.Tcs.IsAmpleClass
import AFTD.Kb.Tcs.ConceptClassShatters

/-!
# ample_relative_integer_projection_weights

Topic: learning   Node: 74f89bd4e6c3

Provenance: original. Related work: Partial answer to OP-4584, arXiv:2612.41877 Question 5.2. The projection bijections of Lemma 2.2(a) motivate the equations. The nested case is motivated by arXiv:1812.02099 Section 6.4. Theorem 4.3 of arXiv:2612.41877 gives actual roots through dimension three.

Let X be a finite type with decidable equality. Let C and D be finite sets of functions X → Bool. Suppose C is ample, D is contained in C, and D is either empty or ample. There are integer weights a(v,S) indexed by all functions v : X → Bool and all finite subsets S of X. If a(v,S) is nonzero, then v belongs to C, S is shattered by C, every function agreeing with v outside S belongs to C, and for every w in D there is an i in S where v and w differ. For every v in C and every finite subset Y of X such that v differs from each member of D somewhere in Y, the sum over all S contained in Y and all functions w : X → Bool agreeing with v on Y of a(w,S) is one. The weights can have either sign.
-/

namespace AmpleInterp
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]
abbrev Word (X : Type*) := X → Bool
abbrev Lin (X : Type*) := (Word X → ℚ) →ₗ[ℚ] ℚ

def labels (C : Finset (Word X)) : Finset (Finset X) :=
  univ.filter (concept_class_shatters C)

@[simp] lemma mem_labels {S : Finset X} {C : Finset (Word X)} :
    S ∈ labels C ↔ concept_class_shatters C S := by
  simp [labels]

def flag (S : Finset X) (p : Word X) : Word X → ℚ :=
  fun w => if ∀ i ∈ S, w i = p i then 1 else 0

def ev (v : Word X) : Lin X where
  toFun f := f v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def onClass (C : Finset (Word X)) (L : Lin X) : Prop :=
  ∀ f : Word X → ℚ, (∀ w ∈ C, f w = 0) → L f = 0

variable {C D : Finset (Word X)} {S T : Finset X} {L : Lin X}

lemma flip_eq {i : X} (hi : i ∈ S) (p : Word X) :
    flag S p + flag S (Function.update p i (!p i)) = flag (S.erase i) p := by
  funext w
  have a : (∀ x ∈ S, w x = p x) ↔
      (∀ x ∈ S.erase i, w x = p x) ∧ w i = p i := by
    refine ⟨fun h => ⟨fun x hx => h x (mem_erase.mp hx).2,h i hi⟩, ?_⟩
    rintro ⟨h, e⟩ x hx
    by_cases g : x = i
    · subst x; exact e
    exact h x (mem_erase.mpr ⟨g, hx⟩)
  have b : (∀ x ∈ S, w x = Function.update p i (!p i) x) ↔
      (∀ x ∈ S.erase i, w x = p x) ∧ w i ≠ p i := by
    constructor
    · intro h
      refine ⟨fun x hx => ?_, ?_⟩
      · rw [h x (mem_erase.mp hx).2, Function.update_of_ne (mem_erase.mp hx).1]
      · have e := h i hi
        simp only [Function.update_self] at e
        rw [e]; cases p i <;> decide
    · rintro ⟨h, e⟩ x hx
      by_cases g : x = i
      · subst x
        simp only [Function.update_self]
        revert e
        cases w i <;> cases p i <;> decide
      rw [Function.update_of_ne g]
      exact h x (mem_erase.mpr ⟨g,hx⟩)
  simp only [Pi.add_apply, flag, a, b]
  split_ifs <;> simp_all

lemma change_property {P : ℚ → Prop} (closed : ∀ a b, P (a+b) → P a → P b) {U : Finset X} (hsub' : U ⊆ S)
    (hz : ∀ i ∈ U, ∀ p, P (L (flag (S.erase i) p)))
    {p q : Word X} (hq : ∀ i ∈ S, i ∉ U → p i = q i) (h : P (L (flag S p))) : P (L (flag S q)) := by
  suffices H : ∀ V : Finset X, V ⊆ U → ∀ u : Word X,
      (∀ i ∈ S, i ∉ V → u i = q i) → P (L (flag S u)) → P (L (flag S q)) from
    H U Subset.rfl p hq h
  intro V
  induction V using Finset.induction_on with
  | empty =>
    intro _ u hu he
    have heq : flag S u = flag S q := by
      funext w
      simp only [flag]
      have e : (∀ i ∈ S, w i = u i) ↔ ∀ i ∈ S, w i = q i :=
        ⟨fun hx i hi => (hx i hi).trans (hu i hi (notMem_empty _)),
         fun hx i hi => (hx i hi).trans (hu i hi (notMem_empty _)).symm⟩
      simp only [e]
    rwa [← heq]
  | @insert i V hi ih =>
    intro hsub u hu he
    have hiu : i ∈ U := hsub (mem_insert_self _ _)
    have his : i ∈ S := hsub' hiu
    have hus : V ⊆ U := (subset_insert _ _).trans hsub
    by_cases e : u i = q i
    · refine ih hus u ?_ he
      intro j hj hn
      by_cases g : j = i
      · subst j; exact e
      exact hu _ hj (by simp [g,hn])
    refine ih hus (Function.update u i (!u i)) ?_ ?_
    · intro j hj hn
      by_cases g : j = i
      · subst j
        simp only [Function.update_self]
        revert e
        cases u i <;> cases q i <;> decide
      rw [Function.update_of_ne g]
      exact hu _ hj (by simp [g,hn])
    have t := hz i hiu u
    rw [← flip_eq his u, map_add] at t
    exact closed _ _ t he

lemma propagate {P : ℚ → Prop} (p0 : P 0) (closed : ∀ a b, P (a+b) → P a → P b) (supp : onClass C L)
    (hz : ∀ T ∈ labels C, T ⊆ S → P (L (flag T (fun _ => false))))
    (q : Word X) : P (L (flag S q)) := by
  induction S using Finset.strongInductionOn generalizing q
  · rename_i S ih
    have prev : ∀ i ∈ S, ∀ p, P (L (flag (S.erase i) p)) := by
      intro i hi p
      exact ih _ (erase_ssubset hi) (fun T hT h => hz _ hT (h.trans (erase_subset _ _))) p
    by_cases hs : concept_class_shatters C S
    · exact change_property closed Subset.rfl prev (fun _ h hn => False.elim (hn h)) (hz S (mem_labels.mpr hs) Subset.rfl)
    unfold concept_class_shatters at hs
    push Not at hs
    obtain ⟨f,hf⟩ := hs
    let p : Word X := fun i => if hi : i ∈ S then f ⟨i,hi⟩ else false
    apply change_property closed Subset.rfl prev (p := p) (fun _ h hn => False.elim (hn h))
    have none : ∀ w ∈ C, flag S p w = 0 := by
      intro w hw
      refine if_neg ?_
      intro h
      obtain ⟨i,hi⟩ := hf w hw
      apply hi
      simpa [p] using h i i.property
    rw [supp _ none]
    exact p0

lemma vanish (supp : onClass C L)
    (hz : ∀ T ∈ labels C, T ⊆ S → L (flag T (fun _ => false)) = 0)
    (q : Word X) : L (flag S q) = 0 :=
  propagate (P := fun x => x = 0) rfl (fun a b h ha => by simpa [ha] using h) supp hz q

def weighted (C : Finset (Word X)) (a : C → ℚ) : Lin X where
  toFun f := ∑ w : C, a w * f w
  map_add' f g := by simp [mul_add, sum_add_distrib]
  map_smul' r f := by simp [mul_sum, mul_left_comm]

lemma weighted_on (a : C → ℚ) : onClass C (weighted C a) := by
  intro f hf
  change ∑ w : C, a w * f w = 0
  exact sum_eq_zero fun w _ => by rw [hf w w.property, mul_zero]

def transform (C : Finset (Word X)) : (C → ℚ) →ₗ[ℚ] (labels C → ℚ) where
  toFun a t := weighted C a (flag t.val (fun _ => false))
  map_add' a b := by ext; simp [weighted, add_mul, sum_add_distrib]
  map_smul' r a := by ext; simp [weighted, mul_assoc, mul_sum]

lemma full (p w : Word X) :
    flag univ p w = if w = p then 1 else 0 := by
  simp [flag, funext_iff]

lemma transform_inj (C : Finset (Word X)) : Function.Injective (transform C) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro a ha
  funext w
  have hz : ∀ T ∈ labels C, T ⊆ univ →
      weighted C a (flag T (fun _ => false)) = 0 :=
    fun T hT _ => congrFun ha ⟨T,hT⟩
  have hv := vanish (weighted_on a) hz w.val
  change ∑ u : C, a u * flag univ w.val u.val = 0 at hv
  simpa [full, ← Subtype.ext_iff] using hv

lemma interpolate (hC : is_ample_class C) (r : labels C → ℚ) :
    ∃ L : Lin X, onClass C L ∧ ∀ T : labels C,
      L (flag T.val (fun _ => false)) = r T := by
  have hcard : C.card = (labels C).card := by
    rw [hC.2]
    apply congrArg Finset.card
    ext t
    rw [Finset.mem_filter, mem_labels]
    exact and_iff_right (mem_univ _)
  have hdim : Module.finrank ℚ (C → ℚ) = Module.finrank ℚ (labels C → ℚ) := by
    simp only [Module.finrank_pi,Fintype.card_coe,hcard]
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
    (transform_inj C)
  obtain ⟨a,ha⟩ := sur r
  exact ⟨weighted C a, weighted_on a, fun T => congrFun ha T⟩

def mon (T : Finset X) := flag T (fun _ => false)

lemma flag_const (S : Finset X) (q : Word X) {v w : Word X}
    (h : ∀ i ∈ S, v i = w i) : flag S q v = flag S q w := by
  have : (∀ i ∈ S, v i = q i) ↔ (∀ i ∈ S, w i = q i) :=
    ⟨fun h' i hi => (h i hi).symm.trans (h' _ hi),
     fun h' i hi => (h i hi).trans (h' _ hi)⟩
  simp only [flag,this]

def Dual (C : Finset (Word X)) (B : Finset X → Lin X) : Prop :=
  ∀ S, onClass C (B S) ∧
    (S ∉ labels C → B S = 0) ∧
    ∀ T ∈ labels C, B S (mon T) = if S = T then 1 else 0

lemma dual_exists (hC : is_ample_class C) : ∃ B, Dual C B := by
  suffices aux : ∀ S : Finset X, ∃ L : Lin X, onClass C L ∧
      (S ∉ labels C → L = 0) ∧
      ∀ T ∈ labels C, L (mon T) = if S = T then 1 else 0 by
    choose B hb using aux
    exact ⟨B,hb⟩
  intro S
  by_cases hs : S ∈ labels C
  · obtain ⟨L,hL,h⟩ := interpolate hC (fun T => if S = T.val then 1 else 0)
    exact ⟨L,hL,fun hn => (hn hs).elim,fun T ht => h ⟨T,ht⟩⟩
  · refine ⟨0,fun _ _ => rfl,fun _ => rfl,?_⟩
    intro T ht
    rw [if_neg (show S ≠ T from fun e => hs (e ▸ ht))]
    rfl

variable {B : Finset X → Lin X}

lemma dual_zero (h : Dual C B) (hST : ¬ S ⊆ T) (q : Word X) :
    B S (flag T q) = 0 := by
  apply vanish (h S).1 _ q
  intro U hu hut
  exact ((h S).2.2 _ hu).trans (if_neg (fun e : S = U => hST (e.symm ▸ hut)))

lemma dual_cube (h : Dual C B) (v : Word X)
    (hv : B S (flag univ v) ≠ 0)
    (w : Word X) (hw : ∀ i, i ∉ S → w i = v i) : w ∈ C := by
  by_contra hnot
  apply hv
  refine change_property (P := fun x => x = 0)
    (fun a b h ha => by simpa [ha] using h) (S := univ) (p := w) (U := S) (subset_univ _) ?_ ?_ ?_
  · intro i hi q
    apply dual_zero h
    intro sub
    exact (mem_erase.mp (sub hi)).1 rfl
  · exact fun i _ => hw i
  · apply (h S).1
    intro u hu
    rw [full, if_neg (by rintro rfl; contradiction)]

lemma dual_expand (h : Dual C B) {K : Lin X} (hk : onClass C K)
    (T : Finset X) (q : Word X) :
    ∑ S : Finset X, K (mon S) * B S (flag T q) = K (flag T q) := by
  let L : Lin X := (∑ S : Finset X, K (mon S) • B S) - K
  have hs : onClass C L := by
    intro f hf
    dsimp only [L]
    rw [LinearMap.sub_apply, LinearMap.sum_apply]
    rw [sum_eq_zero (fun s _ => by
      rw [LinearMap.smul_apply, (h s).1 f hf, smul_zero])]
    exact sub_eq_zero.mpr (hk f hf).symm
  have hz : ∀ S ∈ labels C, S ⊆ T → L (mon S) = 0 := by
    intro S hS _
    dsimp only [L]
    rw [LinearMap.sub_apply, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, smul_eq_mul, fun U => (h U).2.2 _ hS]
    simp
  have e := vanish hs hz q
  dsimp only [L] at e
  rw [LinearMap.sub_apply, LinearMap.sum_apply] at e
  simp only [LinearMap.smul_apply, smul_eq_mul] at e
  exact sub_eq_zero.mp e

def remainder (J : Finset X → Lin X) (v : Word X) : Lin X :=
  ev v - ∑ S : Finset X, mon S v • J S

variable {J : Finset X → Lin X}

lemma remainder_eq (J : Finset X → Lin X) (v : Word X) (f : Word X → ℚ) :
    remainder J v f = f v - ∑ S : Finset X, mon S v * J S f := by
  simp only [remainder, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul]
  rfl

lemma remainder_on (h : Dual D J) (hDC : D ⊆ C) {v : Word X} (hv : v ∈ C) :
    onClass C (remainder J v) := by
  intro f hf
  rw [remainder_eq, hf v hv]
  rw [sum_eq_zero (fun s _ => by
    rw [(h s).1 f (fun w hw => hf w (hDC hw)), mul_zero]), sub_zero]

lemma remainder_const (h : Dual D J) {v w : Word X}
    (ha : ∀ i ∈ S, v i = w i) (q : Word X) :
    remainder J v (flag S q) = remainder J w (flag S q) := by
  rw [remainder_eq, remainder_eq,flag_const S q ha]
  congr 1
  apply sum_congr rfl
  intro U _
  by_cases hu : U ⊆ S
  · rw [show mon U v = mon U w from flag_const _ _ fun i hi => ha _ (hu hi)]
  rw [dual_zero h hu, mul_zero,mul_zero]

lemma remainder_in (h : Dual D J) {v : Word X} (hv : v ∈ D) (q : Word X) :
    remainder J v (flag S q) = 0 := by
  rw [remainder_eq]
  exact sub_eq_zero.mpr (dual_expand h (K := ev v) (fun f hf => hf v hv) S q).symm

lemma remainder_missing (h : Dual D J) (v : Word X)
    (miss : ∀ w ∈ D, ∃ i ∈ S, v i ≠ w i) :
    remainder J v (flag S v) = 1 := by
  rw [remainder_eq]
  have z : ∀ w ∈ D, flag S v w = 0 := by
    intro w hw
    obtain ⟨i,hi,ne⟩ := miss _ hw
    exact if_neg (fun hm => ne (hm _ hi).symm)
  rw [sum_eq_zero (fun s _ => by rw [(h s).1 _ z,mul_zero]), sub_zero]
  exact if_pos (fun _ _ => rfl)

lemma sum_flags (L : Lin X) (S : Finset X) (v : Word X) :
    ∑ w : Word X, (if ∀ i ∈ S, w i = v i then L (flag univ w) else 0) =
      L (flag S v) := by
  have eq : (∑ w : Word X, if ∀ i ∈ S, w i = v i then flag univ w else 0) =
      flag S v := by
    funext z
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single z]
    · split_ifs with h
      · rw [full, if_pos rfl, flag, if_pos h]
      · simp [flag,h]
    · intro w _ hw
      split
      · simp [full, Ne.symm hw]
      · rfl
    · simp
  rw [← eq, map_sum]
  refine sum_congr rfl (fun w _ => ?_)
  split <;> simp

lemma dual_empty : Dual (∅ : Finset (Word X)) (fun _ => 0) := by
  intro S
  refine ⟨fun _ _ => rfl,fun _ => rfl,?_⟩
  intro T ht
  obtain ⟨v,hv,_⟩ := (mem_labels.mp ht) (fun _ => false)
  simp at hv

def integral (x : ℚ) : Prop := ∃ n : ℤ, (n : ℚ) = x

lemma intsub {a b : ℚ} (ha : integral a) (hb : integral b) : integral (a-b) := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  exact ⟨x-y,by simp⟩

lemma intdual (h : Dual C B) (S T : Finset X) (v : Word X) : integral (B S (flag T v)) := by
  refine propagate (P := integral) ⟨0,by simp⟩ ?_ (h S).1 ?_ v
  · intro a b hab ha
    simpa using intsub hab ha
  intro U hu _
  rw [show flag U (fun _ => false) = mon U from rfl, (h S).2.2 _ hu]
  split
  · exact ⟨1,by simp⟩
  · exact ⟨0,by simp⟩

lemma intrem (h : Dual D J) (S : Finset X) (v : Word X) : integral (remainder J v (mon S)) := by
  have im : ∀ t, integral (mon t v) := by
    intro t
    unfold mon flag
    split
    · exact ⟨1,by simp⟩
    · exact ⟨0,by simp⟩
  rw [remainder_eq]
  apply intsub (im S)
  have ip : ∀ t, integral (mon t v * J t (mon S)) := by
    intro t
    obtain ⟨x,hx⟩ := im t
    obtain ⟨y,hy⟩ := intdual h t S (fun _ => false)
    exact ⟨x*y, by rw [Int.cast_mul,hx,hy]; rfl⟩
  unfold integral at *
  choose f hf using ip
  exact ⟨∑ t, f t, by rw [Int.cast_sum]; simp only [hf]⟩

def weight (B J : Finset X → Lin X) (v : Word X) (S : Finset X) : ℚ :=
  remainder J v (mon S) * B S (flag univ v)

lemma intweight (h : Dual C B) (g : Dual D J) (v : Word X) (S : Finset X) :
    integral (weight B J v S) := by
  obtain ⟨x,hx⟩ := intrem g S v
  obtain ⟨y,hy⟩ := intdual h S univ v
  exact ⟨x*y,by rw [Int.cast_mul,hx,hy]; rfl⟩

lemma allowed (h : Dual C B) (g : Dual D J) {v : Word X} (hne : weight B J v S ≠ 0) :
    v ∈ C ∧ concept_class_shatters C S ∧
    (∀ w : Word X, (∀ i, i ∉ S → w i = v i) → w ∈ C) ∧
    ∀ w ∈ D, ∃ i ∈ S, v i ≠ w i := by
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp hne
  have c := dual_cube h v b
  refine ⟨c v (fun _ _ => rfl),?_,c,?_⟩
  · apply mem_labels.mp
    by_contra hn
    apply b
    rw [(h S).2.1 hn]
    rfl
  · intro w hw
    by_contra! hn
    apply a
    exact (remainder_const g hn (fun _ => false)).trans (remainder_in g hw _)

lemma weight_proj (h : Dual C B) (g : Dual D J) (hDC : D ⊆ C)
    {v : Word X} (hv : v ∈ C) (Y : Finset X)
    (miss : ∀ w ∈ D, ∃ i ∈ Y, v i ≠ w i) :
    ∑ S ∈ Y.powerset, ∑ w : Word X,
      (if ∀ i ∈ Y, w i = v i then weight B J w S else 0) = 1 := by
  calc
    _ = ∑ S ∈ Y.powerset, remainder J v (mon S) * B S (flag Y v) := by
      refine sum_congr rfl ?_
      intro S hS
      rw [← sum_flags (B S), mul_sum]
      refine sum_congr rfl ?_
      intro w _
      by_cases e : ∀ i ∈ Y, w i = v i
      · rw [if_pos e, if_pos e, weight]
        have e' : ∀ i ∈ S, w i = v i := fun i hi => e i (mem_powerset.mp hS hi)
        rw [show remainder J w (mon S) = remainder J v (mon S) from
          remainder_const g e' (fun _ => false)]
      rw [if_neg e, if_neg e, mul_zero]
    _ = ∑ S : Finset X, remainder J v (mon S) * B S (flag Y v) := by
      apply sum_subset (subset_univ _)
      intro S _ hs
      rw [dual_zero h (fun hsub : S ⊆ Y => hs (mem_powerset.mpr hsub)), mul_zero]
    _ = remainder J v (flag Y v) := dual_expand h (remainder_on g hDC hv) Y v
    _ = 1 := remainder_missing g v miss

end
end AmpleInterp

theorem ample_relative_integer_projection_weights {X : Type*} [Fintype X] [DecidableEq X]
    (C D : Finset (X → Bool)) (hC : is_ample_class C) (hDC : D ⊆ C)
    (hD : D = ∅ ∨ is_ample_class D) :
    ∃ a : (X → Bool) → Finset X → ℤ,
      (∀ v S, a v S ≠ 0 → v ∈ C ∧ concept_class_shatters C S ∧
        (∀ w : X → Bool, (∀ i, i ∉ S → w i = v i) → w ∈ C) ∧
        ∀ w ∈ D, ∃ i ∈ S, v i ≠ w i) ∧
      ∀ v ∈ C, ∀ Y : Finset X, (∀ w ∈ D, ∃ i ∈ Y, v i ≠ w i) →
        ∑ S ∈ Y.powerset, ∑ w : X → Bool,
          (if ∀ i ∈ Y, w i = v i then a w S else 0) = 1 := by
  classical
  obtain ⟨B,h⟩ := AmpleInterp.dual_exists hC
  have ex : ∃ J, AmpleInterp.Dual D J := by
    rcases hD with rfl|hD
    · exact ⟨_,AmpleInterp.dual_empty⟩
    exact AmpleInterp.dual_exists hD
  obtain ⟨J,g⟩ := ex
  have hi := AmpleInterp.intweight h g
  unfold AmpleInterp.integral at hi
  choose a ha using hi
  refine ⟨a, ?_, ?_⟩
  · intro v S ne
    apply AmpleInterp.allowed h g (v := v) (S := S)
    rw [← ha]
    exact_mod_cast ne
  intro v hv Y miss
  have e := AmpleInterp.weight_proj h g hDC hv Y miss
  simp_rw [← ha] at e
  exact_mod_cast e
