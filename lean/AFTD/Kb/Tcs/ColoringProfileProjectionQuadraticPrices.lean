import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionTest
import AFTD.Kb.Tcs.ColoringProfileProjectionMatching
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileProjectionDifferences

/-!
# coloring_profile_projection_quadratic_prices

Topic: information   Node: 96d0759c70fe

Provenance: original. Related work: OP-4256, IN-3473, toward coloring_profile_nested_shared_optimum and ordered blocks. See the recurrence in arXiv:2612.27023 and the bounded-size Theorem 11 in arXiv:2612.29650. New argument recorded in state/campaigns/color3473/Quadratic.md.

For all natural n,m, any finite family F of subsets of Fin n and any new rows R indexed by Fin m, take real z,E,L with 0<z<1 and L+z<1. Assume ColoringProjection.Safe F z E and a real size bound s on Fin (m+1) with |R j|z ≤ s(j.succ) for all j. If ColoringQuadratic.certificateQ s 0 z E L holds, then ColoringProjection.Safe (F ∪ ColoringKernel.rows R) z L. The certificate uses position 0 for the query and requires a nonnegative lower bound vector on the minors for each fitting nominal support count vector and its virtual matching solution. On each retained set and for each weak ordering of the extra masses, require adjusted linear prices satisfying the quadratic inequality of ColoringQuadratic.tilted for every nonnegative mass vector respecting that order. Each unordered disjoint pair pays the product of its masses times the residual lower bound.
-/

namespace ColoringKernel
noncomputable section
open Finset ColoringDiff
variable {m : ℕ} {q V : SetFn m} {U T : Finset (Fin m)} {i : Fin m}

def pay (q V : SetFn m) (T : Finset (Fin m)) (i : Fin m) :=
  ∑ A ∈ T.powerset, if i ∈ A then q A * V (T \ A) else 0

def remVal (U : Finset (Fin m)) (V : SetFn m) : SetFn m :=
  fun T => if U ⊆ T then V (T \ U) else 0

lemma pay_add (q V W : SetFn m) (x : ℝ) (T) (i) :
    pay q (fun A => V A + x * W A) T i = pay q V T i + x * pay q W T i := by
  simp only [pay,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun A _ => ?_
  split <;> ring

lemma pay_shift (V W : SetFn m) (U T : Finset (Fin m)) (i) (x : ℝ) :
    pay (fun A => V A + if A = U then x else 0) W T i =
      pay V W T i + (if i ∈ U then x * remVal U W T else 0) := by
  have e : (∑ A ∈ T.powerset, if A = U then (if i ∈ U then x * W (T \ U) else 0) else 0)
      = if i ∈ U then x * remVal U W T else 0 := by
    simp only [sum_ite_eq',mem_powerset]
    unfold remVal
    split_ifs <;> simp_all
  rw [← e,pay,pay,← sum_add_distrib]
  refine sum_congr rfl fun A _ => ?_
  by_cases h : A = U
  · subst A
    split_ifs <;> ring
  simp [h]

lemma pay_rem (q V : SetFn m) (U T : Finset (Fin m)) (i) :
    pay q (remVal U V) T i = if U ⊆ T then pay q V (T \ U) i else 0 := by
  by_cases sub : U ⊆ T
  · rw [if_pos sub]
    have f : (T \ U).powerset = T.powerset.filter fun A => U ⊆ T \ A := by
      ext A
      simp only [mem_filter,mem_powerset,subset_iff,mem_sdiff]
      have := subset_iff.mp sub
      grind
    rw [pay,pay,f,sum_filter]
    refine sum_congr rfl fun A _ => ?_
    have e : (T \ A) \ U = (T \ U) \ A := by ext; simp; tauto
    simp only [remVal,e]
    split_ifs <;> simp
  · rw [if_neg sub]
    exact sum_eq_zero fun A _ => by
      have h : ¬ U ⊆ T \ A := fun s => sub (s.trans sdiff_subset)
      simp [remVal,h]

lemma rem_step (r : matching q V) (hi : i ∈ T) (U : Finset (Fin m)) :
    remVal U V T = remVal U V (T.erase i) - pay q (remVal U V) T i +
      if i ∈ U then remVal U V T else 0 := by
  rw [pay_rem]
  by_cases h : U ⊆ T
  · rw [if_pos h]
    by_cases hu : i ∈ U
    · have off : ¬ U ⊆ T.erase i := fun w => notMem_erase i T (w hu)
      have z : pay q V (T \ U) i = 0 :=
        sum_eq_zero fun A ha => if_neg fun m => (mem_sdiff.mp (mem_powerset.mp ha m)).2 hu
      simp [z,hu,remVal,off]
    have st : U ⊆ T.erase i := by
      intro a ha
      exact mem_erase.mpr ⟨ne_of_mem_of_not_mem ha hu,h ha⟩
    have e : T.erase i \ U = (T \ U).erase i := by ext; simp; tauto
    simp only [remVal,if_pos h,if_pos st,if_neg hu,add_zero,e]
    exact r.2 _ i (mem_sdiff.mpr ⟨hi,hu⟩)
  · have e : ¬ U ⊆ T.erase i := fun w => h (w.trans (erase_subset ..))
    simp [remVal,h,e]

lemma match_shift (r : matching q V) (U : Finset (Fin m)) (ne : U.Nonempty) (x : ℝ) :
    matching (fun A => q A + if A = U then x else 0)
      (fun T => V T + (-x) * remVal U V T) := by
  have nil : ¬ U ⊆ ∅ := by simpa using ne.ne_empty
  constructor
  · simp [r.1,remVal,nil]
  intro T i hi
  have e : remVal U (fun A => V A + -x * remVal U V A) T = remVal U V T := by
    have off : ¬ U ⊆ T \ U := by
      obtain ⟨a,h⟩ := ne
      exact fun s => (mem_sdiff.mp (s h)).2 h
    simp [remVal,off]
  change V T + -x * remVal U V T = _ - pay (fun A => q A + if A = U then x else 0)
    (fun T => V T + -x * remVal U V T) T i
  rw [pay_shift,e,pay_add]
  have a : V T = V (T.erase i) - pay q V T i := r.2 T i hi
  have b := rem_step r hi U
  split_ifs at b ⊢ <;> linarith only [a,congrArg (x * ·) b]

def balance (q d : SetFn m) (S : Family m) :=
  fun U => q U - if U ∈ S then d U else 0

lemma undo (r : matching q V) (d : SetFn m) (pos : ∀ U, 0 ≤ d U)
    (S : Family m) (ne : ∀ U ∈ S, U.Nonempty) :
    ∃ P, matching (balance q d S) P ∧
      ∀ T, (∀ A, A ⊂ T → 0 ≤ V A) →
        V T ≤ P T ∧ P T - V T ≤ ∑ U ∈ S, d U * remVal U P T := by
  induction S using Finset.induction_on with
  | empty => exact ⟨V,by rw [show balance q d ∅ = q from funext fun A => by simp [balance]]; exact r,by simp⟩
  | @insert U S us ih =>
    obtain ⟨P,p,b⟩ := ih fun A a => ne _ (mem_insert_of_mem a)
    have hu := ne _ (mem_insert_self ..)
    let R := fun A => P A + d U * remVal U P A
    refine ⟨R,?_,?_⟩
    · have e : balance q d (insert U S) =
          fun A => balance q d S A + if A = U then -d U else 0 := by
        funext A
        by_cases a : A = U
        · subst A
          simp [balance,us,sub_eq_add_neg]
        simp [balance,a]
      rw [e]
      simpa only [neg_neg] using match_shift p U hu (-d U)
    intro T t
    have nn (A) (ha : A ⊂ T) : 0 ≤ P A :=
      le_trans (t A ha) (b A fun B hb => t _ (hb.trans ha)).1
    have plus (A) (s : A ⊆ T) : 0 ≤ d U * remVal U P A := by
      apply mul_nonneg (pos _)
      rw [remVal]
      split
      next sub =>
        obtain ⟨a,ha⟩ := hu
        exact nn _ ⟨sdiff_subset.trans s,fun e =>
          (mem_sdiff.mp (e (s (sub ha)))).2 ha⟩
      exact le_rfl
    have grow (A) (s : A ⊆ T) : P A ≤ R A := le_add_of_nonneg_right (plus A s)
    refine ⟨(b T t).1.trans (grow T Subset.rfl),?_⟩
    rw [sum_insert us]
    have eq : remVal U R T = remVal U P T := by
      have off : ¬ U ⊆ T \ U := by
        obtain ⟨a,h⟩ := hu
        exact fun s => (mem_sdiff.mp (s h)).2 h
      simp [R,remVal,off]
    rw [eq]
    have comp : (∑ A ∈ S, d A * remVal A P T) ≤ ∑ A ∈ S, d A * remVal A R T := by
      apply sum_le_sum
      intro A _
      apply mul_le_mul_of_nonneg_left _ (pos A)
      simp only [remVal]
      split
      · exact grow _ sdiff_subset
      exact le_rfl
    change P T + d U * remVal U P T - V T ≤ _
    linarith only [(b T t).2,comp]

lemma match_congr {p : SetFn m} (r : matching q V) (eq : ∀ U, U.Nonempty → q U = p U) :
    matching p V := by
  refine ⟨r.1,fun T i hi => (r.2 T i hi).trans ?_⟩
  congr 1
  refine sum_congr rfl fun U _ => ?_
  split
  next h => rw [eq U ⟨i,h⟩]
  rfl

def markExtra (w : Family m → ℝ) : SetFn m :=
  fun U => ∑ C, if C.biUnion id = U then w C else 0

def reward (P : SetFn m) (T : Finset (Fin m)) (C : Family m) : ℝ :=
  if (C.biUnion id).Nonempty then remVal (C.biUnion id) P T else 0

lemma sum_reward (P : SetFn m) (T : Finset (Fin m)) (w : Family m → ℝ) :
    ∑ U ∈ univ.erase (∅ : Finset (Fin m)), markExtra w U * remVal U P T =
    ∑ C, w C * reward P T C := by
  simp only [markExtra,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun C _ => ?_
  simp only [reward,sum_ite_eq,mem_erase,mem_univ,and_true,nonempty_iff_ne_empty,mul_ite,mul_zero]

def priced (k : Finset (Fin m) → ℕ) (z E : ℝ) (P : SetFn m) (T : Finset (Fin m)) :=
  ∃ f : Family m → ℝ, (∀ B, 0 ≤ f B) ∧ E * ∑ B, f B ≤ P T ∧
    ∀ C, available k C → reward P T C * (1-z)^(C.card-1) ≤
       ∑ B, if (C ∩ B).card = 1 then f B else 0

lemma loss_le {z E : ℝ} {k : Finset (Fin m) → ℕ} {w : Family m → ℝ}
    {P : SetFn m} (zz : z < 1) (c : cuts z E k w) (p : priced k z E P T) :
    ∑ C, w C * reward P T C ≤ P T := by
  obtain ⟨f,pos,cost,bill⟩ := p
  calc
    _ ≤ ∑ C, ∑ B, (if (C ∩ B).card = 1 then w C / (1-z)^(C.card-1) else 0) * f B := by
      refine sum_le_sum fun C _ => ?_
      by_cases e : w C = 0
      · simp [e]
      have h := bill C (c.2.1 _ e)
      have v : 0 < (1-z)^(C.card-1) := by positivity
      calc
        _ = w C / (1-z)^(C.card-1) * (reward P T C * (1-z)^(C.card-1)) := by
          field_simp
        _ ≤ _ := by
          apply le_trans (mul_le_mul_of_nonneg_left h (div_nonneg (c.1 _) v.le))
          rw [mul_sum]
          exact sum_le_sum fun B _ => by split <;> simp
    _ ≤ _ := by
      rw [sum_comm]
      apply le_trans _ cost
      rw [mul_sum]
      refine sum_le_sum fun B _ => ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (c.2.2 B) (pos B)

lemma priced_nn {z E : ℝ} {k : Finset (Fin m) → ℕ} {w : Family m → ℝ}
    (zz : z < 1) (c : cuts z E k w)
    (r : matching (fun A => q A + markExtra w A) V)
    (bill : ∀ P, matching q P → ∀ T, priced k z E P T) (T : Finset (Fin m)) :
    0 ≤ V T := by
  have pos (U) : 0 ≤ markExtra w U := by
    exact sum_nonneg fun C _ => by split <;> first | exact c.1 _ | exact le_rfl
  obtain ⟨P,hp,bound⟩ := undo r (markExtra w) pos (univ.erase ∅)
    (fun U h => nonempty_iff_ne_empty.mpr (mem_erase.mp h).1)
  have mp : matching q P := match_congr hp fun U hu => by simp [balance,hu.ne_empty]
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    have b := (bound T ih).2
    rw [sum_reward] at b
    linarith only [b,loss_le zz c (bill P mp T)]

def virtualMass (k : Finset (Fin m) → ℕ) (z L : ℝ) (i : Fin m) : SetFn m :=
  fun U => nominal k z U + if U = {i} then 1-L-through (nominal k z) i else 0

def certificate (s : Fin m → ℝ) (i : Fin m) (z E L : ℝ) : Prop :=
  ∀ (k : Finset (Fin m) → ℕ),
    (∀ j, j ≠ i → through (nominal k z) j ≤ s j) →
    ∀ P, matching (virtualMass k z L i) P → ∀ T, priced k z E P T

lemma price_test {s : Fin m → ℝ} {z E L : ℝ} (zz : z < 1)
    (p : certificate s i z E L) : test s i z E L := by
  intro k w P c fit r
  let x := 1-L-through (nominal k z) i
  have h := match_shift r {i} (singleton_nonempty i) x
  have a := match_congr (p := fun A => virtualMass k z L i A + markExtra w A) h
    (fun U _ => by simp only [virtualMass,effective,markExtra,x]; ring)
  have b := priced_nn zz c a (p k fit) univ
  have e : (univ : Finset (Fin m)) \ {i} = univ.erase i := by ext; simp
  simp only [remVal,subset_univ,↓reduceIte,e,x] at b
  linarith only [b]
end
end ColoringKernel

open Finset ColoringKernel ColoringProjection in
theorem coloring_profile_projection_cluster_prices {n m : ℕ} {F : Finset (Finset (Fin n))}
    {z E L : ℝ} (R : Fin m → Finset (Fin n)) (zp : 0 < z) (zz : z < 1)
    (cap : L+z < 1) (safe : Safe F z E)
    (s : Fin (m+1) → ℝ) (size : ∀ j, ((R j).card:ℝ)*z ≤ s j.succ)
    (hp : ColoringKernel.certificate s 0 z E L) : Safe (F ∪ rows R) z L := by
  exact coloring_profile_projection_test R zp zz cap safe s size (price_test zz hp)

namespace ColoringQuadratic
noncomputable section
open Finset ColoringKernel ColoringDiff
variable {m : ℕ} {q V : SetFn m} {U A T : Finset (Fin m)} {i : Fin m}

def bill (d W : SetFn m) (S : Family m) (T : Finset (Fin m)) :=
  ∑ A ∈ S, d A * remVal A W T

def cross (d L : SetFn m) (A U T : Finset (Fin m)) :=
  d A * d U * remVal A (remVal U L) T

def twice (d L : SetFn m) (S : Family m) (T : Finset (Fin m)) :=
  ∑ A ∈ S, ∑ U ∈ S, cross d L A U T

lemma both : A ⊆ T ∧ U ⊆ T \ A ↔ U ⊆ T ∧ A ⊆ T \ U := by
  constructor
  · rintro ⟨a,b⟩
    exact ⟨b.trans sdiff_subset,fun i h =>
      mem_sdiff.mpr ⟨a h,fun g => (mem_sdiff.mp (b g)).2 h⟩⟩
  rintro ⟨a,b⟩
  exact ⟨b.trans sdiff_subset,fun i h =>
    mem_sdiff.mpr ⟨a h,fun g => (mem_sdiff.mp (b g)).2 h⟩⟩

lemma cross_symm (d L : SetFn m) (A U T) : cross d L A U T = cross d L U A T := by
  have c : (T \ A) \ U = (T \ U) \ A := by
    ext i
    simp only [mem_sdiff]
    tauto
  have p : A ⊆ T ∧ U ⊆ T \ A ↔ U ⊆ T ∧ A ⊆ T \ U := both
  by_cases e : A ⊆ T ∧ U ⊆ T \ A
  · obtain ⟨u,a⟩ := p.mp e
    simp only [cross,remVal,if_pos e.1,if_pos e.2,if_pos u,if_pos a,c,mul_comm (d A) (d U)]
  have g := mt p.mpr e
  unfold cross remVal
  split_ifs <;> first | ring1 | tauto

lemma diag (d L : SetFn m) (hu : U.Nonempty) (T) : cross d L U U T = 0 := by
  obtain ⟨i,h⟩ := hu
  have off : ¬ U ⊆ T \ U := fun g => (mem_sdiff.mp (g h)).2 h
  simp [cross,remVal,off]

lemma twice_step (d L : SetFn m) (hu : U.Nonempty) {S : Family m} (us : U ∉ S) (T) :
    twice d L (insert U S) T = twice d L S T + 2 * ∑ A ∈ S, cross d L A U T := by
  have eq : (∑ A ∈ S, cross d L U A T) = ∑ A ∈ S, cross d L A U T :=
    sum_congr rfl fun A _ => cross_symm d L U A T
  simp only [twice,sum_insert us,diag d L hu,sum_add_distrib,eq]
  ring

lemma upper (r : matching q V) (d L : SetFn m) (pos : ∀ U, 0 ≤ d U)
    (S : Family m) (ne : ∀ U ∈ S, U.Nonempty) :
    ∃ P, matching (balance q d S) P ∧
      ∀ T, (∀ A, A ⊂ T → 0 ≤ L A ∧ L A ≤ V A) →
        V T ≤ P T ∧ P T - V T + twice d L S T / 2 ≤ bill d P S T := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨V,by rw [show balance q d ∅ = q from funext fun A => by simp [balance]]; exact r,
      by simp [bill,twice]⟩
  | @insert U S us ih =>
    obtain ⟨P,p,b⟩ := ih fun A a => ne _ (mem_insert_of_mem a)
    have hu := ne _ (mem_insert_self ..)
    let R := fun A => P A + d U * remVal U P A
    refine ⟨R,?_,?_⟩
    · have e : balance q d (insert U S) =
          fun A => balance q d S A + if A = U then -d U else 0 := by
        funext A
        by_cases a : A = U
        · subst A
          simp [balance,us,sub_eq_add_neg]
        simp [balance,a]
      rw [e]
      simpa only [neg_neg] using match_shift p U hu (-d U)
    intro T t
    have low (A) (s : A ⊆ T) : 0 ≤ remVal U L A ∧ remVal U L A ≤ remVal U P A := by
      simp only [remVal]
      split
      next sub =>
        obtain ⟨i,hi⟩ := hu
        have g : A \ U ⊂ T :=
          ⟨sdiff_subset.trans s,fun e => (mem_sdiff.mp (e (s (sub hi)))).2 hi⟩
        exact ⟨(t _ g).1,(t _ g).2.trans (b _ fun B h => t _ (h.trans g)).1⟩
      exact ⟨le_rfl,le_rfl⟩
    have grow (A) (s : A ⊆ T) : P A ≤ R A :=
      le_add_of_nonneg_right (mul_nonneg (pos _) ((low A s).1.trans (low A s).2))
    refine ⟨(b T t).1.trans (grow T Subset.rfl),?_⟩
    have eq : remVal U R T = remVal U P T := by
      have off : ¬ U ⊆ T \ U := by
        obtain ⟨a,h⟩ := hu
        exact fun s => (mem_sdiff.mp (s h)).2 h
      simp [R,remVal,off]
    have comp : bill d P S T + ∑ A ∈ S, cross d L A U T ≤ bill d R S T := by
      rw [bill,bill,← sum_add_distrib]
      refine sum_le_sum fun A _ => ?_
      by_cases h : A ⊆ T
      · have g := mul_le_mul_of_nonneg_left (low (T \ A) sdiff_subset).2
          (mul_nonneg (pos A) (pos U))
        simp only [cross,remVal,if_pos h,R] at g ⊢
        linarith only [g]
      simp [cross,remVal,h]
    rw [twice_step d L hu us,bill,sum_insert us,eq]
    change P T + d U * remVal U P T - V T +
      (twice d L S T + 2 * ∑ A ∈ S, cross d L A U T)/2 ≤
      d U * remVal U P T + bill d R S T
    linarith only [(b T t).2,comp]

def cheaper (d e : SetFn m) := ∀ A B, d A ≤ d B → e A ≤ e B

def tilted (k : Finset (Fin m) → ℕ) (z E : ℝ) (P L : SetFn m) (T : Finset (Fin m)) :=
  ∀ r : SetFn m, (∀ U, 0 ≤ r U) →
    ∃ W : SetFn m, priced k z E W T ∧
      ∀ d : SetFn m, (∀ U, 0 ≤ d U) → cheaper r d →
        W T + L T + bill d P (univ.erase ∅) T ≤
          P T + bill d W (univ.erase ∅) T + twice d L (univ.erase ∅) T / 2

def feasible (k : Finset (Fin m) → ℕ) (z E : ℝ) (P : SetFn m) :=
  ∃ L : SetFn m, (∀ T, 0 ≤ L T) ∧ ∀ T, tilted k z E P L T

lemma positive {z E : ℝ} {k : Finset (Fin m) → ℕ} {w : Family m → ℝ}
    (zz : z < 1) (c : cuts z E k w)
    (r : matching (fun A => q A + markExtra w A) V)
    (b : ∀ P, matching q P → feasible k z E P) (T : Finset (Fin m)) :
    0 ≤ V T := by
  have pos (U) : 0 ≤ markExtra w U := by
    exact sum_nonneg fun C _ => by split <;> first | exact c.1 _ | exact le_rfl
  let S : Family m := univ.erase ∅
  have ne : ∀ U ∈ S, U.Nonempty := fun U h => nonempty_iff_ne_empty.mpr (mem_erase.mp h).1
  obtain ⟨P,hp,_⟩ := undo r (markExtra w) pos S ne
  have mp : matching q P := match_congr hp fun U hu => by simp [balance,S,hu.ne_empty]
  obtain ⟨L,l,t⟩ := b P mp
  obtain ⟨Q,hq,bound⟩ := upper r (markExtra w) L pos S ne
  have same : Q = P := by
    funext A
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      rcases A.eq_empty_or_nonempty with e|⟨i,it⟩
      · rw [e,hp.1,hq.1]
      rw [hp.2 A i it,hq.2 A i it, ih _ (erase_ssubset it)]
      congr 1
      refine sum_congr rfl fun U _ => ?_
      split
      next a =>
        rw [ih _ ⟨sdiff_subset,fun g => (mem_sdiff.mp (g it)).2 a⟩]
      exact rfl
  rw [same] at bound
  apply le_trans (l T)
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    obtain ⟨W,p,v⟩ := t T (markExtra w) pos
    have cost : bill (markExtra w) W S T ≤ W T := by
      unfold bill S
      rw [sum_reward]
      exact loss_le zz c p
    have a := (bound T (fun A h => ⟨l A,ih A h⟩)).2
    have m := v (markExtra w) pos fun _ _ e => e
    unfold S at cost a
    linarith only [cost,a,m]

def certificateQ (s : Fin m → ℝ) (i : Fin m) (z E L : ℝ) : Prop :=
  ∀ (k : Finset (Fin m) → ℕ),
    (∀ j, j ≠ i → through (nominal k z) j ≤ s j) →
    ∀ P, matching (virtualMass k z L i) P → feasible k z E P

lemma quad_test {s : Fin m → ℝ} {z E L : ℝ} (zz : z < 1)
    (p : certificateQ s i z E L) : test s i z E L := by
  intro k w P c fit r
  let x := 1-L-through (nominal k z) i
  have h := match_shift r {i} (singleton_nonempty i) x
  have a := match_congr (p := fun A => virtualMass k z L i A + markExtra w A) h
    (fun U _ => by simp only [virtualMass,effective,markExtra,x]; ring)
  have b := positive zz c a (p k fit) univ
  have e : (univ : Finset (Fin m)) \ {i} = univ.erase i := by ext; simp
  simp only [remVal,subset_univ,↓reduceIte,e,x] at b
  linarith only [b]
end
end ColoringQuadratic

open Finset ColoringKernel ColoringProjection ColoringQuadratic in
theorem coloring_profile_projection_quadratic_prices {n m : ℕ} {F : Finset (Finset (Fin n))}
    {z E L : ℝ} (R : Fin m → Finset (Fin n)) (zp : 0 < z) (zz : z < 1)
    (cap : L+z < 1) (safe : Safe F z E)
    (s : Fin (m+1) → ℝ) (size : ∀ j, ((R j).card:ℝ)*z ≤ s j.succ)
    (hp : ColoringQuadratic.certificateQ s 0 z E L) : Safe (F ∪ rows R) z L := by
  exact coloring_profile_projection_test R zp zz cap safe s size (quad_test zz hp)
