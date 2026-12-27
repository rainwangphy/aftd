import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsConnectedAllocation
import AFTD.Kb.GameTheoryEconomics.AllocationIsEfc
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.CommonRankBelowTopEfxEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsPathConnected
import AFTD.Kb.GameTheoryEconomics.IsSubmodular
import AFTD.Kb.GameTheoryEconomics.PathEfcEnvyFreeableUpper
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# path_submodular_efc_envy_freeable_lower

Topic: fair_division   Node: da5f4a6ffc75

Provenance: original. Related work: Connected variant of OP-4563. Compare connected EF1 for monotone goods in arXiv:2209.01348 and the unrestricted EF1 incompatibility in arXiv:2610.14994 Theorem 5.1. Experiments 84006, 84013, 84037 and 84044.

For every n at least three and every pair of natural numbers m and k with m strictly larger than n times k, there are n monotone submodular real valuations on sets of the m goods, each zero on the empty set, for which no complete allocation connected on the path is simultaneously envy-free up to k goods and envy-freeable by nonnegative subsidies. Goods are ordered by their indices and each bundle must be an interval, possibly empty.
-/

set_option maxHeartbeats 2300000


namespace TailMarket
open Finset
variable {n m k : ℕ}

lemma seat (hm : n*k < m) (t : Fin m) (et : t.val = 3*k) (e : Fin 3 ↪ Fin n)
    (A : Fin m → Fin n) (v : Fin n → Finset (Fin m) → ℝ)
    (cap : ∀ i S, 0 ≤ v i S ∧ v i S ≤ 20)
    (huge : ∀ i, i ∉ Set.range e → ∀ S, v i S = if (∃ x ∈ S, t ≤ x) then 20 else 0)
    (small : ∀ i S, v (e i) S < 20)
    (low : ∀ S, (¬ ∃ x ∈ S, t ≤ x) → v (e 2) S ≤ 10)
    (hi : ∀ S, (∃ x ∈ S, t ≤ x) → 11 ≤ v (e 2) S)
    (ef : allocation_is_efc k v A) (p : Fin n → ℝ)
    (paid : ∀ i j, v i (allocation_bundle A j) + p j ≤ v i (allocation_bundle A i) + p i) :
    (∀ i, i ∉ Set.range e → ∃ x ∈ allocation_bundle A i, t ≤ x) ∧
      ∃ j, ∃ x ∈ allocation_bundle A (e j), t ≤ x := by
  classical
  have core : ∃ j, ∃ x ∈ allocation_bundle A (e j), t ≤ x := by
    by_contra no
    have weak := low (allocation_bundle A (e 2)) (fun h => no ⟨2,h⟩)
    choose R remv using fun j => ef (e 2) j
    let F := (univ : Finset (Fin n)) \ univ.image e
    have count : F.card = n - 3 := by
      unfold F
      rw [card_sdiff_of_subset (subset_univ _), card_image_of_injective _ e.injective]
      simp
    have cover : Ici t ⊆ F.biUnion R := by
      intro x hx
      have hx' := mem_Ici.mp hx
      have own : x ∈ allocation_bundle A (A x) := mem_filter.mpr ⟨mem_univ _,rfl⟩
      have outside : A x ∈ F := by
        refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
        intro h
        obtain ⟨j,_,ej⟩ := mem_image.mp h
        exact no ⟨j,x,ej.symm ▸ own,hx'⟩
      refine mem_biUnion.mpr ⟨A x,outside,?_⟩
      by_contra miss
      have h := hi (allocation_bundle A (A x) \ R (A x))
        ⟨x,mem_sdiff.mpr ⟨own,miss⟩,hx'⟩
      linarith only [h,(remv (A x)).2.2,weak]
    have bound : (Ici t).card ≤ (n-3)*k := calc
      _ ≤ (F.biUnion R).card := card_le_card cover
      _ ≤ ∑ j ∈ F, (R j).card := card_biUnion_le
      _ ≤ ∑ _j ∈ F, k := sum_le_sum fun j _ => (remv j).2.1
      _ = (n-3)*k := by rw [sum_const,smul_eq_mul,count]
    rw [Fin.card_Ici,et,Nat.sub_mul] at bound
    have lt := t.isLt
    omega
  refine ⟨?_,core⟩
  intro i out
  by_contra no
  obtain ⟨j,hj⟩ := core
  have one := paid i (e j)
  rw [huge i out _,if_pos hj,huge i out _,if_neg no] at one
  linarith only [one,paid (e j) i,(cap (e j) (allocation_bundle A i)).1,
    small j (allocation_bundle A (e j))]

end TailMarket



namespace TailMarket
open Finset
variable {n m : ℕ}

lemma select (t : Fin m) (e : Fin 3 ↪ Fin n) (A : Fin m → Fin n)
    (v : Fin n → Finset (Fin m) → ℝ) (p : Fin n → ℝ)
    (h : is_connected_allocation A)
    (huge : ∀ i, i ∉ Set.range e → ∀ S, v i S = if (∃ x ∈ S, t ≤ x) then 20 else 0)
    (paid : ∀ i j, v i (allocation_bundle A j) + p j ≤ v i (allocation_bundle A i) + p i)
    (outside : ∀ i, i ∉ Set.range e → ∃ x ∈ allocation_bundle A i, t ≤ x)
    (core : ∃ j, ∃ x ∈ allocation_bundle A (e j), t ≤ x)
    (pure : ∀ i : Fin 3, ∀ S T : Finset (Fin m), (∀ x ∈ S, t ≤ x) →
      (∃ x ∈ T, t ≤ x) → v (e i) S ≤ v (e i) T) :
    ∃ f : Fin 3 ↪ Fin n, (∀ x : Fin m, x ≤ t → A x ∈ Set.range f) ∧
      (∀ i, v (e i) (allocation_bundle A (e i)) ≤ v (e i) (allocation_bundle A (f i))) ∧
      ∀ i, p (e i) ≤ p (f i) := by
  classical
  have across (j : Fin n) (touch : ∃ y ∈ allocation_bundle A j, t ≤ y)
      (x : Fin m) (hx : x ≤ t) (own : A x = j) : A t = j := by
    obtain ⟨y,hy,ty⟩ := touch
    have hit := h j x (mem_filter.mpr ⟨mem_univ _,own⟩) y hy t hx ty
    exact (mem_filter.mp hit).2
  have left (x : Fin m) (hx : x ≤ t) : A x ∈ Set.range e ∨ A t = A x := by
    by_cases inside : A x ∈ Set.range e
    · exact .inl inside
    exact .inr (across _ (outside (A x) inside) x hx rfl)
  by_cases old : A t ∈ Set.range e
  · refine ⟨e,?_,fun _ => le_rfl,fun _ => le_rfl⟩
    intro x hx
    rcases left x hx with ok|eq
    · exact ok
    rw [← eq]
    exact old
  obtain ⟨r,hr⟩ := core
  have ne (i : Fin 3) : A t ≠ e i := fun eq => old ⟨i,eq.symm⟩
  have tail : ∀ x ∈ allocation_bundle A (e r), t ≤ x := by
    intro x hx
    by_contra bad
    exact ne r (across _ hr x (le_of_not_ge bad) (mem_filter.mp hx).2)
  let g (i : Fin 3) := if i = r then A t else e i
  have inj : Function.Injective g := by
    intro i j eq
    unfold g at eq
    by_cases ir : i = r
    · rw [if_pos ir] at eq
      by_cases jr : j = r
      · exact ir.trans jr.symm
      rw [if_neg jr] at eq
      exact (ne j eq).elim
    rw [if_neg ir] at eq
    by_cases jr : j = r
    · rw [if_pos jr] at eq
      exact (ne i eq.symm).elim
    rw [if_neg jr] at eq
    exact e.injective eq
  let f : Fin 3 ↪ Fin n := ⟨g,inj⟩
  have fr : f r = A t := if_pos rfl
  have same (i : Fin 3) (hi : i ≠ r) : f i = e i := if_neg hi
  have hit : ∃ x ∈ allocation_bundle A (A t), t ≤ x :=
    ⟨t,mem_filter.mpr ⟨mem_univ _,rfl⟩,le_rfl⟩
  refine ⟨f,?_,?_,?_⟩
  · intro x hx
    rcases left x hx with ⟨i,eq⟩|eq
    · have ir : i ≠ r := by
        intro h'
        subst i
        exact ne r (across _ hr x hx eq.symm)
      exact ⟨i,(same i ir).trans eq⟩
    exact ⟨r,fr.trans eq⟩
  · intro i
    by_cases ir : i = r
    · subst i
      rw [fr]
      exact pure r _ _ tail hit
    rw [same i ir]
  intro i
  by_cases ir : i = r
  · subst i
    rw [fr]
    have z := paid (A t) (e r)
    rw [huge _ old (allocation_bundle A (e r)),if_pos hr,
      huge _ old (allocation_bundle A (A t)),if_pos hit] at z
    exact le_of_add_le_add_left z
  rw [same i ir]

end TailMarket


namespace PathBudget
open Finset
abbrev J := Fin 3
variable {m n : ℕ}
abbrev Goods (m : ℕ) := Finset (Fin m)
def hits (S T : Goods m) : Prop := ∃ x ∈ S, x ∈ T
instance (S T : Goods m) : Decidable (hits S T) := by unfold hits; infer_instance
noncomputable def cover (k : ℕ) (T S : Goods m) : ℝ := if hits S T then k else 0
def Good (v : Goods m → ℝ) : Prop :=
  v ∅ = 0 ∧ is_monotone_valuation v ∧ is_submodular v
lemma Good.add {f g : Goods m → ℝ} (a : Good f) (b : Good g) : Good (fun S => f S + g S) := by
  unfold Good
  refine ⟨by simp [a.1,b.1],⟨add_nonneg a.2.1.1 b.2.1.1,
    fun S U h => add_le_add (a.2.1.2 S U h) (b.2.1.2 S U h)⟩,?_⟩
  intro S U x h hx
  linarith only [a.2.2 S U x h hx,b.2.2 S U x h hx]

lemma cover_good (k : ℕ) (T : Goods m) : Good (cover k T) := by
  have z : cover k T ∅ = 0 := by simp [cover,hits]
  have mo (S U : Goods m) (h : S ⊆ U) : cover k T S ≤ cover k T U := by
    unfold cover
    by_cases e : hits S T
    · obtain ⟨x,hx,t⟩ := e
      rw [if_pos (show hits S T from ⟨x,hx,t⟩),if_pos (show hits U T from ⟨x,h hx,t⟩)]
    rw [if_neg e]
    split <;> positivity
  refine ⟨z,⟨z.ge,mo⟩,?_⟩
  intro S U x h _
  by_cases hx : x ∈ T
  · have both (V : Goods m) : cover k T (insert x V) = k :=
      if_pos (show hits (insert x V) T from ⟨x,mem_insert_self _ _,hx⟩)
    rw [both,both]
    exact sub_le_sub_left (mo S U h) _
  have eq (V : Goods m) : cover k T (insert x V) = cover k T V := by
    have e : hits (insert x V) T ↔ hits V T := by
      constructor
      · rintro ⟨y,hy,ht⟩
        rcases mem_insert.mp hy with rfl|h'
        · exact (hx ht).elim
        exact ⟨y,h',ht⟩
      rintro ⟨y,hy,ht⟩
      exact ⟨y,mem_insert_of_mem hy,ht⟩
    simp only [cover,e]
  rw [eq,eq,sub_self,sub_self]

variable (a b c d : Fin m)
noncomputable def core (i : J) (S : Goods m) : ℝ :=
  if i = 0 then cover 5 (Icc a b) S + cover 3 (Ici c) S + cover 1 (Ici b) S
  else if i = 1 then cover 5 {a} S + cover 1 {c} S + cover 1 (Ici c) S + cover 6 (Ici b) S
  else cover 1 {a} S + cover 1 (Icc b c) S + cover 3 (Ici d) S +
    cover 4 (Icc a b ∪ Ici d) S + cover 3 (Ici c) S + cover 1 (Ici b) S

lemma core_good (i : J) : Good (core a b c d i) := by
  fin_cases i <;> unfold core <;>
    norm_num <;> repeat' first | apply Good.add | apply cover_good

lemma bounds (k : ℕ) (T S : Goods m) : 0 ≤ cover k T S ∧ cover k T S ≤ k := by
  unfold cover; split <;> simp

lemma top (i : J) (S : Goods m) : core a b c d i S < 20 := by
  unfold core
  split_ifs <;> simp only [cover] <;> split_ifs <;> norm_num

lemma low (S : Goods m) (ns : ¬ ∃ x ∈ S, d ≤ x) : core a b c d 2 S ≤ 10 := by
  have no : cover 3 (Ici d) S = 0 := by simp [cover,hits,ns]
  simp only [core,show (2 : J) ≠ 0 by decide,show (2 : J) ≠ 1 by decide,if_false,no]
  simp only [cover]
  split_ifs <;> norm_num

lemma minimum (bc : b ≤ c) (cd : c < d)
    (T : Goods m) (e : ∃ x ∈ T, d ≤ x) :
    11 ≤ core a b c d 2 T := by
  obtain ⟨x,hx,l⟩ := e
  have e₁ : hits T (Ici d) := ⟨x,hx,mem_Ici.mpr l⟩
  have e₂ : hits T (Icc a b ∪ Ici d) := ⟨x,hx,mem_union_right _ (mem_Ici.mpr l)⟩
  have e₃ : hits T (Ici c) := ⟨x,hx,mem_Ici.mpr (cd.le.trans l)⟩
  have e₄ : hits T (Ici b) := ⟨x,hx,mem_Ici.mpr (bc.trans (cd.le.trans l))⟩
  have ep : cover 3 (Ici d) T = 3 := by simp [cover,e₁]
  have eq : cover 4 (Icc a b ∪ Ici d) T = 4 := by simp [cover,e₂]
  have er : cover 3 (Ici c) T = 3 := by simp [cover,e₃]
  have es : cover 1 (Ici b) T = 1 := by simp [cover,e₄]
  simp only [core,show (2 : J) ≠ 0 by decide,show (2 : J) ≠ 1 by decide,if_false,ep,eq,er,es]
  <;> linarith only [(bounds 1 {a} T).1,(bounds 1 (Icc b c) T).1]

lemma pure (ab : a ≤ b) (bc : b ≤ c) (cd : c < d)
    (i : J) (S T : Goods m) (h : ∀ x ∈ S, d ≤ x) (e : ∃ x ∈ T, d ≤ x) :
    core a b c d i S ≤ core a b c d i T := by
  have same (k : ℕ) (R : Goods m)
      (u : ∀ x y, d ≤ x → d ≤ y → x ∈ R → y ∈ R) : cover k R S ≤ cover k R T := by
    unfold cover
    by_cases m' : hits S R
    · obtain ⟨x,hx,l⟩ := m'
      obtain ⟨y,hy,r⟩ := e
      rw [if_pos (show hits S R from ⟨x,hx,l⟩),
          if_pos (show hits T R from ⟨y,hy,u x y (h x hx) r l⟩)]
    rw [if_neg m']
    split <;> positivity
  unfold core
  split_ifs <;> repeat' apply add_le_add
  all_goals apply same; intro x y hx hy; simp only [mem_union,mem_Icc,mem_Ici,mem_singleton]; omega



end PathBudget
namespace PathBudget
open Finset
variable {m n : ℕ}
-- For each of three gaps, record whether an additional owner occurs.
def seen (i j : J) (q : Bool) (k : J) : Prop := i = k ∨ j = k ∨ q = true
instance (i j : J) (q : Bool) (k : J) : Decidable (seen i j q k) := by
  unfold seen; infer_instance


def stable (w : J → J → ℕ) : Prop :=
  w 0 1 + w 1 0 ≤ w 0 0 + w 1 1 ∧
  w 0 2 + w 2 0 ≤ w 0 0 + w 2 2 ∧
  w 1 2 + w 2 1 ≤ w 1 1 + w 2 2 ∧
  w 0 1 + w 1 2 + w 2 0 ≤ w 0 0 + w 1 1 + w 2 2 ∧
  w 0 2 + w 1 0 + w 2 1 ≤ w 0 0 + w 1 1 + w 2 2

instance (w : J → J → ℕ) : Decidable (stable w) := by unfold stable; infer_instance

def extraOK (a b c d u t : J) (flag : Bool) : Prop :=
  flag = true → u ≠ t ∧ (a = u ∨ a = t) ∧ (b = u ∨ b = t) ∧
    (c = u ∨ c = t) ∧ (d = u ∨ d = t)

instance (a b c d u t : J) (flag : Bool) : Decidable (extraOK a b c d u t flag) := by
  unfold extraOK; infer_instance


variable {A : Fin m → J}
lemma member (A : Fin m → J) (i) (x) : x ∈ allocation_bundle A i ↔ A x = i := by
  simp [allocation_bundle]

lemma between (h : is_connected_allocation A) {a b t} (eq : A a = A b)
    (l : a ≤ t) (r : t ≤ b) : A a = A t :=
  ((member A (A a) t).mp
    (h (A a) a ((member A _ _).mpr rfl) b ((member A _ _).mpr eq.symm) t l r)).symm

lemma triple (a b u v : J) (ab : a ≠ b) (ua : u ≠ a) (ub : u ≠ b) (vu : v ≠ u) :
    v = a ∨ v = b :=
  (show ∀ a b u v : Fin 3, a ≠ b → u ≠ a → u ≠ b → v ≠ u → v = a ∨ v = b by decide)
    a b u v ab ua ub vu

lemma code (h : is_connected_allocation A) (a b c d u t : Fin m) (ut : u ≤ t)
    (ha : a ≤ u ∨ t ≤ a) (hb : b ≤ u ∨ t ≤ b)
    (hc : c ≤ u ∨ t ≤ c) (hd : d ≤ u ∨ t ≤ d) :
    ∃ q : Bool, extraOK (A a) (A b) (A c) (A d) (A u) (A t) q ∧
      ∀ j, hits (allocation_bundle A j) (Icc u t) ↔ seen (A u) (A t) q j := by
  have ends (j) (e : A u = j ∨ A t = j) : hits (allocation_bundle A j) (Icc u t) := by
    rcases e with e|e
    · exact ⟨u,(member A _ _).mpr e,mem_Icc.mpr ⟨le_rfl,ut⟩⟩
    exact ⟨t,(member A _ _).mpr e,mem_Icc.mpr ⟨ut,le_rfl⟩⟩
  by_cases ex : ∃ p, u ≤ p ∧ p ≤ t ∧ A p ≠ A u ∧ A p ≠ A t
  · obtain ⟨p,l,r,nu,nt⟩ := ex
    have ne : A u ≠ A t := fun e => nu (between h e l r).symm
    have outside (s) (hs : s ≤ u ∨ t ≤ s) : A s = A u ∨ A s = A t := by
      apply triple _ _ _ _ ne nu nt
      intro e
      rcases hs with h₁|h₁
      · exact nu (e.symm.trans (between h e h₁ l))
      exact nt (between h e.symm r h₁)
    refine ⟨true, fun _ => ⟨ne,outside _ ha,outside _ hb,outside _ hc,outside _ hd⟩,?_⟩
    intro j
    refine ⟨fun _ => Or.inr (Or.inr rfl),fun _ => ?_⟩
    by_cases e : j = A p
    · exact ⟨p,(member A _ _).mpr e.symm,mem_Icc.mpr ⟨l,r⟩⟩
    exact ends j ((triple _ _ _ _ ne nu nt e).imp Eq.symm Eq.symm)
  refine ⟨false,fun e => Bool.noConfusion e,?_⟩
  intro j
  constructor
  · rintro ⟨p,hp,t'⟩
    obtain ⟨l,r⟩ := mem_Icc.mp t'
    rw [← (member A j p).mp hp]
    by_cases e : A p = A u
    · exact .inl e.symm
    exact .inr (.inl (not_not.mp (fun ne => ex ⟨p,l,r,e,ne⟩)).symm)
  rintro (e|e|e)
  · exact ends j (.inl e)
  · exact ends j (.inr e)
  contradiction

lemma stable_of_paid (w : J → J → ℕ) (p : J → ℝ)
    (e : ∀ i j, (w i j : ℝ) + p j ≤ w i i + p i) : stable w := by
  unfold stable
  refine ⟨?_,?_,?_,?_,?_⟩
  · suffices (w 0 1 : ℝ) + w 1 0 ≤ w 0 0 + (w 1 1 : ℝ) by exact_mod_cast this
    linarith only [e 0 1,e 1 0]
  · suffices (w 0 2 : ℝ) + w 2 0 ≤ w 0 0 + (w 2 2 : ℝ) by exact_mod_cast this
    linarith only [e 0 2,e 2 0]
  · suffices (w 1 2 : ℝ) + w 2 1 ≤ w 1 1 + (w 2 2 : ℝ) by exact_mod_cast this
    linarith only [e 1 2,e 2 1]
  · suffices (w 0 1 : ℝ) + w 1 2 + w 2 0 ≤ (w 0 0 : ℝ) + w 1 1 + w 2 2 by exact_mod_cast this
    linarith only [e 0 1,e 1 2,e 2 0]
  · suffices (w 0 2 : ℝ) + w 1 0 + w 2 1 ≤ (w 0 0 : ℝ) + w 1 1 + w 2 2 by exact_mod_cast this
    linarith only [e 0 2,e 1 0,e 2 1]


def bit (x : Bool) (k : ℕ) : ℕ := if x then k else 0
def price (i : J) (pa pc l r s t : Bool) : ℕ :=
  if i = 0 then bit l 5 + bit (s || t) 3 + bit (r || (s || t)) 1
  else if i = 1 then bit pa 5 + bit pc 1 + bit (s || t) 1 + bit (r || (s || t)) 6
  else bit pa 1 + bit r 1 + bit t 3 + bit (l || t) 4 +
    bit (s || t) 3 + bit (r || (s || t)) 1

def tab (a b c d : J) (x y z : Bool) (t : J → Bool) (i j : J) : ℕ :=
  price i (decide (a = j)) (decide (c = j)) (decide (seen a b x j))
    (decide (seen b c y j)) (decide (seen c d z j)) (t j)

def extraTail (a b c d : J) (x y z : Bool) (t : J → Bool) : Prop :=
  t d = true ∧ ∀ j, t j = true → j ≠ d →
    ¬ seen a b x j ∧ ¬ seen b c y j ∧ ¬ seen c d z j

instance (a b c d : J) (x y z : Bool) (t : J → Bool) :
    Decidable (extraTail a b c d x y z t) := by unfold extraTail; infer_instance

def passes (a b c d : J) (w : J → J → ℕ) : Prop :=
  (a = b → 5 ≤ w 0 0 ∧ 4 ≤ w 2 2) ∧
  (b = c → 1 ≤ w 0 0 ∧ 6 ≤ w 1 1 ∧ 2 ≤ w 2 2) ∧
  (c = d → 4 ≤ w 0 0 ∧ 7 ≤ w 1 1 ∧ 4 ≤ w 2 2)
instance (a b c d : J) (w : J → J → ℕ) : Decidable (passes a b c d w) := by
  unfold passes; infer_instance

def bits (x y z : Bool) (i : J) := if i = 0 then x else if i = 1 then y else z

lemma impossible (a b : J) : ∀ (c d : J),
    (a = c → a = b) → (b = d → b = c) → (a = d → a = b) →
    ∀ x y z, extraOK a b c d a b x → extraOK a b c d b c y → extraOK a b c d c d z →
    ∀ p q r, extraTail a b c d x y z (bits p q r) →
    passes a b c d (tab a b c d x y z (bits p q r)) →
    ¬ stable (tab a b c d x y z (bits p q r)) := by
  fin_cases a <;> fin_cases b <;> decide

variable {a b c d : Fin m}

lemma gap_bound {S : Goods m} (_ab : a ≤ b) (bc : b ≤ c) (_cd : c ≤ d)
    (i : J) :
    (hits S (Icc a b) → ([5,0,4] : List ℕ).getD i.val 0 ≤ core a b c d i S) ∧
    (hits S (Icc b c) → ([1,6,2] : List ℕ).getD i.val 0 ≤ core a b c d i S) ∧
    (hits S (Icc c d) → ([4,7,4] : List ℕ).getD i.val 0 ≤ core a b c d i S) := by
  have mt (T U : Goods m) (s : T ⊆ U) (h : hits S T) : hits S U := by
    obtain ⟨t,ht,u⟩ := h
    exact ⟨t,ht,s u⟩
  have a₁ := mt (Icc a b) (Icc a b ∪ Ici d) subset_union_left
  have b₁ := mt (Icc b c) (Ici b) (fun _ h => mem_Ici.mpr (mem_Icc.mp h).1)
  have c₁ := mt (Icc c d) (Ici c) (fun _ h => mem_Ici.mpr (mem_Icc.mp h).1)
  have c₂ := mt (Icc c d) (Ici b) (fun _ h => mem_Ici.mpr (bc.trans (mem_Icc.mp h).1))
  refine ⟨?_,?_,?_⟩
  · intro h
    fin_cases i <;> norm_num [core,cover,h,a₁ h,List.getD] <;> split_ifs <;> norm_num
  · intro h
    fin_cases i <;> norm_num [core,cover,h,b₁ h,List.getD] <;> split_ifs <;> norm_num
  intro h
  fin_cases i <;> norm_num [core,cover,h,c₁ h,c₂ h,List.getD] <;> split_ifs <;> norm_num


lemma project {A : Fin m → Fin n} (f : J ↪ Fin n) (h : is_connected_allocation A)
    (all : ∀ x, x ≤ d → A x ∈ Set.range f) :
    ∃ B : Fin m → J, is_connected_allocation B ∧ ∀ x, x ≤ d → A x = f (B x) := by
  have ex (x : Fin m) : ∃ j, f j = A (min x d) := all _ (min_le_right _ _)
  choose B e using ex
  refine ⟨B,?_,fun x l => by rw [e,min_eq_left l]⟩
  intro i x hx y hy z l r
  apply (member B i z).mpr
  apply f.injective
  rw [e]
  refine (mem_filter.mp (h (f i) (min x d) ?_ (min y d) ?_ (min z d)
    (min_le_min_right d l) (min_le_min_right d r))).2
  · exact mem_filter.mpr ⟨mem_univ _,(e x).symm.trans (congrArg f ((member B i x).mp hx))⟩
  exact mem_filter.mpr ⟨mem_univ _,(e y).symm.trans (congrArg f ((member B i y).mp hy))⟩

lemma splitHit (S : Goods m) (u t : Fin m) (le : u ≤ t) :
    hits S (Ici u) ↔ hits S (Icc u t) ∨ hits S (Ici t) := by
  constructor
  · rintro ⟨x,hx,ux⟩
    rcases le_total x t with l|l
    · exact .inl ⟨x,hx,mem_Icc.mpr ⟨mem_Ici.mp ux,l⟩⟩
    exact .inr ⟨x,hx,mem_Ici.mpr l⟩
  rintro (⟨x,hx,h'⟩|⟨x,hx,h'⟩)
  · exact ⟨x,hx,mem_Ici.mpr (mem_Icc.mp h').1⟩
  exact ⟨x,hx,mem_Ici.mpr (le.trans (mem_Ici.mp h'))⟩

lemma unionHit (S T U : Goods m) : hits S (T ∪ U) ↔ hits S T ∨ hits S U := by
  simp only [hits,mem_union,and_or_left,exists_or]

lemma cover_count (S T : Goods m) (k : ℕ) (q : Bool) (hq : hits S T ↔ q = true) :
    cover k T S = (bit q k : ℝ) := by
  simp [cover,bit,hq]

lemma certify (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    {A : Fin m → Fin n} (h : is_connected_allocation A)
    (f : J ↪ Fin n) (B : Fin m → J) (pr : ∀ x, x ≤ d → A x = f (B x))
    (x y z : Bool)
    (hx : ∀ j, hits (allocation_bundle B j) (Icc a b) ↔ seen (B a) (B b) x j)
    (hy : ∀ j, hits (allocation_bundle B j) (Icc b c) ↔ seen (B b) (B c) y j)
    (hz : ∀ j, hits (allocation_bundle B j) (Icc c d) ↔ seen (B c) (B d) z j) :
    ∃ p q r, extraTail (B a) (B b) (B c) (B d) x y z (bits p q r) ∧
      ∀ i j, core a b c d i (allocation_bundle A (f j)) =
        (tab (B a) (B b) (B c) (B d) x y z (bits p q r) i j : ℝ) := by
  let S := fun j => allocation_bundle A (f j)
  let t := fun j => decide (hits (S j) (Ici d))
  have et : bits (t 0) (t 1) (t 2) = t := by funext j; fin_cases j <;> rfl
  have mem (j : J) (u) (l : u ≤ d) : u ∈ S j ↔ B u = j := by
    simp [S,allocation_bundle,pr u l,f.injective.eq_iff]
  have gap (j : J) (u w : Fin m) (l : w ≤ d) :
      hits (S j) (Icc u w) ↔ hits (allocation_bundle B j) (Icc u w) := by
    apply exists_congr
    intro r
    by_cases e : r ∈ Icc u w
    · simp only [mem j r ((mem_Icc.mp e).2.trans l),member,e]
    simp [e]
  have l₁ (j) := (gap j a b (bc.trans cd)).trans (hx j)
  have l₂ (j) := (gap j b c cd).trans (hy j)
  have l₃ (j) := (gap j c d le_rfl).trans (hz j)
  have tail (j) : hits (S j) (Ici d) ↔ t j = true := by simp [t]
  refine ⟨t 0,t 1,t 2,?_⟩
  rw [et]
  constructor
  · refine ⟨(tail _).mp ⟨d,(mem _ _ le_rfl).mpr rfl,mem_Ici.mpr le_rfl⟩,?_⟩
    intro j tj ne
    obtain ⟨r,hr,dr⟩ := (tail j).mpr tj
    have miss (u w : Fin m) (l : w ≤ d) : ¬ hits (S j) (Icc u w) := by
      rintro ⟨s,hs,ws⟩
      have e := h (f j) s hs r hr d ((mem_Icc.mp ws).2.trans l) (mem_Ici.mp dr)
      exact ne ((mem j d le_rfl).mp e).symm
    exact ⟨fun t => miss _ _ (bc.trans cd) ((l₁ j).mpr t),
      fun t => miss _ _ cd ((l₂ j).mpr t),fun t => miss _ _ le_rfl ((l₃ j).mpr t)⟩
  intro i j
  have ea (k) := cover_count (S j) {a} k (decide (B a = j))
    (by simp [hits,mem j a (ab.trans (bc.trans cd))])
  have ec (k) := cover_count (S j) {c} k (decide (B c = j)) (by simp [hits,mem j c cd])
  have el (k) := cover_count (S j) (Icc a b) k (decide (seen (B a) (B b) x j)) (by simp [l₁])
  have er (k) := cover_count (S j) (Icc b c) k (decide (seen (B b) (B c) y j)) (by simp [l₂])
  have et' (k) := cover_count (S j) (Ici d) k (t j) (tail j)
  have es (k) := cover_count (S j) (Ici c) k (decide (seen (B c) (B d) z j) || t j)
    (by simp only [splitHit _ c d cd,l₃,tail,Bool.or_eq_true,decide_eq_true_eq])
  have eu (k) := cover_count (S j) (Ici b) k
    (decide (seen (B b) (B c) y j) || (decide (seen (B c) (B d) z j) || t j))
    (by simp only [splitHit _ b c bc,splitHit _ c d cd,l₂,l₃,tail,Bool.or_eq_true,decide_eq_true_eq])
  have ev (k) := cover_count (S j) (Icc a b ∪ Ici d) k
    (decide (seen (B a) (B b) x j) || t j)
    (by simp only [unionHit,l₁,tail,Bool.or_eq_true,decide_eq_true_eq])
  change core a b c d i (S j) = _
  simp only [core,tab,price,ea,ec,el,er,et',es,eu,ev]
  split_ifs <;> push_cast <;> rfl


lemma force {k : ℕ} {A : Fin m → Fin n} (h : is_connected_allocation A)
    (B : Fin m → J) (f : J ↪ Fin n) (pr : ∀ x, x ≤ d → A x = f (B x))
    (u w : Fin m) (uw : u ≤ w) (wd : w ≤ d) (big : k < (Icc u w).card)
    (same : B u = B w) {R : Goods m} (small : R.card ≤ k) :
    hits (allocation_bundle A (A u) \ R) (Icc u w) := by
  have ns : ¬ Icc u w ⊆ R := fun sub => (big.trans_le (card_le_card sub)).not_ge small
  obtain ⟨x,hx,nx⟩ := not_subset.mp ns
  have eq : A w = A u := by rw [pr w wd,pr u (uw.trans wd),same]
  obtain ⟨l,r⟩ := mem_Icc.mp hx
  have e := h (A u) u (mem_filter.mpr ⟨mem_univ _,rfl⟩) w
    (mem_filter.mpr ⟨mem_univ _,eq⟩) x l r
  exact ⟨x,mem_sdiff.mpr ⟨e,nx⟩,hx⟩

lemma main {k : ℕ} (ab : a ≤ b) (bc : b ≤ c) (cd : c < d)
    (n₁ : k < (Icc a b).card) (n₂ : k < (Icc b c).card) (n₃ : k < (Icc c d).card)
    (A : Fin m → Fin n) (h : is_connected_allocation A)
    (f : J ↪ Fin n) (all : ∀ x, x ≤ d → A x ∈ Set.range f)
    (p : J → ℝ)
    (he : ∀ i j, core a b c d i (allocation_bundle A (f j)) + p j ≤
      core a b c d i (allocation_bundle A (f i)) + p i)
    (ef : ∀ i j, ∃ R : Goods m, R.card ≤ k ∧
      core a b c d i (allocation_bundle A j \ R) ≤ core a b c d i (allocation_bundle A (f i))) :
    False := by
  obtain ⟨B,hB,pr⟩ := project f h all
  obtain ⟨x,ex,hx⟩ := code hB a b c d a b ab (.inl le_rfl) (.inr le_rfl)
    (.inr bc) (.inr (bc.trans cd.le))
  obtain ⟨y,ey,hy⟩ := code hB a b c d b c bc (.inl ab) (.inl le_rfl)
    (.inr le_rfl) (.inr cd.le)
  obtain ⟨z,ez,hz⟩ := code hB a b c d c d cd.le (.inl (ab.trans bc)) (.inl bc)
    (.inl le_rfl) (.inr le_rfl)
  obtain ⟨l,r,s,et,ev⟩ := certify ab bc cd.le h f B pr x y z hx hy hz
  let w := tab (B a) (B b) (B c) (B d) x y z (bits l r s)
  have st : stable w := by
    apply stable_of_paid _ p
    intro i j
    simpa only [ev,w] using he i j
  refine impossible (B a) (B b) (B c) (B d)
    (fun e => between hB e ab bc) (fun e => between hB e bc cd.le)
    (fun e => between hB e ab (bc.trans cd.le)) x y z ex ey ez l r s et ?_ st
  change passes _ _ _ _ w
  have gap := fun (S : Goods m) (i : J) => gap_bound (S:=S) ab bc cd.le i
  refine ⟨?_,?_,?_⟩
  · intro e
    have test (i : J) : ([5,0,4] : List ℕ).getD i.val 0 ≤ w i i := by
      obtain ⟨R,mr,v⟩ := ef i (A a)
      have z := force h B f pr a b ab (bc.trans cd.le) n₁ e mr
      rw [ev] at v
      exact Nat.cast_le.mp (((gap _ i).1 z).trans v)
    exact ⟨test 0,test 2⟩
  · intro e
    have test (i : J) : ([1,6,2] : List ℕ).getD i.val 0 ≤ w i i := by
      obtain ⟨R,mr,v⟩ := ef i (A b)
      have z := force h B f pr b c bc cd.le n₂ e mr
      rw [ev] at v
      exact Nat.cast_le.mp (((gap _ i).2.1 z).trans v)
    exact ⟨test 0,test 1,test 2⟩
  intro e
  have test (i : J) : ([4,7,4] : List ℕ).getD i.val 0 ≤ w i i := by
    obtain ⟨R,mr,v⟩ := ef i (A c)
    have z := force h B f pr c d cd.le le_rfl n₃ e mr
    rw [ev] at v
    exact Nat.cast_le.mp (((gap _ i).2.2 z).trans v)
  exact ⟨test 0,test 1,test 2⟩

end PathBudget

open PathBudget Finset

theorem path_submodular_efc_envy_freeable_lower {n m k : ℕ} (hn : 3 ≤ n)
    (hm : n*k < m) :
    ∃ v : Fin n → Finset (Fin m) → ℝ,
      (∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧ is_submodular (v i)) ∧
      ¬ ∃ A : Fin m → Fin n, is_connected_allocation A ∧ allocation_is_efc k v A ∧
        allocation_is_envy_freeable v A := by
  classical
  have big := (Nat.mul_le_mul_right k hn).trans_lt hm
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨k,by omega⟩
  let c : Fin m := ⟨2*k,by omega⟩
  let d : Fin m := ⟨3*k,big⟩
  by_cases zero : k = 0
  · subst k
    refine ⟨fun _ => cover 1 {a},fun _ => cover_good _ _,?_⟩
    rintro ⟨A,_,ef,_⟩
    let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,by omega⟩
    obtain ⟨z,ne⟩ : ∃ z, A a ≠ z := by
      by_cases hi : A a = i
      · exact ⟨j,by rw [hi]; simp [i,j]⟩
      exact ⟨i,hi⟩
    obtain ⟨R,_,er,bad⟩ := ef z (A a)
    have e : R = ∅ := card_eq_zero.mp (by omega)
    norm_num [e,cover,hits,allocation_bundle,ne] at bad
  have ab : a ≤ b := by simp [a,b]
  have bc : b ≤ c := by simp only [Fin.le_def,b,c]; omega
  have cd : c < d := by simp only [Fin.lt_def,c,d]; omega
  let e : J ↪ Fin n := Fin.castLEEmb hn
  let v := fun i : Fin n => if h : i ∈ Set.range e then core a b c d h.choose else
    cover 20 (Ici d)
  have special (i) : v (e i) = core a b c d i := by
    have h : e i ∈ Set.range e := ⟨i,rfl⟩
    unfold v
    rw [dif_pos h, e.injective h.choose_spec]
  have other (i) (out : i ∉ Set.range e) : v i = cover 20 (Ici d) := dif_neg out
  have good (i) : Good (v i) := by
    by_cases h : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := h
      rw [special]
      exact core_good _ _ _ _ _
    rw [other i h]
    exact cover_good _ _
  refine ⟨v,good,?_⟩
  rintro ⟨A,h,ef,p,_,paid⟩
  have huge (i) (out : i ∉ Set.range e) (S) :
      v i S = if (∃ x ∈ S, d ≤ x) then 20 else 0 := by
    simp [other i out,cover,hits]
  have small (i S) : v (e i) S < 20 := by rw [special]; exact PathBudget.top _ _ _ _ i S
  have cap (i S) : 0 ≤ v i S ∧ v i S ≤ 20 := by
    refine ⟨(good i).2.1.1.trans ((good i).2.1.2 _ _ (empty_subset _)),?_⟩
    by_cases r : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := r
      exact (small j S).le
    rw [huge i r]
    split <;> norm_num
  obtain ⟨out,hit⟩ := TailMarket.seat hm d rfl e A v cap huge small
    (by rw [special]; exact low a b c d)
    (by rw [special]; exact minimum a b c d bc cd) ef p paid
  obtain ⟨f,front,prefer,pay⟩ := TailMarket.select d e A v p h huge paid out hit
    (by intro i; rw [special]; exact PathBudget.pure a b c d ab bc cd i)
  refine PathBudget.main (k:=k) ab bc cd ?_ ?_ ?_ A h f front (fun i => p (e i)) ?_ ?_
  · simp only [Fin.card_Icc,a,b]; omega
  · simp only [Fin.card_Icc,b,c]; omega
  · simp only [Fin.card_Icc,c,d]; omega
  · intro i j
    rw [← special i]
    exact (add_le_add le_rfl (pay j)).trans ((paid _ _).trans (add_le_add (prefer i) le_rfl))
  intro i j
  obtain ⟨R,_,r,l⟩ := ef (e i) j
  rw [← special i]
  exact ⟨R,r,l.trans (prefer i)⟩
