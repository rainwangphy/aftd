import AFTD.Prelude
import AFTD.Kb.Tcs.RipsTwoSidedComparison
import AFTD.Kb.Tcs.RipsSignedCutDetection
import AFTD.Kb.Tcs.RipsFacewiseSkewComparison
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.RipsDoubleLinkFirstSplit
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.SimplicialBoundary
import AFTD.Kb.Tcs.SimplicialBoundaryBoundary

/-!
# rips_double_link_later_split

Topic: combinatorics   Node: 86e64115fecc

Provenance: helper lemma. Proposed here for OP-4251. See state/campaigns/hypercube_rips_top_parity_basis/specialization.md.

In the intersection of two balls of radius r about masks differing in r coordinates, let F be a nonempty set of already suppressed differing bits. Join distinct patterns modulo complement on F and complete either orientation of each pattern. For cycles of size 2^r−2 on the original complex, a filling after adding another differing coordinate to F implies a filling before it.
-/

section
open scoped Classical
namespace RipsLayer
open Finset RipsThreshold RipsCompare
attribute [local instance 1150] LinearOrder.toDecidableEq
variable {J G : Type*} [DecidableEq J] [Fintype G] [LinearOrder G]

def graph (p m : G → Finset J) (s : G → Bool) (k : ℕ) (d : J)
    (D : Finset J → Finset J) : G → G → Prop :=
  fun x y => p x ≠ p y ∨ sideRel k d (D (p x)) m s x y

def fiber (p : G → Finset J) (U : Finset G) (i : Finset J) : Finset G :=
  U.filter fun x => p x = i

def limit (k : ℕ) (i : Finset J) : ℕ :=
  2^(k+1) - if i = ∅ then 2 else 0

variable {p m : G → Finset J} {s : G → Bool} {k : ℕ} {d : J}
  {D : Finset J → Finset J} {U : Finset G} {T : Finset (Finset J)}

lemma graph_refl (x : G) : graph p m s k d D x x := .inr (.inl rfl)

lemma graph_sym (x y : G) : graph p m s k d D x y → graph p m s k d D y x := by
  intro h
  by_cases he : p x = p y
  · apply Or.inr
    rw [← he]
    exact side_sym (Or.resolve_left h (not_not.mpr he))
  · exact .inl (Ne.symm he)

@[simp] lemma mem_fiber {i : Finset J} {x : G} :
    x ∈ fiber p U i ↔ x ∈ U ∧ p x = i := mem_filter

lemma graph_same {i : Finset J} {x y : G} (hx : p x = i) (hy : p y = i) :
    graph p m s k d D x y ↔ sideRel k d (D i) m s x y := by
  simp only [graph,hx,hy,ne_eq,not_true_eq_false,false_or]

lemma cap_iff {E F : G → G → Prop} {n : ℕ}
    (h : ∀ x ∈ U, ∀ y ∈ U, E x y ↔ F x y) : cap E U n ↔ cap F U n := by
  constructor
  · intro he a v w hm hv hw hp
    exact he a v w hm (fun i j => (h _ (hm i).1 _ (hm j).1).mpr (hv i j))
      (fun i hi => hw i ((h _ (hm i).2 _ (hm i).1).mp hi))
      (fun i j hij => (h _ (hm i).2 _ (hm j).1).mpr (hp i j hij))
  · intro hf a v w hm hv hw hp
    exact hf a v w hm (fun i j => (h _ (hm i).1 _ (hm j).1).mp (hv i j))
      (fun i hi => hw i ((h _ (hm i).2 _ (hm i).1).mpr hi))
      (fun i j hij => (h _ (hm i).2 _ (hm j).1).mp (hp i j hij))

theorem sum_cap {b : Finset J → ℕ}
    (hp : ∀ x ∈ U, p x ∈ T)
    (hc : ∀ i ∈ T, cap (sideRel k d (D i) m s) (fiber p U i) (b i)) :
    cap (graph p m s k d D) U (∑ i ∈ T, b i) := by
  induction T using Finset.induction_on generalizing U with
  | empty =>
    intro n v w hm _ _ _
    by_cases hn : n = 0
    · rw [hn]; exact Nat.zero_le _
    let i : Fin n := ⟨0,Nat.pos_of_ne_zero hn⟩
    exact False.elim (notMem_empty _ (hp _ (hm i).1))
  | @insert i T hi ih =>
    rw [sum_insert hi]
    have h₁ : cap (graph p m s k d D) (fiber p U i) (b i) := by
      refine (cap_iff (E := graph p m s k d D) (F := sideRel k d (D i) m s) ?_).mpr
        (hc i (mem_insert_self ..))
      intro x hx y hy
      exact graph_same (mem_fiber.mp hx).2 (mem_fiber.mp hy).2
    have h₂ : cap (graph p m s k d D) (U \ fiber p U i) (∑ l ∈ T, b l) := by
      apply ih
      · intro x hx
        obtain ⟨hu,hne⟩ := mem_sdiff.mp hx
        exact (mem_insert.mp (hp x hu)).resolve_left (fun e => hne (mem_fiber.mpr ⟨hu,e⟩))
      · intro l hl
        apply cap_sub (hc l (mem_insert_of_mem hl))
        intro x hx
        obtain ⟨hu,he⟩ := mem_fiber.mp hx
        exact mem_fiber.mpr ⟨(mem_sdiff.mp hu).1,he⟩
    refine cap_join_sdiff graph_sym h₁ h₂ ?_
    intro x hx y hy
    obtain ⟨hu,hne⟩ := mem_sdiff.mp hy
    exact .inl fun he => hne (mem_fiber.mpr ⟨hu,he.symm.trans (mem_fiber.mp hx).2⟩)

lemma debit_sum {b : ℕ} {i : Finset J} (a : Finset J → ℕ) (hi : i ∈ T) (hb : b ≤ a i) :
    (∑ l ∈ T, (a l - if l = i then b else 0)) = (∑ l ∈ T, a l) - b := by
  have he : (∑ l ∈ T.erase i, (a l - if l = i then b else 0)) = ∑ l ∈ T.erase i, a l := by
    apply sum_congr rfl
    intro l hl
    simp [(mem_erase.mp hl).1]
  rw [← sum_erase_add T (fun l => a l - if l = i then b else 0) hi,
    ← sum_erase_add T a hi,he, if_pos rfl]
  omega

lemma limit_sum (k : ℕ) {T : Finset (Finset J)} (h : ∅ ∈ T) :
    ∑ i ∈ T, limit k i = T.card * 2^(k+1) - 2 := by
  have hb : 2 ≤ 2^(k+1) := by
    have hh : (2:ℕ)^1 ≤ 2^(k+1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    simpa only [pow_one] using hh
  unfold limit
  rw [debit_sum (fun _ => 2^(k+1)) h hb, sum_const, smul_eq_mul]

theorem discount {i : Finset J} {b : ℕ}
    (hp : ∀ x ∈ U, p x ∈ T) (hi : i ∈ T) (hb : b ≤ limit k i)
    (ha : cap (sideRel k d (D i) m s) (fiber p U i) (limit k i - b))
    (hc : ∀ l ∈ T, l ≠ i → cap (sideRel k d (D l) m s) (fiber p U l) (limit k l)) :
    cap (graph p m s k d D) U ((∑ l ∈ T, limit k l) - b) := by
  rw [← debit_sum (limit k) hi hb]
  apply sum_cap hp
  intro l hl
  by_cases he : l = i
  · subst l
    rw [if_pos rfl]
    exact ha
  · rw [if_neg he, Nat.sub_zero]
    exact hc l hl he

end RipsLayer
end

section
open scoped Classical
namespace RipsLayer
open Finset RipsThreshold RipsCompare
attribute [local instance 1150] LinearOrder.toDecidableEq
variable {J G : Type*} [DecidableEq J] [Fintype G] [LinearOrder G]
variable {p m : G → Finset J} {s : G → Bool} {k : ℕ} {d j : J}
  {D E : Finset J → Finset J} {i : Finset J} {U : Finset G}

lemma layer_mono (hDE : D i = insert j (E i)) (hrest : ∀ l, l ≠ i → D l = E l) :
    ∀ x y, graph p m s k d D x y → graph p m s k d E x y := by
  intro x y h
  rcases h with h|h
  · exact .inl h
  apply Or.inr
  by_cases he : p x = i
  · rw [he,hDE] at h
    rw [he]
    exact Or.imp id local_mono h
  · rwa [hrest _ he] at h

lemma transport_compare {X Y X' Y' : G → G → Prop} {a : ℕ}
    (hx : ∀ x ∈ U, ∀ y ∈ U, X x y ↔ X' x y)
    (hy : ∀ x ∈ U, ∀ y ∈ U, Y x y ↔ Y' x y)
    (hc : hcompOn X' Y' U a) : hcompOn X Y U a := by
  intro W hw hY hX
  have hY' : face Y' W := fun x h y h' =>
    (hy x (hw h) y (hw h')).mp (hY x h y h')
  have hX' : ¬ face X' W := fun h => hX fun x hu y hv =>
    (hx x (hw hu) y (hw hv)).mpr (h x hu y hv)
  obtain ⟨c,b,hab,hc',hb'⟩ := hc W hw hY' hX'
  refine ⟨c,b,hab,(cap_iff (U := W) (fun x hu y hv => hx x (hw hu) y (hw hv))).mpr hc',?_⟩
  let R := (U \ W).filter (fun x => ∀ y ∈ W, Y x y)
  have hr : R ⊆ U := fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1
  have hsub : R ⊆ (U \ W).filter (fun x => ∀ y ∈ W, Y' x y) := by
    intro x h
    obtain ⟨hx',he⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hx',fun y hv => (hy x (hr h) y (hw hv)).mp (he y hv)⟩
  exact (cap_iff (U := R) (fun x hu y hv => hy x (hr hu) y (hr hv))).mpr (cap_sub hb' hsub)

theorem layer_compare {A : Finset J} {b : ℕ}
    (hDE : D i = insert j (E i)) (hrest : ∀ l, l ≠ i → D l = E l)
    (hk : 1 ≤ k) (ha : A.card = k) (hd : d ∈ A) (hj : j ∉ A) (hjd : j ∉ E i)
    (hr : i = ∅ → rooted k A m s (fiber p U i))
    (hf : i ≠ ∅ → blocked k d m s (fiber p U i))
    (hout : cap (graph p m s k d E) (U \ fiber p U i) b) :
    hcompOn (graph p m s k d D) (graph p m s k d E) U (limit k i + b) := by
  have hloc : hcompOn (sideRel k d (insert j (E i)) m s) (sideRel k d (E i) m s)
      (fiber p U i) (limit k i) := by
    simpa only [limit,decide_eq_true_eq] using
      rips_two_sided_comparison hk (0 : Fin (k+1)) (Fintype.card_fin _) d (E i) ha hd j hj hjd m s
        (fiber p U i) (decide (i = ∅)) (fun h => hr (of_decide_eq_true h))
          (fun h => hf (of_decide_eq_false h))
  have hcomp : hcompOn (graph p m s k d D) (graph p m s k d E) (fiber p U i)
      (limit k i) := by
    refine transport_compare ?_ ?_ hloc
    · intro x hx y hy
      rw [← hDE]
      exact graph_same (mem_fiber.mp hx).2 (mem_fiber.mp hy).2
    · intro x hx y hy
      exact graph_same (mem_fiber.mp hx).2 (mem_fiber.mp hy).2
  refine comp_join (a := limit k i) (U := U) (T := fiber p U i)
    (X := graph p m s k d D) (Y := graph p m s k d E)
    graph_sym graph_sym (layer_mono hDE hrest)
    (fun _ h => (mem_fiber.mp h).1) ?_ ?_ hout hcomp
  · intro x hx y hy
    obtain ⟨hu,hne⟩ := mem_sdiff.mp hy
    exact .inl fun he => hne (mem_fiber.mpr ⟨hu,he.symm.trans (mem_fiber.mp hx).2⟩)
  · intro x hx y _ h
    obtain ⟨hu,hne⟩ := mem_sdiff.mp hx
    have hn : p x ≠ i := fun he => hne (mem_fiber.mpr ⟨hu,he⟩)
    unfold graph at h ⊢
    rwa [hrest _ hn]

end RipsLayer
end

section
open scoped Classical symmDiff
namespace RipsLayer
open Finset RipsThreshold RipsCompare
attribute [local instance 1150] LinearOrder.toDecidableEq
variable {J G : Type*} [DecidableEq J] [Fintype G] [LinearOrder G]
variable {p m : G → Finset J} {s : G → Bool} {k : ℕ} {d j : J}
  {D E : Finset J → Finset J} {U V : Finset G} {T : Finset (Finset J)}
  {A i l : Finset J} {a b u v : G}

structure Frame (p m : G → Finset J) (s : G → Bool) (k : ℕ) (A : Finset J)
    (U : Finset G) (T : Finset (Finset J)) : Prop where
  size : A.card = k
  cover : ∀ x ∈ U, p x ∈ T
  inj : ∀ x ∈ U, ∀ y ∈ U, p x = p y → s x = s y → m x = m y → x = y
  root : rooted k A m s (fiber p U ∅)

lemma Frame.shrink (f : Frame p m s k A U T) (hv : V ⊆ U) : Frame p m s k A V T :=
  ⟨f.size, fun x hx => f.cover x (hv hx),
    fun x hx y hy => f.inj x (hv hx) y (hv hy), fun x hx =>
      f.root x (mem_fiber.mpr ⟨hv (mem_fiber.mp hx).1, (mem_fiber.mp hx).2⟩)⟩

lemma Frame.base (f : Frame p m s k A U T) (d : J) (B i : Finset J) :
    cap (sideRel k d B m s) (fiber p U i) (limit k i) := by
  by_cases hi : i = ∅
  · subst i
    simp only [limit, if_pos rfl]
    apply side_cap (cost_one k d B ∅) (cost_one k d B A)
    · simp only [Set.mem_singleton_iff]
      rintro _ rfl _ rfl
      exact .inl (by simp [Finset.symmDiff_def,f.size])
    intro x hx
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro h _ rfl
      exact local_sym (.inl ((f.root x hx).1 h).2)
    · rintro h _ rfl
      exact .inl (by simpa [Finset.symmDiff_def] using ((f.root x hx).2 h).2)
  · rw [limit,if_neg hi]
    exact side_cap (cost_zero k d B) (cost_zero k d B) (by simp) (by simp)

lemma Frame.away (f : Frame p m s k A U T) (i : Finset J) :
    Frame p m s k A (U \ fiber p U i) (T.erase i) := by
  have h := f.shrink (V := U \ fiber p U i) (fun _ hx => (mem_sdiff.mp hx).1)
  refine ⟨h.size,?_,h.inj,h.root⟩
  intro x hx
  exact mem_erase.mpr ⟨fun he => (mem_sdiff.mp hx).2 (mem_fiber.mpr ⟨(mem_sdiff.mp hx).1,he⟩),
    h.cover x hx⟩

lemma Frame.full (f : Frame p m s k A U T) (d : J) (D : Finset J → Finset J) :
    cap (graph p m s k d D) U (∑ i ∈ T, limit k i) :=
  sum_cap f.cover (fun i _ => f.base d (D i) i)

lemma Frame.charge (f : Frame p m s k A U T) (hi : i ∈ T) (hio : i ≠ ∅)
    {n : ℕ} (hn : n ≤ 2^(k+1)) (hc : cap (sideRel k d (D i) m s) (fiber p U i) (2^(k+1)-n)) :
    cap (graph p m s k d D) U ((∑ l ∈ T, limit k l) - n) :=
  discount f.cover hi (by simpa [limit,hio] using hn) (by simpa [limit,hio] using hc)
    (fun l _ _ => f.base d (D l) l)

lemma nb_in {X : G → G → Prop} : nb X U a ⊆ U := fun _ h => (nb_mem.mp h).1.2

lemma Frame.single (f : Frame p m s k A U T) (d : J) (D : Finset J → Finset J)
    (ha : a ∈ U) (hao : p a ≠ ∅) :
    cap (graph p m s k d D) (nb (graph p m s k d D) U a) ((∑ l ∈ T, limit k l)-1) := by
  apply (f.shrink nb_in).charge (f.cover a ha) hao (Nat.two_pow_pos _)
  cases he : s a with
  | false =>
    apply side_cap (cost_one k d (D (p a)) (m a)) (cost_zero k d (D (p a))) (by simp)
    intro x hx
    refine ⟨by simp,?_⟩
    rintro h _ hy
    rw [Set.mem_singleton_iff.mp hy]
    have hz := (graph_same (mem_fiber.mp hx).2 rfl).mp (nb_mem.mp (mem_fiber.mp hx).1).2
    exact local_sym (hz.resolve_left (by simp [he,h]))
  | true =>
    apply side_cap (cost_zero k d (D (p a))) (cost_one k d (D (p a)) (m a)) (by simp)
    intro x hx
    refine ⟨?_,by simp⟩
    rintro h _ hy
    rw [Set.mem_singleton_iff.mp hy]
    have hz := (graph_same (mem_fiber.mp hx).2 rfl).mp (nb_mem.mp (mem_fiber.mp hx).1).2
    exact hz.resolve_left (by simp [he,h])

lemma left_dist {x : G} (hx : p x = l) (hxt : s x = true)
    (ha : p a = l) (has : s a = false) (h : graph p m s k d D x a) :
    localRel k d (D l) (m a) (m x) :=
  local_sym (((graph_same hx ha).mp h).resolve_left (by simp [hxt,has]))

lemma equal_d {x y : Finset J} (h : d ∈ x ↔ d ∈ y) : localRel k d ∅ x y := by
  right
  intro j hj
  refine ⟨?_,notMem_empty _⟩
  rintro rfl
  simp [mem_symmDiff,h] at hj

def group (p m : G → Finset J) (s : G → Bool) (U : Finset G) (l : Finset J) (d : J)
    (e : Bool) :=
  U.filter (fun x => p x = l ∧ s x = false ∧ decide (d ∈ m x) = e)

lemma group_mem {e : Bool} : a ∈ group p m s U l d e ↔
    a ∈ U ∧ p a = l ∧ s a = false ∧ decide (d ∈ m a) = e := mem_filter

lemma group_distinct (f : Frame p m s k A U T) {e e' : Bool}
    (ha : a ∈ group p m s U l d e) (hb : b ∈ group p m s U l d e') (hne : a ≠ b) :
    m a ≠ m b := by
  obtain ⟨ha,hpa,hsa,_⟩ := group_mem.mp ha
  obtain ⟨hb,hpb,hsb,_⟩ := group_mem.mp hb
  exact fun h => hne (f.inj _ ha _ hb (hpa.trans hpb.symm) (hsa.trans hsb.symm) h)

lemma group_vs (hd : D l = ∅) {e : Bool} {x : G}
    (hx : p x = l) (hxt : s x = true)
    (ha : a ∈ group p m s U l d e) (h : graph p m s k d D x a) :
    localRel k d ∅ (m a) (m x) := by
  rw [← hd]
  exact left_dist hx hxt (group_mem.mp ha).2.1 (group_mem.mp ha).2.2.1 h

lemma four (hk : 1 ≤ k) : 4 ≤ 2^(k+1) :=
  Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 2 ≤ k+1 by omega)

end RipsLayer
end

section
open scoped Classical symmDiff
namespace RipsLayer
open Finset RipsThreshold RipsCompare
attribute [local instance 1150] LinearOrder.toDecidableEq
variable {J G : Type*} [DecidableEq J] [Fintype G] [LinearOrder G]
variable {p m : G → Finset J} {s : G → Bool} {k : ℕ} {d j : J}
  {D E : Finset J → Finset J} {U V : Finset G} {T : Finset (Finset J)}
  {A i l : Finset J} {a b u v : G}

lemma group_pair (f : Frame p m s k A U T) (hk : 1 ≤ k) (hl : l ∈ T) (hlo : l ≠ ∅)
    (hd : D l = ∅) {e e' : Bool}
    (ha : a ∈ group p m s U l d e) (hb : b ∈ group p m s U l d e') (hne : a ≠ b)
    (hv : V ⊆ U) (ha' : ∀ x ∈ V, graph p m s k d D x a)
    (hb' : ∀ x ∈ V, graph p m s k d D x b) :
    cap (graph p m s k d D) V ((∑ t ∈ T, limit k t)-2) := by
  apply (f.shrink hv).charge hl hlo (by have := four hk; omega)
  rw [hd]
  apply side_cap (cost_two hk d ∅ (group_distinct f ha hb hne)) (cost_zero k d ∅) (by simp)
  intro x hx
  obtain ⟨hx,hp⟩ := mem_fiber.mp hx
  refine ⟨by simp,?_⟩
  intro he y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl|rfl
  · exact group_vs hd hp he ha (ha' x hx)
  · exact group_vs hd hp he hb (hb' x hx)

lemma group_triple (f : Frame p m s k A U T) (hk : 1 ≤ k) (hl : l ∈ T) (hlo : l ≠ ∅)
    (hd : D l = ∅) (ha : a ∈ group p m s U l d false) (hb : b ∈ group p m s U l d true)
    (hu : u ∈ group p m s U l d true) (hne : b ≠ u) :
    let X := graph p m s k d D
    cap X (nb X (nb X (nb X U a) b) u) ((∑ t ∈ T, limit k t)-3) := by
  intro X
  apply (f.shrink (nb_in.trans (nb_in.trans nb_in))).charge hl hlo (by have := four hk; omega)
  rw [hd]
  apply side_cap (cost_three hk (of_decide_eq_false (group_mem.mp ha).2.2.2)
    (of_decide_eq_true (group_mem.mp hb).2.2.2)
    (of_decide_eq_true (group_mem.mp hu).2.2.2) (group_distinct f hb hu hne))
    (cost_zero k d ∅) (by simp)
  intro x hx
  obtain ⟨hx,hp⟩ := mem_fiber.mp hx
  refine ⟨by simp,?_⟩
  intro he y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl|rfl|rfl
  · exact group_vs hd hp he ha (nb_mem.mp (nb_in (nb_in hx))).2
  · exact group_vs hd hp he hb (nb_mem.mp (nb_in hx)).2
  · exact group_vs hd hp he hu (nb_mem.mp hx).2

lemma del_first (f : Frame p m s k A U T) (hl : l ∈ T) (hlo : l ≠ ∅) (hd : D l = ∅) :
    cap (graph p m s k d D) (U \ group p m s U l d false) ((∑ t ∈ T, limit k t)-1) := by
  apply (f.shrink (fun _ h => (mem_sdiff.mp h).1)).charge hl hlo (Nat.two_pow_pos _)
  rw [hd]
  apply side_cap (cost_zero k d ∅) (cost_one k d ∅ {d}) (by simp)
  intro x hx
  obtain ⟨hx,hp⟩ := mem_fiber.mp hx
  obtain ⟨hx,ho⟩ := mem_sdiff.mp hx
  refine ⟨?_,by simp⟩
  intro he y hy
  rw [Set.mem_singleton_iff.mp hy]
  have h : d ∈ m x := by
    by_contra h
    exact ho (group_mem.mpr ⟨hx,hp,he,by simp [h]⟩)
  exact equal_d (by simp [h])

lemma del_second (f : Frame p m s k A U T) (hk : 1 ≤ k) (hl : l ∈ T) (hlo : l ≠ ∅)
    (hd : D l = ∅) (ha : a ∈ group p m s U l d false) :
    let X := graph p m s k d D
    cap X (nb X U a \ group p m s U l d true) ((∑ t ∈ T, limit k t)-2) := by
  intro X
  have hda : d ∉ m a := of_decide_eq_false (group_mem.mp ha).2.2.2
  apply (f.shrink (fun _ h => nb_in (mem_sdiff.mp h).1)).charge hl hlo (by have := four hk; omega)
  rw [hd]
  apply side_cap (cost_one k d ∅ (m a)) (cost_one k d ∅ ∅)
  · simp only [Set.mem_singleton_iff]
    rintro _ rfl _ rfl
    exact equal_d (by simp [hda])
  intro x hx
  obtain ⟨hx,hp⟩ := mem_fiber.mp hx
  obtain ⟨hx,ho⟩ := mem_sdiff.mp hx
  constructor
  · intro he y hy
    rw [Set.mem_singleton_iff.mp hy]
    have h : d ∉ m x := fun h => ho (group_mem.mpr ⟨nb_in hx,hp,he,by simp [h]⟩)
    exact equal_d (by simp [h])
  · intro he y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact group_vs hd hp he ha (nb_mem.mp hx).2

end RipsLayer
end

section
open scoped Classical symmDiff
namespace RipsLayer
open Finset RipsThreshold RipsCompare
attribute [local instance 1150] LinearOrder.toDecidableEq
variable {J G : Type*} [DecidableEq J] [Fintype G] [LinearOrder G]
variable {p m : G → Finset J} {s : G → Bool} {k : ℕ} {d j : J}
  {D E : Finset J → Finset J} {U V : Finset G} {T : Finset (Finset J)}
  {A i l : Finset J} {a b u v : G}

variable {K : Type*} [Field K] {Z : G → G → Prop} {N : ℕ}

def covers (Z : G → G → Prop) (p m : G → Finset J) (s : G → Bool)
    (U : Finset G) (k : ℕ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, Z x y → p x = p y → s x ≠ s y → (m x ∆ m y).card ≤ k

lemma covers.sub (hc : covers Z p m s U k) (d : J) (D : Finset J → Finset J) :
    ∀ x ∈ U, ∀ y ∈ U, Z x y → graph p m s k d D x y := by
  intro x hx y hy hz
  by_cases h : p x = p y
  · right
    by_cases h' : s x = s y
    · exact .inl h'
    exact .inr (.inl (hc x hx y hy hz h h'))
  exact .inl h

lemma constant_nb (hrest : ∀ t, t ≠ i → D t = E t) (ha : p a ≠ i) :
    nb (graph p m s k d D) U a = nb (graph p m s k d E) U a := by
  ext x
  simp only [nb_mem]
  by_cases he : p x = p a
  · rw [graph_same he rfl,graph_same he rfl,hrest _ ha]
  · simp [graph,he]

lemma apart (ha : a ∈ group p m s U l d false) (hb : b ∈ group p m s U l d true) :
    a ≠ b := by
  rintro rfl
  exact Bool.false_ne_true ((group_mem.mp ha).2.2.2.symm.trans (group_mem.mp hb).2.2.2)

lemma group_in {e : Bool} (ha : a ∈ group p m s U l d e) (hli : l ≠ i) :
    a ∈ U \ fiber p U i := by
  obtain ⟨ha,hp,_⟩ := group_mem.mp ha
  exact mem_sdiff.mpr ⟨ha, fun h => hli (hp.symm.trans (mem_fiber.mp h).2)⟩

def keep (Z X : G → G → Prop) (p : G → Finset J) (i : Finset J) :=
  fun x y => Z x y ∨ (p x ≠ i ∧ X x y)

lemma keep_inside {X : G → G → Prop} (hx : v ∈ nb X (nb X U a) b)
    (ho : v ∉ nb (keep Z X p i) (nb (keep Z X p i) U a) b) : p v = i := by
  obtain ⟨⟨hb,hv⟩,hvb⟩ := nb_mem.mp hx
  obtain ⟨⟨ha,hv⟩,hva⟩ := nb_mem.mp hv
  by_contra h
  exact ho (nb_mem.mpr ⟨⟨hb,nb_mem.mpr ⟨⟨ha,hv⟩,.inr ⟨h,hva⟩⟩⟩,.inr ⟨h,hvb⟩⟩)

lemma keep_edges {X : G → G → Prop} (hx : v ∈ nb (keep Z X p i) (nb (keep Z X p i) U a) b)
    (he : p v = i) : Z v a ∧ Z v b := by
  exact ⟨(nb_mem.mp (nb_in hx)).2.resolve_right (fun h => h.1 he),
    (nb_mem.mp hx).2.resolve_right (fun h => h.1 he)⟩

lemma covered_group {e : Bool}
    (ha : a ∈ group p m s U l d e) (hli : l ≠ i) :
    a ∈ group p m s (U \ fiber p U i) l d e :=
  group_mem.mpr ⟨group_in ha hli,(group_mem.mp ha).2⟩

def partners (Z : G → G → Prop) (p m : G → Finset J) (s : G → Bool)
    (k : ℕ) (d : J) (U : Finset G) (i l : Finset J) : Prop :=
  ∀ a ∈ group p m s U l d false, ∀ b ∈ group p m s U l d true,
    blocked k d m s ((fiber p U i).filter (fun x => Z x a ∧ Z x b))

lemma blocked.sub {U V : Finset G} (h : blocked k d m s U) (hle : V ⊆ U) :
    blocked k d m s V := by
  intro e
  obtain ⟨t,y,hy⟩ := h e
  exact ⟨t,y,fun x hx => hy x (hle hx)⟩

set_option maxHeartbeats 1600000 in
theorem layer_peer (f : Frame p m s k A U T) (hk : 1 ≤ k) (hn : N = ∑ t ∈ T, limit k t)
    (hN : 4 ≤ N) (hc : covers Z p m s U k)
    (hDE : D i = insert j (E i)) (hrest : ∀ t, t ≠ i → D t = E t)
    (hd : d ∈ A) (hj : j ∉ A) (hjd : j ∉ E i) (hi : i ∈ T) (hio : i ≠ ∅)
    (hl : l ∈ T) (hlo : l ≠ ∅) (hli : l ≠ i) (hlD : D l = ∅)
    (hpart : partners Z p m s k d U i l)
    (z : Finset G → K) (hz : su (indFlag Z U) N z) (hcyc : simplicial_boundary z = 0)
    (hfill : ∃ g, su (indFlag (graph p m s k d E) U) (N+1) g ∧ simplicial_boundary g = z) :
    ∃ g, su (indFlag (graph p m s k d D) U) (N+1) g ∧ simplicial_boundary g = z := by
  subst N
  let X := graph p m s k d D
  let Y := graph p m s k d E
  let Z' := keep Z X p i
  have hlE : E l = ∅ := (hrest _ hli).symm.trans hlD
  have he {e : Bool} {a : G} (ha : a ∈ group p m s U l d e) : nb X U a = nb Y U a :=
    constant_nb hrest (by rw [(group_mem.mp ha).2.1]; exact hli)
  have hx' : ∀ x ∈ U, ∀ y ∈ U, Z' x y → X x y :=
    fun x h y h' hxy => hxy.elim (hc.sub d D x h y h') And.right
  have hz' : su (indFlag Z' U) (∑ t ∈ T, limit k t) z :=
    su_mono_rel (fun _ _ _ _ h => Or.inl h) hz
  refine peer_inject (X := X) (Y := Y) (S₀ := group p m s U l d false)
    (S₁ := group p m s U l d true) hN graph_refl graph_sym graph_refl graph_sym hx'
    (fun x _ y _ => layer_mono hDE hrest x y) (fun _ h => (group_mem.mp h).1)
    ?_ (ac_flag K graph_refl graph_sym (del_first f hl hlo hlD))
    ?_ ?_ (fun a ha => ac_flag K graph_refl graph_sym (del_second f hk hl hlo hlD ha))
    (fun _ => he) (fun _ => he) ?_ ?_ z hz' hcyc hfill
  · intro a ha b hb hn
    exact group_pair f hk hl hlo hlD ha hb hn (nb_in.trans nb_in)
      (fun _ h => (nb_mem.mp (nb_in h)).2) (fun _ h => (nb_mem.mp h).2)
  · intro a ha b hb
    exact nb_mem.mpr ⟨⟨(apart ha hb).symm,(group_mem.mp hb).1⟩,
      .inr (.inl ((group_mem.mp hb).2.2.1.trans (group_mem.mp ha).2.2.1.symm))⟩
  · intro a ha b hb u hu hne
    exact group_triple f hk hl hlo hlD ha hb hu hne
  · intro a ha b hb v hv ho
    have hvi := keep_inside hv ho
    have hvn : p v ≠ ∅ := by rw [hvi]; exact hio
    let B := nb X (nb X U a) b
    have hB : B ⊆ U := nb_in.trans nb_in
    have hZ : nb Y B v ⊆ B := nb_in
    let V := nb Y B v
    have hg : cap Y (fiber p V i) (limit k i - 1) := by
      have hsing : cap Y (nb Y (fiber p U i) v) (limit k i - 1) := by
        have ff : Frame p m s k A (fiber p U i) {i} := by
          have fr := f.shrink (V := fiber p U i) (fun _ h => (mem_fiber.mp h).1)
          exact ⟨fr.size, fun _ h => mem_singleton.mpr (mem_fiber.mp h).2, fr.inj,fr.root⟩
        simpa only [sum_singleton] using ff.single d E (mem_fiber.mpr ⟨hB hv,hvi⟩) hvn
      apply cap_sub hsing
      intro x h
      obtain ⟨hx,hp⟩ := mem_fiber.mp h
      obtain ⟨⟨hne,hx⟩,hxy⟩ := nb_mem.mp hx
      exact nb_mem.mpr ⟨⟨hne,mem_fiber.mpr ⟨hB hx,hp⟩⟩,hxy⟩
    have hout : cap Y (V \ fiber p V i) ((∑ t ∈ T.erase i, limit k t)-2) := by
      apply group_pair (f.away i) hk (mem_erase.mpr ⟨hli,hl⟩) hlo hlE
        (covered_group ha hli) (covered_group hb hli) (apart ha hb)
      · intro x hx
        obtain ⟨hx,ho⟩ := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨hB (hZ hx),fun h => ho (mem_fiber.mpr ⟨hx,(mem_fiber.mp h).2⟩)⟩
      · intro x hx
        have hy := nb_in (hZ (mem_sdiff.mp hx).1)
        rw [he ha] at hy
        exact (nb_mem.mp hy).2
      · intro x hx
        have hy := (nb_mem.mp (hZ (mem_sdiff.mp hx).1)).2
        have yy : x ∈ nb X U b := nb_mem.mpr ⟨⟨(nb_mem.mp (hZ (mem_sdiff.mp hx).1)).1.1,
          hB (hZ (mem_sdiff.mp hx).1)⟩,hy⟩
        rw [he hb] at yy
        exact (nb_mem.mp yy).2
    have hl2 : 2 ≤ ∑ t ∈ T.erase i, limit k t :=
      le_trans (show 2 ≤ limit k l by simp [limit,hlo]; have := four hk; omega)
        (single_le_sum (f := limit k) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hli,hl⟩))
    have hi1 : 1 ≤ limit k i := by simp [limit,hio]; exact Nat.two_pow_pos _
    have heq := sum_erase_add T (limit k) hi
    rw [show (∑ t ∈ T, limit k t)-3 = limit k i-1 + ((∑ t ∈ T.erase i, limit k t)-2) by omega]
    apply cap_join_sdiff graph_sym hg hout
    intro x hx y hy
    obtain ⟨hy,hny⟩ := mem_sdiff.mp hy
    exact .inl fun h => hny (mem_fiber.mpr ⟨hy,h.symm.trans (mem_fiber.mp hx).2⟩)
  · intro a ha b hb
    let V := nb Z' (nb Z' U a) b
    have hV : V ⊆ U := nb_in.trans nb_in
    have block : blocked k d m s (fiber p V i) := by
      apply blocked.sub (hpart a ha b hb)
      intro x hx
      obtain ⟨hx,hp⟩ := mem_fiber.mp hx
      exact mem_filter.mpr ⟨mem_fiber.mpr ⟨hV hx,hp⟩,keep_edges hx hp⟩
    have hout : cap Y (V \ fiber p V i) ((∑ t ∈ T.erase i, limit k t)-2) := by
      apply group_pair (f.away i) hk (mem_erase.mpr ⟨hli,hl⟩) hlo hlE
        (covered_group ha hli) (covered_group hb hli) (apart ha hb)
      · intro x hx
        obtain ⟨hx,ho⟩ := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨hV hx,fun h => ho (mem_fiber.mpr ⟨hx,(mem_fiber.mp h).2⟩)⟩
      · intro x hx
        have h := (mem_sdiff.mp hx).1
        exact layer_mono hDE hrest x a (hx' x (hV h) a (group_mem.mp ha).1 (nb_mem.mp (nb_in h)).2)
      · intro x hx
        have h := (mem_sdiff.mp hx).1
        exact layer_mono hDE hrest x b (hx' x (hV h) b (group_mem.mp hb).1 (nb_mem.mp h).2)
    have hl2 : 2 ≤ ∑ t ∈ T.erase i, limit k t :=
      le_trans (show 2 ≤ limit k l by simp [limit,hlo]; have := four hk; omega)
        (single_le_sum (f := limit k) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hli,hl⟩))
    have heq := sum_erase_add T (limit k) hi
    rw [show (∑ t ∈ T, limit k t)-2 = limit k i + ((∑ t ∈ T.erase i, limit k t)-2) by omega]
    exact layer_compare hDE hrest hk f.size hd hj hjd (fun h => False.elim (hio h))
      (fun _ => block) hout

end RipsLayer
end

section
open scoped Classical symmDiff
namespace RipsLayer
open Finset RipsThreshold RipsCompare
attribute [local instance 1150] LinearOrder.toDecidableEq
variable {J G : Type*} [DecidableEq J] [Fintype G] [LinearOrder G]
variable {p m : G → Finset J} {s : G → Bool} {k : ℕ} {d j : J}
  {D E : Finset J → Finset J} {U V : Finset G} {T : Finset (Finset J)}
  {A i l : Finset J} {a b u v : G}

variable {K : Type*} [Field K] {Z : G → G → Prop} {N : ℕ}

def permitted (Z : G → G → Prop) (p m : G → Finset J) (s : G → Bool)
    (k : ℕ) (d : J) (U : Finset G) (T : Finset (Finset J)) :=
  ∀ i ∈ T, i ≠ ∅ → blocked k d m s (fiber p U i) ∨
    ∃ l ∈ T, l ≠ ∅ ∧ l.card < i.card ∧ partners Z p m s k d U i l

theorem layer_step (f : Frame p m s k A U T) (hk : 1 ≤ k) (hn : N = ∑ t ∈ T, limit k t)
    (hN : 4 ≤ N) (hc : covers Z p m s U k) (hp : permitted Z p m s k d U T)
    (hDE : D i = insert j (E i)) (hrest : ∀ t, t ≠ i → D t = E t)
    (hd : d ∈ A) (hj : j ∉ A) (hjd : j ∉ E i) (hi : i ∈ T)
    (he : ∀ l ∈ T, l.card < i.card → D l = ∅)
    (z : Finset G → K) (hz : su (indFlag Z U) N z) (hcyc : simplicial_boundary z = 0)
    (hfill : ∃ g, su (indFlag (graph p m s k d E) U) (N+1) g ∧ simplicial_boundary g = z) :
    ∃ g, su (indFlag (graph p m s k d D) U) (N+1) g ∧ simplicial_boundary g = z := by
  by_cases hf : i ≠ ∅ → blocked k d m s (fiber p U i)
  · have hsum : N = limit k i + ∑ t ∈ T.erase i, limit k t := by
      rw [hn,add_comm,sum_erase_add T _ hi]
    have hh : hcompOn (graph p m s k d D) (graph p m s k d E) U N := by
      rw [hsum]
      exact layer_compare hDE hrest hk f.size hd hj hjd (fun h => h.symm ▸ f.root)
        hf ((f.away i).full d E)
    exact direct_inject (by omega) graph_refl graph_sym graph_refl graph_sym
      (fun x _ y _ => layer_mono hDE hrest x y) hh z (su_mono_rel (hc.sub d D) hz) hfill
  · have hio : i ≠ ∅ := by
      intro h
      exact hf (fun ho => False.elim (ho h))
    obtain ⟨l,hl,hlo,hlt,hpart⟩ := (hp i hi hio).resolve_left (fun h => hf (fun _ => h))
    exact layer_peer f hk hn hN hc hDE hrest hd hj hjd hi hio hl hlo
      (fun h => (ne_of_lt hlt) (congrArg Finset.card h)) (he l hl hlt) hpart z hz hcyc hfill

theorem layer_row (f : Frame p m s k A U T) (hk : 1 ≤ k) (hn : N = ∑ t ∈ T, limit k t)
    (hN : 4 ≤ N) (hc : covers Z p m s U k) (hp : permitted Z p m s k d U T)
    (hd : d ∈ A) (z : Finset G → K) (hz : su (indFlag Z U) N z)
    (hcyc : simplicial_boundary z = 0)
    (hfill : ∃ g, su (indFlag (graph p m s k d (fun _ => ∅)) U) (N+1) g ∧
      simplicial_boundary g = z)
    (L : Finset (Finset J)) (hL : L ⊆ T)
    (D : Finset J → Finset J) (hD : ∀ t ∈ T, ∀ j ∈ D t, j ∉ A)
    (he : ∀ t ∈ T, t ∉ L → D t = ∅) :
    ∃ g, su (indFlag (graph p m s k d D) U) (N+1) g ∧ simplicial_boundary g = z := by
  induction L using Finset.strongInductionOn generalizing D with
  | _ L ih =>
    by_cases hne : L.Nonempty
    · obtain ⟨i,hi,hmin⟩ := L.exists_min_image Finset.card hne
      have hzi : ∀ t ∈ T, t.card < i.card → D t = ∅ :=
        fun t ht hlt => he t ht (fun h => (not_le.mpr hlt) (hmin t h))
      let change := fun (B t : Finset J) => if t = i then B else D t
      suffices h : ∀ B : Finset J, (∀ j ∈ B, j ∉ A) →
          ∃ g, su (indFlag (graph p m s k d (change B)) U) (N+1) g ∧
            simplicial_boundary g = z by
        have heq : change (D i) = D := by
          funext t
          by_cases hti : t = i <;> simp [change,hti]
        rw [← heq]
        exact h (D i) (hD i (hL hi))
      intro B hb
      induction B using Finset.induction_on with
      | empty =>
        apply ih (L.erase i) (erase_ssubset hi) ((erase_subset _ _).trans hL)
        · intro t ht
          by_cases hti : t = i
          · simp [change,hti]
          · simpa only [change,if_neg hti] using hD t ht
        · intro t ht hto
          by_cases hti : t = i
          · simp [change,hti]
          · exact (if_neg hti).trans (he t ht (fun h => hto (mem_erase.mpr ⟨hti,h⟩)))
      | @insert j B hj ihB =>
        refine layer_step (i := i) (E := change B) (j := j) f hk hn hN hc hp
          (by simp [change]) (fun t h => by simp [change,h]) hd (hb j (mem_insert_self ..))
          (by simpa [change] using hj) (hL hi) ?_ z hz hcyc
          (ihB (fun j' h => hb j' (mem_insert_of_mem h)))
        intro t ht hlt
        have hti : t ≠ i := fun h => (ne_of_lt hlt) (congrArg Finset.card h)
        simp [change,hti,hzi t ht hlt]
    · obtain ⟨g,hg,hg'⟩ := hfill
      refine ⟨g,su_mono_rel ?_ hg,hg'⟩
      intro x hx y _ hxy
      unfold graph
      rw [he _ (f.cover x hx) (fun h => hne ⟨_,h⟩)]
      exact hxy

end RipsLayer
end

section
open scoped symmDiff
namespace RipsPattern
open Finset
variable {J : Type*} [DecidableEq J]

def orient (f : J) (x : Finset J) := decide (f ∈ x)

def label (f : J) (F x : Finset J) := if f ∈ x then F.erase f \ x else F.erase f ∩ x

def residue (F x : Finset J) := x \ F

variable {f d l i : J} {F x y A : Finset J}

lemma orient_eq : orient f x = orient f y ↔ (f ∈ x ↔ f ∈ y) := decide_eq_decide

@[simp] lemma orient_true : orient f x = true ↔ f ∈ x := by simp [orient]

@[simp] lemma orient_false : orient f x = false ↔ f ∉ x := by simp [orient]

lemma mem_label : i ∈ label f F x ↔ i ∈ F ∧ ¬ (f ∈ x ↔ i ∈ x) := by
  by_cases hi : i = f
  · subst i
    by_cases hf : f ∈ x <;> simp [label,hf]
  · by_cases hf : f ∈ x <;> simp [label,hi,hf]

lemma label_sub (f : J) (F x : Finset J) : label f F x ⊆ F.erase f := by
  intro i hi
  obtain ⟨hi,h⟩ := mem_label.mp hi
  exact mem_erase.mpr ⟨fun he => h (by rw [he]),hi⟩

lemma mem_residue : i ∈ residue F x ↔ i ∈ x ∧ i ∉ F := mem_sdiff

lemma label_eq_iff : label f F x = label f F y ↔
    ∀ i ∈ F, (orient f x = orient f y ↔ (i ∈ x ↔ i ∈ y)) := by
  constructor
  · intro he i hi
    have hm : i ∈ label f F x ↔ i ∈ label f F y := by rw [he]
    rw [mem_label,mem_label,and_iff_right hi,and_iff_right hi] at hm
    rw [orient_eq]
    tauto
  · intro h
    ext i
    rw [mem_label,mem_label]
    by_cases hi : i ∈ F
    · have hm := h i hi
      rw [orient_eq] at hm
      tauto
    · simp [hi]

lemma agree (hl : label f F x = label f F y) (ho : orient f x = orient f y) :
    ∀ i ∈ F, i ∈ x ↔ i ∈ y :=
  fun i hi => (label_eq_iff.mp hl i hi).mp ho

lemma recover (hl : label f F x = label f F y) (ho : orient f x = orient f y)
    (hr : residue F x = residue F y) : x = y := by
  ext i
  by_cases hi : i ∈ F
  · exact agree hl ho i hi
  · have hm : i ∈ residue F x ↔ i ∈ residue F y := by rw [hr]
    simpa [mem_residue,hi] using hm

lemma residue_diff (F x y : Finset J) :
    residue F x ∆ residue F y = (x ∆ y) \ F := by
  ext i
  simp only [mem_symmDiff,mem_residue,mem_sdiff]
  tauto

lemma distance (ho : orient f x ≠ orient f y) :
    (x ∆ y).card = (F.card - (label f F x ∆ label f F y).card) +
      (residue F x ∆ residue F y).card := by
  have hn : ¬ (f ∈ x ↔ f ∈ y) := fun h => ho (orient_eq.mpr h)
  have he : (x ∆ y) ∩ F = F \ (label f F x ∆ label f F y) := by
    ext i
    simp only [mem_inter,mem_symmDiff,mem_sdiff,mem_label]
    tauto
  have hs : label f F x ∆ label f F y ⊆ F := by
    intro i hi
    rcases mem_symmDiff.mp hi with hi | hi
    · exact (mem_label.mp hi.1).1
    · exact (mem_label.mp hi.1).1
  rw [residue_diff,← card_sdiff_of_subset hs,← he,card_inter_add_card_sdiff]

lemma distance_same (hl : label f F x = label f F y) (ho : orient f x = orient f y) :
    (x ∆ y).card = (residue F x ∆ residue F y).card := by
  rw [residue_diff]
  congr 1
  ext i
  by_cases hi : i ∈ F
  · simp [mem_symmDiff,hi,agree hl ho i hi]
  · simp [hi]

lemma label_insert (hd : d ∉ F) :
    label f (insert d F) x = label f (insert d F) y ↔
      label f F x = label f F y ∧ (orient f x = orient f y ↔ (d ∈ x ↔ d ∈ y)) := by
  rw [label_eq_iff,label_eq_iff]
  constructor
  · intro h
    exact ⟨fun i hi => h i (mem_insert_of_mem hi),h d (mem_insert_self ..)⟩
  · rintro ⟨h,he⟩ i hi
    by_cases hm : i ∈ F
    · exact h i hm
    · have hi' := (mem_insert.mp hi).resolve_right hm
      subst i
      exact he

lemma residue_insert (d : J) (F x : Finset J) :
    residue (insert d F) x = (residue F x).erase d := by
  ext i
  simp only [mem_residue,mem_erase,mem_insert]
  tauto

@[simp] lemma orient_empty (f : J) : orient f ∅ = false := orient_false.mpr (notMem_empty _)

@[simp] lemma label_empty (f : J) (F : Finset J) : label f F ∅ = ∅ := by simp [label]

@[simp] lemma residue_empty (F : Finset J) : residue F ∅ = ∅ := by simp [residue]

lemma orient_full (hf : f ∈ F) (hFA : F ⊆ A) : orient f A = true :=
  orient_true.mpr (hFA hf)

lemma label_full (hf : f ∈ F) (hFA : F ⊆ A) : label f F A = ∅ := by
  ext i
  rw [mem_label]
  simp only [notMem_empty,iff_false]
  exact fun h => h.2 (iff_of_true (hFA hf) (hFA h.1))

lemma residue_full (F A : Finset J) : residue F A = A \ F := rfl

@[simp] lemma label_singleton (f : J) (x : Finset J) : label f {f} x = ∅ := by
  by_cases h : f ∈ x <;> simp [label,h]

lemma residue_singleton (f : J) (x : Finset J) : residue {f} x = x.erase f := by
  ext i
  simp [mem_residue,and_comm]

lemma parent_dist (hl : l ∈ x) : (x ∆ x.erase l).card = 1 := by
  rw [symmDiff_comm,symmDiff_of_le (show x.erase l ≤ x from erase_subset _ _),
    card_sdiff_of_subset (erase_subset _ _),card_erase_of_mem hl]
  have : 0 < x.card := card_pos.mpr ⟨l,hl⟩
  omega

end RipsPattern
end

section
open scoped Classical
namespace RipsEnd
noncomputable section
open Finset RipsCompare RipsGate
attribute [local instance 1150] LinearOrder.toDecidableEq
variable {J G : Type*} [DecidableEq J] [Fintype G] [LinearOrder G]
variable {K : Type*} [Field K]

def target (p m : G → Finset J) (s : G → Bool) : G → G → Prop :=
  fun x y => p x ≠ p y ∨ s x = s y ∨ m x = m y

variable {p m : G → Finset J} {s : G → Bool} {U : Finset G}
  {i : Finset J} {T : Finset (Finset J)}

lemma target_refl (x : G) : target p m s x x := .inr (.inl rfl)
lemma target_sym (x y : G) : target p m s x y → target p m s y x := by
  rintro (h|h|h)
  · exact .inl h.symm
  · exact .inr (.inl h.symm)
  · exact .inr (.inr h.symm)

lemma same_label {x y : G} (h : target p m s x y) (hp : p x = p y) (hs : s x ≠ s y) :
    m x = m y :=
  (Or.resolve_left h (not_not.mpr hp)).resolve_left hs

/-- Within one site the first two pivots differ in side or label because the
second witness distinguishes them. Their common neighbors form a clique. -/
lemma site_cap (hp : ∀ x ∈ U, p x = i) : cap (target p m s) U 2 := by
  intro k v w hm hc hd ht
  by_contra hk
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,by omega⟩
  let d : Fin k := ⟨2,by omega⟩
  have hab : a < b := by change (0:ℕ) < 1; decide
  have hbd : b < d := by change (1:ℕ) < 2; decide
  have alt {x y : G} (hx : x ∈ U) (hy : y ∈ U) (h : target p m s x y) :
      s x = s y ∨ m x = m y :=
    Or.resolve_left h (not_not.mpr ((hp x hx).trans (hp y hy).symm))
  have hw := alt (hm b).2 (hm a).1 (ht b a hab)
  have hneq : ¬ (s (v b) = s (v a) ∧ m (v b) = m (v a)) := by
    rintro ⟨hs,hl⟩
    apply hd b
    exact .inr (hw.imp (fun h => h.trans hs.symm) (fun h => h.trans hl.symm))
  have h₁ := alt (hm d).1 (hm a).1 (hc d a)
  have h₂ := alt (hm d).1 (hm b).1 (hc d b)
  have h₃ := alt (hm d).2 (hm a).1 (ht d a (lt_trans hab hbd))
  have h₄ := alt (hm d).2 (hm b).1 (ht d b hbd)
  apply hd d
  apply Or.inr
  rcases alt (hm b).1 (hm a).1 (hc b a) with hs|hl
  · have hn : m (v b) ≠ m (v a) := fun h => hneq ⟨hs,h⟩
    have ha (x : G) (h : s x = s (v a) ∨ m x = m (v a))
        (h' : s x = s (v b) ∨ m x = m (v b)) : s x = s (v a) := by
      by_contra ne
      exact hn ((h'.resolve_left (fun e => ne (e.trans hs))).symm.trans (h.resolve_left ne))
    exact .inl ((ha _ h₃ h₄).trans (ha _ h₁ h₂).symm)
  · have hn : s (v b) ≠ s (v a) := fun h => hneq ⟨h,hl⟩
    have ha (x : G) (h : s x = s (v a) ∨ m x = m (v a))
        (h' : s x = s (v b) ∨ m x = m (v b)) : m x = m (v a) := by
      by_contra ne
      exact hn ((h'.resolve_right (fun e => ne (e.trans hl))).symm.trans (h.resolve_right ne))
    exact .inr ((ha _ h₃ h₄).trans (ha _ h₁ h₂).symm)

lemma target_cap (hp : ∀ x ∈ U, p x ∈ T) : cap (target p m s) U (2*T.card) := by
  induction T using Finset.induction_on generalizing U with
  | empty =>
    intro k v w hm _ _ _
    by_cases hk : k = 0
    · rw [hk] <;> exact Nat.zero_le _
    exact False.elim (notMem_empty _ (hp _ (hm ⟨0,Nat.pos_of_ne_zero hk⟩).1))
  | @insert i T hi ih =>
    let A := U.filter (fun x => p x = i)
    have ha : cap (target p m s) A 2 :=
      site_cap (i := i) (fun _ h => (mem_filter.mp h).2)
    have hb : cap (target p m s) (U \ A) (2*T.card) := by
      apply ih
      intro x hx
      obtain ⟨hu,hna⟩ := mem_sdiff.mp hx
      exact (mem_insert.mp (hp x hu)).resolve_left (fun h => hna (mem_filter.mpr ⟨hu,h⟩))
    rw [show 2*(insert i T).card = 2 + 2*T.card by rw [card_insert_of_notMem hi]; omega]
    refine cap_join_sdiff target_sym ha hb ?_
    intro x hx y hy
    obtain ⟨hu,hna⟩ := mem_sdiff.mp hy
    exact .inl (fun h => hna (mem_filter.mpr ⟨hu,h.symm.trans (mem_filter.mp hx).2⟩))

/-- If the distinguished site has vertices on just one side, no forbidden
diagonal can involve that site. -/
lemma one_side_cap {t : Bool} (hp : ∀ x ∈ U, p x ∈ insert i T)
    (hs : ∀ x ∈ U, p x = i → s x = t) : cap (target p m s) U (2*T.card) := by
  let A := U.filter (fun x => p x ≠ i)
  have ha : cap (target p m s) A (2*T.card) := by
    apply target_cap
    intro x hx
    obtain ⟨hu,hne⟩ := mem_filter.mp hx
    exact (mem_insert.mp (hp x hu)).resolve_left hne
  intro k v w hm hc hd ht
  refine ha k v w ?_ hc hd ht
  intro j
  have h : p (w j) = p (v j) := not_not.mp (fun h => hd j (Or.inl h))
  have hn : p (v j) ≠ i := by
    intro he
    exact hd j (.inr (.inl ((hs _ (hm j).2 (h.trans he)).trans (hs _ (hm j).1 he).symm)))
  exact ⟨mem_filter.mpr ⟨(hm j).1,hn⟩,
    mem_filter.mpr ⟨(hm j).2,fun e => hn (h.symm.trans e)⟩⟩

private lemma via_one_cut {E : G → G → Prop} {N : ℕ} (hr : ∀ x, E x x)
    (hs : ∀ x y, E x y → E y x) {b : G} (hb : b ∈ U) (hd : cap E (U.erase b) N)
    {c : Finset G → K} (hc : su (indFlag E U) (N+1) c) (hz : simplicial_boundary c = 0)
    (hf : ∃ g, su (indFlag E (nb E U b)) (N+1) g ∧ simplicial_boundary g = cut b c) :
    ∃ g, su (indFlag E U) (N+1+1) g ∧ simplicial_boundary g = c := by
  obtain ⟨g,hg,he⟩ := hf
  obtain ⟨u,hu,hc'⟩ := remove_cut hr hs hb hc hg he
  obtain ⟨f,hf',hef⟩ := ac_flag K hr hs hd (N+1) (by omega) _ hc'
    (by rw [bd_add,hz,zero_add]; exact funext (simplicial_boundary_boundary _))
  exact ⟨f-u,su_sub (su_flag_mono (erase_subset _ _) hf') hu,
    by rw [minus,hef,add_sub_cancel_right]⟩

private lemma extend_proj {F : Finset G} {a : G}
    (h : ∀ x ∈ F, ∀ y ∈ F, p x = p y → s x = s y → x = y)
    (ha : ∀ x ∈ F, p x = p a → s x ≠ s a) :
    ∀ x ∈ insert a F, ∀ y ∈ insert a F, p x = p y → s x = s y → x = y := by
  intro x hx y hy hp hs
  rcases mem_insert.mp hx with rfl|hxF <;> rcases mem_insert.mp hy with rfl|hyF
  · rfl
  · exact False.elim (ha _ hyF hp.symm hs.symm)
  · exact False.elim (ha _ hxF hp hs)
  · exact h x hxF y hyF hp hs

private lemma extend_zero {a b : G} {F : Finset G} {N : ℕ} {c : Finset G → K}
    (hc : su (indFlag (target p m s) U) (N+1+1) c)
    (hv : ∀ D : Finset G, D.card = N+1+1 → D ⊆ U →
      (∀ x ∈ D, ∀ y ∈ D, p x = p y → s x = s y → x = y) → c D = 0)
    (ha : p a = i) (hb : p b = i) (hne : s b ≠ s a)
    (hF : ∀ x ∈ F, p x ≠ i)
    (h : ∀ x ∈ F, ∀ y ∈ F, p x = p y → s x = s y → x = y) :
    cut b (cut a c) F = 0 := by
  have he : ∀ x ∈ insert a (insert b F), ∀ y ∈ insert a (insert b F),
      p x = p y → s x = s y → x = y := by
    refine extend_proj (a := a) (extend_proj (a := b) h
      (fun x hx he => False.elim (hF x hx (he.trans hb)))) ?_
    intro x hx he
    rcases mem_insert.mp hx with rfl|hx
    · exact hne
    · exact False.elim (hF x hx (he.trans ha))
  have hz : c (insert a (insert b F)) = 0 := by
    by_contra hn
    exact hn (hv _ (hc _ hn).2 (hc _ hn).1.1 he)
  simp [cut,hz]

/-- The top chain of a join of matching bridges is detected by the coefficients
on sets meeting each site and side at most once. The vertex set may be arbitrary. -/
theorem detection (T : Finset (Finset J)) (U : Finset G)
    (hp : ∀ x ∈ U, p x ∈ T)
    (hinj : ∀ x ∈ U, ∀ y ∈ U, p x = p y → s x = s y → m x = m y → x = y)
    (c : Finset G → K) (hc : su (indFlag (target p m s) U) (2*T.card) c)
    (hz : simplicial_boundary c = 0)
    (hv : ∀ F : Finset G, F.card = 2*T.card → F ⊆ U →
      (∀ x ∈ F, ∀ y ∈ F, p x = p y → s x = s y → x = y) → c F = 0) :
    ∃ g, su (indFlag (target p m s) U) (2*T.card+1) g ∧ simplicial_boundary g = c := by
  induction T using Finset.induction_on generalizing U c with
  | empty =>
    have he : c = 0 := by
      funext F
      change c F = 0
      by_contra hn
      obtain ⟨⟨hsub,_⟩,hm⟩ := hc F hn
      have hem : F = ∅ := Finset.card_eq_zero.mp (by simpa using hm)
      exact hn (hv F hm hsub (by rw [hem]; simp))
    refine ⟨0,?_,?_⟩
    · intro F h
      simp at h
    · rw [he]
      funext F
      simp [simplicial_boundary]
  | @insert i T hi ih =>
    have hN : 2*(insert i T).card = 2*T.card+1+1 := by rw [card_insert_of_notMem hi] <;> omega
    rw [hN] at hc hv ⊢
    let L := U.filter (fun x => p x = i ∧ s x = false)
    have hL : L ⊆ U := filter_subset _ _
    refine signed_cut_detection target_refl target_sym (N := 2*T.card+1+1)
      (by omega) hL ?_ ?_ c hc hz ?_
    · intro a ha b hb hab
      obtain ⟨hau,hpa,hsa⟩ := mem_filter.mp ha
      obtain ⟨hbu,hpb,hsb⟩ := mem_filter.mp hb
      rw [show 2*T.card+1+1-2 = 2*T.card by omega]
      refine one_side_cap (i := i) (t := false) ?_ ?_
      · intro x hx
        exact hp x (nb_mem.mp (nb_mem.mp hx).1.2).1.2
      · intro x hx hpx
        obtain ⟨⟨_,hxa⟩,hxb⟩ := nb_mem.mp hx
        by_contra hne
        have hm₁ := same_label (nb_mem.mp hxa).2 (hpx.trans hpa.symm) (by rwa [hsa])
        have hm₂ := same_label hxb (hpx.trans hpb.symm) (by rwa [hsb])
        exact hab (hinj a hau b hbu (hpa.trans hpb.symm) (hsa.trans hsb.symm)
          (hm₁.symm.trans hm₂))
    · have hd : cap (target p m s) (U \ L) (2*T.card) := by
        refine one_side_cap (i := i) (t := true)
          (fun x hx => hp x (mem_sdiff.mp hx).1) ?_
        intro x hx hpx
        obtain ⟨hu,hn⟩ := mem_sdiff.mp hx
        cases hsx : s x with
        | true => rfl
        | false => exact False.elim (hn (mem_filter.mpr ⟨hu,hpx,hsx⟩))
      intro k hk
      exact ac_flag K target_refl target_sym hd k (by omega)
    · intro a ha
      obtain ⟨hau,hpa,hsa⟩ := mem_filter.mp ha
      let A := nb (target p m s) U a
      have hA : A ⊆ U := (nb_lt (E := target p m s) hau).1
      have hca := su_cut_flag a hc
      have hza := cut_cycle a hz
      by_cases hright : ∃ b ∈ A, p b = i ∧ s b ≠ false
      · obtain ⟨b,hb,hpb,hsb⟩ := hright
        have hmright (x : G) (hx : x ∈ A) (hpx : p x = i) (hsx : s x ≠ false) :
            m x = m a :=
          same_label (nb_mem.mp hx).2 (hpx.trans hpa.symm) (by rwa [hsa])
        have hmb := hmright b hb hpb hsb
        have hrightEq (x : G) (hx : x ∈ A) (hpx : p x = i) (hsx : s x ≠ false) : x = b := by
          have hetrue (z : Bool) (hz' : z ≠ false) : z = true := by
            cases z
            · exact False.elim (hz' rfl)
            · rfl
          have he := (hetrue _ hsx).trans (hetrue _ hsb).symm
          exact hinj _ (hA hx) _ (hA hb) (hpx.trans hpb.symm) he
            ((hmright x hx hpx hsx).trans hmb.symm)
        have hd : cap (target p m s) (A.erase b) (2*T.card) := by
          refine one_side_cap (i := i) (t := false)
            (fun x hx => hp _ (hA (mem_of_mem_erase hx))) ?_
          intro x hx hpx
          obtain ⟨hne,hxa⟩ := mem_erase.mp hx
          by_contra hsx
          exact hne (hrightEq _ hxa hpx hsx)
        refine via_one_cut target_refl target_sym hb hd hca hza ?_
        let D := nb (target p m s) A b
        have hD : D ⊆ U := (nb_lt (E := target p m s) hb).1.trans hA
        have hout (x : G) (hx : x ∈ D) : p x ≠ i := by
          intro hpx
          obtain ⟨⟨hne,hxa⟩,hxb⟩ := nb_mem.mp hx
          by_cases hsx : s x = false
          · have hmx := same_label hxb (hpx.trans hpb.symm)
              (fun e => hsb (e.symm.trans hsx))
            exact (nb_mem.mp hxa).1.1 (hinj x (hA hxa) a hau (hpx.trans hpa.symm)
              (hsx.trans hsa.symm) (hmx.trans hmb))
          · exact hne (hrightEq _ hxa hpx hsx)
        refine ih D (fun x hx => (mem_insert.mp (hp x (hD hx))).resolve_left (hout x hx))
          (fun x hx y hy => hinj x (hD hx) y (hD hy)) _ (su_cut_flag b hca)
          (cut_cycle b hza) ?_
        intro F _ hsub hf
        exact extend_zero hc hv hpa hpb (by rwa [hsa]) (fun x hx => hout x (hsub hx)) hf
      · have hd : cap (target p m s) A (2*T.card) := by
          refine one_side_cap (i := i) (t := false) (fun x hx => hp _ (hA hx)) ?_
          intro x hx hpx
          by_contra hsx
          exact hright ⟨x,hx,hpx,hsx⟩
        exact ac_flag K target_refl target_sym hd (2*T.card+1) (by omega) _ hca hza

end
end RipsEnd
end

section
open scoped Classical symmDiff
namespace RipsPattern
open Finset RipsThreshold RipsCompare RipsLayer
attribute [local instance 1150] LinearOrder.toDecidableEq
variable {J G : Type*} [DecidableEq J] [Fintype G] [LinearOrder G]
variable {m : G → Finset J} {f d : J} {A F x y : Finset J}
  {r k : ℕ} {U : Finset G} {K : Type*} [Field K]

structure Lens (m : G → Finset J) (U : Finset G) (r : ℕ) (A : Finset J) : Prop where
  rank : A.card = r
  inj : ∀ x ∈ U, ∀ y ∈ U, m x = m y → x = y
  misses : ∀ i ∈ U, m i ≠ ∅ ∧ m i ≠ A
  close : ∀ i ∈ U, (m i).card ≤ r ∧ (A ∆ m i).card ≤ r

abbrev near (r : ℕ) (m : G → Finset J) := fun x y => (m x ∆ m y).card ≤ r

abbrev weak (r : ℕ) (m : G → Finset J) (f : J) (F : Finset J) :=
  fun x y => label f F (m x) ≠ label f F (m y) ∨
    orient f (m x) = orient f (m y) ∨ near r m x y

lemma dist_cross (hl : label f F x = label f F y) (ho : orient f x ≠ orient f y) :
    (x ∆ y).card = F.card + (residue F x ∆ residue F y).card := by
  simpa only [hl, symmDiff_self, Finset.bot_eq_empty, card_empty, Nat.sub_zero] using distance (F := F) ho

lemma distance_peer (hl : (label f F x ∆ label f F y).card = 1)
    (ho : orient f x ≠ orient f y) (hx : (x ∆ y).card ≤ r) (hk : F.card + k = r)
    (hd : decide (d ∈ residue F x) ≠ decide (d ∈ residue F y)) :
    ((residue F x ∆ residue F y).erase d).card ≤ k := by
  have he : d ∈ residue F x ∆ residue F y := by
    simp only [mem_symmDiff]
    by_cases h : d ∈ residue F x <;> by_cases h' : d ∈ residue F y <;> simp_all
  rw [card_erase_of_mem he]
  rw [distance (F := F) ho,hl] at hx
  omega

lemma Lens.frame (h : Lens m U r A) (hf : f ∈ F) (hs : F ⊆ A) (hk : F.card + k = r) :
    Frame (label f F ∘ m) (residue F ∘ m) (orient f ∘ m) k (A \ F) U (F.erase f).powerset := by
  have hsz : (A \ F).card = k := by
    rw [card_sdiff_of_subset hs,h.rank]
    omega
  refine ⟨hsz, fun i _ => mem_powerset.mpr (label_sub _ _ _),
    fun i hi j hj hl ho hr => h.inj _ hi _ hj (recover hl ho hr),?_⟩
  intro i hi
  obtain ⟨hi,he⟩ := mem_fiber.mp hi
  change label f F (m i) = ∅ at he
  obtain ⟨hc,hc'⟩ := h.close i hi
  have ha := he.trans (label_full hf hs).symm
  have hz := he.trans (label_empty f F).symm
  simp only [Function.comp_apply]
  constructor
  · intro e
    constructor
    · intro h0
      exact (h.misses i hi).1 (recover hz (e.trans (orient_empty f).symm) (h0.trans (residue_empty F).symm))
    · have hne : orient f A ≠ orient f (m i) := by simp [orient_full hf hs,e]
      rw [dist_cross ha.symm hne,residue_full] at hc'
      omega
  · intro e
    constructor
    · intro h0
      exact (h.misses i hi).2 (recover ha (e.trans (orient_full hf hs).symm) h0)
    · have hne : orient f (m i) ≠ orient f ∅ := by rw [e,orient_empty]; decide
      have ht := dist_cross hz hne
      rw [residue_empty] at ht
      simp [Finset.symmDiff_def] at ht
      omega

lemma original_covers (m : G → Finset J) (U : Finset G) (f : J) (hk : F.card + k = r) :
    covers (near r m) (label f F ∘ m) (residue F ∘ m) (orient f ∘ m) U k := by
  intro i _ j _ hc hl ho
  unfold near at hc
  rw [dist_cross hl ho] at hc
  exact Nat.le_of_add_le_add_left (hc.trans_eq hk.symm)

private lemma separate {Z : G → G → Prop} {a b x : G} {X : Finset G}
    (h : x ∈ X.filter (fun y => Z y a ∧ Z y b)) : x ∈ X ∧ Z x a ∧ Z x b :=
  mem_filter.mp h

theorem Lens.allowed (h : Lens m U r A) (hf : f ∈ F) (hs : F ⊆ A) (hk : F.card + k = r)
    (hd : d ∈ A \ F) :
    permitted (near r m) (label f F ∘ m) (residue F ∘ m) (orient f ∘ m)
      k d U (F.erase f).powerset := by
  intro i hi hio
  obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr hio
  let l := i.erase u
  have hdist : (i ∆ l).card = 1 := parent_dist hu
  by_cases he : l = ∅
  · left
    rw [he] at hdist
    intro e
    cases e
    · refine ⟨false,residue F A,?_⟩
      intro x hx hsx hd'
      obtain ⟨hx,hpx⟩ := mem_fiber.mp hx
      simp only [Function.comp_apply] at hpx hsx hd' ⊢
      apply distance_peer (f := f) _ _ _ hk
      · rw [hd']
        have hda : d ∈ residue F A := hd
        simp [hda]
      · rw [hpx,label_full hf hs]; exact hdist
      · rw [hsx,orient_full hf hs]; decide
      · rw [symmDiff_comm]; exact (h.close x hx).2
    · refine ⟨true,residue F ∅,?_⟩
      intro x hx hsx hd'
      obtain ⟨hx,hpx⟩ := mem_fiber.mp hx
      simp only [Function.comp_apply] at hpx hsx hd' ⊢
      apply distance_peer (f := f) _ _ _ hk
      · simp [hd']
      · rw [hpx,label_empty]; exact hdist
      · rw [hsx,orient_empty]; decide
      · simpa [Finset.symmDiff_def] using (h.close x hx).1
  · right
    refine ⟨l,mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hi)),he,
      card_lt_card (erase_ssubset hu),?_⟩
    intro a ha b hb e
    obtain ⟨_,hpa,hsa,hda⟩ := group_mem.mp ha
    obtain ⟨_,hpb,hsb,hdb⟩ := group_mem.mp hb
    simp only [Function.comp_apply] at hpa hsa hda hpb hsb hdb
    cases e
    · refine ⟨true,residue F (m b),?_⟩
      intro x hx hsx hd'
      obtain ⟨hx,_,hx'⟩ := separate (Z := near r m) hx
      have hpx := (mem_fiber.mp hx).2
      simp only [Function.comp_apply] at hpx hsx hd' ⊢
      exact distance_peer (f := f) (by rw [hpx,hpb]; exact hdist) (by rw [hsx,hsb]; decide)
        hx' hk (by rw [hd',hdb]; decide)
    · refine ⟨true,residue F (m a),?_⟩
      intro x hx hsx hd'
      obtain ⟨hx,hx',_⟩ := separate (Z := near r m) hx
      have hpx := (mem_fiber.mp hx).2
      simp only [Function.comp_apply] at hpx hsx hd' ⊢
      exact distance_peer (f := f) (by rw [hpx,hpa]; exact hdist) (by rw [hsx,hsa]; decide)
        hx' hk (by rw [hd',hda]; decide)

end RipsPattern
end

section
open scoped Classical symmDiff
namespace RipsPattern
open Finset RipsThreshold RipsCompare RipsLayer
attribute [local instance 1150] LinearOrder.toDecidableEq
variable {J G : Type*} [DecidableEq J] [Fintype G] [LinearOrder G]
variable {m : G → Finset J} {f d : J} {A F x y : Finset J}
  {r k : ℕ} {U : Finset G} {K : Type*} [Field K]

lemma total (hf : f ∈ F) (hk : F.card + k = r) :
    (∑ t ∈ (F.erase f).powerset, limit k t) = 2^r-2 := by
  have hh := card_erase_add_one hf
  rw [limit_sum k (mem_powerset.mpr (empty_subset _)),card_powerset,← pow_add]
  rw [show (F.erase f).card + (k+1) = r by omega]

lemma after (h : Lens m U r A) (hf : f ∈ F) (hs : F ⊆ A) (hk : F.card + k = r)
    (hd : d ∉ F) (x y : G) :
    weak r m f (insert d F) x y →
      graph (label f F ∘ m) (residue F ∘ m) (orient f ∘ m) k d (fun _ => ∅) x y := by
  intro hw
  by_cases hp : label f F (m x) = label f F (m y)
  · right
    by_cases ho : orient f (m x) = orient f (m y)
    · exact .inl ho
    right
    by_cases he : (d ∈ m x ↔ d ∈ m y)
    · exact equal_d (by simp [mem_residue,hd,he])
    have hn := (label_insert (f := f) (x := m x) (y := m y) hd).mpr
      ⟨hp,iff_of_false ho he⟩
    have hn' := (hw.resolve_left (not_not.mpr hn)).resolve_left ho
    exact .inl (original_covers m univ f hk x (mem_univ _) y (mem_univ _) hn' hp ho)
  · exact .inl hp

lemma before [Fintype J] (h : Lens m U r A) (hs : F ⊆ A) (hk : F.card + k = r) (x y : G) :
    graph (label f F ∘ m) (residue F ∘ m) (orient f ∘ m) k d (fun _ => Aᶜ) x y →
      weak r m f F x y := by
  intro hg
  by_cases hp : label f F (m x) = label f F (m y)
  · right
    by_cases ho : orient f (m x) = orient f (m y)
    · exact .inl ho
    right
    have h0 := (hg.resolve_left (not_not.mpr hp)).resolve_left ho
    unfold near
    rw [dist_cross hp ho]
    rcases h0 with hc|hc
    · exact (Nat.add_le_add_left hc _).trans_eq hk
    · have hsub : residue F (m x) ∆ residue F (m y) ⊆ A \ F := by
        intro i hi
        refine mem_sdiff.mpr ⟨by simpa using (hc i hi).2,?_⟩
        rw [residue_diff] at hi
        exact (mem_sdiff.mp hi).2
      have hle := card_le_card hsub
      rw [card_sdiff_of_subset hs,h.rank] at hle
      omega
  · exact .inl hp

theorem Lens.next [Fintype J] (h : Lens m U r A) (hr : 3 ≤ r)
    (hf : f ∈ F) (hs : F ⊆ A) (hd : d ∈ A \ F)
    (z : Finset G → K) (hz : su (indFlag (near r m) U) (2^r-2) z)
    (hcyc : simplicial_boundary z = 0)
    (hfill : ∃ g, su (indFlag (weak r m f (insert d F)) U) (2^r-2+1) g ∧
      simplicial_boundary g = z) :
    ∃ g, su (indFlag (weak r m f F) U) (2^r-2+1) g ∧ simplicial_boundary g = z := by
  let k := (A \ F).card
  have hk : F.card + k = r := by
    have hl := card_le_card hs
    unfold k
    rw [card_sdiff_of_subset hs]
    have := h.rank
    omega
  have hp : 1 ≤ k := card_pos.mpr ⟨d,hd⟩
  have hN : 4 ≤ 2^r-2 := by
    have hh : 8 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hr
    omega
  obtain ⟨g,hg,he⟩ := hfill
  obtain ⟨b,hb,he'⟩ := layer_row (h.frame hf hs hk) hp (total hf hk).symm hN
    (original_covers m U f hk) (h.allowed hf hs hk hd) hd z hz hcyc
    ⟨g,su_mono_rel (fun x _ y _ => after h hf hs hk (mem_sdiff.mp hd).2 x y) hg,he⟩
    _ (Subset.refl _) (fun _ => Aᶜ)
    (fun _ _ _ h' h'' => (mem_compl.mp h') (mem_sdiff.mp h'').1) (by tauto)
  exact ⟨b,su_mono_rel (fun x _ y _ => before h hs hk x y) hb,he'⟩

lemma last (h : Lens m U r A) (hf : f ∈ A) (x y : G) :
    weak r m f A x y ↔
      RipsEnd.target (label f A ∘ m) (residue A ∘ m) (orient f ∘ m) x y := by
  by_cases hp : label f A (m x) = label f A (m y)
  · by_cases ho : orient f (m x) = orient f (m y)
    · exact iff_of_true (.inr (.inl ho)) (.inr (.inl ho))
    have hc : near r m x y ↔ residue A (m x) = residue A (m y) := by
      unfold near
      rw [dist_cross hp ho,h.rank]
      constructor
      · intro hh
        have he : residue A (m x) ∆ residue A (m y) = ∅ :=
          card_eq_zero.mp (by omega)
        exact symmDiff_eq_bot.mp he
      · intro he
        simp [he]
    simp only [weak, RipsEnd.target,Function.comp_apply,hp,ne_eq,not_true_eq_false,
      ho,false_or,hc]
  · exact iff_of_true (.inl hp) (.inl hp)

theorem Lens.end_fill (h : Lens m U r A) (hf : f ∈ A)
    (z : Finset G → K) (hz : su (indFlag (near r m) U) (2^r-2) z)
    (hcyc : simplicial_boundary z = 0)
    (hv : ∀ W : Finset G, W.card = 2^r-2 →
      (∀ x ∈ W, ∀ y ∈ W, (∀ i ∈ A, i ∈ m x ↔ i ∈ m y) → x = y) → z W = 0) :
    ∃ g, su (indFlag (weak r m f A) U) (2^r-2+1) g ∧ simplicial_boundary g = z := by
  have fr := h.frame hf (Subset.refl _) (show A.card + 0 = r from h.rank)
  let T := (A.erase f).powerset.erase ∅
  have ht : 2*T.card = 2^r-2 := by
    have he := card_erase_add_one (show (∅ : Finset J) ∈ (A.erase f).powerset by simp)
    have he' := card_erase_add_one hf
    rw [card_powerset] at he
    rw [← h.rank,← he',pow_succ]
    unfold T
    omega
  have hp : ∀ x ∈ U, label f A (m x) ∈ T := by
    intro x hx
    refine mem_erase.mpr ⟨?_,fr.cover x hx⟩
    intro hz'
    have hr := fr.root x (mem_fiber.mpr ⟨hx,hz'⟩)
    cases ho : orient f (m x) with
    | false =>
      have hm := hr.1 ho
      rw [sdiff_self] at hm
      exact hm.1 (card_eq_zero.mp (by simpa [Finset.symmDiff_def] using hm.2))
    | true =>
      have hm := hr.2 ho
      rw [sdiff_self] at hm
      exact hm.1 (card_eq_zero.mp (Nat.eq_zero_of_le_zero hm.2))
  obtain ⟨g,hg,he⟩ := RipsEnd.detection T U hp fr.inj z
    (by rw [ht]; exact su_mono_rel (fun x _ y _ hxy => (last h hf x y).mp (.inr (.inr hxy))) hz)
    hcyc (by
      intro W hw _ hproj
      apply hv W (hw.trans ht)
      intro x hx y hy he
      have ho := orient_eq.mpr (he f hf)
      exact hproj x hx y hy (label_eq_iff.mpr (fun i hi => iff_of_true ho (he i hi))) ho)
  rw [ht] at hg
  exact ⟨g,su_mono_rel (fun x _ y _ => (last h hf x y).mpr) hg,he⟩

end RipsPattern
end

open RipsPattern RipsCompare in
open scoped Classical in
theorem rips_double_link_later_split {J G : Type*} [DecidableEq J] [Fintype G] [LinearOrder G]
    {m : G → Finset J} {f d : J} {A F : Finset J} {r : ℕ} {U : Finset G} {K : Type*} [Field K]
    [Fintype J] (h : Lens m U r A) (hr : 3 ≤ r)
    (hf : f ∈ F) (hs : F ⊆ A) (hd : d ∈ A \ F)
    (z : Finset G → K) (hz : su (indFlag (near r m) U) (2^r-2) z)
    (hcyc : simplicial_boundary z = 0)
    (hfill : ∃ g, su (indFlag (weak r m f (insert d F)) U) (2^r-2+1) g ∧
      simplicial_boundary g = z) :
    ∃ g, su (indFlag (weak r m f F) U) (2^r-2+1) g ∧ simplicial_boundary g = z := by
  exact RipsPattern.Lens.next h hr hf hs hd z hz hcyc hfill
