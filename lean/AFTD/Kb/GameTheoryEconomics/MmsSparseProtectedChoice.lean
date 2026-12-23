import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsThreeOccurrences

/-!
# mms_sparse_protected_choice

Topic: fair_division   Node: 7c9f8fe5ccc4

Provenance: helper lemma. OP-4106, subadditive_half_mms campaign, session 3. Extension of the cyclic offer argument in subadditive_half_mms_three_occurrences to selected classes and a protected successor. Compare arXiv:2612.31277 §4 and arXiv:2506.20317 Theorem 11.

Let α be a finite type of goods, n a natural number, C(i,j) a finite set of goods and U(i,j) a winning predicate on sets, for i,j in Fin n. For each i the classes are pairwise disjoint. Each i has a set of active labels, with monotone self-dual rules on the active classes, and every good belongs to at most three active classes. Let p be an injection Fin n → Fin n with p(p(i)) ≠ i for every i. Assume that for every function f from tuples Fin n → Fin n to Fin n there exist tuples x,y with each coordinate active and an agent i such that f(x)=f(y)=i, x(i)=y(i), and x(j) ≠ y(j) for every j outside {i,p(i)}. Then there exist an active tuple and pairwise disjoint sets of goods winning for its selected labels.
-/

namespace MmsProtect
open Finset

variable {n : ℕ}
abbrev L (n : ℕ) := Fin n × Fin n
abbrev T (n : ℕ) := Fin n → Fin n

lemma opposite (a b c d : Fin 3) (ab : b = a+1) (cd : d = c+2) :
    a = c ∨ b = d ∨ (a = d ∧ b = c) := by
  subst b; subst d
  revert a c
  decide

lemma choose_direction (p : Fin n → Fin n) (hp : Function.Injective p)
    (cycle : ∀ i, p (p i) ≠ i)
    (G : Finset (L n)) (sep : ∀ l ∈ G, ∀ k ∈ G, l.1 = k.1 → l = k)
    (c : L n → Fin 3) (inj : Set.InjOn c G) :
    ∃ δ : Fin 3, (δ = 1 ∨ δ = 2) ∧
      ∀ l ∈ G, ∀ k ∈ G, k.1 = p l.1 → c k ≠ c l + δ := by
  by_cases h : ∀ l ∈ G, ∀ k ∈ G, k.1 = p l.1 → c k ≠ c l + 1
  · exact ⟨1,Or.inl rfl,h⟩
  push Not at h
  obtain ⟨l,hl,k,hk,e,eq⟩ := h
  refine ⟨2,Or.inr rfl,?_⟩
  intro u hu v hv f ef
  have bad : l ≠ u := by
    rintro rfl
    have vk := sep _ hv _ hk (f.trans e.symm)
    subst v
    have ne : ∀ a : Fin 3, a + 1 ≠ a + 2 := by decide
    exact ne _ (eq.symm.trans ef)
  rcases opposite _ _ _ _ eq ef with a|b|⟨a,b⟩
  · exact bad (inj hl hu a)
  · have kv := inj hk hv b
    exact bad (sep _ hl _ hu (hp (e.symm.trans ((congrArg Prod.fst kv).trans f))))
  have eq1 : l = v := inj hl hv a
  have eq2 : k = u := inj hk hu b
  subst v; subst u
  exact cycle l.1 (by rw [← e,← f])

lemma turn (a b δ : Fin 3) (ne : a ≠ b) (ok : δ = 1 ∨ δ = 2) :
    a = b+δ ∨ b = a+δ := by
  revert a b δ
  decide

lemma offer (p : Fin n → Fin n) (hp : Function.Injective p)
    (cycle : ∀ i, p (p i) ≠ i) (G : Finset (L n)) (small : G.card ≤ 3)
    (sep : ∀ l ∈ G, ∀ k ∈ G, l.1 = k.1 → l = k) :
    ∃ f : T n → Fin n → Prop,
      (∀ x i j, f x i → f x j → i = j) ∧
      ∀ (x y : T n) i, x i = y i → (∀ j, j ≠ i → j ≠ p i → x j ≠ y j) →
        (i,x i) ∈ G → f x i ∨ f y i := by
  classical
  have card : Fintype.card G ≤ 3 := by simpa using small
  let c (l : L n) := if hl : l ∈ G then
    Fin.castLE card (Fintype.equivFin G ⟨l,hl⟩) else 0
  have inj : Set.InjOn c G := by
    intro a ha b hb e
    simp only [c,dif_pos (show a ∈ G from ha), dif_pos (show b ∈ G from hb)] at e
    exact congrArg Subtype.val ((Fintype.equivFin G).injective (Fin.castLE_injective card e))
  obtain ⟨δ,hδ,no⟩ := choose_direction p hp cycle G sep c inj
  let f (x : T n) (i : Fin n) := (i,x i) ∈ G ∧
    ∀ j, (j,x j) ∈ G → c (j,x j) ≠ c (i,x i) + δ
  refine ⟨f,?_,?_⟩
  · intro x i j hi hj
    by_contra ne
    have diff : c (i,x i) ≠ c (j,x j) :=
      fun e => ne (congrArg Prod.fst (inj hi.1 hj.1 e))
    exact (turn _ _ δ diff hδ).elim (hj.2 _ hi.1) (hi.2 _ hj.1)
  intro x y i e apart hit
  have missing (x : T n) (m : (i,x i) ∈ G) (nf : ¬ f x i) :
      ∃ j, (j,x j) ∈ G ∧ c (j,x j) = c (i,x i) + δ := by
    by_contra! bad
    exact nf ⟨m,bad⟩
  by_contra! h
  obtain ⟨j,hj,ej⟩ := missing x hit h.1
  obtain ⟨k,hk,ek⟩ := missing y (by rwa [← e]) h.2
  have nj : j ≠ i := by
    rintro rfl
    have ne : ∀ a d : Fin 3, d = 1 ∨ d = 2 → a ≠ a+d := by decide
    exact ne _ _ hδ ej
  have np : j ≠ p i := fun f => no _ hit _ hj f ej
  rw [e] at ej
  have eq := inj hj hk (ej.trans ek.symm)
  have jk : j = k := congrArg Prod.fst eq
  subst k
  exact apart j nj np (congrArg Prod.snd eq)

end MmsProtect

theorem mms_sparse_protected_choice {α : Type} [Fintype α] [DecidableEq α]
    (n : ℕ) (C : Fin n × Fin n → Finset α) (U : Fin n × Fin n → Finset α → Prop)
    (active : Fin n → Finset (Fin n))
    (sep : ∀ i, Pairwise (fun j k => Disjoint (C (i,j)) (C (i,k))))
    (dual : ∀ l : Fin n × Fin n, l.2 ∈ active l.1 → mms_self_dual (C l) (U l))
    (small : ∀ z, (Finset.univ.filter fun l : Fin n × Fin n => l.2 ∈ active l.1 ∧ z ∈ C l).card ≤ 3)
    (p : Fin n → Fin n) (inj : Function.Injective p) (cyc : ∀ i, p (p i) ≠ i)
    (hit : ∀ f : (Fin n → Fin n) → Fin n,
      ∃ x y : Fin n → Fin n, (∀ j, x j ∈ active j) ∧ (∀ j, y j ∈ active j) ∧
        ∃ i, f x = i ∧ f y = i ∧ x i = y i ∧
          ∀ j, j ≠ i → j ≠ p i → x j ≠ y j) :
    ∃ x : Fin n → Fin n, (∀ i, x i ∈ active i) ∧ ∃ X : Fin n → Finset α,
      Pairwise (fun i j => Disjoint (X i) (X j)) ∧ ∀ i, U (i,x i) (X i) := by
  classical
  let G (z : α) := Finset.univ.filter fun l : Fin n × Fin n => l.2 ∈ active l.1 ∧ z ∈ C l
  have per (z : α) (l) (hl : l ∈ G z) (k) (hk : k ∈ G z) (eq : l.1 = k.1) : l = k := by
    refine Prod.ext eq ?_
    by_contra ne
    have a := (Finset.mem_filter.mp hl).2.2
    have b := (Finset.mem_filter.mp hk).2.2
    exact Finset.disjoint_left.mp (sep l.1 ne) a (by rw [eq]; exact b)
  choose give uniq covers using fun z => MmsProtect.offer p inj cyc (G z) (small z) (per z)
  let X (x : Fin n → Fin n) (i) := Finset.univ.filter fun z => give z x i
  have dis (x) : Pairwise fun i j => Disjoint (X x i) (X x j) := by
    intro i j ne
    exact Finset.disjoint_left.mpr fun {z} a b =>
      ne (uniq z _ _ _ (Finset.mem_filter.mp a).2 (Finset.mem_filter.mp b).2)
  by_contra no
  have need (x : Fin n → Fin n) : ∃ i, (∀ j, x j ∈ active j) → ¬ U (i,x i) (X x i) := by
    by_cases e : ∀ j, x j ∈ active j
    · by_contra! h
      exact no ⟨x,e,X x,dis x,fun i => (h i).2⟩
    have : Nonempty (Fin n) := by
      by_contra v
      exact e (fun j => (v ⟨j⟩).elim)
    exact ⟨Classical.choice this,fun a => (e a).elim⟩
  choose f hf using need
  obtain ⟨x,y,hx,hy,i,ex,ey,e,diff⟩ := hit f
  have lost := hf x hx
  have lost' := hf y hy
  rw [ex] at lost
  rw [ey,← e] at lost'
  have h := dual (i,x i) (hx i)
  have w : U (i,x i) (C (i,x i) \ X x i) := Classical.byContradiction fun a => lost ((h.2 _).mpr a)
  apply lost'
  apply h.1 _ _ _ w
  intro z hz
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hz
  have one := covers z x y i e diff (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx i,a⟩)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,one.resolve_left
    (fun hn => b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))⟩
