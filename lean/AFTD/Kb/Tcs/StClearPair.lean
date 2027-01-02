import AFTD.Prelude
import AFTD.Kb.Tcs.StDonorSplice
import AFTD.Kb.Tcs.StRepeatedCutGood
import AFTD.Kb.Tcs.StOrderedCutGain

/-!
# st_clear_pair

Topic: graphs   Node: 80589273ed4a

Provenance: helper lemma. IN-4065, OP-3769, Conjecture 4 of arXiv:2612.21926. Reduction for st_crowded_triples in state/campaigns/revised_st_conjecture/ordered-cuts-4065.md. The fixed-end construction reuses the method in state/techniques/2026-12-29-op-4398-5.md.

Take an active row i with earlier occurrence j and later occurrence k whose inward donors b(i,j) and a(i,k) differ. If a subset U of other active rows has no occurrence between the two, a successful selection on U after merging those donors lifts to a successful selection on the whole family. All slots are internal and spaced at least three steps apart.
-/

open STJoin
open scoped Classical

namespace STSplice

variable {I A : Type}

def Legal (S : Finset I) (p : I → Fin 3 → ℕ) (a b : I → Fin 3 → A)
    (u : ℕ) (l r : I ⊕ A) : Prop :=
  ∃ i ∈ S, ∃ j,
    (u+1 = p i j ∧ l = Sum.inr (a i j) ∧ r = Sum.inl i) ∨
    (u = p i j ∧ l = Sum.inl i ∧ r = Sum.inr (b i j))

def Wins (N : ℕ) (S : Finset I) (p : I → Fin 3 → ℕ) (a b : I → Fin 3 → A) : Prop :=
  ∃ (D : ℕ → ℕ → Prop) (f : ℕ → I ⊕ A), Good N D f ∧
    ∀ u, D u (u+1) → Legal S p a b u (f u) (f (u+1))

def Spacing (N : ℕ) (p : I → Fin 3 → ℕ) : Prop :=
  (∀ i j, 0 < p i j ∧ p i j < N) ∧
  (∀ i j k l, (i ≠ k ∨ j ≠ l) → p i j + 3 ≤ p k l ∨ p k l + 3 ≤ p i j)

def Covers (S : Finset I) (T : Finset A) (a b : I → Fin 3 → A) : Prop :=
  ∀ i ∈ S, ∀ j, a i j ∈ T ∧ b i j ∈ T

def Interrupted (S : Finset I) (p : I → Fin 3 → ℕ) (a b : I → Fin 3 → A) : Prop :=
  ∀ i ∈ S, ∀ j k, p i j < p i k → b i j ≠ a i k →
    ∀ U : Finset I, U.Nonempty → U ⊆ S → i ∉ U →
    ∀ W : Finset A, Covers U W a b → W.card ≤ U.card + 1 → b i j ∈ W → a i k ∈ W →
    ∃ r ∈ U, ∃ s, p i j < p r s ∧ p r s < p i k

def Hard : Prop :=
  ∀ {I A : Type} (N : ℕ) (S : Finset I) (T : Finset A) (p : I → Fin 3 → ℕ)
    (a b : I → Fin 3 → A),
    S.Nonempty → T.card = S.card → Covers S T a b → Spacing N p →
    (∀ i ∈ S, Function.Injective (a i) ∧ Function.Injective (b i)) →
    (∀ U : Finset I, U.Nonempty → U ⊂ S →
      ∀ W : Finset A, Covers U W a b → U.card < W.card) →
    (∀ i ∈ S, ∀ j k, p i j < p i k → a i j = b i j → a i k ≠ b i k) →
    Interrupted S p a b → Wins N S p a b

end STSplice

open STSplice

theorem st_restore_cuts {I A : Type} {N : ℕ} {S : Finset I} {p : I → Fin 3 → ℕ}
    {a b : I → Fin 3 → A} (q : A → A) {D : ℕ → ℕ → Prop} {f : ℕ → I ⊕ A}
    (ok : Good N D f)
    (legal : ∀ u, D u (u+1) →
      Legal S p (fun i j => q (a i j)) (fun i j => q (b i j)) u (f u) (f (u+1))) :
    ∃ g : ℕ → I ⊕ A, (∀ u, Hit D u → f u = Sum.map id q (g u)) ∧
      ∀ u, D u (u+1) → Legal S p a b u (g u) (g (u+1)) := by
  have pair (u) : ∃ l r, D u (u+1) →
      f u = Sum.map id q l ∧ f (u+1) = Sum.map id q r ∧ Legal S p a b u l r := by
    by_cases d : D u (u+1)
    · obtain ⟨i,hi,j,h|h⟩ := legal _ d
      · exact ⟨Sum.inr (a i j),Sum.inl i,fun _ => ⟨h.2.1,h.2.2,i,hi,j,
          Or.inl ⟨h.1,rfl,rfl⟩⟩⟩
      · exact ⟨Sum.inl i,Sum.inr (b i j),fun _ => ⟨h.2.1,h.2.2,i,hi,j,
          Or.inr ⟨h.1,rfl,rfl⟩⟩⟩
    · exact ⟨f u,f (u+1),fun t => (d t).elim⟩
  choose l r spec using pair
  let g (u : ℕ) := if D u (u+1) then l u else r (u-1)
  have ends (u) (d : D u (u+1)) : g u = l u ∧ g (u+1) = r u := by
    have no : ¬D (u+1) (u+1+1) := fun t => by have := ok.single (ok.sym d) t; omega
    simp [g,d,no]
  refine ⟨g,?_,?_⟩
  · rintro u ⟨v,d⟩
    rcases (ok.edge d).2.2 with e|e
    · subst v
      rw [(ends u d).1]
      exact (spec u d).1
    · subst u
      rw [(ends v (ok.sym d)).2]
      exact (spec v (ok.sym d)).2.1
  · intro u d
    rw [(ends u d).1,(ends u d).2]
    exact (spec u d).2.2

open STJoin STSplice
open scoped Classical

theorem st_slots_injective {I A : Type} {N : ℕ} {S : Finset I} {p : I → Fin 3 → ℕ}
    {a b : I → Fin 3 → A} (sp : Spacing N p) (bad : ¬ Wins N S p a b) :
    ∀ i ∈ S, Function.Injective (a i) ∧ Function.Injective (b i) := by
  have forbid (x y : ℕ) (l r : I ⊕ A) (ne : l ≠ r)
      (sep : x+1 < y ∨ y+1 < x) (xb : x < N) (yb : y < N)
      (hx : Legal S p a b x l r) (hy : Legal S p a b y l r) : False := by
    have ordered (u v : ℕ) (gap : u+1 < v) (bound : v < N)
        (hu : Legal S p a b u l r) (hv : Legal S p a b v l r) : False := by
      obtain ⟨D,f,good,cuts⟩ := st_repeated_cut_good gap bound l r ne
      apply bad
      refine ⟨D,f,good,?_⟩
      intro w hw
      obtain ⟨pos,hl,hr⟩ := cuts w hw
      rw [hl,hr]
      rcases pos with e|e
      · rw [e]
        exact hu
      · rw [e]
        exact hv
    rcases sep with h|h
    · exact ordered x y h yb hx hy
    · exact ordered y x h xb hy hx
  intro i hi
  constructor
  · intro j k eq
    by_contra jk
    have hj := sp.1 i j
    have hk := sp.1 i k
    have sep := sp.2 i j i k (Or.inr jk)
    refine forbid (p i j - 1) (p i k - 1) (Sum.inr (a i j)) (Sum.inl i)
      (by simp) (by omega) (by omega) (by omega) ?_ ?_
    · exact ⟨i,hi,j,Or.inl ⟨by omega,rfl,rfl⟩⟩
    · exact ⟨i,hi,k,Or.inl ⟨by omega,by rw [eq],rfl⟩⟩
  · intro j k eq
    by_contra jk
    have sep := sp.2 i j i k (Or.inr jk)
    refine forbid (p i j) (p i k) (Sum.inl i) (Sum.inr (b i j))
      (by simp) (by omega) (sp.1 i j).2 (sp.1 i k).2 ?_ ?_
    · exact ⟨i,hi,j,Or.inr ⟨rfl,rfl,rfl⟩⟩
    · exact ⟨i,hi,k,Or.inr ⟨rfl,rfl,by rw [eq]⟩⟩

open STJoin STSplice
open scoped Classical

namespace STSplice

noncomputable def merge {A : Type} (a b z : A) : A := if z = a then b else z

lemma merge_eq {I A : Type} (a b : A) (z w : I ⊕ A) :
    Sum.map id (merge a b) z = Sum.map id (merge a b) w ↔
      z = w ∨ (z = Sum.inr a ∧ w = Sum.inr b) ∨
        (z = Sum.inr b ∧ w = Sum.inr a) := by
  cases z <;> cases w <;> simp [merge]
  split_ifs <;> grind

end STSplice

theorem st_clear_pair {I A : Type} {N : ℕ} {S : Finset I} {p : I → Fin 3 → ℕ}
    {a b : I → Fin 3 → A} {i : I} {j k : Fin 3}
    (sp : Spacing N p) (hi : i ∈ S) (before : p i j < p i k) (dif : b i j ≠ a i k)
    {U : Finset I} (sub : U ⊆ S) (out : i ∉ U)
    (clear : ¬∃ r ∈ U, ∃ s, p i j < p r s ∧ p r s < p i k)
    (smaller : Wins N U p (fun r s => merge (b i j) (a i k) (a r s))
      (fun r s => merge (b i j) (a i k) (b r s))) :
    Wins N S p a b := by
  let x := p i j
  let y := p i k - 1
  have sep := sp.2 i j i k (Or.inr (by rintro rfl; omega))
  have bound : y < N := by have := (sp.1 i k).2; unfold y; omega
  have gap : x + 1 < y := by unfold x y; omega
  obtain ⟨D,f,ok,legal⟩ := smaller
  let q := merge (b i j) (a i k)
  obtain ⟨g,fg,old⟩ := st_restore_cuts (S := U) (p := p) (a := a) (b := b) q ok legal
  have loc (u) (d : D u (u+1)) :
      (u+1 < x ∨ y+1 < u) ∧ g u ≠ Sum.inl i ∧ g (u+1) ≠ Sum.inl i := by
    obtain ⟨r,hr,s,h⟩ := old _ d
    have ne : r ≠ i := fun e => out (e ▸ hr)
    have notin : ¬ (p i j < p r s ∧ p r s < p i k) :=
      fun v => clear ⟨r,hr,s,v⟩
    have lo := sp.2 r s i j (Or.inl ne)
    have hi' := sp.2 r s i k (Or.inl ne)
    unfold x y
    rcases h with ⟨e,l,r'⟩|⟨e,l,r'⟩ <;> refine ⟨by omega,?_⟩ <;> simp [l,r',ne]
  have info (u) (hit : Hit D u) :
      (u < x ∨ y+1 < u) ∧ g u ≠ Sum.inl i := by
    obtain ⟨v,d⟩ := hit
    rcases (ok.edge d).2.2 with h|h
    · subst v
      have := loc _ d
      exact ⟨by omega,this.2.1⟩
    · subst u
      have := loc _ (ok.sym d)
      exact ⟨by omega,this.2.2⟩
  have equ (u v) (hu : Hit D u) (hv : Hit D v) : f u = f v ↔ g u = g v ∨
      (g u = Sum.inr (b i j) ∧ g v = Sum.inr (a i k)) ∨
      (g u = Sum.inr (a i k) ∧ g v = Sum.inr (b i j)) := by
    rw [fg u hu,fg v hv]
    exact merge_eq _ _ _ _
  obtain ⟨E,h,good,avail⟩ := st_donor_splice (c := Sum.inl i) ok gap bound (fun z hz => (info z hz).1)
    (show (Sum.inr (b i j) : I ⊕ A) ≠ Sum.inr (a i k) from fun e => dif (Sum.inr.inj e))
    (by simp) (by simp) (fun z hz => (info z hz).2) equ
  refine ⟨E,h,good,?_⟩
  intro u d
  rcases avail u d with ⟨d',l,r⟩|⟨e,l,r⟩|⟨e,l,r⟩
  · obtain ⟨t,ht,w,c⟩ := old _ d'
    rw [l,r]
    exact ⟨t,sub ht,w,c⟩
  · exact ⟨i,hi,j,Or.inr ⟨e,l,r⟩⟩
  · exact ⟨i,hi,k,Or.inl ⟨by unfold y at e; omega,l,r⟩⟩
