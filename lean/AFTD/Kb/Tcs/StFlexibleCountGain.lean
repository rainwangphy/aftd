import AFTD.Prelude
import AFTD.Kb.Tcs.StFlexibleSlot
import AFTD.Kb.Tcs.StOrderedCutGain

/-!
# st_flexible_count_gain

Topic: graphs   Node: 91160e894397

Provenance: original. Related work: IN-4065, OP-3769, Conjecture 4 of arXiv:2612.21926. Reduction for st_crowded_triples in state/campaigns/revised_st_conjecture/ordered-cuts-4065.md. The fixed-end construction reuses the method in state/techniques/2026-12-29-op-4398-5.md. This quantitative condition develops the rotation criterion of st_wire_gain using donor identifications. Compare the parity setting of arXiv:2406.07942 and the circuit-nullity formulation arXiv:0903.4405.

Let G be a finite simple graph and P a simple path between distinct vertices x,y. Let α be a finite type with an injection g into vertices outside P. Use positions numbered 0 through the length of P. Fix a natural t with t+1 on P and labels c,d in α adjacent via g to the positions t,t+1 respectively. Take a finite subset S of any index type J and functions p from J to the naturals and a,b from J to α. For i in S the three-position intervals from p(i) to p(i)+2 inclusive lie on P, are disjoint from positions t and t+1, and are pairwise disjoint. The two outer positions of each such interval have contacts to g(a(i)), and its central position has a contact to g(b(i)). No distinctness of the labels is required. If the cardinality of α is at most the cardinality of S plus one, there is a strictly longer simple path in G with the same endpoints containing every vertex of P.
-/

open STJoin
open scoped Classical

theorem st_unary_good {α : Type} {N t : ℕ} (bound : t < N) (c : α) :
    ∃ (D : ℕ → ℕ → Prop) (f : ℕ → α), Good N D f ∧
      ∀ u, D u (u+1) → u = t ∧ f u = c ∧ f (u+1) = c := by
  let D : ℕ → ℕ → Prop := fun u v => (u=t ∧ v=t+1) ∨ (v=t ∧ u=t+1)
  have hit (u) : Hit D u ↔ u = t ∨ u = t+1 := by
    unfold Hit D
    constructor
    · rintro ⟨v,h⟩
      omega
    · rintro (h|h)
      · exact ⟨t+1, Or.inl ⟨h,rfl⟩⟩
      · exact ⟨t, Or.inr ⟨rfl,h⟩⟩
  refine ⟨D,fun _ => c,⟨?_,?_,?_,⟨t,t+1,.inl ⟨rfl,rfl⟩⟩,?_,?_⟩,?_⟩
  · intro u v h; unfold D at *; omega
  · intro u v h; unfold D at h; omega
  · intro u v w h k; unfold D at h k; omega
  · intro u _
    have e : {w | Hit D w ∧ c = c} = {t,t+1} := by
      ext w; simp [hit]
    rw [e]; exact Set.ncard_pair (by omega)
  · intro A az step join u
    induction u with
    | zero => exact fun _ => az
    | succ u ih =>
      intro hu
      have m := ih (by omega)
      by_cases h : D u (u+1)
      · exact join u m ⟨_,h⟩ _ ⟨u,by unfold D at *; omega⟩ rfl
      · exact (step u (by omega) h).mp m
  · intro u d
    exact ⟨by unfold D at d; omega,rfl,rfl⟩

open STJoin
open scoped Classical

namespace STFlex

def Offer {J α : Type} (S : Finset J) (p : J → ℕ) (a b : J → α)
    (t : ℕ) (c d : α) (u : ℕ) (l r : α) : Prop :=
    (u = t ∧ l = c ∧ r = d) ∨
    ∃ i ∈ S, (u = p i ∧ l = a i ∧ r = b i) ∨ (u = p i+1 ∧ l = b i ∧ r = a i)

end STFlex

open STFlex

theorem st_restore_offers {J α : Type} {N t : ℕ} {S : Finset J} {p : J → ℕ}
    {a b : J → α} {c d : α} (q : α → α) {D : ℕ → ℕ → Prop} {f : ℕ → α}
    (ok : Good N D f)
    (legal : ∀ u, D u (u+1) →
      Offer S p (q ∘ a) (q ∘ b) t (q c) (q d) u (f u) (f (u+1))) :
    ∃ g : ℕ → α, (∀ u, Hit D u → f u = q (g u)) ∧
      ∀ u, D u (u+1) → Offer S p a b t c d u (g u) (g (u+1)) := by
  have pair (u) : ∃ l r, D u (u+1) →
      f u = q l ∧ f (u+1) = q r ∧ Offer S p a b t c d u l r := by
    by_cases e : D u (u+1)
    · rcases legal _ e with h|⟨i,hi,h|h⟩
      · exact ⟨c,d,fun _ => ⟨h.2.1,h.2.2,Or.inl ⟨h.1,rfl,rfl⟩⟩⟩
      · exact ⟨a i,b i,fun _ => ⟨h.2.1,h.2.2,.inr ⟨i,hi,.inl ⟨h.1,rfl,rfl⟩⟩⟩⟩
      · exact ⟨b i,a i,fun _ => ⟨h.2.1,h.2.2,.inr ⟨i,hi,.inr ⟨h.1,rfl,rfl⟩⟩⟩⟩
    · exact ⟨f u,f (u+1),fun t => (e t).elim⟩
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

open STFlex STJoin
open scoped Classical

theorem st_many_flexible {J α : Type} {N t : ℕ} {p : J → ℕ} (tb : t < N) (m : ℕ) :
    ∀ (S : Finset J) (T : Finset α) (a b : J → α) (c d : α), S.card ≤ m →
      T.card ≤ S.card+1 → c ∈ T → d ∈ T →
      (∀ i ∈ S, a i ∈ T ∧ b i ∈ T ∧ p i+2 ≤ N ∧ (t+1 < p i ∨ p i+2 < t)) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → p i+3 ≤ p j ∨ p j+3 ≤ p i) →
      ∃ (D : ℕ → ℕ → Prop) (f : ℕ → α), Good N D f ∧
        ∀ u, D u (u+1) → Offer S p a b t c d u (f u) (f (u+1)) := by
  induction m with
  | zero =>
    intro S T a b c d size cnt hc hd _ _
    have e := Finset.card_le_one.mp (show T.card ≤ 1 by omega) c hc d hd
    subst d
    obtain ⟨D,f,ok,h⟩ := st_unary_good tb c
    exact ⟨D,f,ok,fun u z => Or.inl (h u z)⟩
  | succ m ih =>
    intro S T a b c d size cnt hc hd spec sep
    by_cases small : S.card ≤ m
    · exact ih S T a b c d small cnt hc hd spec sep
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    obtain ⟨ha,hb,bound,away⟩ := spec i hi
    by_cases ab : a i = b i
    · obtain ⟨D,f,ok,h⟩ := st_unary_good (by omega : p i < N) (a i)
      refine ⟨D,f,ok,?_⟩
      intro u z
      obtain ⟨e,l,r⟩ := h u z
      exact .inr ⟨i,hi,.inl ⟨e,l,r.trans ab⟩⟩
    let q : α → α := fun z => if z = a i then b i else z
    have mem {v} (hv : v ∈ T) : q v ∈ T.erase (a i) := by
      apply Finset.mem_erase.mpr
      unfold q
      split
      · exact ⟨Ne.symm ab,hb⟩
      · exact ⟨by assumption,hv⟩
    have c1 := Finset.card_erase_of_mem hi
    have c2 := Finset.card_erase_of_mem ha
    have rest {r} (h : r ∈ S.erase i) := (Finset.mem_erase.mp h).2
    obtain ⟨D,f,ok,legal⟩ := ih (S.erase i) (T.erase (a i)) (q ∘ a) (q ∘ b) (q c) (q d)
      (by omega) (by omega) (mem hc) (mem hd)
      (fun j hj => ⟨mem (spec j (rest hj)).1, mem (spec j (rest hj)).2.1,(spec j (rest hj)).2.2⟩)
      (fun j hj k hk => sep j (rest hj) k (rest hk))
    obtain ⟨g,fg,old⟩ := st_restore_offers (a := a) (b := b) (c := c) (d := d) q ok legal
    have free (u) (hu : Hit D u) : u < p i ∨ p i+2 < u := by
      obtain ⟨v,hv,e⟩ := STFlex.incident ok hu
      rcases old _ hv with ⟨e',_,_⟩|⟨j,hj,h⟩
      · omega
      have := sep j (rest hj) i hi (Finset.mem_erase.mp hj).1
      rcases h with ⟨e',_,_⟩|⟨e',_,_⟩ <;> omega
    have eqv (u v) (hu : Hit D u) (hv : Hit D v) : f u = f v ↔ g u = g v ∨
        (g u = a i ∧ g v = b i) ∨ (g u = b i ∧ g v = a i) := by
      rw [fg u hu,fg v hv]
      unfold q
      split_ifs <;> grind
    obtain ⟨E,h,good,slots⟩ := st_flexible_slot ok bound free ab eqv
    refine ⟨E,h,good,?_⟩
    intro u z
    rcases slots _ z with ⟨h',l,r⟩|new
    · rw [l,r]
      rcases old u h' with hold|⟨j,hj,pos⟩
      · exact .inl hold
      · exact .inr ⟨j,rest hj,pos⟩
    · exact .inr ⟨i,hi,new⟩

open SimpleGraph SimpleGraph.Walk STJoin STFlex

theorem st_flexible_count_gain {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}
    (xy : x ≠ y) (P : G.Walk x y) (hp : P.IsPath)
    {J α : Type} [Fintype α] (S : Finset J) (p : J → ℕ)
    (g : α → V) (inj : Function.Injective g) (fresh : ∀ i, g i ∉ P.support)
    (cnt : Fintype.card α ≤ S.card + 1)
    (a b : J → α) (t : ℕ) (c d : α)
    (tb : t < P.length) (ltc : G.Adj (P.getVert t) (g c))
    (rtd : G.Adj (P.getVert (t+1)) (g d))
    (bounds : ∀ i ∈ S, p i+2 ≤ P.length ∧ (t+1 < p i ∨ p i+2 < t))
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → p i+3 ≤ p j ∨ p j+3 ≤ p i)
    (adj : ∀ i ∈ S, G.Adj (P.getVert (p i)) (g (a i)) ∧
      G.Adj (P.getVert (p i+1)) (g (b i)) ∧ G.Adj (P.getVert (p i+2)) (g (a i))) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ P.length < Q.length ∧ ∀ u ∈ P.support, u ∈ Q.support := by
  obtain ⟨D,f,ok,slots⟩ := st_many_flexible (p := p) tb S.card S Finset.univ a b c d le_rfl
    (by simpa using cnt) (Finset.mem_univ _) (Finset.mem_univ _)
    (fun i hi => ⟨Finset.mem_univ _,Finset.mem_univ _,bounds i hi⟩) sep
  apply st_ordered_cut_gain xy P hp D f g inj ok
  intro u hu
  refine ⟨fresh _,?_⟩
  obtain ⟨v,hv,e⟩ := STFlex.incident ok hu
  have pair : G.Adj (P.getVert v) (g (f v)) ∧ G.Adj (P.getVert (v+1)) (g (f (v+1))) := by
    rcases slots v hv with ⟨w,l,r⟩|⟨i,hi,⟨w,l,r⟩|⟨w,l,r⟩⟩
    · rw [l,r,w]; exact ⟨ltc,rtd⟩
    · rw [l,r,w]; exact ⟨(adj _ hi).1,(adj _ hi).2.1⟩
    · rw [l,r,w]; exact (adj _ hi).2
  rcases e with rfl|rfl
  · exact pair.1
  · exact pair.2
