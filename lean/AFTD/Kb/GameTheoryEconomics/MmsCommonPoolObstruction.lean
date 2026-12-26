import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsIntersectingExtension
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_common_pool_obstruction

Topic: fair_division   Node: b60041c1f85b

Provenance: original. Related work: OP-4106, IN-2838, session 1 of subadditive_half_mms_five. Compare arXiv:2502.05141 Lemma 3 and arXiv:2612.31277 §4. Refutation of the fixed-pool step of a five-agent proof strategy. See experiment 80459 and state/campaigns/subadditive_half_mms_five/grid.md. The extra copy index lets all labels win simultaneously in the example.

Fix the finite ground set Point = ((Fin 5 → Fin 5) × Fin 5) and index all rows and labels by Fin 5. There exist a family C of finite subsets of Point indexed by row and label, and predicates W on finite subsets indexed by row and label, satisfying all of the following. For each row i the five C i a are pairwise disjoint, and each point belongs to some C i a. For every row i and label x the predicate W i x is monotone self-dual on C i x. There exists a family R of finite subsets of Point, one per row, with W i x (R i) for every i,x and with the five R i pairwise disjoint. For every five pairwise distinct indices i,a,b,c,d and every finite pool G with W i x G for some x, the following is impossible. For every u equal to a or b and every v equal to c or d, there are labels x,y and a finite set S with W u x S, S disjoint from G and S disjoint from C v y. All of C,W,R are existentially quantified, with no specific choice required.
-/

namespace MmsSeedGrid
open Finset
abbrev I := Fin 5
abbrev Point := (I → I) × I

def tile (i x : I) : Finset Point := univ.filter fun p => p.1 i = x

@[simp] theorem mem {i x : I} {p : Point} : p ∈ tile i x ↔ p.1 i = x := by
  simp [tile]
attribute [irreducible] tile

def Full (i x j : I) (S : Finset Point) :=
  ∃ y, ∀ p : Point, p.1 i = x → p.1 j = y → p ∈ S

def Double (i x j k : I) (S : Finset Point) :=
  ∃ y z, ∀ p : Point, p.1 i = x → p.1 j = y → p.1 k = z → p ∈ S

def Frame (i x : I) (S : Finset Point) :=
  ∃ a b c d : I, i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d ∧
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    Double i x a c S ∧ Double i x a d S ∧ Double i x b c S ∧ Double i x b d S

def Seed (i x : I) (S : Finset Point) :=
  (∀ p : Point, p.1 i = x → p.2 = i → p ∈ S) ∨
  (∃ j : I, i ≠ j ∧ Full i x j S ∧
    ∀ y : I, ∃ p : Point, p.1 i = x ∧ p.1 j = y ∧ p ∈ S) ∨ Frame i x S
variable {i x j k l m : I} {S T : Finset Point}

theorem hit (w : Double i x j k S) (v : Double i x l m T)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (im : i ≠ m)
    (jl : j ≠ l) (jm : j ≠ m) (kl : k ≠ l) (km : k ≠ m)
    (jk : j ≠ k) (lm : l ≠ m) : ¬ Disjoint S T := by
  obtain ⟨a,b,s⟩ := w
  obtain ⟨c,d,r⟩ := v
  let p : Point := (fun z => if z = i then x else if z = j then a else
    if z = k then b else if z = l then c else d, i)
  have pi : p.1 i = x := by simp [p]
  have pj : p.1 j = a := by simp [p,ij.symm]
  have pk : p.1 k = b := by simp [p,ik.symm,jk.symm]
  have pl : p.1 l = c := by simp [p,il.symm,jl.symm,kl.symm]
  have pm : p.1 m = d := by simp [p,im.symm,jm.symm,km.symm,lm.symm]
  exact not_disjoint_iff.mpr ⟨p,s p pi pj pk,r p pi pl pm⟩

theorem Frame.pick (w : Frame i x S) (j : I) :
    ∃ a b, i ≠ a ∧ i ≠ b ∧ a ≠ b ∧ j ≠ a ∧ j ≠ b ∧ Double i x a b S := by
  obtain ⟨a,b,c,d,ia,ib,ic,id,ab,ac,ad,bc,bd,cd,s,t,u,v⟩ := w
  by_cases e : j = a
  · exact ⟨b,c,ib,ic,bc,by grind,by grind,u⟩
  by_cases f : j = c
  · exact ⟨a,d,ia,id,ad,e,by grind,t⟩
  exact ⟨a,c,ia,ic,ac,e,f,s⟩

theorem Frame.meet (w : Frame i x S) (v : Frame i x T) : ¬ Disjoint S T := by
  obtain ⟨a,b,c,d,ia,ib,ic,id,ab,ac,ad,bc,bd,cd,s,t,u,r⟩ := w
  obtain ⟨e,f,g,h,ie,if',ig,ih,ef,eg,eh,fg,fh,gh,w1,w2,w3,w4⟩ := v
  intro bad
  have conflict {l m} (il : i ≠ l) (im : i ≠ m) (lm : l ≠ m) (z : Double i x l m T) :
      (a = l ∨ a = m) ∨ (c = l ∨ c = m) ∧ (d = l ∨ d = m) := by
    by_cases q : a = l ∨ a = m
    · exact Or.inl q
    obtain ⟨al,am⟩ := not_or.mp q
    right
    constructor
    · by_contra! v
      exact hit s z ia ic il im al am v.1 v.2 ac lm bad
    · by_contra! v
      exact hit t z ia id il im al am v.1 v.2 ad lm bad
  have h1 := conflict ie ig eg w1
  have h2 := conflict ie ih eh w2
  have h3 := conflict if' ig fg w3
  have h4 := conflict if' ih fh w4
  grind

theorem line (w : Full i x j S) (v : Frame i x T) (ij : i ≠ j) : ¬ Disjoint S T := by
  obtain ⟨a,f⟩ := w
  obtain ⟨k,l,ik,il,kl,jk,jl,b,c,t⟩ := v.pick j
  let p : Point := (fun z => if z = i then x else if z = j then a else if z = k then b else c,i)
  exact not_disjoint_iff.mpr ⟨p,f p (by simp [p]) (by simp [p,ij.symm]),
    t p (by simp [p]) (by simp [p,ik.symm,jk.symm]) (by simp [p,il.symm,jl.symm,kl.symm])⟩

theorem privateHit (h : ∀ p : Point, p.1 i = x → p.2 = i → p ∈ S) (w : Seed i x T) :
    ¬ Disjoint S T := by
  rcases w with v | ⟨j,ij,⟨a,f⟩,_⟩ | v
  · exact not_disjoint_iff.mpr ⟨(fun _ => x,i),h _ rfl rfl,v _ rfl rfl⟩
  · let p : Point := (fun z => if z = i then x else a,i)
    exact not_disjoint_iff.mpr ⟨p,h p (by simp [p]) rfl,f p (by simp [p]) (by simp [p,ij.symm])⟩
  · obtain ⟨k,l,ik,il,kl,_,_,b,c,t⟩ := v.pick i
    let p : Point := (fun z => if z = i then x else if z = k then b else c,i)
    exact not_disjoint_iff.mpr ⟨p,h p (by simp [p]) rfl,
      t p (by simp [p]) (by simp [p,ik.symm]) (by simp [p,il.symm,kl.symm])⟩

theorem meet (s : Seed i x S) (t : Seed i x T) : ¬ Disjoint S T := by
  by_cases u : ∀ p : Point, p.1 i = x → p.2 = i → p ∈ S
  · exact privateHit u t
  by_cases v : ∀ p : Point, p.1 i = x → p.2 = i → p ∈ T
  · exact fun d => privateHit v s d.symm
  rcases s.resolve_left u with ⟨j,ij,h,m⟩ | h <;>
    rcases t.resolve_left v with ⟨k,ik,r,n⟩ | r
  · obtain ⟨a,f⟩ := h
    by_cases q : j = k
    · subst k
      obtain ⟨p,px,pa,pt⟩ := n a
      exact not_disjoint_iff.mpr ⟨p,f p px pa,pt⟩
    obtain ⟨b,g⟩ := r
    let p : Point := (fun z => if z = i then x else if z = j then a else b,i)
    exact not_disjoint_iff.mpr ⟨p,f p (by simp [p]) (by simp [p,ij.symm]),
      g p (by simp [p]) (by simp [p,ik.symm,Ne.symm q])⟩
  · exact line h r ij
  · exact fun d => line r h ik d.symm
  · exact h.meet r

theorem extend (i x : I) :
    ∃ W, mms_self_dual (tile i x) W ∧ ∀ S, S ⊆ tile i x → Seed i x S → W S := by
  have ne : (tile i x).Nonempty := ⟨(fun _ => x,i),mem.mpr rfl⟩
  obtain ⟨W,d,e⟩ := mms_intersecting_extension ne
    (fun S => S ⊆ tile i x ∧ Seed i x S) (fun _ s => s.1) (fun _ _ s t => meet s.2 t.2)
  exact ⟨W,d,fun S sub w => e S ⟨sub,w⟩⟩

theorem pay {W : Finset Point → Prop}
    (d : mms_self_dual (tile i x) W) (e : ∀ S, S ⊆ tile i x → Seed i x S → W S)
    (ij : i ≠ j) {a : I} (h : W S) (off : Disjoint S (tile j a)) : Full i x j S := by
  by_contra no
  apply (d.2 S).mp h
  apply e _ sdiff_subset
  refine .inr (.inl ⟨j,ij,⟨a,fun p g t => mem_sdiff.mpr
    ⟨mem.mpr g,fun hs => disjoint_left.mp off hs (mem.mpr t)⟩⟩,?_⟩)
  intro y
  by_contra! notouch
  apply no
  refine ⟨y,?_⟩
  intro p pi pj
  by_contra hp
  exact notouch p pi pj (mem_sdiff.mpr ⟨mem.mpr pi,hp⟩)

def lane (i : I) := univ.filter fun p : Point => p.2 = i

theorem lane_mem {p : Point} : p ∈ lane i ↔ p.2 = i := by simp [lane]
attribute [irreducible] lane

end MmsSeedGrid

open MmsSeedGrid Finset

theorem mms_common_pool_obstruction :
    ∃ (C : I → I → Finset Point) (W : I → I → Finset Point → Prop),
      (∀ i, Pairwise fun a b => Disjoint (C i a) (C i b)) ∧
      (∀ i, ∀ p, ∃ a, p ∈ C i a) ∧
      (∀ i x, mms_self_dual (C i x) (W i x)) ∧
      (∃ R : I → Finset Point, (∀ i x, W i x (R i)) ∧ Pairwise fun i j => Disjoint (R i) (R j)) ∧
      ∀ i a b c d : I, i ≠ a → i ≠ b → i ≠ c → i ≠ d →
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        ∀ G : Finset Point, (∃ x, W i x G) →
        ¬ (∀ u v, (u = a ∨ u = b) → (v = c ∨ v = d) →
           ∃ x y S, W u x S ∧ Disjoint S G ∧ Disjoint S (C v y)) := by
  classical
  choose W h e using MmsSeedGrid.extend
  refine ⟨tile,W,?_,fun i p => ⟨p.1 i,MmsSeedGrid.mem.mpr rfl⟩,h,⟨lane,?_,?_⟩,?_⟩
  · intro i a b ab
    exact disjoint_left.mpr fun _ x y => ab ((MmsSeedGrid.mem.mp x).symm.trans (MmsSeedGrid.mem.mp y))
  · intro i x
    apply (h i x).1 _ _ inter_subset_right
    apply e _ _ _ inter_subset_left
    exact .inl fun p pi pj => mem_inter.mpr ⟨MmsSeedGrid.mem.mpr pi,lane_mem.mpr pj⟩
  · intro i j ij
    exact disjoint_left.mpr fun _ x y => ij ((lane_mem.mp x).symm.trans (lane_mem.mp y))
  · intro i a b c d ia ib ic id ab ac ad bc bd cd G g avoid
    obtain ⟨x,w⟩ := g
    have f (u v : I) (au : u = a ∨ u = b) (cv : v = c ∨ v = d) (uv : u ≠ v) :
        Double i x u v (tile i x \ G) := by
      obtain ⟨r,s,S,t,p,q⟩ := avoid u v au cv
      obtain ⟨y,k⟩ := MmsSeedGrid.pay (h u r) (e u r) uv t q
      exact ⟨r,y,fun z pi pu pv => mem_sdiff.mpr ⟨MmsSeedGrid.mem.mpr pi,
        disjoint_left.mp p (k z pu pv)⟩⟩
    apply (h i x).2 G |>.mp w
    apply e _ _ _ sdiff_subset
    exact .inr (.inr ⟨a,b,c,d,ia,ib,ic,id,ab,ac,ad,bc,bd,cd,
      f a c (.inl rfl) (.inl rfl) ac,f a d (.inl rfl) (.inr rfl) ad,
      f b c (.inr rfl) (.inl rfl) bc,f b d (.inr rfl) (.inr rfl) bd⟩)
