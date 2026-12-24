import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsThreeDistinctFailureBound

/-!
# mms_label_growth_obstruction

Topic: fair_division   Node: 002bbbe6e0d1

Provenance: original. Related work: OP-4106, session 6 of subadditive_half_mms. Compare arXiv:2612.31277 §4 and arXiv:2502.05141 on the existence problem. Obstruction to extending mms_fixed_label_extension to k=n−1. Adapts the tip rule from mms_occupied_column_obstruction. Experiments 76567,76568,76587 and state/campaigns/subadditive_half_mms/forced_pairs.md.

For all natural numbers d and s, put g=2d+3, c=2g, k=cs. Assume s>(c+1)^(d+1) (c·c)^(d+2). Take the old agent set I=(Fin g × Bool) × Fin s, the label set J=Option I and the goods type α=I ⊕ (Fin g × Option J). Then I has k elements and J has k+1. There exist finite classes C i j for each old agent i in I and label j in J and D j for one additional agent and each j in J, with corresponding monotone self-dual winning predicates W i j and R j on finite subsets of α. Classes within each agent are pairwise disjoint. There are finite sets F of functions I → J and G of pairs (p,z) of such a function and a label in J, satisfying the following. A function p lies in F exactly when there exist pairwise disjoint finite sets A i winning for W i (p i) for all old i. A pair (p,z) lies in G exactly when such sets exist together with one more finite set B disjoint from each A i and winning for R z. Then 0 < |G| and |J|^d |G| < |F|.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace MmsPressure
open Finset Classical
noncomputable section
variable {d s : ℕ}

abbrev Team (d : ℕ) := Fin (2*d+3)
abbrev R (d : ℕ) := Fin (d+2)
abbrev Kind (d : ℕ) := Team d × Bool
abbrev Agent (d s : ℕ) := Kind d × Fin s
abbrev Label (d s : ℕ) := Option (Agent d s)
abbrev Seat (d s : ℕ) := Agent d s ⊕ Kind d
abbrev Word (d s : ℕ) := Agent d s → Label d s
abbrev Entry (d s : ℕ) := Word d s × Label d s
def kinds (d : ℕ) := (2*d+3)*2
def seat (i : Agent d s) : Label d s → Seat d s
  | none => .inr i.1
  | some j => .inl j
def used (p : Word d s) (i : Agent d s) := seat i (p i)
def ok (p : Word d s) := Function.Injective (used p)
def space (p : Word d s) := (univ : Finset (Seat d s)) \ (univ.image (used p))
def absent (p : Word d s) (a : Kind d) := ∀ i : Fin s, p (a,i) ≠ none
def old (d s : ℕ) := (univ : Finset (Word d s)).filter ok

lemma mem_old {p : Word d s} : p ∈ old d s ↔ ok p := by simp [old]
lemma count_kind (d : ℕ) : Fintype.card (Kind d) = kinds d := by simp [Kind,Team,kinds]
lemma count_new (d s : ℕ) : Fintype.card (Label d s) = kinds d*s+1 := by
  simp [Label,Agent,kinds]
lemma count_space {p : Word d s} (h : ok p) : (space p).card = kinds d := by
  rw [space,card_sdiff_of_subset (subset_univ _),card_image_of_injective _ h,
    card_univ,card_univ,Fintype.card_sum,count_kind]
  omega

lemma mem_space {p : Word d s} {a : Kind d} : Sum.inr a ∈ space p ↔ absent p a := by
  simp only [space,mem_sdiff,mem_univ,true_and,mem_image]
  constructor
  · intro h i m
    exact h ⟨(a,i),by simp [used,m,seat]⟩
  rintro h ⟨⟨b,j⟩,e⟩
  unfold used at e
  cases u : p (b,j) with
  | none =>
    rw [u,seat] at e
    obtain rfl := Sum.inr.inj e
    exact h j u
  | some v =>
    rw [u,seat] at e
    contradiction

lemma old_pos (d s : ℕ) : 0 < (old d s).card := by
  apply card_pos.mpr
  refine ⟨fun i => some i,mem_old.mpr ?_⟩
  exact fun _ _ h => Sum.inl.inj h

structure Pick (d s : ℕ) where
  key : R d → Kind d
  who : R d → Fin s
  inj : Function.Injective key

def Pick.fresh (t : Pick d s) (p : Word d s) := ∀ j, absent p (t.key j)
def Pick.atId (t : Pick d s) (j : R d) : Agent d s := (t.key j,t.who j)
def patch (p : Word d s) (t : Pick d s) (i : Agent d s) : Label d s :=
  if ∃ j, t.atId j=i then none else p i
lemma placed (p : Word d s) (t : Pick d s) (j : R d) :
    used (patch p t) (t.atId j) = Sum.inr (t.key j) := by
  rw [used,patch,if_pos (show ∃ i, t.atId i=t.atId j from ⟨_,rfl⟩)]
  rfl
lemma retained (p : Word d s) (t : Pick d s) {i : Agent d s} (u : ¬∃ j, t.atId j=i) :
    used (patch p t) i = used p i := by simp [used,patch,u]
lemma different {p : Word d s} {a : Kind d} (m : absent p a) (i : Agent d s) :
    used p i ≠ Sum.inr a := by
  intro e
  exact (mem_sdiff.mp (mem_space.mpr m)).2 (mem_image.mpr ⟨i,mem_univ _,e⟩)
end
end MmsPressure

namespace MmsPressure
open Finset Classical
noncomputable section
variable {d s : ℕ}
variable {t v : Pick d s} {p q : Word d s}

lemma patch_ok (m : ok p) (h : t.fresh p) : ok (patch p t) := by
  intro i j e
  by_cases i1 : ∃ u, t.atId u=i
  · obtain ⟨u,rfl⟩ := i1
    rw [placed] at e
    by_cases j1 : ∃ w, t.atId w=j
    · obtain ⟨w,rfl⟩ := j1
      rw [placed] at e
      exact congrArg _ (t.inj (Sum.inr.inj e))
    rw [retained _ _ j1] at e
    exact (different (h u) _ e.symm).elim
  rw [retained _ _ i1] at e
  by_cases j1 : ∃ w, t.atId w=j
  · obtain ⟨w,rfl⟩ := j1
    rw [placed] at e
    exact (different (h w) _ e).elim
  rw [retained _ _ j1] at e
  exact m e

lemma emptied (m : ok p) (h : t.fresh p) (u : R d) :
    used p (t.atId u) ∈ space (patch p t) := by
  apply mem_sdiff.mpr
  refine ⟨mem_univ _,?_⟩
  intro g
  obtain ⟨j,_,e⟩ := mem_image.mp g
  by_cases j1 : ∃ w, t.atId w=j
  · obtain ⟨w,rfl⟩ := j1
    rw [placed] at e
    exact different (h w) _ e.symm
  rw [retained _ _ j1] at e
  exact j1 ⟨u,(m e).symm⟩

lemma recover (m : ok (patch p t)) (e : patch p t = patch q v)
    (a : t.key = v.key)
    (u : (fun i => used p (t.atId i)) = (fun i => used q (v.atId i))) :
    p=q ∧ t.who=v.who := by
  have ids : t.atId = v.atId := by
    funext j
    apply m
    rw [placed,a,e,placed]
  have inv (i : Agent d s) (r : used p i = used q i) : p i = q i := by
    unfold used at r
    cases c : p i <;> cases w : q i <;> simp [c,w,seat] at r ⊢ <;> exact r
  refine ⟨?_,funext fun i => congrArg Prod.snd (congrFun ids i)⟩
  funext i
  by_cases i1 : ∃ j, t.atId j=i
  · obtain ⟨j,rfl⟩ := i1
    apply inv
    rw [←ids] at u
    exact congrFun u j
  have y := congrFun e i
  simp only [patch,←ids,i1,if_false] at y
  exact y
end
end MmsPressure

namespace MmsPressure
open Finset Classical
noncomputable section
variable {d s : ℕ}

abbrev Input (d s : ℕ) := Entry d s × (R d → Fin s)
def enough (p : Word d s) := ∃ a : R d → Kind d, Function.Injective a ∧ ∀ j, absent p (a j)

lemma count (G : Finset (Entry d s))
    (good : ∀ w ∈ G, ok w.1 ∧ enough w.1) :
    G.card*s^(d+2) ≤ (old d s).card * ((kinds d*s+1)*((kinds d*kinds d)^(d+2))) := by
  have choices (w : Entry d s) : ∃ a : R d → Kind d, Function.Injective a ∧
      (w ∈ G → ∀ j, absent w.1 (a j)) := by
    by_cases g : w ∈ G
    · obtain ⟨a,b,l⟩ := (good w g).2
      exact ⟨a,b,fun _ => l⟩
    refine ⟨fun i => (⟨i.val,by omega⟩,false),?_,fun h => (g h).elim⟩
    intro i j e
    exact Fin.ext (congrArg (fun x : Kind d => x.1.val) e)
  choose a ne fresh using choices
  let D := G ×ˢ (univ : Finset (R d → Fin s))
  let t (x : Input d s) : Pick d s := ⟨a x.1,x.2,ne x.1⟩
  let f (x : Input d s) := patch x.1.1 (t x)
  have active {x : Input d s} (m : x ∈ D) : ok x.1.1 ∧ (t x).fresh x.1.1 :=
    ⟨(good _ (mem_product.mp m).1).1,fresh _ (mem_product.mp m).1⟩
  have fit : Set.MapsTo f (↑D) ↑(old d s) := fun x m =>
    mem_old.mpr (patch_ok (active m).1 (active m).2)
  have slots (p : Word d s) (h : p ∈ old d s) :
      (D.filter fun x => f x = p).card ≤ (kinds d*s+1)*((kinds d*kinds d)^(d+2)) := by
    have tag (x : Input d s) (m : x ∈ D.filter fun x => f x = p) (j : R d) :
        used x.1.1 ((t x).atId j) ∈ space p := by
      obtain ⟨m,e⟩ := mem_filter.mp m
      obtain ⟨k,v⟩ := active m
      rw [←e]
      exact emptied k v j
    let F := D.filter fun x => f x = p
    let stamp (x : ↥F) : Label d s × (R d → Kind d) × (R d → ↥(space p)) :=
      (x.val.1.2,(t x.val).key,fun j => ⟨_,tag x.val x.property j⟩)
    have inj : Function.Injective stamp := by
      rintro ⟨x,u⟩ ⟨y,v⟩ r
      obtain ⟨m,e⟩ := mem_filter.mp u
      obtain ⟨_,j⟩ := mem_filter.mp v
      have l := mem_old.mp (show f x ∈ old d s from fit m)
      obtain ⟨h1,h2,h3⟩ := (show x.1.2=y.1.2 ∧ (t x).key = (t y).key ∧
        (fun i => used x.1.1 ((t x).atId i)) = (fun i => used y.1.1 ((t y).atId i)) from
        ⟨(Prod.mk.inj r).1,(Prod.mk.inj (Prod.mk.inj r).2).1,
         funext fun i => congrArg Subtype.val (congrFun (Prod.mk.inj (Prod.mk.inj r).2).2 i)⟩)
      obtain ⟨p,q⟩ := recover (t:=t x) (v:=t y) (p:=x.1.1) (q:=y.1.1)
        l (e.trans j.symm) h2 h3
      exact Subtype.ext (Prod.ext (Prod.ext p h1) q)
    have l := Fintype.card_le_of_injective stamp inj
    simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,count_new,count_kind,
      count_space (mem_old.mp h),R,Fintype.card_fin] at l
    rw [mul_pow]
    exact l
  have c : D.card = G.card*s^(d+2) := by simp [D,R,Fintype.card_fun]
  rw [←c,card_eq_sum_card_fiberwise fit]
  exact (sum_le_sum slots).trans_eq (by simp)

lemma gap (big : (kinds d + 1)^(d+1) * (kinds d*kinds d)^(d+2) < s)
    (G : Finset (Entry d s)) (good : ∀ w ∈ G, ok w.1 ∧ enough w.1) :
    (kinds d*s+1)^d * G.card < (old d s).card := by
  have x := count G good
  let n := kinds d*s+1
  let c := (kinds d*kinds d)^(d+2)
  have sp : 0 < s := Nat.zero_lt_of_lt big
  have h : n^d*(n*c) < s^(d+2) := by
    have m : n ≤ (kinds d+1)*s := by unfold n; rw [add_mul,one_mul]; omega
    calc
      _ = n^(d+1)*c := by rw [pow_succ,mul_assoc]
      _ ≤ ((kinds d+1)*s)^(d+1)*c := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left m _)
      _ = ((kinds d+1)^(d+1)*c)*s^(d+1) := by rw [mul_pow,mul_right_comm]
      _ < s*s^(d+1) := Nat.mul_lt_mul_of_pos_right big (pow_pos sp _)
      _ = _ := by rw [mul_comm,←pow_succ]
  have a := Nat.mul_lt_mul_of_pos_left h (old_pos d s)
  have b := Nat.mul_le_mul_left (n^d) x
  rw [←mul_assoc, mul_left_comm (n^d) (old d s).card] at b
  exact Nat.lt_of_mul_lt_mul_right (b.trans_lt a)

end
end MmsPressure

namespace MmsPressure
open Finset
open scoped Classical
noncomputable section
variable {d s : ℕ}

abbrev Goods (d s : ℕ) := Agent d s ⊕ (Team d × Option (Label d s))
abbrev Box (d s : ℕ) := Finset (Goods d s)
def tip (d s : ℕ) (i : Team d) : Goods d s := Sum.inr (i,none)
def leaf (i : Team d) (z : Label d s) : Goods d s := Sum.inr (i,some z)
def leaves (d s : ℕ) (i : Team d) : Box d s := (univ : Finset (Label d s)).image (leaf i)
lemma leaf_mem (i : Team d) (z : Label d s) : leaf i z ∈ leaves d s i :=
  mem_image.mpr ⟨z,mem_univ _,rfl⟩
lemma not_tip (d s : ℕ) (i : Team d) : tip d s i ∉ leaves d s i := by simp [tip,leaves,leaf]

-- A tip together with any leaf, or all leaves.
def game (i : Team d) (S : Box d s) :=
  leaves d s i ⊆ S ∨ (tip d s i ∈ S ∧ ∃ x ∈ leaves d s i, x ∈ S)
lemma dual_game (d s : ℕ) (i : Team d) : mms_self_dual (insert (tip d s i) (leaves d s i)) (game i) := by
  let C := insert (tip d s i) (leaves d s i)
  let U := leaves d s i
  have inc : U ⊆ C := subset_insert _ _
  have non : U.Nonempty := ⟨_,leaf_mem i none⟩
  constructor
  · rintro S T sub (h|⟨a,x,h,b⟩)
    · exact Or.inl (h.trans sub)
    exact Or.inr ⟨sub a,x,h,sub b⟩
  intro S
  have one : U ⊆ C \ S ↔ ¬ ∃ x ∈ U, x ∈ S := by
    constructor
    · rintro h ⟨x,a,b⟩
      exact (mem_sdiff.mp (h a)).2 b
    intro h x hx
    exact mem_sdiff.mpr ⟨inc hx,fun s => h ⟨x,hx,s⟩⟩
  have two : (∃ x ∈ U, x ∈ C \ S) ↔ ¬ U ⊆ S := by
    constructor
    · rintro ⟨x,hx,q⟩ e
      exact (mem_sdiff.mp q).2 (e hx)
    intro h
    obtain ⟨x,u,w⟩ := not_subset.mp h
    exact ⟨x,u,mem_sdiff.mpr ⟨inc u,w⟩⟩
  have three : U ⊆ S → ∃ x ∈ U, x ∈ S := by
    intro h
    obtain ⟨x,hx⟩ := non
    exact ⟨x,hx,h hx⟩
  change (U ⊆ S ∨ (tip d s i ∈ S ∧ ∃ x ∈ U, x ∈ S)) ↔ ¬ (U ⊆ C \ S ∨ (tip d s i ∈ C \ S ∧ ∃ x ∈ U, x ∈ C \ S))
  have mem : tip d s i ∈ C := mem_insert_self _ _
  rw [one,two,mem_sdiff]
  constructor
  · rintro (h|⟨u,v⟩) (a|⟨⟨_,b⟩,c⟩)
    · exact a (three h)
    · exact c h
    · exact a v
    exact b u
  intro w
  by_cases sub : U ⊆ S
  · exact Or.inl sub
  exact Or.inr ⟨Classical.byContradiction fun h => w (Or.inr ⟨⟨mem,h⟩,sub⟩),
    Classical.byContradiction fun h => w (Or.inl h)⟩

def support : Seat d s → Box d s
  | .inl i => {Sum.inl i}
  | .inr (i,false) => {tip d s i}
  | .inr (i,true) => insert (tip d s i) (leaves d s i)

def win : Seat d s → Box d s → Prop
  | .inl i => fun S => Sum.inl i ∈ S
  | .inr (i,false) => fun S => tip d s i ∈ S
  | .inr (i,true) => game i

def prize : Seat d s → Box d s
  | .inl i => {Sum.inl i}
  | .inr (i,false) => {tip d s i}
  | .inr (i,true) => leaves d s i

lemma one_dual (x : Goods d s) : mms_self_dual {x} (fun S => x ∈ S) :=
  ⟨fun _ _ h m => h m,fun S => by simp⟩

lemma dual (x : Seat d s) : mms_self_dual (support x) (win x) := by
  rcases x with i|⟨i,b⟩
  · exact one_dual _
  cases b
  · exact one_dual _
  exact dual_game _ _ _

lemma prize_win (x : Seat d s) : win x (prize x) := by
  rcases x with i|⟨i,b⟩
  · exact mem_singleton_self _
  cases b
  · exact mem_singleton_self _
  exact Or.inl Subset.rfl

def owner : Goods d s → Seat d s
  | .inl i => .inl i
  | .inr (i,none) => .inr (i,false)
  | .inr (i,some _) => .inr (i,true)

lemma identify (x : Seat d s) {v} (m : v ∈ prize x) : owner v = x := by
  rcases x with i|⟨i,b⟩
  · rw [mem_singleton.mp m]; rfl
  cases b
  · rw [mem_singleton.mp m]; rfl
  obtain ⟨z,_,rfl⟩ := mem_image.mp m
  rfl

lemma separate (i : Agent d s) :
    Pairwise fun j k => Disjoint (support (seat i j)) (support (seat i k)) := by
  intro j k ne
  rcases i with ⟨⟨u,b⟩,v⟩
  cases j <;> cases k <;> cases b <;>
    simp_all [support,seat,tip,leaves,leaf,disjoint_left]

lemma pack_iff (p : Word d s) : ok p ↔ ∃ A : Agent d s → Box d s,
    (∀ i, win (seat i (p i)) (A i)) ∧ Pairwise fun i j => Disjoint (A i) (A j) := by
  constructor
  · intro h
    refine ⟨fun i => prize (used p i),fun i => prize_win _,?_⟩
    intro i j ne
    exact disjoint_left.mpr fun _ u v => ne (h ((identify _ u).symm.trans (identify _ v)))
  rintro ⟨A,w,d⟩ i j e
  have u := w i
  change win (used p i) (A i) at u
  rw [e] at u
  exact Classical.byContradiction fun h => MmsTrio.clash ⟨_,_,dual (used p j)⟩ u (w j) (d h)
end
end MmsPressure

namespace MmsPressure
open Finset
open scoped Classical
noncomputable section
variable {d s : ℕ}

def column (z : Label d s) : Box d s := univ.image fun i => leaf i z
def ballot (z : Label d s) (S : Box d s) := univ.filter fun i => leaf i z ∈ S
def majority (z : Label d s) (S : Box d s) := d+2 ≤ (ballot z S).card

lemma columns (d s : ℕ) : Pairwise fun z w : Label d s => Disjoint (column z) (column w) := by
  intro z w n
  apply disjoint_left.mpr
  intro x h l
  obtain ⟨a,_,rfl⟩ := mem_image.mp h
  obtain ⟨b,_,k⟩ := mem_image.mp l
  exact n (Option.some.inj (congrArg Prod.snd (Sum.inr.inj k))).symm

lemma maj_dual (z : Label d s) : mms_self_dual (column z) (majority z) := by
  constructor
  · intro S T h m
    exact m.trans (card_le_card fun i g =>
      mem_filter.mpr ⟨mem_univ _,h (mem_filter.mp g).2⟩)
  intro S
  have p : ballot z (column z \ S) = univ \ ballot z S := by
    ext i
    have l : leaf i z ∈ column z := mem_image.mpr ⟨i,mem_univ _,rfl⟩
    simp [ballot,l]
  have u := card_le_univ (ballot z S)
  simp only [Team,Fintype.card_fin] at u
  unfold majority
  rw [p,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega
def extendible (w : Entry d s) := ∃ (A : Agent d s → Box d s) (B : Box d s),
   (∀ i, win (seat i (w.1 i)) (A i)) ∧ majority w.2 B ∧
   (Pairwise fun i j => Disjoint (A i) (A j)) ∧ (∀ i, Disjoint (A i) B)
def complete (d s : ℕ) := univ.filter (@extendible d s)

lemma free {p : Word d s} {z : Label d s} {B : Box d s} {A : Agent d s → Box d s}
    (w : ∀ i, win (seat i (p i)) (A i)) (dis : Pairwise fun i j => Disjoint (A i) (A j))
    (l : ∀ i, Disjoint (A i) B) {b : Team d} (u : leaf b z ∈ B) :
    ∃ v : Bool, absent p (b,v) := by
  by_cases a : absent p (b,false)
  · exact ⟨_,a⟩
  unfold absent at a
  push Not at a
  obtain ⟨i,e⟩ := a
  refine ⟨true,fun j g => ?_⟩
  have f := w ((b,false),i)
  rw [e] at f
  change tip d s b ∈ A ((b,false),i) at f
  have t := w ((b,true),j)
  rw [g] at t
  change game b (A ((b,true),j)) at t
  rcases t with h|h
  · exact disjoint_left.mp (l _) (h (leaf_mem b z)) u
  exact disjoint_left.mp (dis (i:=((b,false),i)) (j:=((b,true),j)) (by simp)) f h.1

lemma missed (w : Entry d s) (m : w ∈ complete d s) : ok w.1 ∧ enough w.1 := by
  obtain ⟨A,B,g,h,dis,l⟩ := (mem_filter.mp m).2
  refine ⟨(pack_iff w.1).mpr ⟨A,g,dis⟩,?_⟩
  have c : Fintype.card (R d) ≤ Fintype.card ↥(ballot w.2 B) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le c
  have miss (j : R d) : ∃ v, absent w.1 ((f j).val,v) :=
    free g dis l (mem_filter.mp (f j).property).2
  choose b e using miss
  refine ⟨fun j => ((f j).val,b j),?_,e⟩
  intro i j eq
  exact f.injective (Subtype.ext (congrArg Prod.fst eq))

lemma full_pos (d s : ℕ) : 0 < (complete d s).card := by
  let p : Word d s := fun i => some i
  have good : majority (none : Label d s) (column none) := by
    have h : ballot (none : Label d s) (column none) = univ := by
      ext i
      exact ⟨fun _ => mem_univ _,fun _ =>
        mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩⟩
    rw [majority,h,card_univ,Fintype.card_fin]
    omega
  refine card_pos.mpr ⟨(p,none),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  refine ⟨fun i => {Sum.inl i},column none,fun _ => mem_singleton_self _,good,?_,?_⟩
  · intro i j h
    simp [h]
  intro i
  simp [column,leaf]
end
end MmsPressure

theorem mms_label_growth_obstruction (d s : ℕ)
    (hs : ((2*d+3)*2+1)^(d+1) * ((2*d+3)*2*((2*d+3)*2))^(d+2) < s) :
    let I := (Fin (2*d+3) × Bool) × Fin s
    let J := Option I
    let α := I ⊕ (Fin (2*d+3) × Option J)
    Fintype.card I = (2*d+3)*2*s ∧ Fintype.card J = (2*d+3)*2*s+1 ∧
    ∃ (C : I → J → Finset α) (D : J → Finset α)
      (W : I → J → Finset α → Prop) (R : J → Finset α → Prop)
      (F : Finset (I → J)) (G : Finset ((I → J) × J)),
      (∀ i, Pairwise fun j k => Disjoint (C i j) (C i k)) ∧
      (Pairwise fun j k => Disjoint (D j) (D k)) ∧
      (∀ i j, mms_self_dual (C i j) (W i j)) ∧ (∀ j, mms_self_dual (D j) (R j)) ∧
      (∀ p, p ∈ F ↔ ∃ A : I → Finset α,
        (∀ i, W i (p i) (A i)) ∧ Pairwise fun i j => Disjoint (A i) (A j)) ∧
      (∀ w, w ∈ G ↔ ∃ (A : I → Finset α) (B : Finset α),
        (∀ i, W i (w.1 i) (A i)) ∧ R w.2 B ∧
        (Pairwise fun i j => Disjoint (A i) (A j)) ∧ (∀ i, Disjoint (A i) B)) ∧
      0 < G.card ∧ Fintype.card J ^ d * G.card < F.card := by
  classical
  have change_dec {α : Type} {e f : DecidableEq α} {S : Finset α} {W : Finset α → Prop} (h : @mms_self_dual α e S W) : @mms_self_dual α f S W := by
    rw [Subsingleton.elim f e]; exact h
  open MmsPressure in
    exact ⟨by simp [mul_assoc], count_new d s,fun i j => support (seat i j),column,
      fun i j => win (seat i j),majority,old d s,complete d s,separate,columns d s,
      fun _ _ => change_dec (dual _),fun j => change_dec (maj_dual j),fun p => mem_old.trans (pack_iff p),
      fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)),full_pos d s,
      by rw [count_new d s]; exact gap hs _ missed⟩
