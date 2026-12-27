import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1CommonCutSecretive
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.Endpoints
import AFTD.Kb.Tcs.Code

/-!
# ef1_common_cut_one_spare

Topic: fair_division   Node: 00f95f23f32e

Provenance: original. Related work: Extension of ef1_common_cut_secretive for OP-4560. Compare https://paulgoelz.de/papers/variable.pdf and https://cdn.aaai.org/ojs/3995/3995-13-7054-1-10-20190704.pdf for connected group and secretive assignments with monotone goods. Experiments 82694, 82698, 82709, 82720 and 82800 motivated the one-spare argument.

Let n,k,m be natural numbers with n+1 = 2*k and 1 ≤ m. The items have type Option (Fin k × Fin m), with none the extra item. Each observer i in Fin n has an arbitrary real valuation on finite sets of these items. For every threshold t from 0 through m and either Boolean b, observer i values the images under some of EfCopies.strip m t (b,j) equally for all rows j in Fin k. These are prefixes of length t when b is true and complementary suffixes otherwise. The conclusion is that there exists a family A indexed by Bool × Fin k of bundles of the full item type such that every item belongs to exactly one slot. For every reserved slot s there exists an injective map a from Fin n into Bool × Fin k avoiding s. For all i and every slot p, including s, the value to i of A p is at most the value of A (a i), or there exists an item g in the union of A (a i) and A p such that erasing g from both makes that inequality hold. The assignment can depend on s. The partition is fixed before s is chosen.
-/

namespace EfHand
open Finset
variable {n k : ℕ}

abbrev Seat (k : ℕ) := Bool × Fin k
abbrev Code := Bool × Bool × Bool
abbrev Rank (n : ℕ) := Fin n → Code → ℝ

abbrev A : Code := (true,false,false)
abbrev B : Code := (false,false,false)
abbrev AX : Code := (true,true,false)
abbrev BX : Code := (false,true,false)
abbrev AY : Code := (true,false,true)
abbrev BY : Code := (false,false,true)
abbrev AXY : Code := (true,true,true)
abbrev BXY : Code := (false,true,true)

-- L lists the rows on which x goes to side A. The spare y goes to (b,j).
def cell (L : Finset (Fin k)) (b : Bool) (j : Fin k) (p : Seat k) : Code :=
  (p.1,decide (p.2 ∈ L) == p.1,decide (p = (b,j)))

def Lose (a c : Code) : Prop :=
  (a.2.1 = true ∧ c = (a.1,false,a.2.2)) ∨ (a.2.2 = true ∧ c = (a.1,a.2.1,false))

def Pass (u : Code → ℝ) (a c : Code) : Prop :=
  u c ≤ u a ∨ (∃ d, Lose a d ∧ u c ≤ u d) ∨ ∃ d, Lose c d ∧ u d ≤ u a

def Works (v : Rank n) (j : Fin k) : Prop :=
  ∃ (L : Finset (Fin k)) (b : Bool), ∀ s : Seat k,
    ∃ f : Fin n → Seat k, Function.Injective f ∧ (∀ i, f i ≠ s) ∧
      ∀ i p, Pass (v i) (cell L b j (f i)) (cell L b j p)

def Big (k : ℕ) (P : Fin n → Prop) : Prop := by
  classical
  exact k ≤ (univ.filter P).card

def More (k : ℕ) (v : Rank n) (a c : Code) := Big k (fun i => v i c ≤ v i a)

def Switch (k : ℕ) (v : Rank n) : Prop :=
  (More k v A BX ∧ More k v B AX) ∨ (More k v BX A ∧ More k v AX B)

end EfHand

namespace EfSpike
open Finset
variable {n k : ℕ}

/-- One slot on the second side has its own acceptance criterion. -/
lemma spike (hn : n+1 = 2*k) (P Q W : Fin n → Prop) [DecidablePred P] [DecidablePred Q]
    (hp : k ≤ (univ.filter P).card) (hq : k ≤ (univ.filter Q).card)
    (hu : ∀ i, P i ∨ Q i) (hw : ∃ i, W i) (he : ∀ i, P i ∨ W i)
    (j : Fin k) (s : Bool × Fin k) :
    ∃ a : Fin n → Bool × Fin k, Function.Injective a ∧ (∀ i, a i ≠ s) ∧
      ∀ i, (if (a i).1 then P i else if (a i).2 = j then W i else Q i) := by
  classical
  let F (i : Fin n) (b : Bool) := if b then P i else Q i
  let G (i : Fin n) (p : Bool × Fin k) := if p.1 then P i else if p.2 = j then W i else Q i
  have hc (b : Bool) : k ≤ (univ.filter fun i => F i b).card := by
    cases b
    · refine hq.trans (card_le_card ?_)
      intro i hi
      simpa [F] using hi
    refine hp.trans (card_le_card ?_)
    intro i hi
    simpa [F] using hi
  obtain ⟨a,ha,hne,hf⟩ := EfCopies.sides hn F (fun i => by simpa [F] using hu i) hc s
  have liftSlot (i : Fin n) (p : Bool × Fin k) (h : F i p.1)
      (e : p = (false,j) → W i) : G i p := by
    rcases p with ⟨b,l⟩
    cases b
    · by_cases d : l = j
      · subst l
        simpa [G] using e rfl
      simpa [G,F,d] using h
    simpa [G,F] using h
  by_cases bad : ∃ i, a i = (false,j) ∧ ¬ W i
  · obtain ⟨i,ai,ni⟩ := bad
    obtain ⟨w,ww⟩ := hw
    -- The current holder accepts either ordinary side, so can swap with w.
    have pi := (he i).resolve_right ni
    have qi : Q i := by simpa [F,ai] using hf i
    refine ⟨a ∘ Equiv.swap i w,ha.comp (Equiv.swap i w).injective,
      fun u => hne (Equiv.swap i w u),?_⟩
    intro u
    change G u (a (Equiv.swap i w u))
    by_cases ui : u = i
    · subst u
      rw [Equiv.swap_apply_left]
      apply liftSlot
      · unfold F
        split <;> assumption
      intro e
      exact (ha (e.trans ai.symm)) ▸ ww
    by_cases uw : u = w
    · subst u
      rw [Equiv.swap_apply_right,ai]
      simpa [G] using ww
    rw [Equiv.swap_apply_of_ne_of_ne ui uw]
    exact liftSlot u (a u) (hf u) (fun e => (ui (ha (e.trans ai.symm))).elim)
  exact ⟨a,ha,hne,fun i => liftSlot i (a i) (hf i)
    (fun e => Classical.byContradiction fun h => bad ⟨i,e,h⟩)⟩

end EfSpike

namespace EfHand
open Finset
variable {n k : ℕ} {P Q : Fin n → Prop}

lemma Big.up (h : Big k P) (e : ∀ i, P i → Q i) : Big k Q := by
  classical
  unfold Big at *
  refine h.trans (card_le_card ?_)
  exact fun i hi => mem_filter.mpr ⟨mem_univ _,e i (mem_filter.mp hi).2⟩

lemma Big.card [d : DecidablePred P] (h : Big k P) : k ≤ (univ.filter P).card := by
  have eq : d = fun i => Classical.propDecidable (P i) := Subsingleton.elim _ _
  rw [eq]
  exact h

lemma Big.some (hn : n+1 = 2*k) (h : Big k P) : ∃ i, P i := by
  classical
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < k) h.card)
  exact ⟨i,(mem_filter.mp hi).2⟩

lemma Big.both (hn : n+1 = 2*k) (h : Big k P) (t : Big k Q) : ∃ i, P i ∧ Q i := by
  classical
  by_contra no
  have d : Disjoint (univ.filter P) (univ.filter Q) :=
    disjoint_left.mpr fun i hi hq => no ⟨i,(mem_filter.mp hi).2,(mem_filter.mp hq).2⟩
  have hh := h.card
  have tt := t.card
  have c := card_le_univ (univ.filter P ∪ univ.filter Q)
  rw [card_union_of_disjoint d,Fintype.card_fin] at c
  omega

lemma other (hn : n+1 = 2*k) (h : ¬Big k P) (e : ∀ i, ¬ P i → Q i) : Big k Q := by
  classical
  have low : (univ.filter P).card < k := by
    apply lt_of_not_ge
    intro l
    apply h
    unfold Big
    refine l.trans (card_le_card ?_)
    exact fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  have hi : k ≤ (univ.filter fun i => ¬ P i).card := by
    have g := card_filter_add_card_filter_not (s := univ) P
    rw [card_univ,Fintype.card_fin] at g
    omega
  unfold Big
  refine hi.trans (card_le_card ?_)
  exact fun i hq => mem_filter.mpr ⟨mem_univ _,e i (mem_filter.mp hq).2⟩

def Tickets (u : Code → ℝ) (a c d e : Code) : Prop :=
  Pass u a c ∧ Pass u a d ∧ Pass u a e

def flipSeat (b : Bool) (x : Seat k) : Seat k :=
  (if b then !x.1 else x.1,x.2)

lemma twice (b : Bool) (x : Seat k) : flipSeat b (flipSeat b x) = x := by
  rcases x with ⟨l,r⟩
  cases l <;> cases b <;> rfl

lemma setup (j : Fin k) (a c d : Code)
    (sh : (a,c,d) = (B,AX,AXY) ∨ (a,c,d) = (A,BX,BXY) ∨
      (a,c,d) = (BX,A,AY) ∨ (a,c,d) = (AX,B,BY)) :
    ∃ L b, ∀ p : Seat k, cell L b j (flipSeat b p) =
      if p.1 then a else if p.2 = j then d else c := by
  simp only [Prod.mk.injEq] at sh
  rcases sh with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  refine ⟨univ,true,?_⟩
  rotate_left
  refine ⟨∅,false,?_⟩
  rotate_left
  refine ⟨∅,true,?_⟩
  rotate_left
  refine ⟨univ,false,?_⟩
  all_goals
    rintro ⟨l,t⟩
    cases l <;> by_cases et : t = j <;>
      simp [cell,flipSeat,et,A,B,AX,BX,AY,BY,AXY,BXY]
lemma ticket (hn : n+1 = 2*k) (v : Rank n) (j : Fin k)
    (a c d : Code) (sh : (a,c,d) = (B,AX,AXY) ∨ (a,c,d) = (A,BX,BXY) ∨
      (a,c,d) = (BX,A,AY) ∨ (a,c,d) = (AX,B,BY))
    (p q w : Fin n → Prop) (hp : Big k p) (hq : Big k q)
    (hu : ∀ i, p i ∨ q i) (hw : ∃ i, w i) (he : ∀ i, p i ∨ w i)
    (pa : ∀ i, p i → Tickets (v i) a a c d)
    (pc : ∀ i, q i → Tickets (v i) c a c d)
    (pd : ∀ i, w i → Tickets (v i) d a c d) : Works v j := by
  classical
  obtain ⟨L,b,hL⟩ := setup j a c d sh
  refine ⟨L,b,fun s => ?_⟩
  obtain ⟨f,hf,ne,h⟩ := EfSpike.spike hn p q w hp.card hq.card hu hw he j (flipSeat b s)
  refine ⟨flipSeat b ∘ f,(Function.LeftInverse.injective (twice (k:=k) b)).comp hf,?_,?_⟩
  · intro i e
    apply ne i
    rw [← e]
    exact (twice b (f i)).symm
  intro i r
  have z : Tickets (v i) (cell L b j (flipSeat b (f i))) a c d := by
    rw [hL]
    have u := h i
    by_cases ok : (f i).1 = true
    · rw [if_pos ok] at u ⊢
      exact pa i u
    rw [if_neg ok] at u ⊢
    by_cases sp : (f i).2 = j
    · rw [if_pos sp] at u ⊢
      exact pd i u
    rw [if_neg sp] at u ⊢
    exact pc i u
  have hr := hL (flipSeat b r)
  rw [twice] at hr
  rw [hr]
  split
  · exact z.1
  split
  · exact z.2.2
  exact z.2.1

end EfHand

namespace EfHand
open Finset
namespace Down

variable {n k : ℕ} {u : Code → ℝ} {X Y Z : Code}

lemma keep (d : Lose X Y) (e : u Z ≤ u Y) : Pass u X Z :=
  .inr (.inl ⟨Y,d,e⟩)

lemma erase (d : Lose X Y) (e : u Y ≤ u Z) : Pass u Z X :=
  .inr (.inr ⟨Y,d,e⟩)

lemma ax : Lose AX A := .inl ⟨rfl,rfl⟩
lemma ay : Lose AY A := .inr ⟨rfl,rfl⟩
lemma bx : Lose BX B := .inl ⟨rfl,rfl⟩
lemma ax_y : Lose AXY AX := .inr ⟨rfl,rfl⟩
lemma ay_x : Lose AXY AY := .inl ⟨rfl,rfl⟩
lemma bx_y : Lose BXY BX := .inr ⟨rfl,rfl⟩

-- At the first endpoint, a voter who prefers AX to B can take either AX or AXY.
lemma firstBoard (hn : n+1 = 2*k) (v : Rank n) (j : Fin k)
    (side : More k v A B) (t : More k v B AX)
    (w : ∃ i, v i B ≤ v i AX ∨ v i B ≤ v i AY) : Works v j := by
  have q : Big k (fun i => v i B ≤ v i A ∨ v i B ≤ v i AX) :=
    Big.up (P:=fun i => v i B ≤ v i A) side (fun _ e => .inl e)
  refine ticket hn v j B AX AXY (.inl rfl)
    (fun i => v i AX ≤ v i B) (fun i => v i B ≤ v i A ∨ v i B ≤ v i AX)
    (fun i => v i B ≤ v i AX ∨ v i B ≤ v i AY) t q ?_ w ?_ ?_ ?_ ?_
  · intro i
    exact (le_total (v i AX) (v i B)).imp id Or.inr
  · intro i
    exact (le_total (v i AX) (v i B)).imp id Or.inl
  · intro i e
    exact ⟨.inl le_rfl,.inl e,erase ax_y e⟩
  · intro i e
    exact ⟨e.elim (keep ax) (fun d => .inl d),.inl le_rfl,erase ax_y le_rfl⟩
  intro i e
  exact ⟨e.elim (keep ax_y) (keep ay_x),keep ax_y le_rfl,.inl le_rfl⟩

def C (v : Rank n) (i : Fin n) : Prop := v i B ≤ v i A ∧ v i BX ≤ v i A

-- The distinguished row carries AY and BX. All other rows carry AX and B.
lemma shape (j : Fin k) (p : Seat k) :
    (p.1 = true ∧ (cell (univ.erase j) true j p = AX ∨ cell (univ.erase j) true j p = AY)) ∨
    (cell (univ.erase j) true j p = B ∨ cell (univ.erase j) true j p = BX) := by
  rcases p with ⟨b,l⟩
  cases b <;> by_cases e : l = j <;> simp [cell,e,AX,AY,B,BX]

lemma onRight (g : X = B ∨ X = BX) (h : u Z ≤ u B ∨ Z = BX) : Pass u X Z := by
  rcases g with rfl|rfl
  · rcases h with e|rfl
    · exact .inl e
    exact erase bx le_rfl
  rcases h with e|rfl
  · exact keep bx e
  exact .inl le_rfl

lemma mixed (hn : n+1 = 2*k) (v : Rank n) (j : Fin k)
    (sm : ∀ i, v i AX ≤ v i B ∧ v i AY ≤ v i B) (large : Big k (C v)) : Works v j := by
  classical
  let P (i : Fin n) (b : Bool) := if b then C v i else True
  have hc (b : Bool) : k ≤ (univ.filter fun i => P i b).card := by
    apply Big.card
    exact large.up (fun i h => by cases b <;> simp [P,h])
  refine ⟨univ.erase j,true,?_⟩
  intro s
  obtain ⟨f,hf,fs,h⟩ := EfCopies.sides hn P (fun i => .inr (by simp [P])) hc s
  refine ⟨f,hf,fs,?_⟩
  intro i p
  have target : v i (cell (univ.erase j) true j p) ≤ v i B ∨
      cell (univ.erase j) true j p = BX := by
    rcases shape j p with ⟨_,e|e⟩|e|e
    · exact .inl (by rw [e]; exact (sm i).1)
    · exact .inl (by rw [e]; exact (sm i).2)
    · exact .inl (le_of_eq (congrArg (v i) e))
    exact .inr e
  rcases shape j (f i) with ⟨e,g⟩|g
  · have ci : C v i := by simpa [P,e] using h i
    have d : v i (cell (univ.erase j) true j p) ≤ v i A := by
      rcases target with d|d
      · exact d.trans ci.1
      rw [d]
      exact ci.2
    rcases g with g|g <;> rw [g]
    · exact keep ax d
    exact keep ay d
  exact onRight g target

lemma lastBoard (hn : n+1 = 2*k) (v : Rank n) (j : Fin k)
    (side : More k v A B) (h : More k v A BX) (small : ¬ Big k (C v)) : Works v j := by
  have q : Big k (fun i => ¬ C v i) := other hn small (fun _ e => e)
  have w : ∃ i, v i A ≤ v i BX := by
    obtain ⟨i,e,d⟩ := Big.both hn q (show Big k (fun i => v i B ≤ v i A) from side)
    exact ⟨i,le_of_not_ge (fun g => e ⟨d,g⟩)⟩
  refine ticket hn v j A BX BXY (.inr (.inl rfl))
    (fun i => v i BX ≤ v i A) (fun i => ¬ C v i) (fun i => v i A ≤ v i BX)
    h q ?_ w ?_ ?_ ?_ ?_
  · intro i
    by_cases e : v i BX ≤ v i A
    · exact .inl e
    exact .inr (fun g => e g.2)
  · intro i
    exact le_total _ _
  · intro i e
    exact ⟨.inl le_rfl,.inl e,erase bx_y e⟩
  · intro i e
    refine ⟨?_,.inl le_rfl,erase bx_y le_rfl⟩
    rcases le_total (v i A) (v i B) with g|g
    · exact keep bx g
    exact .inl (le_of_not_ge (fun d => e ⟨g,d⟩))
  intro i e
  exact ⟨keep bx_y e,keep bx_y le_rfl,.inl le_rfl⟩

end Down

lemma down {n k : ℕ} (hn : n+1 = 2*k) (v : Rank n) (j : Fin k)
    (side : More k v A B) (h : More k v A BX) (t : More k v B AX) : Works v j := by
  by_cases w : ∃ i, v i B ≤ v i AX ∨ v i B ≤ v i AY
  · exact Down.firstBoard hn v j side t w
  by_cases g : Big k (Down.C v)
  · exact Down.mixed hn v j (fun i =>
      ⟨le_of_not_ge (fun e => w ⟨i,.inl e⟩),le_of_not_ge (fun e => w ⟨i,.inr e⟩)⟩) g
  exact Down.lastBoard hn v j side h g

end EfHand

namespace EfHand
open Finset

namespace Mix
variable {n k : ℕ} {L : Finset (Fin k)} {j : Fin k} {p : Seat k}
variable {u : Code → ℝ} {a : Code}

/-- The unmodified B slots in the rows where A gets x. -/
def bases (L : Finset (Fin k)) (j : Fin k) : Finset (Seat k) :=
  (L.erase j).image (Prod.mk false)

def arms (L : Finset (Fin k)) : Finset (Seat k) :=
  L.image (Prod.mk true)

lemma baseCode (hp : p ∈ bases L j) : cell L false j p = B := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
  obtain ⟨ne,mem⟩ := mem_erase.mp hr
  simp [cell,B,mem,ne]

lemma armCode (hp : p ∈ arms L) : cell L false j p = AX := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
  simp [cell,AX,hr]

lemma specialCode (hj : j ∈ L) : cell L false j (false,j) = BY := by
  simp [cell,BY,hj]

lemma outside (hj : j ∈ L) (hr : p.2 ∉ L) :
    cell L false j p = A ∨ cell L false j p = BX := by
  rcases p with ⟨b,r⟩
  change r ∉ L at hr
  have ne : r ≠ j := fun e => hr (e.symm ▸ hj)
  cases b <;> simp [cell,A,BX,hr,ne]

/-- A slot of code a passes every comparison on this board. -/
def Win (u : Code → ℝ) (L : Finset (Fin k)) (j : Fin k) (a : Code) :=
  ∀ p, Pass u a (cell L false j p)

lemma inside (hp : p.2 ∈ L) :
    cell L false j p = B ∨ cell L false j p = AX ∨ cell L false j p = BY := by
  rcases p with ⟨b,r⟩
  change r ∈ L at hp
  cases b
  · by_cases e : r = j
    · subst r
      exact .inr (.inr (specialCode hp))
    exact .inl (baseCode (mem_image.mpr ⟨r,mem_erase.mpr ⟨e,hp⟩,rfl⟩))
  exact .inr (.inl (armCode (mem_image.mpr ⟨r,hp,rfl⟩)))

lemma win (hj : j ∈ L) (ha : Pass u a A) (hb : Pass u a B)
    (hx : Pass u a AX) (hw : Pass u a BX) (hy : Pass u a BY) : Win u L j a := by
  intro p
  by_cases hp : p.2 ∈ L
  · rcases inside (j := j) (p := p) hp with e|e|e
    · rw [e]; exact hb
    · rw [e]; exact hx
    rw [e]; exact hy
  rcases outside (p := p) hj hp with e|e
  · rw [e]; exact ha
  rw [e]; exact hw

lemma axDrop : Lose AX A := .inl ⟨rfl,rfl⟩
lemma bxDrop : Lose BX B := .inl ⟨rfl,rfl⟩
lemma byDrop : Lose BY B := .inr ⟨rfl,rfl⟩

lemma above (hj : j ∈ L) (ha : u A ≤ u a) (hb : u B ≤ u a) : Win u L j a :=
  win hj (.inl ha) (.inl hb) (.inr (.inr ⟨A,axDrop,ha⟩))
    (.inr (.inr ⟨B,bxDrop,hb⟩)) (.inr (.inr ⟨B,byDrop,hb⟩))

lemma strong (hj : j ∈ L) (hb : u B ≤ u AX) : Win u L j AX :=
  win hj (.inr (.inl ⟨A,axDrop,le_rfl⟩)) (.inl hb) (.inl le_rfl)
    (.inr (.inr ⟨B,bxDrop,hb⟩)) (.inr (.inr ⟨B,byDrop,hb⟩))

/-- A voter who prefers B to A can use at least one other slot.
If all rows are in L, the only rival codes are B, AX and BY. -/
lemma extra (hj : j ∈ L) (hb : u A ≤ u B) (hu : u A ≤ u BX) :
    ∃ p, p ∉ bases L j ∧ Win u L j (cell L false j p) := by
  have offer {q : Seat k} {c : Code} (hc : cell L false j q = c) (ne : c ≠ B)
      (h : Win u L j c) : ∃ p, p ∉ bases L j ∧ Win u L j (cell L false j p) :=
    ⟨q,fun m => ne (hc.symm.trans (baseCode m)),by rw [hc]; exact h⟩
  rcases le_total (u B) (u BY) with e|e
  · exact offer (specialCode hj) (by decide) (above hj (hb.trans e) e)
  by_cases w : ∃ r, r ∉ L
  · obtain ⟨r,hr⟩ := w
    have ne : r ≠ j := fun g => hr (g.symm ▸ hj)
    have q : cell L false j (false,r) = BX := by simp [cell,BX,hr,ne]
    exact offer q (by decide)
      (win hj (.inl hu) (.inr (.inl ⟨B,bxDrop,le_rfl⟩)) (.inr (.inr ⟨A,axDrop,hu⟩))
        (.inl le_rfl) (.inr (.inl ⟨B,bxDrop,e⟩)))
  rcases le_total (u B) (u AX) with f|f
  · have q : cell L false j (true,j) = AX := by simp [cell,AX,hj]
    exact offer q (by decide) (strong hj f)
  refine offer (specialCode hj) (by decide) ?_
  intro p
  have hp : p.2 ∈ L := Classical.byContradiction fun d => w ⟨p.2,d⟩
  rcases inside (j := j) (p := p) hp with t|t|t
  · rw [t]; exact .inr (.inl ⟨B,byDrop,le_rfl⟩)
  · rw [t]; exact .inr (.inl ⟨B,byDrop,f⟩)
  rw [t]; exact .inl le_rfl

set_option maxHeartbeats 1000000 in
/-- Matching after reserving a seat. D can use all ordinary B slots
and each of its members has an alternative. Everyone else can use all rows
outside L. At least k of those voters form G and can also use the AX slots.
One voter in G accepts the special BY slot. -/
lemma assign (hn : n+1 = 2*k) (D G : Finset (Fin n)) (dg : Disjoint D G)
    (large : k ≤ G.card) (L : Finset (Fin k)) (j : Fin k) (hj : j ∈ L)
    (size : L.card = D.card + 1) (R : Fin n → Seat k → Prop)
    (base : ∀ i ∈ D, ∀ p ∈ bases L j, R i p)
    (move : ∀ i ∈ D, ∃ p, p ∉ bases L j ∧ R i p)
    (usual : ∀ i ∉ D, ∀ p : Seat k, p.2 ∉ L → R i p)
    (good : ∀ i ∈ G, ∀ p ∈ arms L, R i p)
    (special : ∃ i ∈ G, R i (false,j)) (s : Seat k) :
    ∃ f : Fin n → Seat k, Function.Injective f ∧ (∀ i, f i ≠ s) ∧ ∀ i, R i (f i) := by
  classical
  let N (i : Fin n) := (univ.erase s).filter (R i)
  have count : (bases L j).card = D.card := by
    rw [bases,card_image_of_injective _ (Prod.mk_right_injective false),
      card_erase_of_mem hj,size] <;> omega
  have hall (U : Finset (Fin n)) : U.card ≤ (U.biUnion N).card := by
    by_contra! hsmall
    let V := insert s (U.biUnion N)
    have hv : V.card ≤ U.card := (card_insert_le s (U.biUnion N)).trans hsmall
    have mem (i) (hi : i ∈ U) (p) (h : R i p) : p ∈ V := by
      by_cases e : p = s
      · exact mem_insert.mpr (.inl e)
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨i,hi,
        mem_filter.mpr ⟨mem_erase.mpr ⟨e,mem_univ _⟩,h⟩⟩)
    by_cases allD : U ⊆ D
    · obtain ⟨i,hi⟩ := card_pos.mp (show 0 < U.card by omega)
      obtain ⟨p,hp,h⟩ := move i (allD hi)
      have sub : insert p (bases L j) ⊆ V := by
        intro q hq
        rcases mem_insert.mp hq with e|m
        · subst q; exact mem i hi _ h
        exact mem i hi _ (base i (allD hi) q m)
      have bd := card_le_card sub
      rw [card_insert_of_notMem hp,count] at bd
      have := card_le_card allD
      omega
    obtain ⟨i,hi,di⟩ := Finset.not_subset.mp allD
    -- Add all of D and all ordinary B slots. A deficit persists, since
    -- meeting D already gave access to all these slots.
    let T := U ∪ D
    let W := V ∪ bases L j
    have wt : W.card ≤ T.card := by
      by_cases sep : Disjoint U D
      · have add := card_union_le V (bases L j)
        rw [count] at add
        change (V ∪ bases L j).card ≤ (U ∪ D).card
        rw [card_union_of_disjoint sep]
        exact add.trans (Nat.add_le_add_right hv _)
      obtain ⟨d,ud,dd⟩ := Finset.not_disjoint_iff.mp sep
      have sub : bases L j ⊆ V := fun p hp => mem d ud p (base d dd p hp)
      change (V ∪ bases L j).card ≤ (U ∪ D).card
      rw [union_eq_left.mpr sub]
      exact hv.trans (card_le_card subset_union_left)
    have cover : (univ : Finset (Seat k)) ⊆ insert (false,j) (W ∪ arms L) := by
      rintro ⟨b,r⟩ _
      by_cases hr : r ∈ L
      · cases b
        · by_cases e : r = j
          · subst r; exact mem_insert_self _ _
          have m : (false,r) ∈ bases L j :=
            mem_image.mpr ⟨r,mem_erase.mpr ⟨e,hr⟩,rfl⟩
          exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ m))
        have m : (true,r) ∈ arms L := mem_image.mpr ⟨r,hr,rfl⟩
        exact mem_insert_of_mem (mem_union_right _ m)
      have m := mem i hi (b,r) (usual i di (b,r) hr)
      exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ m))
    have slots : (univ : Finset (Seat k)).card = 2*k := by simp [Seat]
    by_cases sep : Disjoint U G
    · have tg : Disjoint T G := disjoint_union_left.mpr ⟨sep,dg⟩
      have small : T.card + G.card ≤ n := by
        rw [← card_union_of_disjoint tg]
        simpa using card_le_univ (T ∪ G)
      have sub : insert i D ⊆ T := by
        intro d hd
        rcases mem_insert.mp hd with e|e
        · subst d; exact mem_union_left _ hi
        exact mem_union_right _ e
      have more := card_le_card sub
      rw [card_insert_of_notMem di] at more
      have ax : (arms L).card = D.card + 1 := by
        rw [arms,card_image_of_injective _ (Prod.mk_right_injective true),size]
      have full := (card_le_card cover).trans (card_insert_le _ _)
      have upper := card_union_le W (arms L)
      omega
    obtain ⟨m,mu,mg⟩ := Finset.not_disjoint_iff.mp sep
    have aw : arms L ⊆ W :=
      fun p hp => mem_union_left _ (mem m mu p (good m mg p hp))
    rw [union_eq_left.mpr aw] at cover
    -- Every seat except possibly BY is covered. Equality forces all
    -- voters into T, including the voter in G who accepts BY.
    have near := (card_le_card cover).trans (card_insert_le _ _)
    have top : T.card ≤ n := by simpa using card_le_univ T
    have te : T = univ := eq_univ_of_card T (by rw [Fintype.card_fin]; omega)
    obtain ⟨a,ag,ok⟩ := special
    have ta : a ∈ T := by rw [te]; exact mem_univ _
    have au : a ∈ U := (mem_union.mp ta).resolve_right (fun ad => disjoint_left.mp dg ad ag)
    have sw : (false,j) ∈ W := mem_union_left _ (mem a au _ ok)
    rw [insert_eq_of_mem sw] at cover
    have := card_le_card cover
    omega
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact ⟨f,inj,fun i => (mem_erase.mp (mem_filter.mp (hf i)).1).1,
    fun i => (mem_filter.mp (hf i)).2⟩

end Mix

lemma mixed {n k : ℕ} (hn : n+1 = 2*k) (v : Rank n) (j : Fin k)
    (unanim : ∀ i, v i A < v i BX)
    (many : Big k (fun i => v i B < v i A ∧ v i B < v i AX))
    (marked : ∃ i, v i B < v i A ∧ v i B < v i AX ∧ v i A < v i BY) : Works v j := by
  classical
  let D := univ.filter fun i => v i A < v i B
  let G := univ.filter fun i => v i B < v i A ∧ v i B < v i AX
  have large : k ≤ G.card := many.card
  have dg : Disjoint D G := by
    apply disjoint_left.mpr
    intro i hd hg
    exact (mem_filter.mp hd).2.not_ge (mem_filter.mp hg).2.1.le
  have total : D.card + G.card ≤ n := by
    rw [← card_union_of_disjoint dg]
    simpa using card_le_univ (D ∪ G)
  have enough : D.card ≤ (univ.erase j).card := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨F,sub,num⟩ := exists_subset_card_eq enough
  let L := insert j F
  have hj : j ∈ L := mem_insert_self _ _
  have sz : L.card = D.card + 1 := by
    have ne : j ∉ F := fun m => (mem_erase.mp (sub m)).1 rfl
    change (insert j F).card = D.card + 1
    rw [card_insert_of_notMem ne,num]
  refine ⟨L,false,Mix.assign hn D G dg large L j hj sz
    (fun i p => Mix.Win (v i) L j (cell L false j p)) ?_ ?_ ?_ ?_ ?_⟩
  · intro i hd p hp
    rw [Mix.baseCode hp]
    exact Mix.above hj (mem_filter.mp hd).2.le le_rfl
  · intro i hd
    exact Mix.extra hj (mem_filter.mp hd).2.le (unanim i).le
  · intro i hd p hp
    have a : v i B ≤ v i A :=
      le_of_not_gt fun e => hd (mem_filter.mpr ⟨mem_univ _,e⟩)
    rcases Mix.outside (p := p) hj hp with e|e
    · rw [e]; exact Mix.above hj le_rfl a
    rw [e]; exact Mix.above hj (unanim i).le (a.trans (unanim i).le)
  · intro i hg p hp
    rw [Mix.armCode (j := j) hp]
    exact Mix.strong hj (mem_filter.mp hg).2.2.le
  obtain ⟨i,a,b,c⟩ := marked
  refine ⟨i,mem_filter.mpr ⟨mem_univ _,a,b⟩,?_⟩
  rw [Mix.specialCode hj]
  exact Mix.above hj c.le (a.trans c).le

end EfHand

namespace EfHand
open Finset
variable {n k : ℕ}
namespace Up
variable {u : Code → ℝ} {a c d : Code}
lemma self (u : Code → ℝ) (a : Code) : Pass u a a := Or.inl le_rfl
lemma own (e : Lose a d) (h : u c ≤ u d) : Pass u a c := .inr (.inl ⟨d,e,h⟩)
lemma rival (e : Lose c d) (h : u d ≤ u a) : Pass u a c := .inr (.inr ⟨d,e,h⟩)
lemma ax : Lose AX A := .inl ⟨rfl,rfl⟩
lemma bx : Lose BX B := .inl ⟨rfl,rfl⟩
lemma ay : Lose AY A := .inr ⟨rfl,rfl⟩
lemma byB : Lose BY B := .inr ⟨rfl,rfl⟩
lemma bxy : Lose BXY BX := .inr ⟨rfl,rfl⟩
lemma byx : Lose BXY BY := .inl ⟨rfl,rfl⟩

lemma first (hn : n+1 = 2*k) (v : Rank n) (j : Fin k) (side : More k v A B)
    (h : More k v BX A) (no : ¬Works v j) (r : Fin n) : v r A < v r BX := by
  by_contra! er
  apply no
  refine ticket hn v j BX A AY (.inr (.inr (.inl rfl)))
    (fun i => v i A ≤ v i BX) (fun i => v i B ≤ v i A ∨ v i BX ≤ v i A)
    (fun i => v i BX ≤ v i A)
    h (Big.up side fun _ e => .inl e)
    (fun i => (le_total _ _).imp_right Or.inr) ⟨r,er⟩ (fun i => le_total _ _) ?_ ?_ ?_
  · intro i hi
    exact ⟨self _ _,.inl hi,rival ay hi⟩
  · intro i hi
    exact ⟨hi.elim (rival bx) Or.inl,self _ _,rival ay le_rfl⟩
  intro i hi
  exact ⟨own ay hi,own ay le_rfl,self _ _⟩

lemma notMany (hn : n+1 = 2*k) (v : Rank n) (j : Fin k)
    (unanim : ∀ i, v i A < v i BX) (no : ¬Works v j) :
    ¬Big k (fun i => v i B ≤ v i A ∧ v i BY ≤ v i A) := by
  intro big
  apply no
  refine ticket hn v j A BX BXY (.inr (.inl rfl))
    (fun i => v i B ≤ v i A ∧ v i BY ≤ v i A)
    (fun _ => True) (fun _ => True) big (big.up fun _ _ => trivial)
    (fun _ => .inr trivial) ?_ (fun _ => .inr trivial) ?_ ?_ ?_
  · obtain ⟨i,_⟩ := Big.some hn big
    exact ⟨i,trivial⟩
  · intro i hi
    exact ⟨self _ _,rival bx hi.1,rival byx hi.2⟩
  · exact fun i _ => ⟨.inl (unanim i).le,self _ _,rival bxy le_rfl⟩
  exact fun i _ => ⟨own bxy (unanim i).le,own bxy le_rfl,self _ _⟩

lemma strong (hn : n+1 = 2*k) (v : Rank n) (j : Fin k) (t : More k v AX B)
    (r : Fin n) (hr : v r A < v r BY) (no : ¬Works v j) :
    Big k (fun i => v i B < v i A ∧ v i B < v i AX) := by
  have ng : ¬Big k (fun i => v i A ≤ v i B ∨ v i AX ≤ v i B) := by
    intro h
    apply no
    refine ticket hn v j AX B BY (.inr (.inr (.inr rfl)))
      (fun i => v i B ≤ v i AX) (fun i => v i A ≤ v i B ∨ v i AX ≤ v i B)
      (fun i => v i A ≤ v i BY ∨ v i AX ≤ v i B) t h
      (fun i => (le_total _ _).imp_right Or.inr) ⟨r,.inl hr.le⟩
      (fun i => (le_total _ _).imp_right Or.inr) ?_ ?_ ?_
    · intro i hi
      exact ⟨self _ _,.inl hi,rival byB hi⟩
    · intro i hi
      exact ⟨hi.elim (rival ax) Or.inl,self _ _,rival byB le_rfl⟩
    intro i hi
    exact ⟨hi.elim (rival ax) (own byB),own byB le_rfl,self _ _⟩
  exact other hn ng fun i h =>
    ⟨lt_of_not_ge fun e => h (.inl e),lt_of_not_ge fun e => h (.inr e)⟩

end Up

lemma up (hn : n+1 = 2*k) (v : Rank n) (j : Fin k) (side : More k v A B)
    (h : More k v BX A) (t : More k v AX B) : Works v j := by
  by_contra no
  have u := Up.first hn v j side h no
  have small := Up.notMany hn v j u no
  have cross (P : Fin n → Prop) (hp : Big k P) (w : ∀ i, P i → v i B ≤ v i A) :
      ∃ i, P i ∧ v i A < v i BY := by
    by_contra! ne
    exact small (hp.up fun i hi => ⟨w i hi,ne i hi⟩)
  obtain ⟨r,_,hr⟩ := cross _ side (fun _ e => e)
  have big := Up.strong hn v j t r hr no
  obtain ⟨i,hi,hb⟩ := cross _ big (fun _ e => e.1.le)
  exact no (mixed hn v j u big ⟨i,hi.1,hi.2,hb⟩)

end EfHand

namespace EfHand
open Finset
variable {n k : ℕ}

def reverseCode (x : Code) : Code := (!x.1, x.2)

lemma reverseLose {x y : Code} (h : Lose x y) : Lose (reverseCode x) (reverseCode y) := by
  rcases h with ⟨m,rfl⟩ | ⟨m,rfl⟩
  · exact .inl ⟨m,rfl⟩
  exact .inr ⟨m,rfl⟩

lemma reverseCell (L : Finset (Fin k)) (b : Bool) (j : Fin k) (x : Seat k) :
    reverseCode (cell L b j (flipSeat true x)) = cell Lᶜ (!b) j x := by
  rcases x with ⟨a,r⟩
  cases a <;> cases b <;> by_cases e : r ∈ L <;> simp [reverseCode,cell,flipSeat,e]

lemma reversePass {u : Code → ℝ} {x y : Code} (h : Pass (u ∘ reverseCode) x y) :
    Pass u (reverseCode x) (reverseCode y) := by
  rcases h with h | ⟨w,hw,e⟩ | ⟨w,hw,e⟩
  · exact .inl h
  · exact .inr (.inl ⟨reverseCode w,reverseLose hw,e⟩)
  exact .inr (.inr ⟨reverseCode w,reverseLose hw,e⟩)

lemma reverseWorks (v : Rank n) (j : Fin k)
    (h : Works (fun i => v i ∘ reverseCode) j) : Works v j := by
  obtain ⟨L,b,g⟩ := h
  refine ⟨Lᶜ,!b,fun s => ?_⟩
  obtain ⟨f,hf,ne,hp⟩ := g (flipSeat true s)
  refine ⟨flipSeat true ∘ f,(Function.LeftInverse.injective (twice (k:=k) true)).comp hf,?_,?_⟩
  · intro i e
    exact ne i (by rw [← e]; exact (twice true (f i)).symm)
  intro i p
  rw [← reverseCell L b j _,← reverseCell L b j _,Function.comp_apply,twice]
  exact reversePass (hp i (flipSeat true p))

lemma oriented (hn : n+1 = 2*k) (v : Rank n) (j : Fin k)
    (side : More k v A B) (w : Switch k v) : Works v j := by
  rcases w with ⟨h,t⟩|⟨h,t⟩
  · exact down hn v j side h t
  exact up hn v j side h t

lemma localStep (hn : n+1 = 2*k) (v : Rank n) (j : Fin k)
    (w : Switch k v) : Works v j := by
  by_cases side : More k v A B
  · exact oriented hn v j side w
  apply reverseWorks
  have opp : More k v B A := other hn side fun _ h => le_of_not_ge h
  apply oriented hn _ j opp
  rcases w with ⟨h,t⟩|⟨h,t⟩
  · exact Or.inl ⟨t,h⟩
  exact Or.inr ⟨t,h⟩

end EfHand

namespace EfHand.Lift
open Finset
variable {n k m : ℕ}

abbrev Bag (k m : ℕ) := Finset (Option (Fin k × Fin m))
abbrev Profile (n k m : ℕ) := Fin n → Bag k m → ℝ

def panel (m t : ℕ) (p : Seat k) : Bag k m :=
  (EfCopies.strip m t p).image Option.some

def Same (v : Profile n k m) : Prop :=
  ∀ i t, t ≤ m → ∀ (b : Bool) (j l : Fin k), v i (panel m t (b,j)) = v i (panel m t (b,l))

/-- At the earlier cut the two sides are A and Bx. At the later
cut they are Ax and B. The middle bit records possession of x. -/
def boundary (x : Fin m) (b w : Bool) : ℕ := if b = w then x.val+1 else x.val

def piece (x : Fin m) (r : Fin k) (c : Code) : Bag k m :=
  if c.2.2 then insert none (panel m (boundary x c.1 c.2.1) (c.1,r))
  else panel m (boundary x c.1 c.2.1) (c.1,r)

def rank (v : Profile n k m) (j : Fin k) (x : Fin m) : Rank n :=
  fun i c => v i (piece x j c)

def board (x : Fin m) (L : Finset (Fin k)) (b : Bool) (j : Fin k) (p : Seat k) : Bag k m :=
  piece x p.2 (cell L b j p)

/-- A weak majority exists for either orientation, with ties allowed. -/
lemma majority (hn : n+1 = 2*k) (P Q : Fin n → Prop) (h : ∀ i, P i ∨ Q i) :
    Big k P ∨ Big k Q := by
  classical
  let S := univ.filter P
  let T := univ.filter Q
  have hu : (univ : Finset (Fin n)) ⊆ S ∪ T := by
    intro i _
    rcases h i with a|a
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,a⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,a⟩)
  have count := (card_le_card hu).trans (card_union_le _ _)
  rw [card_univ,Fintype.card_fin] at count
  change k ≤ S.card ∨ k ≤ T.card
  omega

/-- Even at a tie we may orient the two endpoints in opposite directions.
With no switch, a direction valid at zero persists and excludes the other
direction at every positive cut. -/
lemma crossing (hm : 1 ≤ m) (P : ℕ → Bool → Prop)
    (anySide : ∀ t, P t true ∨ P t false)
    (ends : ∀ b, P 0 b → P m (!b)) :
    ∃ x : Fin m, (P x.val true ∧ P (x.val+1) false) ∨
      (P x.val false ∧ P (x.val+1) true) := by
  by_contra no
  obtain ⟨b,hb⟩ : ∃ b, P 0 b :=
    (anySide 0).elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
  have block (t : ℕ) (ht : t < m) (h : P t b) : ¬ P (t+1) (!b) := by
    intro g
    apply no
    refine ⟨⟨t,ht⟩,?_⟩
    cases b
    · exact Or.inr ⟨h,g⟩
    exact Or.inl ⟨h,g⟩
  have either (t : ℕ) : P t b ∨ P t (!b) := by
    cases b
    · exact (anySide t).symm
    exact anySide t
  have persist (t : ℕ) (ht : t ≤ m) : P t b := by
    induction t with
    | zero => exact hb
    | succ t ih =>
      exact (either (t+1)).resolve_right (block t ht (ih (by omega)))
  have bad := block (m-1) (by omega) (persist (m-1) (by omega))
  rw [Nat.sub_add_cancel hm] at bad
  exact bad (ends b hb)

def vote (v : Profile n k m) (j : Fin k) (t : ℕ) (b : Bool) : Prop :=
  Big k (fun i => v i (panel m t (!b,j)) ≤ v i (panel m t (b,j)))

lemma findSwitch (hn : n+1 = 2*k) (hm : 1 ≤ m) (v : Profile n k m) (j : Fin k) :
    ∃ x : Fin m, Switch k (rank v j x) := by
  have anySide (t : ℕ) : vote v j t true ∨ vote v j t false := by
    unfold vote
    exact majority hn _ _ (fun i => le_total _ _)
  have ends (b : Bool) : vote v j 0 b → vote v j m (!b) := by
    intro h
    simpa only [vote,panel,EfCopies.strip_end] using h
  obtain ⟨x,hx⟩ := crossing hm (vote v j) anySide ends
  exact ⟨x,hx⟩

lemma mem_none (x : Fin m) (r : Fin k) (c : Code) :
    none ∈ piece x r c ↔ c.2.2 = true := by
  by_cases e : c.2.2 = true <;> simp [piece,e,panel,mem_image]

lemma mem_some (x : Fin m) (r : Fin k) (c : Code) (g : Fin k × Fin m) :
    some g ∈ piece x r c ↔ g ∈ EfCopies.strip m (boundary x c.1 c.2.1) (c.1,r) := by
  by_cases e : c.2.2 = true <;> simp [piece,e,panel,mem_image]

lemma mem_spare (x : Fin m) (L : Finset (Fin k)) (b : Bool) (j : Fin k) (p : Seat k) :
    none ∈ board x L b j p ↔ p = (b,j) := by
  simp only [board,mem_none,cell,decide_eq_true_eq]

lemma mem_item (x : Fin m) (L : Finset (Fin k)) (b : Bool) (j : Fin k) (p : Seat k)
    (g : Fin k × Fin m) :
    some g ∈ board x L b j p ↔
      g ∈ EfCopies.strip m (if g.1 ∈ L then x.val+1 else x.val) p := by
  rcases p with ⟨a,r⟩
  by_cases e : g.1 = r
  · cases a <;> by_cases h : r ∈ L <;> simp [board,mem_some,cell,boundary,e,h]
  simp [board,mem_some,EfCopies.strip,e]

lemma covers (x : Fin m) (L : Finset (Fin k)) (b : Bool) (j : Fin k)
    (g : Option (Fin k × Fin m)) : ∃! p, g ∈ board x L b j p := by
  cases g with
  | none =>
    exact ⟨(b,j),(mem_spare x L b j _).mpr rfl,fun p h => (mem_spare x L b j p).mp h⟩
  | some g =>
    obtain ⟨p,hp,unique⟩ :=
      EfCopies.sides_cover (if g.1 ∈ L then x.val+1 else x.val) g
    exact ⟨p,(mem_item x L b j p g).mpr hp,
      fun q h => unique q ((mem_item x L b j q g).mp h)⟩

/-- Removing the moving item reverses the increase of a prefix or
shortens a suffix. The spare flag is unchanged. -/
lemma eraseX (x : Fin m) (r : Fin k) (b y : Bool) :
    some (r,x) ∈ piece x r (b,true,y) ∧
      (piece x r (b,true,y)).erase (some (r,x)) = piece x r (b,false,y) := by
  constructor
  · rw [mem_some]
    cases b <;> simp [boundary,EfCopies.strip]
  have e : (EfCopies.strip m (boundary x b true) (b,r)).erase (r,x) =
      EfCopies.strip m (boundary x b false) (b,r) := by
    cases b
    · exact EfCopies.shrink x r
    exact EfCopies.grow x r
  ext g
  cases g with
  | none => simp [mem_none]
  | some g =>
    have h : g ∈ (EfCopies.strip m (boundary x b true) (b,r)).erase (r,x) ↔
        g ∈ EfCopies.strip m (boundary x b false) (b,r) := by rw [e]
    simpa only [mem_erase,ne_eq,Option.some.injEq,mem_some] using h

lemma eraseY (x : Fin m) (r : Fin k) (b w : Bool) :
    none ∈ piece x r (b,w,true) ∧
      (piece x r (b,w,true)).erase none = piece x r (b,w,false) := by
  constructor
  · exact (mem_none _ _ _).mpr rfl
  ext g
  cases g <;> simp [mem_none,mem_some]

lemma realizeLoss (x : Fin m) (r : Fin k) {c d : Code} (h : Lose c d) :
    ∃ g ∈ piece x r c, (piece x r c).erase g = piece x r d := by
  rcases c with ⟨b,w,y⟩
  rcases h with ⟨hw,rfl⟩|⟨hy,rfl⟩
  · change w = true at hw
    subst w
    exact ⟨some (r,x),eraseX x r b y⟩
  change y = true at hy
  subst y
  exact ⟨none,eraseY x r b w⟩

/-- The only bundles whose value is read on a different row have no spare.
They are ordinary strips even after one of the indicated losses. -/
lemma read {v : Profile n k m} (hv : Same v) (x : Fin m) (j r : Fin k) (i : Fin n)
    (c : Code) (locality : c.2.2 = true → r = j) :
    v i (piece x r c) = rank v j x i c := by
  by_cases e : r = j
  · subst r
    rfl
  have hy : c.2.2 ≠ true := fun h => e (locality h)
  have bound : boundary x c.1 c.2.1 ≤ m := by
    unfold boundary
    split
    · exact x.isLt
    exact x.isLt.le
  simpa only [rank,piece,if_neg hy] using hv i _ bound c.1 r j

lemma localCell (L : Finset (Fin k)) (b : Bool) (j : Fin k) (p : Seat k)
    (h : (cell L b j p).2.2 = true) : p.2 = j := by
  have eq : p = (b,j) := of_decide_eq_true h
  rw [eq]

lemma value {v : Profile n k m} (hv : Same v) (x : Fin m) (L : Finset (Fin k))
    (b : Bool) (j : Fin k) (i : Fin n) (p : Seat k) :
    v i (board x L b j p) = rank v j x i (cell L b j p) :=
  read hv x j p.2 i _ (localCell L b j p)

lemma lossValue {v : Profile n k m} (hv : Same v) (x : Fin m) (L : Finset (Fin k))
    (b : Bool) (j : Fin k) (i : Fin n) (p : Seat k) {d : Code}
    (h : Lose (cell L b j p) d) :
    ∃ g ∈ board x L b j p, v i ((board x L b j p).erase g) = rank v j x i d := by
  obtain ⟨g,hg,e⟩ := realizeLoss x p.2 h
  refine ⟨g,hg,?_⟩
  unfold board
  rw [e]
  apply read hv
  intro hd
  apply localCell L b j p
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact hd
  exact (Bool.false_ne_true hd).elim

lemma realizePass {v : Profile n k m} (hv : Same v) (x : Fin m) (L : Finset (Fin k))
    (b : Bool) (j : Fin k) (i : Fin n) (p q : Seat k)
    (h : Pass (rank v j x i) (cell L b j p) (cell L b j q)) :
    v i (board x L b j q) ≤ v i (board x L b j p) ∨
      ∃ g ∈ board x L b j p ∪ board x L b j q,
        v i ((board x L b j q).erase g) ≤ v i ((board x L b j p).erase g) := by
  by_cases ne : p = q
  · subst q
    exact Or.inl le_rfl
  rcases h with h|⟨d,hd,h⟩|⟨d,hd,h⟩
  · left
    rw [value hv x L b j i q,value hv x L b j i p]
    exact h
  · obtain ⟨g,hg,e⟩ := lossValue hv x L b j i p hd
    have out : g ∉ board x L b j q := fun hq => ne ((covers x L b j g).unique hg hq)
    refine Or.inr ⟨g,mem_union_left _ hg,?_⟩
    rw [erase_eq_of_notMem out,e,value hv x L b j i q]
    exact h
  obtain ⟨g,hg,e⟩ := lossValue hv x L b j i q hd
  have out : g ∉ board x L b j p := fun hp => ne ((covers x L b j g).unique hp hg)
  refine Or.inr ⟨g,mem_union_right _ hg,?_⟩
  rw [erase_eq_of_notMem out,e,value hv x L b j i p]
  exact h

end EfHand.Lift

open EfCopies EfHand.Lift in
theorem ef1_common_cut_one_spare {n k m : ℕ} (hn : n+1 = 2*k) (hm : 1 ≤ m)
    (v : Fin n → Finset (Option (Fin k × Fin m)) → ℝ)
    (hv : ∀ i t, t ≤ m → ∀ (b : Bool) (j l : Fin k),
      v i ((strip m t (b,j)).image Option.some) = v i ((strip m t (b,l)).image Option.some)) :
    ∃ A : (Bool × Fin k) → Finset (Option (Fin k × Fin m)),
      (∀ g, ∃! p, g ∈ A p) ∧
      ∀ s : Bool × Fin k, ∃ a : Fin n → Bool × Fin k, Function.Injective a ∧
        (∀ i, a i ≠ s) ∧ ∀ i p,
          v i (A p) ≤ v i (A (a i)) ∨
            ∃ g ∈ A (a i) ∪ A p, v i ((A p).erase g) ≤ v i ((A (a i)).erase g) := by
  let j : Fin k := ⟨0,by omega⟩
  obtain ⟨x,hx⟩ := findSwitch hn hm v j
  obtain ⟨L,b,hw⟩ := EfHand.localStep hn (rank v j x) j hx
  refine ⟨board x L b j,covers x L b j,?_⟩
  intro s
  obtain ⟨a,inj,avoid,pass⟩ := hw s
  exact ⟨a,inj,avoid,fun i p => realizePass hv x L b j i (a i) p (pass i p)⟩
