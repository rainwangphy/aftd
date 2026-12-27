import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourPivotActual
import AFTD.Kb.GameTheoryEconomics.Ef1FourLowerCrossingParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ef1_four_local_crossing_parity

Topic: fair_division   Node: 0216e1a4bbcc

Provenance: helper lemma. OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf . AFTD campaign on four agents, parity method for three common rankings and a two-level observer. An extreme pivot would make all four slots acceptable to the common observer.

On sorted bases with an upper crossing, failure for the three common observers and one binary observer makes the lower crossing indicator orthogonal to every bit array whose lines have zero sum.
-/

namespace EfLocal
open EfBox EfBridge EfLower Finset
set_option maxHeartbeats 2000000

variable {m : ℕ}

/-- Give each mover a destination among the three nonpivot slots. -/
def filled (F : Frame m) (d : New → Slot) (s : Slot) :=
  F.S s ∪ (univ.filter (fun i => d i = s)).image F.L

lemma filled_mem (F : Frame m) (d : New → Slot) (s : Slot) (a : Fin m) :
    a ∈ filled F d s ↔ a ∈ F.S s ∨ ∃ i, d i = s ∧ F.L i = a := by
  simp [filled]

lemma parts (F : Frame m) (d : New → Slot) : partitioned (filled F d) := by
  intro a
  rcases F.cover a with ⟨r,ha⟩|⟨i,rfl⟩
  · refine ⟨r,fun s => ?_⟩
    rw [filled_mem]
    constructor
    · rintro (h|⟨i,_,e⟩)
      · exact F.apart h ha
      exact (F.fresh i r (e.symm ▸ ha)).elim
    rintro rfl
    exact Or.inl ha
  refine ⟨d i,fun s => ?_⟩
  rw [filled_mem]
  constructor
  · rintro (h|⟨j,hj,he⟩)
    · exact (F.fresh i s h).elim
    exact hj.symm.trans (congrArg d (F.inj he))
  intro eq
  exact Or.inr ⟨i,eq.symm,rfl⟩

lemma single (F : Frame m) (d : New → Slot) (inj : Function.Injective d) (i : New) :
    filled F d (d i) = insert (F.L i) (F.S (d i)) := by
  ext a
  rw [filled_mem,mem_insert]
  simp only [inj.eq_iff,exists_eq_left]
  rw [@eq_comm _ (F.L i) a,or_comm]

lemma untouched (F : Frame m) (d : New → Slot) (p : Slot) (avoid : ∀ i, d i ≠ p) :
    filled F d p = F.S p := by
  ext a
  rw [filled_mem]
  simp [avoid]

lemma encoding (F : Frame m) (v : Bag m → ℝ) (x y z p : Slot)
    (t : crossing (fun s => v (F.S s)) (fun i s => v (insert (F.L i) (F.S s))) x y z p) :
    ∃ d : New → Slot, Function.Injective d ∧ (∀ i, d i ≠ p) ∧
      (∀ s, s ≠ p → ∃ i, d i = s) ∧
      ∀ i, across (fun s => v (F.S s)) (fun j s => v (insert (F.L j) (F.S s))) i (d i) p := by
  have table : ∀ x y z p : Slot, x ≠ y → x ≠ z → y ≠ z → x ≠ p → y ≠ p → z ≠ p →
      (∀ i j : New, ![x,y,z] i = ![x,y,z] j → i = j) ∧
      (∀ i : New, ![x,y,z] i ≠ p) ∧
      (∀ s : Slot, s ≠ p → ∃ i : New, ![x,y,z] i = s) := by
    decide +kernel
  obtain ⟨xy,xz,yz,hx,hy,hz⟩ := t
  obtain ⟨a,b,c⟩ := table x y z p xy xz yz (missing hx) (missing hy) (missing hz)
  refine ⟨![x,y,z],fun i j => a i j,b,c,?_⟩
  intro i
  fin_cases i
  · exact hx
  · exact hy
  exact hz

/-- At the least pivot all final bundles are below its score, so a source
can erase its mover. At the greatest pivot erase the rival's mover. -/
lemma middle (F : Frame m) (v : Bag m → ℝ) (h : Bag m → Prop)
    (sorted : StrictMono (fun s => v (F.S s))) (no : ¬ solution v h)
    (x y z p : Slot)
    (t : crossing (fun s => v (F.S s)) (fun i s => v (insert (F.L i) (F.S s))) x y z p) :
    p = 1 ∨ p = 2 := by
  by_contra bad
  have ex : p = 0 ∨ p = 3 :=
    (by decide +kernel : ∀ z : Slot, ¬ (z = 1 ∨ z = 2) → z = 0 ∨ z = 3) p bad
  obtain ⟨d,inj,avoid,hits,turn⟩ := encoding F v x y z p t
  have part := parts F d
  have cmp (s : Slot) : short (filled F d s) (F.S s) ∧
      (s ≤ p → v (F.S p) ≤ v (filled F d s)) ∧
      (p ≤ s → v (filled F d s) ≤ v (F.S p)) := by
    by_cases e : s = p
    · subst s
      rw [untouched F d p avoid]
      exact ⟨Or.inl rfl,fun _ => le_rfl,fun _ => le_rfl⟩
    obtain ⟨i,hi⟩ := hits s e
    subst s
    rw [single F d inj i]
    refine ⟨.inr ⟨F.L i,mem_insert_self _ _,(erase_insert (F.fresh i (d i))).symm⟩,?_,?_⟩
    · intro a
      rcases turn i with l|r
      · exact l.2.le
      exact (r.2.not_ge (sorted.monotone a)).elim
    intro a
    rcases turn i with l|r
    · exact (l.1.not_ge (sorted.monotone a)).elim
    exact r.1.le
  obtain ⟨r,_,hr⟩ := exists_max_image univ (fun s => binary h (filled F d s)) univ_nonempty
  apply no
  apply realize v h _ part r
  intro i j ij
  by_cases ir : i = r
  · rw [if_pos ir,ir]
    exact .inl (hr j (mem_univ j))
  rw [if_neg ir]
  have disj : ∀ a ∈ filled F d i, a ∉ filled F d j := by
    intro a ai aj
    obtain ⟨s,hs⟩ := part a
    exact ij (((hs i).mp ai).trans ((hs j).mp aj).symm)
  by_contra deny
  obtain ⟨l,k⟩ := failed _ _ _ disj deny
  rcases ex with e|e
  · have pi : p ≤ i := e.symm ▸ (show (0 : Slot) ≤ i from Fin.zero_le _)
    have pj : p ≤ j := e.symm ▸ (show (0 : Slot) ≤ j from Fin.zero_le _)
    exact (l _ (cmp i).1).not_ge (((cmp j).2.2 pj).trans (sorted.monotone pi))
  have ip : i ≤ p := by rw [e]; exact (by decide +kernel : ∀ z : Slot, z ≤ 3) i
  have jp : j ≤ p := by rw [e]; exact (by decide +kernel : ∀ z : Slot, z ≤ 3) j
  exact (k _ (cmp j).1).not_ge ((sorted.monotone jp).trans ((cmp i).2.1 ip))

def reorder (F : Frame m) (f : New → New) (inj : Function.Injective f) : Frame m where
  S := F.S
  L := F.L ∘ f
  U := F.U
  inj := F.inj.comp inj
  cover := by
    intro a
    rcases F.cover a with h|⟨i,hi⟩
    · exact .inl h
    obtain ⟨j,rfl⟩ := Finite.surjective_of_injective inj i
    exact .inr ⟨j,hi⟩
  apart := F.apart
  fresh := fun i => F.fresh (f i)
  inside := F.inside
  one := F.one
  keep := F.keep

def targets (p : Slot) : New → Slot := ![0,if p = 1 then 2 else 1,3]

lemma reindex (p : Slot) (hp : p = 1 ∨ p = 2) (d : New → Slot)
    (hits : ∀ s, s ≠ p → ∃ i, d i = s) :
    ∃ f : New → New, Function.Injective f ∧ d (f 0) = 0 ∧
      (p = 1 → d (f 1) = 2) ∧ (p = 2 → d (f 1) = 1) ∧ d (f 2) = 3 := by
  have table : ∀ p : Slot, p = 1 ∨ p = 2 →
      (∀ i, targets p i ≠ p) ∧ (∀ i j, targets p i = targets p j → i = j) := by
    decide +kernel
  obtain ⟨avoid,inj⟩ := table p hp
  choose f hf using fun i => hits (targets p i) (avoid i)
  refine ⟨f,?_,hf 0,?_,?_,hf 2⟩
  · intro i j eq
    exact inj _ _ ((hf i).symm.trans ((congrArg d eq).trans (hf j)))
  · intro eq
    subst p
    exact hf 1
  intro eq
  subst p
  exact hf 1

lemma propagate (F : Frame m) (v : Bag m → ℝ) (h : Bag m → Prop)
    (q : Slot) (hv : Function.Injective v) (sorted : StrictMono (fun s => v (F.S s)))
    (u : up F v q) (no : ¬ solution v h) (x y z p : Slot)
    (t : crossing (fun s => v (F.S s)) (fun i s => v (insert (F.L i) (F.S s))) x y z p)
    (hp : p = 1 ∨ p = 2) :
    spread (fun s => v (F.S s)) (fun i s => v (insert (F.L i) (F.S s))) := by
  obtain ⟨d,_,_,hits,turn⟩ := encoding F v x y z p t
  obtain ⟨f,inj,e0,e1,e2,e3⟩ := reindex p hp d hits
  have lo (i : New) (s : Slot) (e : d i = s) (lt : s < p) :
      v (F.S p) < v (insert (F.L i) (F.S s)) := by
    subst s
    rcases turn i with l|r
    · exact l.2
    exact (r.2.not_ge (sorted lt).le).elim
  have hi (i : New) (s : Slot) (e : d i = s) (lt : p < s) :
      v (insert (F.L i) (F.S s)) < v (F.S p) := by
    subst s
    rcases turn i with l|r
    · exact (l.1.not_ge (sorted lt).le).elim
    exact r.1
  have desc : down (reorder F f inj) v p :=
    ⟨hp,lo _ _ e0 (by rcases hp with rfl|rfl <;> decide),fun e => hi _ _ (e1 e) (by rw [e]; decide),
      fun e => lo _ _ (e2 e) (by rw [e]; decide),hi _ _ e3 (by rcases hp with rfl|rfl <;> decide)⟩
  have all := ef1_four_pivot_actual m (reorder F f inj) v h q p hv sorted u desc no
  intro i
  obtain ⟨j,rfl⟩ := Finite.surjective_of_injective inj i
  exact all j

end EfLocal

open EfBridge EfBox EfLower

theorem ef1_four_local_crossing_parity (m : ℕ) (F : Frame m) (v : Bag m → ℝ)
    (h : Bag m → Prop) (q : Slot) (hv : Function.Injective v)
    (sorted : StrictMono (fun s => v (F.S s)))
    (u : up F v q) (no : ¬ solution v h) (C : Col → Col → Col → Bit)
    (hx : ∀ y z, ∑ x, C x y z = 0) (hy : ∀ x z, ∑ y, C x y z = 0)
    (hz : ∀ x y, ∑ z, C x y z = 0) :
    ∑ x, ∑ y, ∑ z, C x y z *
      indicator (fun s => v (F.S s)) (fun i s => v (insert (F.L i) (F.S s))) x y z = 0 := by
  exact ef1_four_lower_crossing_parity _ _ sorted (EfLocal.middle F v h sorted no)
    (EfLocal.propagate F v h q hv sorted u no) C hx hy hz
