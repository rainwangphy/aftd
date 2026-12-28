import AFTD.Prelude

/-!
# op_3013_ordered_pulse_packing

Topic: automata   Node: 12f80ef0cd5e

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. IN-3245, experiment 87327. Evaluates order preserving generalizations of the block resets in op_3013_block_concentration. The counting argument is independent of their construction.

Consider a local counter with nondecreasing blank and pulse maps, each advancing at most one site per letter, started at zero. On repetitions of p−1 blanks and a pulse, add a fixed correction less than p, even depending on p, to the first passage time to H. To attain H+e for all E≤e<2E and all periods p in a set P with 0<p≤E/4 and 8(H+2E)p≤Eq whenever p<q in P, the number of counters must be at least E times half the number of periods.
-/

namespace GateWidth.OrderedClock
open Finset
open scoped Classical
set_option maxHeartbeats 1400000

/-- An ordered local upper counter. The wait at the exit may even
be chosen from the period of the input. -/
structure Device where
  blank : ℕ → ℕ
  hit : ℕ → ℕ
  offset : ℕ → ℕ
  mb : Monotone blank
  mh : Monotone hit
  ub : ∀ i, blank i ≤ i+1
  uh : ∀ i, hit i ≤ i+1

namespace Device
variable (g : Device) {p f h H m r n s e E : ℕ}

def coast (q : ℕ) : ℕ → ℕ
  | 0 => q
  | i+1 => g.blank (coast q i)

def beforeBlock (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => g.hit (g.coast (beforeBlock p i) (p-1))

def position (p i : ℕ) := g.coast (g.beforeBlock p i) (p-1)
def traps (H : ℕ) := (range H).filter fun z => g.blank z ≤ z

/-- The word repeats p−1 blanks and one hit, ending with r<p blanks. -/
structure Passage (p H m r : ℕ) : Prop where
  rem : r < p
  endAt : g.coast (g.beforeBlock p m) r = H
  early : ∀ i < m, ∀ j < p, g.coast (g.beforeBlock p i) j < H
  finalBlock : ∀ j < r, g.coast (g.beforeBlock p m) j < H

def covers (H p e : ℕ) :=
  g.offset p < p ∧ ∃ m r, g.Passage p H m r ∧ m*p+r+g.offset p=H+e

lemma single (one : g.Passage p H m r) (two : g.Passage p H n s) : m=n ∧ r=s := by
  rcases lt_trichotomy m n with lt|eq|gt
  · have := two.early m lt r one.rem
    have := one.endAt
    omega
  · subst n
    refine ⟨rfl,?_⟩
    rcases lt_trichotomy r s with lt|eq|gt
    · have := two.finalBlock r lt
      have := one.endAt
      omega
    · exact eq
    have := one.finalBlock s gt
    have := two.endAt
    omega
  have := one.early n gt s two.rem
  have := two.endAt
  omega

lemma coastBound (q j : ℕ) : g.coast q j ≤ q+j := by
  induction j with
  | zero => simp [coast]
  | succ j ih =>
    rw [coast]
    exact (g.ub _).trans (by omega)

lemma coastMono (j : ℕ) {q w : ℕ} (qw : q ≤ w) : g.coast q j ≤ g.coast w j := by
  induction j with
  | zero => exact qw
  | succ j ih => exact g.mb ih

lemma held (j : ℕ) {q z : ℕ} (qz : q ≤ z) (stall : g.blank z ≤ z) : g.coast q j ≤ z := by
  induction j with
  | zero => exact qz
  | succ j ih => exact (g.mb ih).trans stall

lemma advances (q j : ℕ) (up : g.coast q j < g.blank (g.coast q j)) :
    g.coast q j=q+j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [coast] at *
    have inc : g.coast q j < g.blank (g.coast q j) := by
      by_contra! lower
      exact (not_lt_of_ge (g.mb lower)) up
    have := ih inc
    have := g.ub (g.coast q j)
    omega

lemma barrier (ok : g.Passage p H m r) {z : ℕ} (lt : z < H) :
    z+1 < g.hit z + p := by
  have := ok.rem
  by_contra! trap
  have bound (i : ℕ) : g.beforeBlock p i + (p-1) ≤ z := by
    induction i with
    | zero => rw [beforeBlock]; omega
    | succ i ih =>
      have := g.mh ((g.coastBound _ _).trans ih)
      rw [beforeBlock]
      omega
  have := bound m
  have last := g.coastBound (g.beforeBlock p m) r
  rw [ok.endAt] at last
  omega

lemma allTraps (ok : g.Passage p H m r) : (g.traps H).card ≤ m := by
  have sub : g.traps H ⊆ (range m).image (g.position p) := by
    intro z hz
    obtain ⟨lt,stall⟩ := mem_filter.mp hz
    have lt := mem_range.mp lt
    by_contra missing
    have small (i : ℕ) (hi : i ≤ m) : g.beforeBlock p i ≤ z := by
      induction i with
      | zero => rw [beforeBlock]; omega
      | succ i ih =>
        have atHit : g.position p i ≤ z := g.held _ (ih (by omega)) stall
        have ne : g.position p i ≠ z :=
          fun eq => missing (mem_image.mpr ⟨i,mem_range.mpr hi,eq⟩)
        change g.hit (g.position p i) ≤ z
        exact (g.uh _).trans (by omega)
    have last := g.held r (small m le_rfl) stall
    rw [ok.endAt] at last
    omega
  simpa using (card_le_card sub).trans card_image_le

lemma better (ok : g.Passage p H m r) (i : ℕ) (hi : i < m) :
    g.beforeBlock p i < g.beforeBlock p (i+1) := by
  by_contra! low
  have down (j : ℕ) (ij : i ≤ j) :
      g.beforeBlock p (j+1) ≤ g.beforeBlock p j := by
    induction j,ij using Nat.le_induction with
    | base => exact low
    | succ j _ ih => exact g.mh (g.coastMono _ ih)
  have h := down (m-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h
  have bad := (g.coastMono r h).trans_lt (ok.early _ (by omega) _ ok.rem)
  rw [ok.endAt] at bad
  omega

lemma charged (ok : g.Passage p H m r) :
    ((range m).filter (fun i => g.position p i ∈ g.traps H)).card ≤ (g.traps H).card := by
  let S := (range m).filter fun i => g.position p i ∈ g.traps H
  have rising (i j : ℕ) (le : i < j) (up : j < m) : g.position p i < g.position p j := by
    have a : g.beforeBlock p (i+1) ≤ g.beforeBlock p j := by
      induction j,le using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ih => exact (ih (by omega)).trans (g.better ok _ (by omega)).le
    have b := a.trans_lt (g.better ok j up)
    exact lt_of_not_ge (fun ge => (not_lt_of_ge (g.mh ge)) b)
  apply card_le_card_of_injOn (g.position p)
  · exact fun i hi => (mem_filter.mp hi).2
  intro i hi j hj eq
  have ii := mem_range.mp (mem_filter.mp hi).1
  have jj := mem_range.mp (mem_filter.mp hj).1
  exact le_antisymm (le_of_not_gt (fun lt => (rising _ _ lt ii).ne eq.symm))
    (le_of_not_gt (fun lt => (rising _ _ lt jj).ne eq))

lemma delay (ok : g.Passage p H m r) (small : g.Passage f H n s) :
    m*p ≤ H + m*f + (g.traps H).card*p := by
  have fp := ok.rem
  have step (i : ℕ) (hi : i < m) :
      g.beforeBlock p i + p ≤ g.beforeBlock p (i+1) + f +
        if g.position p i ∈ g.traps H then p else 0 := by
    have lt : g.position p i < H := ok.early _ hi _ (by omega)
    by_cases inS : g.position p i ∈ g.traps H
    · rw [if_pos inS]
      have := g.better ok i hi
      omega
    rw [if_neg inS]
    have inc : g.position p i < g.blank (g.position p i) :=
      lt_of_not_ge (fun lo => inS (mem_filter.mpr ⟨mem_range.mpr lt,lo⟩))
    have eq : g.position p i=g.beforeBlock p i+(p-1) := g.advances _ _ inc
    have hb := g.barrier small lt
    change _ ≤ g.hit (g.position p i) + _ + _
    omega
  have acc (i : ℕ) (le : i ≤ m) : i*p ≤ g.beforeBlock p i + i*f +
      ((range i).filter (fun j => g.position p j ∈ g.traps H)).card*p := by
    induction i with
    | zero => simp
    | succ i ih =>
      have st := step i le
      have prev := ih (by omega)
      rw [Nat.succ_mul,Nat.succ_mul,range_add_one,filter_insert]
      split
      · rw [card_insert_of_notMem (by simp),Nat.succ_mul]
        split at st <;> first | contradiction | omega
      split at st <;> first | contradiction | omega
  have final : g.beforeBlock p m ≤ H := by
    by_cases zero : r=0
    · have h := ok.endAt
      rw [zero,coast] at h
      exact h.le
    exact (ok.finalBlock 0 (by omega)).le
  exact (acc m le_rfl).trans (Nat.add_le_add (Nat.add_le_add_right final _)
    (Nat.mul_le_mul_right _ (g.charged ok)))

lemma noThree (pos : 0<p) (cap : 4*p ≤ E) (hh : 0<h)
    (left : 8*((H+2*E)*f) ≤ E*p) (right : 8*((H+2*E)*p) ≤ E*h)
    {a b c : ℕ} (_high : a < 2*E) (lo : E ≤ b) (up : b < 2*E) (top : c < 2*E)
    (one : g.covers H f a) (two : g.covers H p b) (three : g.covers H h c) : False := by
  obtain ⟨_,s,t,small,_⟩ := one
  obtain ⟨op,m,r,mid,me⟩ := two
  obtain ⟨_,k,l,last,ke⟩ := three
  have shift {x y z : ℕ} (yp : 0 < y) (xy : x*y ≤ H+2*E)
      (r : 8*((H+2*E)*z) ≤ E*y) : 8*(x*z) ≤ E := by
    apply Nat.le_of_mul_le_mul_right _ yp
    rw [Nat.mul_assoc 8,Nat.mul_right_comm x z y]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ xy)) r
  have sm := shift pos (by omega : m*p ≤ H+2*E) left
  have lg := shift hh (by omega : k*h ≤ H+2*E) right
  have d := g.delay mid small
  have tr := Nat.mul_le_mul_right p (g.allTraps last)
  have := mid.rem
  omega

end Device

end GateWidth.OrderedClock

open GateWidth.OrderedClock Finset in

theorem op_3013_ordered_pulse_packing (H E : ℕ) (P : Finset ℕ)
    (size : ∀ p ∈ P, 0 < p ∧ 4*p ≤ E)
    (sep : ∀ p ∈ P, ∀ q ∈ P, p < q → 8*((H+2*E)*p) ≤ E*q)
    (S : Finset Device)
    (cover : ∀ p ∈ P, ∀ e, E ≤ e → e < 2*E → ∃ g ∈ S, g.covers H p e) :
    P.card*E ≤ 2*S.card := by
  classical
  let tests := P ×ˢ Ico E (2*E)
  let used := fun g : Device => tests.filter fun x => g.covers H x.1 x.2
  have get {g : Device} {x : ℕ × ℕ} (h : x ∈ used g) :
      x.1 ∈ P ∧ E ≤ x.2 ∧ x.2 < 2*E ∧ g.covers H x.1 x.2 := by
    obtain ⟨p,c⟩ := mem_filter.mp h
    obtain ⟨hp,he⟩ := mem_product.mp p
    exact ⟨hp,(mem_Ico.mp he).1,(mem_Ico.mp he).2,c⟩
  have bound (g : Device) : (used g).card ≤ 2 := by
    let A := (used g).image Prod.fst
    have eq : A.card=(used g).card := by
      apply card_image_of_injOn
      rintro ⟨p,a⟩ ha ⟨q,b⟩ hb e
      change p=q at e
      subst q
      obtain ⟨_,_,_,_,m,r,one,o⟩ := get ha
      obtain ⟨_,_,_,_,n,s,two,t⟩ := get hb
      have z := g.single one two
      dsimp only at o t
      obtain ⟨rfl,rfl⟩ := z
      exact Prod.ext rfl (by dsimp; omega)
    rw [← eq]
    by_cases non : A.Nonempty
    · have inc : A ⊆ {A.min' non,A.max' non} := by
        intro p hp
        have m := A.min'_le p hp
        have n := A.le_max' p hp
        by_contra bad
        simp only [mem_insert,mem_singleton,not_or] at bad
        obtain ⟨x,hx,ex⟩ := mem_image.mp (A.min'_mem non)
        obtain ⟨y,hy,ey⟩ := mem_image.mp hp
        obtain ⟨z,hz,ez⟩ := mem_image.mp (A.max'_mem non)
        obtain ⟨fx,_,tx,cx⟩ := get hx
        obtain ⟨fy,by',ty,cy⟩ := get hy
        obtain ⟨fz,_,tz,cz⟩ := get hz
        have xy : x.1 < y.1 := by omega
        have yz : y.1 < z.1 := by omega
        exact g.noThree (size _ fy).1 (size _ fy).2 (size _ fz).1
          (sep _ fx _ fy xy) (sep _ fy _ fz yz) tx by' ty tz cx cy cz
      exact (card_le_card inc).trans (card_le_two)
    simp [not_nonempty_iff_eq_empty.mp non]
  have sub : tests ⊆ S.biUnion used := by
    intro x hx
    obtain ⟨hp,he⟩ := mem_product.mp hx
    obtain ⟨g,hg,ok⟩ := cover _ hp _ (mem_Ico.mp he).1 (mem_Ico.mp he).2
    exact mem_biUnion.mpr ⟨g,hg,mem_filter.mpr ⟨hx,ok⟩⟩
  calc
    _ = tests.card := by simp [tests,show 2*E-E=E by omega]
    _ ≤ (S.biUnion used).card := card_le_card sub
    _ ≤ ∑ g ∈ S, (used g).card := card_biUnion_le
    _ ≤ ∑ _g ∈ S, 2 := sum_le_sum fun g _ => bound g
    _ = _ := by simp [Nat.mul_comm]
