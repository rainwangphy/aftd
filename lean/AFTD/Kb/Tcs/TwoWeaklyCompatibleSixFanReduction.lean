import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.SplitSidesProjectionLossAndSquares
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTriangleStructure
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFiveFanLoss
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSingleExtensionTripleBound

/-!
# two_weakly_compatible_six_fan_reduction

Topic: combinatorics   Node: eeba9e0e369a

Provenance: helper lemma. Reduction for two_weakly_compatible_six_fan_loss, OP-3554. Based on the chain argument of AFTD OP-2807 and experiments 93956 and 93962.

For n ≥ 10, let S be a finite 2-weakly compatible family of subsets of Fin n whose members all omit r. Say U is represented when U or its complement belongs to S. Every set of size at most two including the empty set is represented. On every set T of size 4 or 5, at most two elements have the property that deleting the element from T leaves a represented set. This applies even when T is absent. Suppose the labels x,y,z,a,b,c,r are pairwise distinct and the three sets {x,y,z,a,b}, {x,y,z,a,c} and {x,y,z,b,c} are represented. If each of x,y,z has at least 3n−6 deletion collisions, there exists a SplitSix.Log on S satisfying SplitSix.Ready. In particular after reordering the two triples and choosing an outside marker for each short row, at least 11 of the 41 tests in Log.items hold in each of the three directions.
-/

set_option maxHeartbeats 1600000

namespace SplitSix
open Finset OP2807.Bridge

variable {n : ℕ} {S : Finset (Finset (Fin n))} {f : Fin 6 ↪ Fin n} {m : ℕ → Fin n}

/-- Bits 0 through 5 describe the residual and tag labels. Bit 6 indicates
the presence of one outside label, determined by the row. -/
def core (f : Fin 6 ↪ Fin n) (r : ℕ) :=
  (univ.filter fun i : Fin 6 => r.testBit i.val = true).map f

def row (f : Fin 6 ↪ Fin n) (m : ℕ → Fin n) (r : ℕ) :=
  if r.testBit 6 then insert (m r) (core f r) else core f r

def same (m : ℕ → Fin n) (u v : ℕ) (i j : Fin 4) : Prop :=
  if u.testBit 6 && v.testBit 6 then
    (if i.val == j.val then m u = m v else m u ≠ m v)
  else True

def bitAt (r : ℕ) (i : Fin 4) (p : Fin 10) : Bool :=
  if p.val < 6 then r.testBit p.val else r.testBit 6 && (p.val == 6+i.val)

def localRow (r : ℕ) (i : Fin 4) :=
  univ.filter fun p : Fin 10 => bitAt r i p = true

/-- A relation preserving and reflecting equality of the labels that occur
can be extended to an embedding, using the four spare places. -/
lemma extendConflict (hn : 10 ≤ n) (P : Fin 10 → Fin n → Prop)
    (h : ∀ a x b y, P a x → P b y → (a = b ↔ x = y)) :
    ∃ g : Fin 10 ↪ Fin n, ∀ a x, P a x → g a = x := by
  let D := {z : Fin 10 × Fin n // P z.1 z.2}
  let e := Fin.castLEEmb hn
  have left : Function.Injective (fun z : D => e z.val.1) := by
    intro x y eq
    have t := e.injective eq
    exact Subtype.ext (Prod.ext t ((h _ _ _ _ x.property y.property).mp t))
  have right : Function.Injective (fun z : D => z.val.2) := by
    intro x y eq
    exact Subtype.ext (Prod.ext ((h _ _ _ _ x.property y.property).mpr eq) eq)
  obtain ⟨σ,hs⟩ := Equiv.Perm.exists_extending_pair _ _ left right
  exact ⟨e.trans σ.toEmbedding,fun a x hp => hs ⟨(a,x),hp⟩⟩

lemma same_iff (u v : ℕ) (i j : Fin 4) :
    same m u v i j ↔
    (u.testBit 6 = true → v.testBit 6 = true → (i = j ↔ m u = m v)) := by
  by_cases hu : u.testBit 6 = true <;> by_cases hv : v.testBit 6 = true <;>
    by_cases hi : i = j <;> simp [same,hu,hv,hi,← Fin.ext_iff]

lemma same_self (m : ℕ → Fin n) (u : ℕ) (i : Fin 4) : same m u u i i :=
  (same_iff _ _ _ _).mpr (fun _ _ => iff_of_true rfl rfl)

def fitsSlot (m : ℕ → Fin n) (a b : ℕ × Fin 4) := same m a.1 b.1 a.2 b.2

lemma embedTable (hn : 10 ≤ n) (out : ∀ r, m r ∉ univ.map f)
    (L : List (ℕ × Fin 4)) (h : L.Pairwise (fitsSlot m)) :
    ∃ g : Fin 10 ↪ Fin n, ∀ z ∈ L, row f m z.1 = (localRow z.1 z.2).map g := by
  have : Std.Symm (fitsSlot m) :=
    ⟨fun _ _ e => (same_iff _ _ _ _).mpr fun hu hv =>
      Iff.trans eq_comm (((same_iff _ _ _ _).mp e hv hu).trans eq_comm)⟩
  have all := List.Pairwise.forall_of_forall (fun z _ => show fitsSlot m z z from same_self m z.1 z.2) h
  let P := fun (a : Fin 10) (x : Fin n) =>
    (∃ j : Fin 6, a.val = j.val ∧ x = f j) ∨
    ∃ z ∈ L, z.1.testBit 6 = true ∧ a.val = 6+z.2.val ∧ x = m z.1
  have disj (i : Fin 6) (r : ℕ) : f i ≠ m r :=
    fun e => out r (mem_map.mpr ⟨i,mem_univ _,e⟩)
  have good : ∀ a x b y, P a x → P b y → (a = b ↔ x = y) := by
    rintro a _ b _ (⟨i,ai,rfl⟩|⟨z,hz,r,az,rfl⟩) (⟨j,bj,rfl⟩|⟨w,hw,s,bw,rfl⟩)
    · rw [f.injective.eq_iff]
      omega
    · exact iff_of_false (by omega) (disj _ _)
    · exact iff_of_false (by omega) (disj _ _).symm
    · rw [← (same_iff _ _ _ _).mp (all hz hw) r s]
      omega
  obtain ⟨g,hg⟩ := extendConflict hn P good
  refine ⟨g,?_⟩
  rintro ⟨r,i⟩ hz
  change row f m r = (localRow r i).map g
  ext x
  simp only [row,core,localRow,mem_map,mem_filter,mem_univ,true_and]
  constructor
  · intro hmem
    split at hmem
    · rename_i hr
      rcases mem_insert.mp hmem with rfl|hx
      · let a : Fin 10 := ⟨6+i.val,by omega⟩
        exact ⟨a,by simp [bitAt,a,hr],hg a _ (Or.inr ⟨(r,i),hz,hr,rfl,rfl⟩)⟩
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
      exact ⟨⟨j.val,by omega⟩,by simpa [bitAt,j.isLt] using (mem_filter.mp hj).2,
        hg _ _ (Or.inl ⟨j,rfl,rfl⟩)⟩
    · obtain ⟨j,hj,rfl⟩ := mem_map.mp hmem
      exact ⟨⟨j.val,by omega⟩,by simpa [bitAt,j.isLt] using (mem_filter.mp hj).2,
        hg _ _ (Or.inl ⟨j,rfl,rfl⟩)⟩
  · rintro ⟨a,ha,rfl⟩
    unfold bitAt at ha
    split at ha
    · rename_i ht
      let j : Fin 6 := ⟨a.val,ht⟩
      have hj : g a ∈ (univ.filter fun j : Fin 6 => r.testBit j.val = true).map f :=
        mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,ha⟩,(hg a _ (Or.inl ⟨j,rfl,rfl⟩)).symm⟩
      split
      · exact mem_insert_of_mem hj
      · exact hj
    · simp only [Bool.and_eq_true,beq_iff_eq] at ha
      obtain ⟨hr,hi⟩ := ha
      rw [if_pos hr]
      exact mem_insert.mpr (Or.inl (hg a _ (Or.inr ⟨(r,i),hz,hr,hi,rfl⟩)))

lemma embedRows (hn : 10 ≤ n) (out : ∀ r, m r ∉ univ.map f)
    (u v w t : ℕ) (i j k l : Fin 4)
    (uv : same m u v i j) (uw : same m u w i k) (ut : same m u t i l)
    (vw : same m v w j k) (vt : same m v t j l) (wt : same m w t k l) :
    ∃ g : Fin 10 ↪ Fin n, row f m u = (localRow u i).map g ∧
      row f m v = (localRow v j).map g ∧ row f m w = (localRow w k).map g ∧
      row f m t = (localRow t l).map g := by
  obtain ⟨g,h⟩ := embedTable hn out [(u,i),(v,j),(w,k),(t,l)] (by
    simp [List.pairwise_cons,fitsSlot,uv,uw,ut,vw,vt,wt])
  exact ⟨g,h (u,i) (by simp),h (v,j) (by simp),h (w,k) (by simp),h (t,l) (by simp)⟩

/-- Orient a represented split toward its two anchors and the private label. -/
lemma orientConflict {U : Finset (Fin n)} {p q a b c d : Fin n} (h : Side S U)
    (hq : q ∈ U ↔ p ∈ U) (ha : a ∈ U ↔ p ∈ U)
    (hb : b ∈ U ↔ p ∉ U) (hc : c ∈ U ↔ p ∉ U) (hd : d ∈ U ↔ p ∉ U) :
    ∃ V, Side S V ∧ p ∈ V ∧ q ∈ V ∧ a ∈ V ∧ b ∉ V ∧ c ∉ V ∧ d ∉ V := by
  by_cases hp : p ∈ U
  · exact ⟨U,h,hp,hq.mpr hp,ha.mpr hp,fun t => hb.mp t hp,
      fun t => hc.mp t hp,fun t => hd.mp t hp⟩
  · refine ⟨Uᶜ,h.flip,mem_compl.mpr hp,mem_compl.mpr (mt hq.mp hp),
      mem_compl.mpr (mt ha.mp hp),?_,?_,?_⟩
    · exact fun t => mem_compl.mp t (hb.mpr hp)
    · exact fun t => mem_compl.mp t (hc.mpr hp)
    · exact fun t => mem_compl.mp t (hd.mpr hp)

def oneCheck (u : ℕ) (i : Fin 4) (p q a b c d : Fin 10) : Bool :=
  let b₀ := bitAt u i p
  (bitAt u i q == b₀) && (bitAt u i a == b₀) &&
    (bitAt u i b == !b₀) && (bitAt u i c == !b₀) && (bitAt u i d == !b₀)

def fourCheck (u v w t : ℕ) (i j k l : Fin 4) (p q a b c d : Fin 10) : Bool :=
  (p.val != q.val) && oneCheck u i p q a b c d && oneCheck v j p q b a c d &&
    oneCheck w k p q c a b d && oneCheck t l p q d a b c

lemma sideOfCheck (g : Fin 10 ↪ Fin n) {u : ℕ} {i : Fin 4} {p q a b c d : Fin 10}
    (h : Side S ((localRow u i).map g)) (e : oneCheck u i p q a b c d = true) :
    ∃ V, Side S V ∧ g p ∈ V ∧ g q ∈ V ∧ g a ∈ V ∧ g b ∉ V ∧ g c ∉ V ∧ g d ∉ V := by
  simp only [oneCheck,Bool.and_eq_true,beq_iff_eq] at e
  obtain ⟨⟨⟨⟨hq,ha⟩,hb⟩,hc⟩,hd⟩ := e
  apply orientConflict h
  all_goals simp [localRow,hq,ha,hb,hc,hd]

lemma fourBad (hn : 10 ≤ n) (ok : split_sides_two_weakly_compatible S)
    (out : ∀ r, m r ∉ univ.map f) (u v w t : ℕ) (i j k l : Fin 4)
    (p q a b c d : Fin 10) (check : fourCheck u v w t i j k l p q a b c d = true)
    (uv : same m u v i j) (uw : same m u w i k) (ut : same m u t i l)
    (vw : same m v w j k) (vt : same m v t j l) (wt : same m w t k l)
    (hu : Side S (row f m u)) (hv : Side S (row f m v))
    (hw : Side S (row f m w)) (ht : Side S (row f m t)) : False := by
  obtain ⟨g,eu,ev,ew,et⟩ := embedRows hn out u v w t i j k l uv uw ut vw vt wt
  rw [eu] at hu
  rw [ev] at hv
  rw [ew] at hw
  rw [et] at ht
  simp only [fourCheck,Bool.and_eq_true,bne_iff_ne] at check
  obtain ⟨⟨⟨⟨pq,cu⟩,cv⟩,cw⟩,ct⟩ := check
  obtain ⟨A,hA,pa,qa,aa,ba,ca,da⟩ := sideOfCheck g hu cu
  obtain ⟨B,hB,pb,qb,bb,ab,cb,db⟩ := sideOfCheck g hv cv
  obtain ⟨C,hC,pc,qc,cc,ac,bc,dc⟩ := sideOfCheck g hw cw
  obtain ⟨D,hD,pd,qd,dd,ad,bd,cd⟩ := sideOfCheck g ht ct
  exact four ok (g.injective.ne (show p ≠ q by omega)) hA hB hC hD
    pa pb pc pd qa qb qc qd aa ab ac ad ba bb bc bd ca cb cc cd da db dc dd

def threeCheck (u v w : ℕ) (i j k : Fin 4) : Bool :=
  let A := localRow u i
  let B := localRow v j
  let C := localRow w k
  decide (3 ≤ A.card ∧ A.card ≤ 4 ∧ B.card = A.card ∧ C.card = A.card ∧
    (A ∪ B ∪ C).card = A.card + 1 ∧ A ≠ B ∧ A ≠ C ∧ B ≠ C)

lemma erasedConflict {T A : Finset (Fin n)} (h : A ⊆ T) (hs : T.card = A.card + 1) :
    ∃ a ∈ T, T.erase a = A := by
  have nsub : ¬ T ⊆ A := by
    intro t
    have := card_le_card t
    omega
  obtain ⟨a,ha,hna⟩ := not_subset.mp nsub
  refine ⟨a,ha,(eq_of_subset_of_card_le (show A ⊆ T.erase a from ?_) ?_).symm⟩
  · exact fun _ hb => mem_erase.mpr ⟨ne_of_mem_of_not_mem hb hna,h hb⟩
  · rw [card_erase_of_mem ha]
    omega

lemma dropsConflict (lower : ∀ T : Finset (Fin n), 4 ≤ T.card → T.card ≤ 5 →
      (T.filter fun i => T.erase i ∈ S ∨ (T.erase i)ᶜ ∈ S).card ≤ 2)
    (A B C : Finset (Fin n)) (hA : Side S A) (hB : Side S B) (hC : Side S C)
    (hs : 3 ≤ A.card ∧ A.card ≤ 4 ∧ B.card = A.card ∧ C.card = A.card ∧
      (A ∪ B ∪ C).card = A.card + 1 ∧ A ≠ B ∧ A ≠ C ∧ B ≠ C) : False := by
  obtain ⟨lo,hi,hb,hc,hT,ab,ac,bc⟩ := hs
  let T := A ∪ B ∪ C
  change T.card = A.card + 1 at hT
  obtain ⟨a,ha,ea⟩ := erasedConflict (show A ⊆ T from
    subset_union_left.trans subset_union_left) hT
  obtain ⟨b,hb',eb⟩ := erasedConflict (show B ⊆ T from
    subset_union_right.trans subset_union_left) (by rw [hb,hT])
  obtain ⟨c,hc',ec⟩ := erasedConflict (show C ⊆ T from subset_union_right) (by rw [hc,hT])
  have nab : a ≠ b := fun e => ab (ea.symm.trans (e.symm ▸ eb))
  have nac : a ≠ c := fun e => ac (ea.symm.trans (e.symm ▸ ec))
  have nbc : b ≠ c := fun e => bc (eb.symm.trans (e.symm ▸ ec))
  have sub : ({a,b,c} : Finset (Fin n)) ⊆ T.filter (fun i => T.erase i ∈ S ∨ (T.erase i)ᶜ ∈ S) := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact mem_filter.mpr ⟨ha,ea.symm ▸ hA⟩
    · exact mem_filter.mpr ⟨hb',eb.symm ▸ hB⟩
    · exact mem_filter.mpr ⟨hc',ec.symm ▸ hC⟩
  have bound := (card_le_card sub).trans (lower T (by omega) (by omega))
  simp [nab,nac,nbc] at bound

lemma threeBad (hn : 10 ≤ n)
    (lower : ∀ T : Finset (Fin n), 4 ≤ T.card → T.card ≤ 5 →
      (T.filter fun i => T.erase i ∈ S ∨ (T.erase i)ᶜ ∈ S).card ≤ 2)
    (out : ∀ r, m r ∉ univ.map f) (u v w : ℕ) (i j k : Fin 4)
    (check : threeCheck u v w i j k = true)
    (uv : same m u v i j) (uw : same m u w i k) (vw : same m v w j k)
    (hu : Side S (row f m u)) (hv : Side S (row f m v))
    (hw : Side S (row f m w)) : False := by
  obtain ⟨g,eu,ev,ew,_⟩ := embedRows hn out u v w w i j k k uv uw uw vw vw (same_self _ _ _)
  rw [eu] at hu
  rw [ev] at hv
  rw [ew] at hw
  apply dropsConflict lower _ _ _ hu hv hw
  unfold threeCheck at check
  simpa only [card_map,← map_union,Ne,map_inj] using of_decide_eq_true check

end SplitSix

namespace SplitSix
open Finset OP2807.Bridge
variable {n : ℕ}

structure Log (n : ℕ) where
  S : Finset (Finset (Fin n))
  f : Fin 6 ↪ Fin n
  m : ℕ → Fin n

def Log.hit (d : Log n) (u : ℕ) : Prop := Side d.S (row d.f d.m u)
def Log.edge (d : Log n) (u v : ℕ) : Prop := d.hit u ∧ d.hit v
def Log.eq (d : Log n) (u v : ℕ) : Prop := d.m u = d.m v
def masks (i j k t : ℕ) := [t+i, t+i+j, t+i+k, t+7]
def Log.absent (d : Log n) (i j k t : ℕ) : Prop :=
  ¬ ∃ u ∈ masks i j k t, d.hit u
def Log.tight (d : Log n) (i j k : ℕ) : Prop :=
  ∃ a, ∀ t ∈ [72,80,96], (∃ u ∈ masks i j k t, d.hit u) ∧
    ∀ u ∈ masks i j k t, d.hit u → d.m u = a
def Log.single (d : Log n) (i j k t : ℕ) : List Prop :=
  [d.hit (t+i+j), d.hit (t+i+k), d.edge (t+j+k) (t+7)]
def Log.ends (d : Log n) (i j k t : ℕ) : List Prop :=
  [d.hit (t+i), d.edge (t+j) (t+j+i), d.edge (t+k) (t+k+i), d.hit (t+k+j)]
def Log.mixed (d : Log n) (i j k t : ℕ) : List Prop :=
  [d.hit (t+i), d.edge (t+j) (t+j+i), d.edge (t+k) (t+k+i), d.edge (t+j+k) (t+7),
   d.absent i j k t]

def Log.items (d : Log n) (i j k : ℕ) : List Prop :=
  [d.tight i j k, d.hit 7] ++ d.single i j k 8 ++ d.single i j k 16 ++
  d.single i j k 32 ++ d.single i j k 64 ++ d.ends i j k 48 ++ d.ends i j k 40 ++
  d.ends i j k 24 ++ d.mixed i j k 72 ++ d.mixed i j k 80 ++ d.mixed i j k 96

open scoped Classical in
noncomputable def bit (p : Prop) : ℕ := if p then 1 else 0
noncomputable def count (l : List Prop) : ℕ := (l.map bit).sum
lemma bit_le (p : Prop) : bit p ≤ 1 := by unfold bit; split <;> simp
lemma yes {p : Prop} (h : p) : bit p = 1 := by simp [bit,h]
lemma no {p : Prop} (h : ¬p) : bit p = 0 := by simp [bit,h]
lemma count_cons (p : Prop) (l : List Prop) : count (p::l) = bit p + count l := by
  simp [count]
lemma count_le (l : List Prop) : count l ≤ l.length := by
  induction l with
  | nil => simp [count]
  | cons p l ih => rw [count_cons,List.length_cons]; have := bit_le p; omega

def Log.tailOf (d : Log n) (i j k a : ℕ) := (d.items i j k).reverse.drop (41-a)
def Log.q (d : Log n) (i j k a b : ℕ) := b ≤ count (d.tailOf i j k a)

def Log.normal (d : Log n) : Prop :=
  (∀ t ∈ [48,40,24], ∀ i ∈ [1,2,4], d.hit (t+i) → d.hit 49) ∧
  (∀ t ∈ [48,40,24], ∀ i ∈ [1,2,4], ∀ j ∈ [1,2,4], i ≠ j →
    d.hit (t+i) → d.hit (t+i+j) → d.hit 51)

structure Ready (d : Log n) : Prop where
  hn : 10 ≤ n
  ok : split_sides_two_weakly_compatible d.S
  lower : ∀ T : Finset (Fin n), 4 ≤ T.card → T.card ≤ 5 →
      (T.filter fun i => T.erase i ∈ d.S ∨ (T.erase i)ᶜ ∈ d.S).card ≤ 2
  out : ∀ u, d.m u ∉ univ.map d.f
  ab : d.hit 31
  ac : d.hit 47
  bc : d.hit 55
  norm : d.normal
  x : 11 ≤ count (d.items 1 2 4)
  y : 11 ≤ count (d.items 2 1 4)
  z : 11 ≤ count (d.items 4 1 2)

lemma rule1 (p : Prop) (l : List Prop) (b : ℕ)
    (h : b+2 ≤ count (p::l)) (_ : ¬ b+2 ≤ count l) (t : ¬ b+1 ≤ count l) : False := by
  rw [count_cons] at h
  have := bit_le p
  omega
lemma rule2 (p : Prop) (l : List Prop) (b : ℕ)
    (h : b+1 ≤ count (p::l)) (s : ¬ b+1 ≤ count l) (t : ¬ p) : False := by
  rw [count_cons,no t] at h
  omega
lemma rule3 (p : Prop) (l : List Prop) (b : ℕ) (len : l.length = b+1)
    (h : b+2 ≤ count (p::l)) (t : ¬ b+1 ≤ count l) : False :=
  rule1 p l b h (by have := count_le l; omega) t
lemma rule4 (p : Prop) (l : List Prop) (b : ℕ) (len : l.length = b)
    (h : b+1 ≤ count (p::l)) (t : ¬ p) : False :=
  rule2 p l b h (by have := count_le l; omega) t

variable (d : Log n)
lemma edgeL (u v : ℕ) (h : d.edge u v) (g : ¬ d.hit u) : False := g h.1
lemma edgeR (u v : ℕ) (h : d.edge u v) (g : ¬ d.hit v) : False := g h.2
lemma noHit (i j k t u : ℕ) (h : decide (u ∈ masks i j k t) = true)
    (a : d.absent i j k t) (b : d.hit u) : False := a ⟨u,of_decide_eq_true h,b⟩
lemma needsHit (i j k t : ℕ) (h : decide (t ∈ [72,80,96]) = true)
    (a : d.tight i j k) (b : d.absent i j k t) : False := by
  obtain ⟨_,hw⟩ := a
  exact b (hw t (of_decide_eq_true h)).1

lemma forceEq (i j k t s u v : ℕ)
    (h : decide (t ∈ [72,80,96] ∧ s ∈ [72,80,96] ∧
      u ∈ masks i j k t ∧ v ∈ masks i j k s) = true)
    (a : d.tight i j k) (b : d.hit u) (c : d.hit v) (e : ¬ d.eq u v) : False := by
  obtain ⟨_,hw⟩ := a
  obtain ⟨ht,hs,hu,hv⟩ := of_decide_eq_true h
  exact e (((hw t ht).2 u hu b).trans ((hw s hs).2 v hv c).symm)

lemma useOne (h : Ready d) (t i : ℕ) (r : decide (t ∈ [48,40,24] ∧ i ∈ [1,2,4]) = true)
    (u : d.hit (t+i)) (b : ¬ d.hit 49) : False :=
  b (h.norm.1 t (of_decide_eq_true r).1 i (of_decide_eq_true r).2 u)
lemma useTwo (h : Ready d) (t i j : ℕ)
    (r : decide (t ∈ [48,40,24] ∧ i ∈ [1,2,4] ∧ j ∈ [1,2,4] ∧ i ≠ j) = true)
    (u : d.hit (t+i)) (v : d.hit (t+i+j)) (b : ¬ d.hit 51) : False := by
  obtain ⟨ht,hi,hj,ne⟩ := of_decide_eq_true r
  exact b (h.norm.2 t ht i hi j hj ne u v)

lemma tri1 (a b c : ℕ) (x : d.eq a b) (y : d.eq b c) (z : ¬d.eq a c) : False :=
  z (Eq.trans x y)
lemma tri2 (a b c : ℕ) (x : d.eq a c) (y : d.eq b c) (z : ¬d.eq a b) : False :=
  z (Eq.trans x (Eq.symm y))
lemma tri3 (a b c : ℕ) (x : d.eq a b) (y : d.eq a c) (z : ¬d.eq b c) : False :=
  z (Eq.trans (Eq.symm x) y)

lemma fullQ (i j k : ℕ) (h : 11 ≤ count (d.items i j k))
    (b : ¬ d.q i j k 41 11) : False := by
  apply b
  simpa [Log.q,Log.tailOf,count] using h
end SplitSix

namespace SplitSix
open Finset SplitPuncture OP2807.Bridge SplitFive

variable {m n : ℕ}

lemma shrink_quint (g : Fin m ↪ Fin n) {z : Fin n} (out : ∀ i, g i ≠ z)
    {S : Finset (Finset (Fin n))} (x y a b : Fin m) (h : Side S {g x,g y,z,g a,g b}) :
    Side (S.image (shrink g)) {x,y,a,b} := by
  have e : shrink g {g x,g y,z,g a,g b} = {x,y,a,b} := by
    ext i
    simp only [mem_shrink,mem_insert,mem_singleton,g.injective.eq_iff,out i,false_or]
  rw [← e]
  rcases h with h|h
  · exact Or.inl (mem_image_of_mem _ h)
  refine Or.inr (mem_image.mpr ⟨_,h,?_⟩)
  ext i
  simp only [mem_shrink,mem_compl]

lemma shrink_double_face (g : Fin m ↪ Fin n) {z : Fin n}
    (out : ∀ i, g i ≠ z) (cov : ∀ j, j ≠ z → ∃ i, g i = j)
    (S : Finset (Finset (Fin n))) (x y : Fin m) :
    (face (del (del S z) (g y)) (g x)).card ≤
      (face (del (S.image (shrink g)) y) x).card := by
  have comm : del (del S z) (g y) = del (del S (g y)) z := by
    unfold del
    rw [image_image,image_image]
    apply image_congr
    intro U _
    ext j
    simp only [Function.comp_apply, mem_erase]
    tauto
  have proj : del (S.image (shrink g)) y = (del S (g y)).image (shrink g) := by
    unfold del
    rw [image_image,image_image]
    apply image_congr
    intro U _
    ext j
    simp only [Function.comp_apply,mem_shrink,mem_erase,ne_eq,g.injective.eq_iff]
  rw [comm,proj]
  exact shrink_face g out cov _ _

set_option maxHeartbeats 1000000 in
lemma six_lift {n : ℕ} (S : Finset (Finset (Fin n))) (x y z a b c r : Fin n)
    (ok : split_sides_two_weakly_compatible S) (norm : ∀ U ∈ S, r ∉ U)
    (nd : [x,y,z,a,b,c,r].Nodup)
    (ab : Side S {x,y,z,a,b}) (ac : Side S {x,y,z,a,c}) (bc : Side S {x,y,z,b,c}) :
    (face (del (del S z) y) x).card ≤ 3*n-12 ∧
    ((face (del (del S z) y) x).card = 3*n-12 →
      ∃ d : Fin n, d ∉ ({x,y,z,a,b,c} : Finset (Fin n)) ∧
        ∀ p ∈ ({a,b,c} : Finset (Fin n)), Side S {x,d,p} ∨ Side S {x,y,d,p} ∨
          Side S {x,z,d,p} ∨ Side S {x,y,z,d,p}) := by
  cases n with
  | zero => exact Fin.elim0 x
  | succ m =>
    let f : Fin m ↪ Fin (m+1) := ⟨z.succAbove,Fin.succAbove_right_injective⟩
    have out (i : Fin m) : f i ≠ z := Fin.succAbove_ne z i
    have cov (j : Fin (m+1)) (w : j ≠ z) : ∃ i, f i = j := Fin.exists_succAbove_eq w
    simp at nd
    obtain ⟨X,rfl⟩ := cov x (by grind)
    obtain ⟨Y,rfl⟩ := cov y (by grind)
    obtain ⟨A,rfl⟩ := cov a (by grind)
    obtain ⟨B,rfl⟩ := cov b (by grind)
    obtain ⟨C,rfl⟩ := cov c (by grind)
    obtain ⟨R,rfl⟩ := cov r (by grind)
    have nod : [X,Y,A,B,C,R].Nodup := by
      simp only [f.injective.eq_iff] at nd
      simp
      exact ⟨⟨nd.1.1,nd.1.2.2⟩,nd.2.1.2,nd.2.2.2⟩
    have root : ∀ U ∈ S.image (shrink f), R ∉ U := by
      intro U hU
      obtain ⟨V,hV,rfl⟩ := mem_image.mp hU
      exact fun e => norm V hV ((mem_shrink f V R).mp e)
    obtain ⟨le,eq⟩ := five_lift (S.image (shrink f)) X Y A B C R
      (shrink_compat f ok) root nod (shrink_quint f out X Y A B ab)
      (shrink_quint f out X Y A C ac) (shrink_quint f out X Y B C bc)
    have lower := shrink_double_face f out cov S X Y
    refine ⟨by omega,?_⟩
    intro cost
    obtain ⟨d,hd,hdp⟩ := eq (by omega)
    refine ⟨f d,?_,?_⟩
    · simpa only [mem_insert,mem_singleton,f.injective.eq_iff,out d,false_or] using hd
    · intro p hp
      have pre : ∃ P ∈ ({A,B,C} : Finset (Fin m)), f P = p := by
        simp only [mem_insert,mem_singleton] at hp
        rcases hp with rfl|rfl|rfl
        · exact ⟨A,by simp,rfl⟩
        · exact ⟨B,by simp,rfl⟩
        · exact ⟨C,by simp,rfl⟩
      obtain ⟨P,hP,rfl⟩ := pre
      rcases hdp P hP with h|h
      · have t := lift_side f out cov _ h
        rw [map_insert,map_insert,map_singleton,insert_comm z (f X)] at t
        exact t.elim Or.inl (fun u => Or.inr (Or.inr (Or.inl u)))
      · have t := lift_side f out cov _ h
        rw [map_insert,map_insert,map_insert,map_singleton,insert_comm z (f X),
          insert_comm z (f Y)] at t
        exact Or.inr (t.elim Or.inl (fun u => Or.inr (Or.inr u)))

end SplitSix

namespace SplitSix
open Finset OP2807.Bridge SplitPuncture

def Normal {n : ℕ} (S : Finset (Finset (Fin n))) (x y _a b c : Fin n)
    (I P : Finset (Fin n)) : Prop :=
  (∀ t ∈ P, ∀ i ∈ I, Side S (insert i (P.erase t)) → Side S {x,b,c}) ∧
  (∀ t ∈ P, ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
    Side S (insert i (P.erase t)) → Side S (insert j (insert i (P.erase t))) →
    Side S {x,y,b,c})

/-- Give first priority to an endpoint containing both successive steps.
If none exists, put a single step first whenever one exists. -/
lemma normalize {n : ℕ} (S : Finset (Finset (Fin n))) (x y z a b c r : Fin n)
    (nd : [x,y,z,a,b,c,r].Nodup) :
    ∃ X Y Z A B C : Fin n, [X,Y,Z,A,B,C,r].Nodup ∧
      ({X,Y,Z} : Finset (Fin n)) = {x,y,z} ∧ ({A,B,C} : Finset (Fin n)) = {a,b,c} ∧
      Normal S X Y A B C {X,Y,Z} {A,B,C} := by
  let I : Finset (Fin n) := {x,y,z}
  let P : Finset (Fin n) := {a,b,c}
  have sz : I.card = 3 ∧ P.card = 3 := by
    simp at nd
    exact ⟨card_eq_three.mpr ⟨x,y,z,by grind,by grind,by grind,rfl⟩,
      card_eq_three.mpr ⟨a,b,c,by grind,by grind,by grind,rfl⟩⟩
  let one := ∃ t ∈ P, ∃ i ∈ I, Side S (insert i (P.erase t))
  let two := ∃ t ∈ P, ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧
    Side S (insert i (P.erase t)) ∧ Side S (insert j (insert i (P.erase t)))
  have pick : ∃ X ∈ I, ∃ Y ∈ I, ∃ A ∈ P, X ≠ Y ∧
      (one → Side S (insert X (P.erase A))) ∧
      (two → Side S (insert Y (insert X (P.erase A)))) := by
    by_cases h : two
    · obtain ⟨t,ht,i,hi,j,hj,ij,u,v⟩ := h
      exact ⟨i,hi,j,hj,t,ht,ij,fun _ => u,fun _ => v⟩
    by_cases k : one
    · obtain ⟨t,ht,i,hi,u⟩ := k
      obtain ⟨j,hj,_,_,_,ji,_⟩ := SplitFive.others sz.1 hi
      exact ⟨i,hi,j,hj,t,ht,ji.symm,fun _ => u,fun e => (h e).elim⟩
    have xy : x ≠ y := by simp at nd; grind
    exact ⟨x,by simp [I],y,by simp [I],a,by simp [P],xy,
      fun e => (k e).elim,fun e => (h e).elim⟩
  obtain ⟨X,hX,Y,hY,A,hA,xy,h₁,h₂⟩ := pick
  have hy : Y ∈ I.erase X := mem_erase.mpr ⟨xy.symm,hY⟩
  obtain ⟨Z,hZ⟩ := card_eq_one.mp
    (show ((I.erase X).erase Y).card = 1 by
      rw [card_erase_of_mem hy,card_erase_of_mem hX,sz.1])
  obtain ⟨B,C,_,hBC⟩ := card_eq_two.mp
    (show (P.erase A).card = 2 by rw [card_erase_of_mem hA,sz.2])
  have ei : ({X,Y,Z} : Finset (Fin n)) = I := by
    rw [← hZ,insert_erase hy,insert_erase hX]
  have ep : ({A,B,C} : Finset (Fin n)) = P := by
    rw [← hBC,insert_erase hA]
  have group (u v w d e f g : Fin n) :
      [u,v,w,d,e,f,g].toFinset = ({u,v,w} : Finset (Fin n)) ∪ {d,e,f} ∪ {g} := by
    ext s
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      mem_union, mem_insert, mem_singleton, or_assoc]
  refine ⟨X,Y,Z,A,B,C,?_,ei,ep,?_⟩
  · apply Multiset.coe_nodup.mp
    apply Multiset.toFinset_card_eq_card_iff_nodup.mp
    change [X,Y,Z,A,B,C,r].toFinset.card = 7
    have eq : [X,Y,Z,A,B,C,r].toFinset = [x,y,z,a,b,c,r].toFinset := by
      rw [group,group,ei,ep]
    rw [eq]
    exact List.toFinset_card_of_nodup nd
  · rw [ei,ep]
    constructor
    · intro t ht i hi u
      rw [← hBC]
      exact h₁ ⟨t,ht,i,hi,u⟩
    · intro t ht i hi j hj ij u v
      rw [← hBC,insert_comm X Y]
      exact h₂ ⟨t,ht,i,hi,j,hj,ij,u,v⟩

end SplitSix

namespace SplitSix
open Finset OP2807.Bridge SplitPuncture

variable {n : ℕ} {S : Finset (Finset (Fin n))}
  {A P I U B C D : Finset (Fin n)} {x y z r a b c : Fin n}

structure Frame (S : Finset (Finset (Fin n))) (x y z r : Fin n)
    (I P A : Finset (Fin n)) : Prop where
  big : 10 ≤ n
  ok : split_sides_two_weakly_compatible S
  root : ∀ U ∈ S, r ∉ U
  per : ∀ U : Finset (Fin n), U.card ≤ 2 → Side S U
  distinct : [x,y,z,r].Nodup
  xyz : I = {x,y,z}
  sep : Disjoint I P
  outside : A = (I ∪ P)ᶜ
  fan : Fan S A P

def turn (I B : Finset (Fin n)) := Iᶜ \ B
def rootAt (r : Fin n) (I B : Finset (Fin n)) :=
  if r ∈ B then turn I B else B

lemma oriented (hr : r ∉ I) (dis : Disjoint I B) :
    rootAt r I (turn I B) = rootAt r I B := by
  by_cases u : r ∈ B
  · simp [rootAt,turn,hr,u]
  have t : turn I (turn I B) = B := by
    ext i
    have g : i ∈ B → i ∉ I := fun h => disjoint_left.mp dis.symm h
    simp only [turn,mem_sdiff,mem_compl]
    tauto
  have : r ∈ turn I B := by simp [turn,hr,u]
  rw [rootAt,if_pos this,t,rootAt,if_neg u]

lemma Frame.small (h : Frame S x y z r I P A) : 4 < Iᶜ.card := by
  have e : I.card ≤ 3 := by rw [h.xyz]; exact card_le_three
  rw [card_compl,Fintype.card_fin]
  have := h.big
  omega

lemma Frame.uniq (h : Frame S x y z r I P A)
    (b : B.card ≤ 2) (c : C.card ≤ 2)
    (e : rootAt r I B = rootAt r I C)
    (g : Disjoint I B) (f : Disjoint I C) : B = C := by
  have low (D : Finset (Fin n)) (d : D.card ≤ 2) : 2 < (turn I D).card := by
    have := h.small
    have := card_le_card (inter_subset_right (s₁ := Iᶜ) (s₂ := D))
    have := card_sdiff_add_card_inter Iᶜ D
    unfold turn
    omega
  have l := low _ b
  have m := low _ c
  unfold rootAt at e
  split at e <;> split at e
  · ext i
    have u : i ∈ B → i ∉ I := fun w => disjoint_left.mp g.symm w
    have v : i ∈ C → i ∉ I := fun w => disjoint_left.mp f.symm w
    have t : i ∈ turn I B ↔ i ∈ turn I C := by rw [e]
    simp only [turn,mem_sdiff,mem_compl] at t
    tauto
  · rw [e] at l; omega
  · rw [← e] at m; omega
  · exact e

def PairSide (S : Finset (Finset (Fin n))) (x : Fin n) (D : Finset (Fin n)) :=
  Side S D ∧ Side S (insert x D)

/-- Short bases at which both residual choices are charged. -/
def Reserved (S : Finset (Finset (Fin n))) (I P : Finset (Fin n))
    (x : Fin n) (B : Finset (Fin n)) :=
  B.card = 2 ∧ (B ∩ P).Nonempty ∧ ∃ U, Side S U ∧ x ∈ U ∧ U \ I = B

open scoped Classical in
noncomputable def reserved (S : Finset (Finset (Fin n))) (I P : Finset (Fin n))
    (x : Fin n) := univ.filter (Reserved S I P x)

def Pay (P B : Finset (Fin n)) (u : Prop) : Prop :=
  (B.card ≤ 1 ∧ u) ∨ (B.card = 2 ∧ (B ∩ P).Nonempty)

open scoped Classical in
noncomputable def paid (S : Finset (Finset (Fin n))) (I P : Finset (Fin n))
    (x y z : Fin n) := univ.filter fun D =>
  x ∉ D ∧ PairSide S x D ∧ Pay P (D \ I) (y ∈ D ∨ z ∈ D)

lemma Frame.xi (h : Frame S x y z r I P A) : x ∈ I := by simp [h.xyz]
lemma Frame.ri (h : Frame S x y z r I P A) : r ∉ I := by
  have := h.distinct
  simp [h.xyz] at *; grind
lemma Frame.ai (h : Frame S x y z r I P A) : Disjoint I A := by
  rw [h.outside]
  exact disjoint_left.mpr fun i hi m => mem_compl.mp m (mem_union_left _ hi)

lemma Frame.project (h : Frame S x y z r I P A) (u : U ∈ S) :
    (if x ∈ U then insert x (U \ I) else U \ I) ∈ del (del S z) y := by
  have m : (U.erase z).erase y ∈ del (del S z) y :=
    mem_image_of_mem _ (mem_image_of_mem _ u)
  have nd := h.distinct
  simp at nd
  split
  all_goals
    convert m using 1
    ext i
    simp only [h.xyz,mem_insert,mem_sdiff,mem_singleton,mem_erase]
    grind

lemma Frame.normal (h : Frame S x y z r I P A) (u : Side S U) :
    (if (x ∈ U ↔ r ∉ U) then insert x (rootAt r I (U \ I)) else rootAt r I (U \ I))
      ∈ del (del S z) y := by
  have ri := h.ri
  by_cases m : r ∈ U
  · have t : Uᶜ ∈ S := u.resolve_left fun g => h.root U g m
    have eq : turn I (U \ I) = Uᶜ \ I := by
      ext i; simp only [turn,mem_sdiff,mem_compl]; tauto
    have k : r ∈ U \ I := mem_sdiff.mpr ⟨m,ri⟩
    simpa only [rootAt,if_pos k,eq,m,not_true,iff_false,mem_compl] using
      h.project t
  have t : U ∈ S := u.resolve_right fun g => h.root _ g (mem_compl.mpr m)
  have k : r ∉ U \ I := fun g => m (mem_sdiff.mp g).1
  simpa only [rootAt,if_neg k,m,not_false_eq_true,iff_true] using h.project t


lemma Frame.reserve_mem (h : Frame S x y z r I P A) (m : Reserved S I P x B) :
    rootAt r I B ∈ face (del (del S z) y) x := by
  obtain ⟨b,_,U,u,xu,rfl⟩ := m
  have m := h.normal u
  have m' := h.normal (h.per (U \ I) (le_of_eq b))
  have xi := h.xi
  have ri := h.ri
  have nj : x ∉ rootAt r I (U \ I) := by
    unfold rootAt
    split <;> simp [turn,xi]
  have dup : (U \ I) \ I = U \ I := by ext; simp
  have t : x ∉ U \ I := fun g => (mem_sdiff.mp g).2 xi
  rw [dup] at m'
  apply mem_face.mpr
  by_cases v : r ∈ U
  · have v' := mem_sdiff.mpr ⟨v,ri⟩
    rw [if_neg (by tauto)] at m
    rw [if_pos (by tauto)] at m'
    exact ⟨m,nj,m'⟩
  · have v' : r ∉ U \ I := fun g => v (mem_sdiff.mp g).1
    rw [if_pos (by tauto)] at m
    rw [if_neg (by tauto)] at m'
    exact ⟨m',nj,m⟩

lemma Frame.puncture (h : Frame S x y z r I P A) (m : D ∈ face S x) :
    D \ I ∈ face (del (del S z) y) x := by
  obtain ⟨a,b,c⟩ := mem_face.mp m
  have v := h.project a
  have w := h.project c
  have e : insert x D \ I = D \ I := by
    ext j
    have := h.xi
    simp only [mem_insert,mem_sdiff]
    grind
  rw [if_neg b] at v
  rw [if_pos (mem_insert_self _ _),e] at w
  exact mem_face.mpr ⟨v,fun t => (mem_sdiff.mp t).2 h.xi,w⟩

lemma Frame.mirror (h : Frame S x y z r I P A) (m : D ∈ face S x) :
    x ∉ turn {x} D ∧ PairSide S x (turn {x} D) ∧
    turn {x} D \ I = turn I (D \ I) ∧ rootAt r {x} (turn {x} D) = D := by
  obtain ⟨a,b,c⟩ := mem_face.mp m
  have l : turn {x} D = (insert x D)ᶜ := by ext; simp [turn]
  have u : insert x (turn {x} D) = Dᶜ := by
    ext i
    simp only [l,mem_insert,mem_compl]
    grind
  refine ⟨by simp [l],⟨l.symm ▸ (show Side S (insert x D) from Or.inl c).flip,
    u.symm ▸ (show Side S D from Or.inl a).flip⟩,?_,?_⟩
  · ext i
    have := h.xi
    simp only [turn,mem_singleton,mem_sdiff,mem_compl]
    grind
  · have nd := h.distinct
    have rx : r ∉ ({x} : Finset (Fin n)) := by simp at nd ⊢; grind
    rw [oriented rx (by simpa using b : Disjoint {x} D)]
    exact if_neg (h.root _ a)

noncomputable def clean (S : Finset (Finset (Fin n))) (r : Fin n) (I P : Finset (Fin n)) (x y z : Fin n) :=
  face S x \ (paid S I P x y z).image (rootAt r {x})

def Safe (S : Finset (Finset (Fin n))) (I P : Finset (Fin n)) (x y z : Fin n)
    (D : Finset (Fin n)) :=
  x ∉ D ∧ PairSide S x D ∧ ¬ Pay P (D \ I) (y ∈ D ∨ z ∈ D)

lemma Frame.safe (h : Frame S x y z r I P A) (m : D ∈ clean S r I P x y z) :
    Safe S I P x y z D ∧ Safe S I P x y z (turn {x} D) := by
  classical
  obtain ⟨m,k⟩ := mem_sdiff.mp m
  obtain ⟨a,b,c⟩ := mem_face.mp m
  obtain ⟨u,v,_,w⟩ := h.mirror m
  constructor
  · refine ⟨b,⟨Or.inl a,Or.inl c⟩,fun t => k (mem_image.mpr ⟨D,?_,if_neg (h.root _ a)⟩)⟩
    exact mem_filter.mpr ⟨mem_univ _,b,⟨Or.inl a,Or.inl c⟩,t⟩
  · refine ⟨u,v,fun t => k (mem_image.mpr ⟨_,?_,w⟩)⟩
    exact mem_filter.mpr ⟨mem_univ _,u,v,t⟩

lemma Frame.nested (h : Frame S x y z r I P A) (s : PairSide S x D)
    (t : PairSide S x C) (_xd : x ∉ D) (xc : x ∉ C)
    (e : D \ I = C \ I) (miss : 1 < (P \ D).card)
    (big : 1 < (D ∩ A).card) : C ⊆ D := by
  have common (i) (m : i ∉ I) : i ∈ D ↔ i ∈ C := by
    have := show i ∈ D \ I ↔ i ∈ C \ I by rw [e]
    simpa [m] using this
  have tags : insert x D ∩ P = C ∩ P := by
    ext i
    by_cases m : i ∈ P
    · have ni := disjoint_left.mp h.sep.symm m
      have ne := ne_of_mem_of_not_mem h.xi ni
      simp [m,ne.symm,common i ni]
    simp [m]
  have diff_eq : P \ insert x D = P \ D := by
    ext i
    have xt := disjoint_left.mp h.sep h.xi
    simp only [mem_insert,mem_sdiff]
    grind
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp big
  have aux (i) (m : i ∈ D ∩ A) : i ∈ insert x D ∩ A ∧ i ∈ C := by
    obtain ⟨v,w⟩ := mem_inter.mp m
    exact ⟨mem_inter.mpr ⟨mem_insert_of_mem v,w⟩,
      (common i (disjoint_left.mp h.ai.symm w)).mp v⟩
  rcases h.fan.chain h.ok s.2 t.1 tags (by rwa [diff_eq])
      (aux p hp).1 (aux p hp).2 (aux q hq).1 (aux q hq).2 ne with le|le
  · exact (xc (mem_inter.mp (le (mem_inter.mpr ⟨mem_insert_self _ _,
      mem_compl.mpr (disjoint_left.mp h.ai h.xi)⟩))).1).elim
  intro i m
  by_cases u : i ∈ A
  · exact (common i (disjoint_left.mp h.ai.symm u)).mpr m
  exact (mem_insert.mp (mem_inter.mp (le (mem_inter.mpr ⟨m,mem_compl.mpr u⟩))).1).resolve_left
    (ne_of_mem_of_not_mem m xc)


lemma Frame.coalesce (h : Frame S x y z r I P A)
    (s : Safe S I P x y z D) (t : Safe S I P x y z C)
    (e : D \ I = C \ I) (miss : 1 < (P \ D).card) : D = C := by
  have common (Q : Finset (Fin n)) (hq : Disjoint I Q) : D ∩ Q = C ∩ Q := by
    ext i
    by_cases m : i ∈ Q
    · have eq : i ∈ D \ I ↔ i ∈ C \ I := by rw [e]
      simpa [m,disjoint_left.mp hq.symm m] using eq
    simp [m]
  have tags := common P h.sep
  have outside := common A h.ai
  by_cases big : 1 < (D ∩ A).card
  · have mm : P \ D = P \ C := by
      ext i
      have eq : i ∈ D ∩ P ↔ i ∈ C ∩ P := by rw [tags]
      simp only [mem_inter,mem_sdiff] at *
      tauto
    exact Subset.antisymm (h.nested t.2.1 s.2.1 t.1 s.1 e.symm (mm ▸ miss)
      (outside ▸ big)) (h.nested s.2.1 t.2.1 s.1 t.1 e miss big)
  have bound : (D \ I).card ≤ 1 := by
    have eq : (D \ I) \ P = D ∩ A := by
      ext i
      simp only [h.outside,mem_sdiff,mem_union,mem_compl,mem_inter]; tauto
    have sm : ((D \ I) ∩ P).card ≤ 1 := by
      have := card_sdiff_add_card_inter P D
      have := h.fan.1
      have le := card_le_card (show (D \ I) ∩ P ⊆ P ∩ D from fun i hi =>
        mem_inter.mpr ⟨(mem_inter.mp hi).2,(mem_sdiff.mp (mem_inter.mp hi).1).1⟩)
      omega
    have total := card_sdiff_add_card_inter (D \ I) P
    rw [eq] at total
    by_contra! more
    have pos : 0 < ((D \ I) ∩ P).card := by omega
    exact s.2.2 (Or.inr ⟨by omega,card_pos.mp pos⟩)
  have base (U) (q : Safe S I P x y z U) (b : (U \ I).card ≤ 1) : U \ I = U := by
    have no : ¬ (y ∈ U ∨ z ∈ U) := fun r => q.2.2 (Or.inl ⟨b,r⟩)
    have := q.1
    ext i
    simp only [h.xyz,mem_sdiff,mem_insert,mem_singleton]
    grind
  exact (base _ s bound).symm.trans (e.trans (base _ t (e ▸ bound)))

lemma Frame.inject (h : Frame S x y z r I P A) :
    Set.InjOn (fun D => D \ I) (↑(clean S r I P x y z)) := by
  intro D m C v e
  change D \ I = C \ I at e
  rcases missing h.fan.1 D with j | j
  · exact h.coalesce (h.safe m).1 (h.safe v).1 e j
  have m' := h.mirror (mem_sdiff.mp m).1
  have v' := h.mirror (mem_sdiff.mp v).1
  have diff : P \ turn {x} D = P \ Dᶜ := by
    have xP := disjoint_left.mp h.sep h.xi
    ext i
    simp only [turn,mem_sdiff,mem_singleton,mem_compl]
    grind
  have u := h.coalesce (h.safe m).2 (h.safe v).2
    (by rw [m'.2.2.1,v'.2.2.1,e]) (by rwa [diff])
  exact m'.2.2.2.symm.trans ((congrArg (rootAt r {x}) u).trans v'.2.2.2)

lemma Frame.account (h : Frame S x y z r I P A) :
    (face S x).card + (reserved S I P x).card ≤
      (face (del (del S z) y) x).card + (paid S I P x y z).card := by
  classical
  let F := clean S r I P x y z
  let R := reserved S I P x
  have res {B} (m : B ∈ R) : Reserved S I P x B := (mem_filter.mp m).2
  have di {B} (m : B ∈ R) : Disjoint I B := by
    obtain ⟨_,_,_,_,_,rfl⟩ := res m
    exact disjoint_sdiff_self_right
  have inj : Set.InjOn (rootAt r I) (↑R) := fun _ a _ b e =>
    h.uniq (res a).1.le (res b).1.le e (di a) (di b)
  let key := fun D : Finset (Fin n) => D \ I
  have small : (F.image key) ∪ R.image (rootAt r I) ⊆ face (del (del S z) y) x := by
    intro U m
    rcases mem_union.mp m with v|v
    · obtain ⟨D,w,rfl⟩ := mem_image.mp v
      exact h.puncture (mem_sdiff.mp w).1
    obtain ⟨B,w,rfl⟩ := mem_image.mp v
    exact h.reserve_mem (res w)
  have dj : Disjoint (F.image key) (R.image (rootAt r I)) := by
    apply disjoint_left.mpr
    intro U u v
    obtain ⟨D,w,rfl⟩ := mem_image.mp u
    obtain ⟨B,b,e⟩ := mem_image.mp v
    obtain ⟨s,t⟩ := h.safe w
    have pay (D) (g : Safe S I P x y z D) (ee : D \ I = B) : False :=
      g.2.2 (Or.inr (by rw [ee]; exact ⟨(res b).1,(res b).2.1⟩))
    change rootAt r I B = D \ I at e
    by_cases a : r ∈ B
    · rw [rootAt,if_pos a] at e
      apply pay _ t
      rw [(h.mirror (mem_sdiff.mp w).1).2.2.1,← e]
      ext i
      have g : i ∈ B → i ∉ I := fun m => disjoint_left.mp (di b).symm m
      simp only [turn,mem_sdiff,mem_compl]
      tauto
    rw [rootAt,if_neg a] at e
    exact pay _ s e.symm
  have le := card_le_card small
  rw [card_union_of_disjoint dj,card_image_of_injOn h.inject,card_image_of_injOn inj] at le
  have cov : face S x ⊆ F ∪ (paid S I P x y z).image (rootAt r {x}) := by
    intro D m
    by_cases k : D ∈ (paid S I P x y z).image (rootAt r {x})
    · exact mem_union_right _ k
    exact mem_union_left _ (mem_sdiff.mpr ⟨m,k⟩)
  have le' := (card_le_card cov).trans (card_union_le _ _)
  have le'' : ((paid S I P x y z).image (rootAt r {x})).card ≤ (paid S I P x y z).card :=
    card_image_le
  change F.card + R.card ≤ _ at le
  change (face S x).card + R.card ≤ _
  omega

end SplitSix

namespace SplitSix
open Finset OP2807.Bridge SplitPuncture
variable {n : ℕ} {S : Finset (Finset (Fin n))}
  {A P I U V B C D : Finset (Fin n)} {x y z r a b c p u v : Fin n} {m : Bool}

/-- Two short sides with the same tag and another common label have the
same outside label. Without a tag we use two common residual labels. -/
lemma Frame.common (h : Frame S x y z r I P A)
    (hu : u ∈ A) (hv : v ∈ A) (s : Side S (insert u U)) (t : Side S (insert v V))
    (du : Disjoint U A) (dv : Disjoint V A)
    (tags : U ∩ P = V ∩ P) (miss : 1 < (P \ U).card)
    (xi : x ∈ U) (xj : x ∈ V) (pi : p ∈ U) (pj : p ∈ V) (ne : x ≠ p) : u = v := by
  have up := disjoint_left.mp h.fan.2.1 hu
  have vp := disjoint_left.mp h.fan.2.1 hv
  have tag : insert u U ∩ P = insert v V ∩ P := by
    ext i
    have e : i ∈ U ∩ P ↔ i ∈ V ∩ P := by rw [tags]
    simp only [mem_insert,mem_inter] at e ⊢
    grind
  have ex : P \ insert u U = P \ U := by
    ext i; simp only [mem_sdiff,mem_insert]; grind
  have aux (a) (b : a ∈ U) : a ∈ insert u U ∩ Aᶜ :=
    mem_inter.mpr ⟨mem_insert_of_mem b,mem_compl.mpr (disjoint_left.mp du b)⟩
  rcases OP2807.One.dual h.fan h.ok s t tag (by rwa [ex]) (aux _ xi)
    (mem_insert_of_mem xj) (aux _ pi) (mem_insert_of_mem pj) ne with le|le
  · exact (mem_insert.mp (mem_inter.mp (le (mem_inter.mpr ⟨mem_insert_self _ _,hu⟩))).1).resolve_right
      (disjoint_left.mp dv.symm hu)
  · exact ((mem_insert.mp (mem_inter.mp (le (mem_inter.mpr ⟨mem_insert_self _ _,hv⟩))).1).resolve_right
      (disjoint_left.mp du.symm hv)).symm

def Form (A : Finset (Fin n)) (m : Bool) (U D : Finset (Fin n)) :=
  if m then ∃ u ∈ A, D = insert u U else D = U
def Has (S : Finset (Finset (Fin n))) (A : Finset (Fin n)) (m : Bool) (U : Finset (Fin n)) :=
  ∃ D, Form A m U D ∧ Side S D

lemma pure_has : Has S A false U ↔ Side S U := by simp [Has,Form]
lemma mark_has : Has S A true U ↔ ∃ u ∈ A, Side S (insert u U) := by
  constructor
  · rintro ⟨D,form,s⟩
    obtain ⟨u,a,rfl⟩ := (show ∃ u ∈ A, D = insert u U from form)
    exact ⟨u,a,s⟩
  rintro ⟨u,a,s⟩
  exact ⟨_,⟨u,a,rfl⟩,s⟩

/-- At most one base fits a specified short code of a charged edge. -/
def Limit (f : Finset (Fin n) → Prop) (k : ℕ) :=
  ∃ W : Finset (Finset (Fin n)), W.card ≤ k ∧ ∀ D, f D → D ∈ W

lemma Limit.add {f g : Finset (Fin n) → Prop} {j k : ℕ} (s : Limit f j) (t : Limit g k) :
    Limit (fun D => f D ∨ g D) (j+k) := by
  obtain ⟨X,hX,l⟩ := s
  obtain ⟨Y,hY,r⟩ := t
  exact ⟨_,(card_union_le X Y).trans (Nat.add_le_add hX hY),fun D a =>
    mem_union.mpr (a.imp (l D) (r D))⟩

lemma Limit.le {f : Finset (Fin n) → Prop} {k : ℕ}
    {W : Finset (Finset (Fin n))} (s : Limit f k) (sub : ∀ D ∈ W, f D) : W.card ≤ k := by
  obtain ⟨T,l,v⟩ := s
  exact (card_le_card (show W ⊆ T from fun D h => v D (sub D h))).trans l

lemma limit_of {f : Finset (Fin n) → Prop} {k : ℕ}
    (unique : ∀ D, f D → ∀ C, f C → D = C) (pos : ∀ D, f D → 1 ≤ k) :
    Limit f k := by
  by_cases g : ∃ D, f D
  · obtain ⟨D,n⟩ := g
    exact ⟨{D},by simpa using pos _ n,fun C m => mem_singleton.mpr (unique _ m _ n)⟩
  exact ⟨∅,by simp,fun D m => False.elim (g ⟨D,m⟩)⟩

def Way (S : Finset (Finset (Fin n))) (A : Finset (Fin n)) (x : Fin n) (m : Bool)
    (U D : Finset (Fin n)) :=
  x ∉ D ∧ PairSide S x D ∧ Form A m U D

lemma Way.both (g : Way S A x m U D) :
    Has S A m U ∧ Has S A m (insert x U) := by
  refine ⟨⟨D,g.2.2,g.2.1.1⟩,⟨insert x D,?_,g.2.1.2⟩⟩
  rcases g with ⟨_,_,d⟩
  cases m
  · exact congrArg (insert x) (show D = U from d)
  obtain ⟨u,h,rfl⟩ := (show ∃ u ∈ A, D = insert u U from d)
  exact ⟨u,h,insert_comm _ _ _⟩

lemma Frame.way (h : Frame S x y z r I P A)
    (g : m = true → Disjoint U A ∧ (U ∩ P).card ≤ 1 ∧ U.Nonempty)
    (D) (a : Way S A x m U D) (C) (b : Way S A x m U C) : D = C := by
  cases m with
  | false => exact (show D = U from a.2.2).trans (Eq.symm b.2.2)
  | true =>
    obtain ⟨dis,sz,p,hp⟩ := g rfl
    obtain ⟨u,hu,rfl⟩ := (show ∃ u ∈ A, D = insert u U from a.2.2)
    obtain ⟨v,hv,rfl⟩ := (show ∃ v ∈ A, C = insert v U from b.2.2)
    have d : Disjoint (insert x U) A := disjoint_insert_left.mpr
      ⟨disjoint_left.mp h.ai h.xi,dis⟩
    have miss : 1 < (P \ insert x U).card := by
      have e : P \ insert x U = P \ U := by
        ext i
        have := disjoint_left.mp h.sep h.xi
        simp only [mem_sdiff,mem_insert]; grind
      rw [e]
      have w := card_sdiff_add_card_inter P U
      rw [inter_comm,h.fan.1] at w
      omega
    have eq := h.common hu hv (U := insert x U) (V := insert x U)
      (by rw [insert_comm]; exact a.2.1.2) (by rw [insert_comm]; exact b.2.1.2)
      d d rfl miss (mem_insert_self _ _) (mem_insert_self _ _)
      (mem_insert_of_mem hp) (mem_insert_of_mem hp)
      (ne_of_mem_of_not_mem (mem_insert_of_mem hp) a.1).symm
    rw [eq]

def Valid (A P : Finset (Fin n)) (m : Bool) (U : Finset (Fin n)) :=
  m = true → Disjoint U A ∧ (U ∩ P).card ≤ 1 ∧ U.Nonempty

lemma Frame.top (h : Frame S x y z r I P A) (g : Valid A P m U) :
    Limit (Way S A x m U) (bit (Has S A m (insert x U))) :=
  limit_of (h.way g) fun _ t => (yes t.both.2).symm.le

lemma Frame.bot (h : Frame S x y z r I P A) (g : Valid A P m U) :
    Limit (Way S A x m U) (bit (Has S A m U)) :=
  limit_of (h.way g) fun _ t => (yes t.both.1).symm.le

lemma Frame.mid (h : Frame S x y z r I P A) (g : Valid A P m U) :
    Limit (Way S A x m U) (bit (Has S A m U ∧ Has S A m (insert x U))) :=
  limit_of (h.way g) fun _ t => (yes t.both).symm.le


def Tail (S : Finset (Finset (Fin n))) (A : Finset (Fin n)) (x y z : Fin n)
    (m : Bool) (B D : Finset (Fin n)) :=
  Way S A x m (insert y B) D ∨ Way S A x m (insert z B) D ∨ Way S A x m (insert y (insert z B)) D
def All4 (S : Finset (Finset (Fin n))) (A : Finset (Fin n)) (x y z : Fin n)
    (m : Bool) (B D : Finset (Fin n)) :=
  Way S A x m B D ∨ Tail S A x y z m B D

noncomputable def sc (S : Finset (Finset (Fin n))) (A : Finset (Fin n)) (x y z : Fin n)
    (m : Bool) (B : Finset (Fin n)) :=
  bit (Has S A m (insert x (insert y B))) +
  (bit (Has S A m (insert x (insert z B))) +
   bit (Has S A m (insert y (insert z B)) ∧ Has S A m (insert x (insert y (insert z B)))))
noncomputable def ec (S : Finset (Finset (Fin n))) (A : Finset (Fin n)) (x y z : Fin n)
    (B : Finset (Fin n)) :=
  bit (Has S A false (insert x B)) +
  (bit (Has S A false (insert y B) ∧ Has S A false (insert x (insert y B))) +
  (bit (Has S A false (insert z B) ∧ Has S A false (insert x (insert z B))) +
   bit (Has S A false (insert y (insert z B)))))
noncomputable def mc (S : Finset (Finset (Fin n))) (A : Finset (Fin n)) (x y z : Fin n)
    (B : Finset (Fin n)) :=
  bit (Has S A true (insert x B)) +
  (bit (Has S A true (insert y B) ∧ Has S A true (insert x (insert y B))) +
  (bit (Has S A true (insert z B) ∧ Has S A true (insert x (insert z B))) +
   bit (Has S A true (insert y (insert z B)) ∧ Has S A true (insert x (insert y (insert z B))))))

lemma Frame.add_v (h : Frame S x y z r I P A) (j : u ∈ I) (g : Valid A P m U) :
    Valid A P m (insert u U) := by
  intro b
  obtain ⟨t,q,_⟩ := g b
  have sub : insert u U ∩ P ⊆ U ∩ P := by
    intro i a
    obtain ⟨iU,ip⟩ := mem_inter.mp a
    exact mem_inter.mpr ⟨(mem_insert.mp iU).resolve_left
      (ne_of_mem_of_not_mem ip (disjoint_left.mp h.sep j)),ip⟩
  exact ⟨disjoint_insert_left.mpr ⟨disjoint_left.mp h.ai j,t⟩,
    (card_le_card sub).trans q,insert_nonempty _ _⟩

lemma Frame.yi (h : Frame S x y z r I P A) : y ∈ I := by simp [h.xyz]
lemma Frame.zi (h : Frame S x y z r I P A) : z ∈ I := by simp [h.xyz]

lemma Frame.slot (h : Frame S x y z r I P A) (u : p ∈ I) :
    Valid A P m {p} := by
  intro _
  exact ⟨disjoint_singleton_left.mpr (disjoint_left.mp h.ai u),
    (card_le_card inter_subset_left).trans (by simp),singleton_nonempty _⟩

lemma Frame.zero (h : Frame S x y z r I P A) :
    Limit (Tail S A x y z false ∅) (2 + bit (Side S {x,y,z})) := by
  have a (U : Finset (Fin n)) : Limit (Way S A x false U) 1 :=
    limit_of (h.way (by simp)) fun _ _ => le_rfl
  have b := h.top (m := false) (U := ({y,z} : Finset (Fin n))) (by simp [Valid])
  rw [pure_has] at b
  rw [show 2 + bit (Side S {x,y,z}) = 1 + (1 + bit (Side S {x,y,z})) by omega]
  exact (a {y}).add ((a {z}).add b)

lemma Frame.one (h : Frame S x y z r I P A)
    (u : Valid A P m (insert y B)) (v : Valid A P m (insert z B)) :
    Limit (Tail S A x y z m B) (sc S A x y z m B) :=
  (h.top u).add ((h.top v).add (h.mid (h.add_v h.yi v)))

lemma Frame.two (h : Frame S x y z r I P A) (B : Finset (Fin n)) :
    Limit (All4 S A x y z false B) (ec S A x y z B) :=
  (h.top (by simp [Valid])).add ((h.mid (by simp [Valid])).add
    ((h.mid (by simp [Valid])).add (h.bot (by simp [Valid]))))

lemma Frame.mix (h : Frame S x y z r I P A) (t : a ∈ P) :
    Limit (All4 S A x y z true {a}) (mc S A x y z {a}) := by
  have g : Valid A P true {a} := fun _ =>
    ⟨disjoint_singleton_left.mpr (disjoint_left.mp h.fan.2.1.symm t),
      (card_le_card inter_subset_left).trans (by simp),singleton_nonempty _⟩
  have w := h.add_v h.zi g
  exact (h.top g).add ((h.mid (h.add_v h.yi g)).add
    ((h.mid w).add (h.mid (h.add_v h.yi w))))

lemma Frame.parts (h : Frame S x y z r I P A) (t : PairSide S x D)
    (xd : x ∉ D) (f : Form A m B (D \ I)) :
    (Way S A x m B D ∧ y ∉ D ∧ z ∉ D) ∨ Tail S A x y z m B D := by
  have extend {U V : Finset (Fin n)} (u : Fin n) (g : Form A m U V) : Form A m (insert u U) (insert u V) := by
    cases m
    · exact congrArg (insert u) (show V = U from g)
    obtain ⟨p,q,rfl⟩ := (show ∃ p ∈ A, V = insert p U from g)
    exact ⟨p,q,insert_comm _ _ _⟩
  by_cases l : y ∈ D
  · by_cases r : z ∈ D
    · have eq : insert y (insert z (D \ I)) = D := by
        ext i; simp only [h.xyz,mem_insert,mem_singleton,mem_sdiff]; grind
      have w := extend y (extend z f)
      rw [eq] at w
      exact Or.inr (Or.inr (Or.inr ⟨xd,t,w⟩))
    have eq : insert y (D \ I) = D := by
      ext i; simp only [h.xyz,mem_insert,mem_singleton,mem_sdiff]; grind
    have w := extend y f
    rw [eq] at w
    exact Or.inr (Or.inl ⟨xd,t,w⟩)
  by_cases r : z ∈ D
  · have eq : insert z (D \ I) = D := by
      ext i; simp only [h.xyz,mem_insert,mem_singleton,mem_sdiff]; grind
    have w := extend z f
    rw [eq] at w
    exact Or.inr (Or.inr (Or.inl ⟨xd,t,w⟩))
  have eq : D \ I = D := by
    ext i; simp only [h.xyz,mem_insert,mem_singleton,mem_sdiff]; grind
  rw [eq] at f
  exact Or.inl ⟨⟨xd,t,f⟩,l,r⟩



def Singles (S : Finset (Finset (Fin n))) (A : Finset (Fin n)) (x y z a b c : Fin n)
    (D : Finset (Fin n)) :=
  Tail S A x y z false ∅ D ∨ Tail S A x y z false {a} D ∨
  Tail S A x y z false {b} D ∨ Tail S A x y z false {c} D ∨ Tail S A x y z true ∅ D

def Pairs (S : Finset (Finset (Fin n))) (A : Finset (Fin n)) (x y z a b c : Fin n)
    (D : Finset (Fin n)) :=
  All4 S A x y z false {b,c} D ∨ All4 S A x y z false {a,c} D ∨
  All4 S A x y z false {a,b} D ∨ All4 S A x y z true {a} D ∨
  All4 S A x y z true {b} D ∨ All4 S A x y z true {c} D

lemma Frame.split_paid (h : Frame S x y z r I P A) (tags : P = {a,b,c})
    (D) (m : D ∈ paid S I P x y z) : Singles S A x y z a b c D ∨ Pairs S A x y z a b c D := by
  classical
  obtain ⟨_,xd,t,u⟩ := mem_filter.mp m
  have di : Disjoint (D \ I) I := disjoint_sdiff_self_left
  have out (i : Fin n) (mi : i ∈ D \ I) (np : i ∉ P) : i ∈ A := by
    rw [h.outside]
    exact mem_compl.mpr (fun e => (mem_union.mp e).elim (mem_sdiff.mp mi).2 np)
  rcases u with ⟨small,j⟩ | ⟨two,p,hp⟩
  · left
    have f {b : Bool} {U} (k : Form A b U (D \ I)) : Tail S A x y z b U D :=
      (h.parts t xd k).resolve_left (fun e => j.elim e.2.1 e.2.2)
    by_cases l : D \ I = ∅
    · exact Or.inl (f l)
    obtain ⟨w,eq⟩ := card_eq_one.mp
      (Nat.le_antisymm small (Nat.one_le_iff_ne_zero.mpr (mt card_eq_zero.mp l)))
    right
    by_cases wp : w ∈ P
    · rw [tags] at wp
      simp only [mem_insert,mem_singleton] at wp
      rcases wp with rfl|rfl|rfl
      · exact Or.inl (f eq)
      · exact Or.inr (Or.inl (f eq))
      · exact Or.inr (Or.inr (Or.inl (f eq)))
    exact Or.inr (Or.inr (Or.inr (f ⟨w,out _ (by rw [eq]; simp) wp,eq⟩)))
  right
  have f {b : Bool} {U} (k : Form A b U (D \ I)) : All4 S A x y z b U D :=
    (h.parts t xd k).imp_left And.left
  obtain ⟨pD,pP⟩ := mem_inter.mp hp
  obtain ⟨w,eq⟩ := card_eq_one.mp (show ((D \ I).erase p).card = 1 by
    rw [card_erase_of_mem pD,two])
  have e : D \ I = {w,p} := by
    rw [Finset.pair_comm,← eq,insert_erase pD]
  have ne : w ≠ p := fun l => notMem_erase p (D \ I)
    (by rw [eq,l]; simp)
  by_cases wp : w ∈ P
  · rw [tags] at wp pP
    simp only [mem_insert,mem_singleton] at wp pP
    have k : D \ I = {b,c} ∨ D \ I = {a,c} ∨ D \ I = {a,b} := by
      have comm (i j : Fin n) : ({i,j} : Finset (Fin n)) = {j,i} := Finset.pair_comm i j
      grind
    rcases k with k|k|k
    · exact Or.inl (f k)
    · exact Or.inr (Or.inl (f k))
    · exact Or.inr (Or.inr (Or.inl (f k)))
  have wA := out _ (by rw [e]; simp) wp
  have f' : All4 S A x y z true {p} D := f ⟨w,wA,e⟩
  rw [tags] at pP
  simp only [mem_insert,mem_singleton] at pP
  exact Or.inr (Or.inr (Or.inr (by rcases pP with rfl|rfl|rfl <;> tauto)))

noncomputable def singlesCost (S : Finset (Finset (Fin n))) (A : Finset (Fin n))
    (x y z a b c : Fin n) :=
  (2 + bit (Side S {x,y,z})) + (sc S A x y z false {a} +
    (sc S A x y z false {b} + (sc S A x y z false {c} + sc S A x y z true ∅)))

noncomputable def pairsCost (S : Finset (Finset (Fin n))) (A : Finset (Fin n))
    (x y z a b c : Fin n) :=
  ec S A x y z {b,c} + (ec S A x y z {a,c} + (ec S A x y z {a,b} +
    (mc S A x y z {a} + (mc S A x y z {b} + mc S A x y z {c}))))

lemma Frame.paid_le (h : Frame S x y z r I P A) (tags : P = {a,b,c}) :
    (paid S I P x y z).card ≤ singlesCost S A x y z a b c + pairsCost S A x y z a b c := by
  have single (p : Fin n) := h.one (B := {p}) (m := false) (by simp [Valid]) (by simp [Valid])
  have s : Limit (Singles S A x y z a b c) (singlesCost S A x y z a b c) :=
    h.zero.add ((single a).add ((single b).add ((single c).add
      (h.one (B := ∅) (h.slot h.yi) (h.slot h.zi)))))
  have p : Limit (Pairs S A x y z a b c) (pairsCost S A x y z a b c) :=
    (h.two {b,c}).add ((h.two {a,c}).add ((h.two {a,b}).add
      ((h.mix (a := a) (by simp [tags])).add ((h.mix (a := b) (by simp [tags])).add
      (h.mix (a := c) (by simp [tags]))))))
  exact (s.add p).le (h.split_paid tags)

end SplitSix

namespace SplitSix
open Finset OP2807.Bridge SplitPuncture
variable {n : ℕ} {S : Finset (Finset (Fin n))}
  {A P I U V B C D : Finset (Fin n)} {x y z r a b c p u v : Fin n}

def Over (S : Finset (Finset (Fin n))) (I : Finset (Fin n)) (x p u : Fin n) :=
  ∃ V, Side S V ∧ x ∈ V ∧ V \ I = {u,p}
def Active (S : Finset (Finset (Fin n))) (I A : Finset (Fin n)) (x p : Fin n) :=
  ∃ u ∈ A, Over S I x p u
def Sharp (S : Finset (Finset (Fin n))) (I A P : Finset (Fin n)) (x : Fin n) :=
  ∃ u ∈ A, ∀ p ∈ P, Over S I x p u

lemma Frame.marker (h : Frame S x y z r I P A) (hp : p ∈ P)
    (hu : u ∈ A) (hv : v ∈ A) (s : Over S I x p u) (t : Over S I x p v) : u = v := by
  obtain ⟨B,b,xb,hb⟩ := s
  obtain ⟨C,c,xc,hc⟩ := t
  have info (T : Finset (Fin n)) (w : Fin n) (a : w ∈ A) (e : T \ I = {w,p}) :
      w ∈ T ∧ p ∈ T ∧ T ∩ P = {p} ∧ T ∩ A = {w} := by
    have wp := disjoint_left.mp h.fan.2.1 a
    have pa := disjoint_left.mp h.fan.2.1.symm hp
    have ch (i : Fin n) : i ∈ T ∧ i ∉ I ↔ i = w ∨ i = p := by
      simpa only [mem_sdiff,mem_insert,mem_singleton] using
        (show i ∈ T \ I ↔ i ∈ ({w,p} : Finset (Fin n)) by rw [e])
    refine ⟨((ch _).mpr (Or.inl rfl)).1,((ch _).mpr (Or.inr rfl)).1,?_,?_⟩
    · ext i
      have d : i ∈ P → i ∉ I := fun l => disjoint_left.mp h.sep.symm l
      have := ch i
      simp only [mem_inter,mem_singleton]; grind
    · ext i
      have d : i ∈ A → i ∉ I := fun l => disjoint_left.mp h.ai.symm l
      have := ch i
      simp only [mem_inter,mem_singleton]; grind
  obtain ⟨_,pb,eb,fb⟩ := info B u hu hb
  obtain ⟨_,pc,ec,fc⟩ := info C v hv hc
  have miss : 1 < (P \ B).card := by
    have w := card_sdiff_add_card_inter P B
    rw [inter_comm,eb,h.fan.1,card_singleton] at w
    omega
  have res := OP2807.One.dual h.fan h.ok b c (eb.trans ec.symm) miss
    (mem_inter.mpr ⟨xb,mem_compl.mpr (disjoint_left.mp h.ai h.xi)⟩) xc
    (mem_inter.mpr ⟨pb,mem_compl.mpr (disjoint_left.mp h.fan.2.1.symm hp)⟩) pc
    (ne_of_mem_of_not_mem hp (disjoint_left.mp h.sep h.xi)).symm
  rw [fb,fc] at res
  rcases res with le|le
  · exact mem_singleton.mp (le (mem_singleton_self _))
  exact (mem_singleton.mp (le (mem_singleton_self _))).symm

lemma Frame.reserve_pair (h : Frame S x y z r I P A) (a b c : Fin n)
    (tags : P = {a,b,c}) (nd : [a,b,c].Nodup) :
    {b,c} ∈ reserved S I P x := by
  classical
  have ap : a ∈ P := by simp [tags]
  have bp : b ∈ P := by simp [tags]
  have cp : c ∈ P := by simp [tags]
  have ai := disjoint_left.mp h.sep.symm ap
  have bi := disjoint_left.mp h.sep.symm bp
  have ci := disjoint_left.mp h.sep.symm cp
  have s := (h.fan.2.2 a ap).flip
  simp at nd
  refine mem_filter.mpr ⟨mem_univ _,by simp [nd],⟨b,by simp [bp]⟩,_,s,?_,?_⟩
  · have xi := h.xi
    have xp := disjoint_left.mp h.sep xi
    exact mem_compl.mpr (fun e => (mem_insert.mp e).elim
      (ne_of_mem_of_not_mem xi ai) (disjoint_left.mp h.ai xi))
  ext i
  simp only [h.outside,tags,mem_sdiff,mem_compl,mem_insert,mem_singleton,mem_union]
  grind

lemma bit_compl (p : Prop) : bit p + bit (¬ p) = 1 := by
  by_cases h : p
  · rw [yes h,no (not_not.mpr h)]
  · rw [no h,yes h]

lemma Frame.reserve_ge (h : Frame S x y z r I P A) (tags : P = {a,b,c}) (nd : [a,b,c].Nodup) :
    6 ≤ (reserved S I P x).card + bit (¬Active S I A x a) +
      bit (¬Active S I A x b) + bit (¬Active S I A x c) := by
  classical
  let R := reserved S I P x
  let L : Finset (Finset (Fin n)) := {{b,c},{a,c},{a,b}}
  let M := P.filter (Active S I A x)
  have ab := h.reserve_pair a b c tags nd
  have ca := h.reserve_pair b a c (by rw [tags,insert_comm a b])
    (by simp at nd ⊢; grind)
  have bc := h.reserve_pair c a b (by rw [tags]; ext; simp; tauto)
    (by simp at nd ⊢; grind)
  have sub : L ⊆ R := by
    simp only [L,insert_subset_iff,singleton_subset_iff]
    exact ⟨ab,ca,bc⟩
  have size : L.card = 3 := by
    have eq (i j k : Fin n) (h₁ : i ≠ j) (h₂ : i ≠ k) :
        ({i,k} : Finset (Fin n)) ≠ {j,k} := by
      intro e
      have : i ∈ ({j,k} : Finset (Fin n)) := e ▸ mem_insert_self _ _
      simp [h₁,h₂] at this
    simp at nd
    have e : ({b,c} : Finset (Fin n)) ≠ {a,b} := by
      intro l
      have : c ∈ ({a,b} : Finset (Fin n)) := l ▸ (by simp : c ∈ ({b,c} : Finset (Fin n)))
      simp at this; grind
    have e₁ := eq b a c (by grind) (by grind)
    have e₂ : ({a,c} : Finset (Fin n)) ≠ {a,b} := by
      rw [Finset.pair_comm a c,Finset.pair_comm a b]
      exact eq _ _ _ (by grind) (by grind)
    simp [L,e,e₁,e₂]
  have target (p : Fin n) (hp : p ∈ M) :
      ∃ B ∈ R \ L, B ∩ P = {p} := by
    obtain ⟨pp,u,hu,t⟩ := mem_filter.mp hp
    have up := disjoint_left.mp h.fan.2.1 hu
    have ne := ne_of_mem_of_not_mem pp up
    have uR : ({u,p} : Finset (Fin n)) ∈ R := by
      refine mem_filter.mpr ⟨mem_univ _,by simp [ne.symm],⟨p,by simp [pp]⟩,t⟩
    have uL : ({u,p} : Finset (Fin n)) ∉ L := by
      intro h
      have e : ({u,p} : Finset (Fin n)) ⊆ P := by
        simp only [L,mem_insert,mem_singleton] at h
        rcases h with h|h|h <;> rw [h,tags] <;> simp
      exact up (e (mem_insert_self _ _))
    refine ⟨_,mem_sdiff.mpr ⟨uR,uL⟩,?_⟩
    ext i
    simp only [mem_inter,mem_insert,mem_singleton]
    grind
  have card : M.card ≤ (R \ L).card := by
    have sub : M.image (fun p => ({p} : Finset (Fin n))) ⊆ (R \ L).image (· ∩ P) := by
      intro B m
      obtain ⟨p,hp,rfl⟩ := mem_image.mp m
      exact mem_image.mpr (target _ hp)
    have inj : Function.Injective (fun p : Fin n => ({p} : Finset (Fin n))) :=
      fun i j e => by simpa using e
    have le := card_le_card sub
    rw [card_image_of_injective _ inj] at le
    exact le.trans card_image_le
  have exactM : M.card = bit (Active S I A x a) + bit (Active S I A x b) +
      bit (Active S I A x c) := by
    simp at nd
    unfold M
    rw [tags,card_filter]
    rw [sum_insert (by simp [nd]),sum_insert (by simp [nd]),sum_singleton]
    simp only [bit,add_assoc]
  have := bit_compl (Active S I A x a)
  have := bit_compl (Active S I A x b)
  have := bit_compl (Active S I A x c)
  rw [card_sdiff_of_subset sub] at card
  have := card_le_card sub
  change 6 ≤ R.card + _ + _ + _
  omega


def On (S : Finset (Finset (Fin n))) (x y z p u : Fin n) :=
  Side S {u,x,p} ∨ Side S {u,x,y,p} ∨ Side S {u,x,z,p} ∨ Side S {u,x,y,z,p}

lemma Frame.on (h : Frame S x y z r I P A) (hp : p ∈ P) (hu : u ∈ A) :
    Over S I x p u ↔ On S x y z p u := by
  have ui := disjoint_left.mp h.ai.symm hu
  have pi := disjoint_left.mp h.sep.symm hp
  have xyz := h.xyz
  have nd := h.distinct
  simp only [xyz,mem_insert,mem_singleton,not_or] at ui pi
  simp at nd
  constructor
  · rintro ⟨V,w,xv,e⟩
    have mem (j : Fin n) : (j ∈ V ∧ ¬(j = x ∨ j = y ∨ j = z)) ↔ j = u ∨ j = p := by
      simpa only [xyz,mem_sdiff,mem_insert,mem_singleton] using
        (show j ∈ V \ I ↔ j ∈ ({u,p} : Finset (Fin n)) by rw [e])
    by_cases yy : y ∈ V <;> by_cases zz : z ∈ V
    · have q : V = {u,x,y,z,p} := by
        ext j; have := mem j; simp only [mem_insert,mem_singleton]; grind
      exact Or.inr (Or.inr (Or.inr (q ▸ w)))
    · have q : V = {u,x,y,p} := by
        ext j; have ha := mem j; have hb := mem u; have hc := mem p
        simp only [mem_insert,mem_singleton]; grind
      exact Or.inr (Or.inl (q ▸ w))
    · have q : V = {u,x,z,p} := by
        ext j; have ha := mem j; have hb := mem u; have hc := mem p
        simp only [mem_insert,mem_singleton]; grind
      exact Or.inr (Or.inr (Or.inl (q ▸ w)))
    have q : V = {u,x,p} := by
      ext j; have ha := mem j; have hb := mem u; have hc := mem p
      simp only [mem_insert,mem_singleton]; grind
    exact Or.inl (q ▸ w)
  rintro (s|s|s|s)
  all_goals
    refine ⟨_,s,by simp,?_⟩
    ext j
    simp only [xyz,mem_sdiff,mem_insert,mem_singleton]
    grind

lemma Frame.sharp (h : Frame S x y z r I P A) (tags : P = {a,b,c})
    (m : ∃ d : Fin n, d ∉ ({x,y,z,a,b,c} : Finset (Fin n)) ∧
        ∀ p ∈ ({a,b,c} : Finset (Fin n)), Side S {x,d,p} ∨ Side S {x,y,d,p} ∨
          Side S {x,z,d,p} ∨ Side S {x,y,z,d,p}) : Sharp S I A P x := by
  obtain ⟨d,dout,t⟩ := m
  have da : d ∈ A := by
    simp [h.outside,h.xyz,tags] at dout ⊢
    tauto
  refine ⟨d,da,fun p hp => (h.on hp da).mpr ?_⟩
  simpa only [On,insert_comm x d,insert_comm y d,insert_comm z d] using t p (tags ▸ hp)

lemma Frame.high (h : Frame S x y z r I P A) (tags : P = {a,b,c})
    (nd : [x,y,z,a,b,c,r].Nodup)
    (ab : Side S {x,y,z,a,b}) (ac : Side S {x,y,z,a,c}) (bc : Side S {x,y,z,b,c})
    (hi : 3*n-6 ≤ (face S x).card) :
    13 ≤ singlesCost S A x y z a b c + pairsCost S A x y z a b c +
      bit (¬Active S I A x a) + bit (¬Active S I A x b) + bit (¬Active S I A x c) +
      bit (Sharp S I A P x) := by
  obtain ⟨cap,eq⟩ := six_lift S x y z a b c r h.ok h.root nd ab ac bc
  have lo := h.reserve_ge tags (by simp at nd ⊢; grind)
  have paid := h.paid_le tags
  have acc := h.account
  have := h.big
  by_cases t : (face (del (del S z) y) x).card = 3*n-12
  · rw [yes (h.sharp tags (eq t))]
    omega
  omega
end SplitSix

namespace SplitSix
open Finset OP2807.Bridge SplitPuncture
variable {n : ℕ} {S : Finset (Finset (Fin n))}
  {A P I U V B C D : Finset (Fin n)} {x y z r a b c p u v : Fin n} {d : Log n}
  {i j k t : ℕ} {m : Bool}

structure Realizes (d : Log n) (A : Finset (Fin n)) : Prop where
  out : ∀ l, d.m l ∈ A
  pick : ∀ l, (∃ a ∈ A, Side d.S (insert a (core d.f l))) →
      Side d.S (insert (d.m l) (core d.f l))

lemma chooseMarkers (f : Fin 6 ↪ Fin n) (S : Finset (Finset (Fin n))) (h : A.Nonempty) :
    ∃ m : ℕ → Fin n, Realizes ⟨S,f,m⟩ A := by
  classical
  obtain ⟨a,ha⟩ := h
  have aux (l : ℕ) : ∃ u ∈ A, (∃ v ∈ A, Side S (insert v (core f l))) →
      Side S (insert u (core f l)) := by
    by_cases g : ∃ v ∈ A, Side S (insert v (core f l))
    · obtain ⟨u,b,c⟩ := g
      exact ⟨u,b,fun _ => c⟩
    exact ⟨a,ha,fun e => (g e).elim⟩
  choose m a b using aux
  exact ⟨m,a,b⟩

def pattern6 (l : ℕ) := univ.filter fun i : Fin 6 => l.testBit i.val = true
def matches6 (l : ℕ) (m : Bool) (B : Finset (Fin 6)) : Bool :=
  (l.testBit 6 == m) && decide (pattern6 l = B)

lemma Realizes.hit (w : Realizes d A) (l : ℕ) (m : Bool) (B : Finset (Fin 6))
    (check : matches6 l m B = true) : d.hit l ↔ Has d.S A m (B.map d.f) := by
  simp only [matches6,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at check
  obtain ⟨em,rfl⟩ := check
  cases m
  · rw [pure_has]
    simp [Log.hit,row,core,pattern6,em]
  rw [mark_has]
  unfold Log.hit row
  rw [if_pos em]
  exact ⟨fun a => ⟨_,w.out l,a⟩,w.pick l⟩

def stencil (i j k t : ℕ) (m : Bool) (x y z : Fin 6) (B : Finset (Fin 6)) : Bool :=
  matches6 (t+i) m (insert x B) &&
  matches6 (t+j) m (insert y B) &&
  matches6 (t+k) m (insert z B) &&
  matches6 (t+i+j) m (insert x (insert y B)) &&
  matches6 (t+i+k) m (insert x (insert z B)) &&
  matches6 (t+j+k) m (insert y (insert z B)) &&
  matches6 (t+7) m (insert x (insert y (insert z B)))

structure Panel (d : Log n) (A : Finset (Fin n)) (i j k t : ℕ) (m : Bool)
    (x y z : Fin n) (B : Finset (Fin n)) : Prop where
  h1 : d.hit (t+i) ↔ Has d.S A m (insert x B)
  h2 : d.hit (t+j) ↔ Has d.S A m (insert y B)
  h3 : d.hit (t+k) ↔ Has d.S A m (insert z B)
  h12 : d.hit (t+j+i) ↔ Has d.S A m (insert x (insert y B))
  h13 : d.hit (t+k+i) ↔ Has d.S A m (insert x (insert z B))
  h23 : d.hit (t+j+k) ↔ Has d.S A m (insert y (insert z B))
  h7 : d.hit (t+7) ↔ Has d.S A m (insert x (insert y (insert z B)))
  marked : ∀ u ∈ masks i j k t, d.hit u → m = true →
    Side d.S (insert (d.m u) (insert x B)) ∨
    Side d.S (insert (d.m u) (insert x (insert y B))) ∨
    Side d.S (insert (d.m u) (insert x (insert z B))) ∨
    Side d.S (insert (d.m u) (insert x (insert y (insert z B))))

lemma Realizes.panel (w : Realizes d A) (i j k t : ℕ) (m : Bool)
    (x y z : Fin 6) (B : Finset (Fin 6)) (ch : stencil i j k t m x y z B = true) :
    Panel d A i j k t m (d.f x) (d.f y) (d.f z) (B.map d.f) := by
  simp only [stencil,Bool.and_eq_true] at ch
  obtain ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h12⟩,h13⟩,h23⟩,h7⟩ := ch
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [map_insert] using w.hit _ _ _ h1
  · simpa only [map_insert] using w.hit _ _ _ h2
  · simpa only [map_insert] using w.hit _ _ _ h3
  · rw [show t+j+i=t+i+j by omega]
    simpa only [map_insert] using w.hit _ _ _ h12
  · rw [show t+k+i=t+i+k by omega]
    simpa only [map_insert] using w.hit _ _ _ h13
  · simpa only [map_insert] using w.hit _ _ _ h23
  · simpa only [map_insert] using w.hit _ _ _ h7
  intro u hu h r
  have aux {U : Finset (Fin 6)} (v : matches6 u m U = true) :
      Side d.S (insert (d.m u) (U.map d.f)) := by
    simp only [matches6,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at v
    obtain ⟨e,rfl⟩ := v
    unfold Log.hit row at h
    rwa [if_pos (e.trans r)] at h
  simp only [masks,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact Or.inl (by simpa only [map_insert] using aux h1)
  · exact Or.inr (Or.inl (by simpa only [map_insert] using aux h12))
  · exact Or.inr (Or.inr (Or.inl (by simpa only [map_insert] using aux h13)))
  exact Or.inr (Or.inr (Or.inr (by simpa only [map_insert] using aux h7)))

lemma Panel.one (e : Panel d A i j k t m x y z B) :
    count (d.single i j k t) = sc d.S A x y z m B := by
  simp only [Log.single,count,Log.edge,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,sc,show t+i+j=t+j+i by omega,show t+i+k=t+k+i by omega,
    e.h12,e.h13,e.h23,e.h7]

lemma Panel.two (e : Panel d A i j k t false x y z B) :
    count (d.ends i j k t) = ec d.S A x y z B := by
  simp only [Log.ends,count,Log.edge,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,ec,show t+k+j=t+j+k by omega,
    e.h1,e.h2,e.h3,e.h12,e.h13,e.h23]

lemma Panel.active (e : Panel d A i j k t true x y z {p})
    (h : Frame d.S x y z r I P A) (w : Realizes d A) (hp : p ∈ P) :
    (Active d.S I A x p ↔ ∃ l ∈ masks i j k t, d.hit l) ∧
    ∀ l ∈ masks i j k t, d.hit l → Over d.S I x p (d.m l) := by
  have aux : ∀ l ∈ masks i j k t, d.hit l → Over d.S I x p (d.m l) :=
    fun l hl a => (h.on hp (w.out l)).mpr (e.marked l hl a rfl)
  refine ⟨⟨?_,?_⟩,aux⟩
  · rintro ⟨u,hu,o⟩
    rcases (h.on hp hu).mp o with v|v|v|v
    · exact ⟨_,by simp [masks],e.h1.mpr (mark_has.mpr ⟨u,hu,v⟩)⟩
    · refine ⟨t+j+i,?_,e.h12.mpr (mark_has.mpr ⟨u,hu,v⟩)⟩
      simp [masks,show t+j+i=t+i+j by omega]
    · refine ⟨t+k+i,?_,e.h13.mpr (mark_has.mpr ⟨u,hu,v⟩)⟩
      simp [masks,show t+k+i=t+i+k by omega]
    exact ⟨t+7,by simp [masks],e.h7.mpr (mark_has.mpr ⟨u,hu,v⟩)⟩
  rintro ⟨l,hl,a⟩
  exact ⟨_,w.out l,aux l hl a⟩

lemma Panel.three (e : Panel d A i j k t true x y z {p})
    (h : Frame d.S x y z r I P A) (w : Realizes d A) (hp : p ∈ P) :
    count (d.mixed i j k t) = mc d.S A x y z {p} + bit (¬Active d.S I A x p) := by
  have eq : d.absent i j k t ↔ ¬Active d.S I A x p := not_congr (e.active h w hp).1.symm
  simp only [Log.mixed,count,Log.edge,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,mc,e.h1,e.h2,e.h3,e.h12,e.h13,e.h23,e.h7,eq]
  simp only [add_assoc]


lemma count_add (l m : List Prop) : count (l ++ m) = count l + count m := by simp [count]

lemma high_of_panels (h : Frame d.S x y z r I {a,b,c} A)
    (w : Realizes d A)
    (hi : 13 ≤ singlesCost d.S A x y z a b c + pairsCost d.S A x y z a b c +
      bit (¬Active d.S I A x a) + bit (¬Active d.S I A x b) + bit (¬Active d.S I A x c) +
      bit (Sharp d.S I A {a,b,c} x))
    (u : d.hit 7 ↔ Side d.S {x,y,z})
    (s₁ : Panel d A i j k 8 false x y z {a})
    (s₂ : Panel d A i j k 16 false x y z {b})
    (s₃ : Panel d A i j k 32 false x y z {c})
    (s₄ : Panel d A i j k 64 true x y z ∅)
    (b₁ : Panel d A i j k 48 false x y z {b,c})
    (b₂ : Panel d A i j k 40 false x y z {a,c})
    (b₃ : Panel d A i j k 24 false x y z {a,b})
    (m₁ : Panel d A i j k 72 true x y z {a})
    (m₂ : Panel d A i j k 80 true x y z {b})
    (m₃ : Panel d A i j k 96 true x y z {c}) :
    11 ≤ count (d.items i j k) := by
  have sh : bit (Sharp d.S I A {a,b,c} x) ≤ bit (d.tight i j k) := by
    by_cases f : Sharp d.S I A {a,b,c} x
    · have g : d.tight i j k := by
        obtain ⟨v,hv,t⟩ := f
        refine ⟨v,?_⟩
        have step {p l} (s : Panel d A i j k l true x y z {p})
            (hp : p ∈ ({a,b,c} : Finset (Fin n))) :
            (∃ u ∈ masks i j k l, d.hit u) ∧ ∀ u ∈ masks i j k l, d.hit u → d.m u = v := by
          obtain ⟨e,g⟩ := s.active h w hp
          exact ⟨e.mp ⟨_,hv,t p hp⟩,fun u hu z =>
            h.marker hp (w.out u) hv (g u hu z) (t p hp)⟩
        intro l hl
        simp at hl
        rcases hl with rfl|rfl|rfl
        · exact step m₁ (by simp)
        · exact step m₂ (by simp)
        exact step m₃ (by simp)
      rw [yes g]
      exact bit_le _
    rw [no f]
    exact Nat.zero_le _
  simp only [Log.items,count_add,s₁.one,s₂.one,s₃.one,s₄.one,b₁.two,b₂.two,b₃.two,
    m₁.three h w (by simp),m₂.three h w (by simp),m₃.three h w (by simp),count_cons,u]
  unfold singlesCost pairsCost at hi
  omega

def direction (i j k : ℕ) (x y z : Fin 6) :=
  matches6 7 false {x,y,z} &&
  stencil i j k 8 false x y z {3} && stencil i j k 16 false x y z {4} &&
  stencil i j k 32 false x y z {5} && stencil i j k 64 true x y z ∅ &&
  stencil i j k 48 false x y z {4,5} && stencil i j k 40 false x y z {3,5} &&
  stencil i j k 24 false x y z {3,4} &&
  stencil i j k 72 true x y z {3} && stencil i j k 80 true x y z {4} &&
  stencil i j k 96 true x y z {5}

lemma check_dir (w : Realizes d A) (X Y Z : Fin 6) (i j k : ℕ)
    (ch : direction i j k X Y Z = true)
    (h : Frame d.S (d.f X) (d.f Y) (d.f Z) r I {d.f 3,d.f 4,d.f 5} A)
    (nd : [d.f X,d.f Y,d.f Z,d.f 3,d.f 4,d.f 5,r].Nodup)
    (ab : Side d.S {d.f X,d.f Y,d.f Z,d.f 3,d.f 4})
    (ac : Side d.S {d.f X,d.f Y,d.f Z,d.f 3,d.f 5})
    (bc : Side d.S {d.f X,d.f Y,d.f Z,d.f 4,d.f 5})
    (hi : 3*n-6 ≤ (face d.S (d.f X)).card) : 11 ≤ count (d.items i j k) := by
  simp only [direction,Bool.and_eq_true] at ch
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨g,s₁⟩,s₂⟩,s₃⟩,s₄⟩,b₁⟩,b₂⟩,b₃⟩,m₁⟩,m₂⟩,m₃⟩ := ch
  apply high_of_panels h w (h.high rfl nd ab ac bc hi)
  · simpa only [map_insert,map_singleton,pure_has] using w.hit _ _ _ g
  · simpa only [map_singleton] using w.panel _ _ _ _ _ _ _ _ _ s₁
  · simpa only [map_singleton] using w.panel _ _ _ _ _ _ _ _ _ s₂
  · simpa only [map_singleton] using w.panel _ _ _ _ _ _ _ _ _ s₃
  · simpa only [map_empty] using w.panel _ _ _ _ _ _ _ _ _ s₄
  · simpa only [map_insert,map_singleton] using w.panel _ _ _ _ _ _ _ _ _ b₁
  · simpa only [map_insert,map_singleton] using w.panel _ _ _ _ _ _ _ _ _ b₂
  · simpa only [map_insert,map_singleton] using w.panel _ _ _ _ _ _ _ _ _ b₃
  · simpa only [map_singleton] using w.panel _ _ _ _ _ _ _ _ _ m₁
  · simpa only [map_singleton] using w.panel _ _ _ _ _ _ _ _ _ m₂
  · simpa only [map_singleton] using w.panel _ _ _ _ _ _ _ _ _ m₃
end SplitSix

namespace SplitSix
open Finset OP2807.Bridge SplitPuncture
variable {n : ℕ} {S : Finset (Finset (Fin n))}
  {A P I U V B C D : Finset (Fin n)} {x y z r a b c p u v : Fin n} {d : Log n}

def slot (i : ℕ) : Fin 6 := if i = 1 then 0 else if i = 2 then 1 else 2
def tagNum (t : ℕ) : Fin 6 := if t = 48 then 3 else if t = 40 then 4 else 5
def pairNum (t : ℕ) : Finset (Fin 6) :=
  if t = 48 then {4,5} else if t = 40 then {3,5} else {3,4}

lemma Realizes.normal (e : Realizes d A)
    (m : Normal d.S (d.f 0) (d.f 1) (d.f 3) (d.f 4) (d.f 5)
      {d.f 0,d.f 1,d.f 2} {d.f 3,d.f 4,d.f 5}) : d.normal := by
  let P : Finset (Fin n) := {d.f 3,d.f 4,d.f 5}
  have pp {t : ℕ} (ht : t ∈ [48,40,24]) : d.f (tagNum t) ∈ P := by
    unfold P tagNum
    split_ifs <;> simp
  have ii (i : ℕ) : d.f (slot i) ∈ ({d.f 0,d.f 1,d.f 2} : Finset (Fin n)) := by
    unfold slot
    split_ifs <;> simp
  have pair {t : ℕ} (ht : t ∈ [48,40,24]) : (pairNum t).map d.f = P.erase (d.f (tagNum t)) := by
    have ne (i j : Fin 6) (h : i ≠ j) := d.f.injective.ne h
    have e₁ := ne 3 4 (by decide)
    have e₂ := ne 3 5 (by decide)
    have e₃ := ne 4 5 (by decide)
    simp at ht
    rcases ht with rfl|rfl|rfl <;> ext a <;>
      simp [pairNum,P,tagNum] <;> grind
  have one {t i : ℕ} (ht : t ∈ [48,40,24]) (hi : i ∈ [1,2,4]) :
      d.hit (t+i) ↔ Side d.S (insert (d.f (slot i)) (P.erase (d.f (tagNum t)))) := by
    have ck : matches6 (t+i) false (insert (slot i) (pairNum t)) = true := by
      simp at ht hi
      rcases ht with rfl|rfl|rfl <;> rcases hi with rfl|rfl|rfl <;> decide +kernel
    simpa only [map_insert,pure_has,pair ht] using e.hit _ _ _ ck
  have two {t i j : ℕ} (ht : t ∈ [48,40,24]) (hi : i ∈ [1,2,4])
      (hj : j ∈ [1,2,4]) (ij : i ≠ j) :
      d.hit (t+i+j) ↔ Side d.S (insert (d.f (slot j)) (insert (d.f (slot i))
        (P.erase (d.f (tagNum t))))) := by
    have ck : matches6 (t+i+j) false (insert (slot j) (insert (slot i) (pairNum t))) = true := by
      simp at ht hi hj
      rcases ht with rfl|rfl|rfl <;> rcases hi with rfl|rfl|rfl <;>
        rcases hj with rfl|rfl|rfl <;> first | contradiction | decide +kernel
    simpa only [map_insert,pure_has,pair ht] using e.hit _ _ _ ck
  constructor
  · intro t ht i hi u
    apply (e.hit 49 false {0,4,5} (by decide +kernel)).mpr
    simpa only [map_insert,map_singleton,pure_has] using
      m.1 _ (pp ht) _ (ii i) ((one ht hi).mp u)
  intro t ht i hi j hj ij u v
  have ne : slot i ≠ slot j := by
    simp at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> first | contradiction | decide
  apply (e.hit 51 false {0,1,4,5} (by decide +kernel)).mpr
  simpa only [map_insert,map_singleton,pure_has] using
    m.2 _ (pp ht) _ (ii i) _ (ii j) (d.f.injective.ne ne)
      ((one ht hi).mp u) ((two ht hi hj ij).mp v)

lemma fan_all (nd : [x,y,z,a,b,c,r].Nodup)
    (ab : Side S {x,y,z,a,b}) (ac : Side S {x,y,z,a,c}) (bc : Side S {x,y,z,b,c}) :
    Fan S (({x,y,z} : Finset (Fin n)) ∪ {a,b,c})ᶜ {a,b,c} := by
  have dj : Disjoint ({x,y,z} : Finset (Fin n)) {a,b,c} := by
    simp at nd ⊢; grind
  simp at nd
  refine ⟨card_eq_three.mpr ⟨a,b,c,by grind,by grind,by grind,rfl⟩,
      disjoint_left.mpr (fun i k m => mem_compl.mp k (mem_union_right _ m)),?_⟩
  intro p hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · convert bc.flip using 1
    ext i; simp only [mem_insert,mem_compl,mem_union,mem_singleton]; grind
  · convert ac.flip using 1
    ext i; simp only [mem_insert,mem_compl,mem_union,mem_singleton]; grind
  convert ab.flip using 1
  ext i; simp only [mem_insert,mem_compl,mem_union,mem_singleton]; grind

lemma fan_points (h : Fan S (({x,y,z} : Finset (Fin n)) ∪ {a,b,c})ᶜ {a,b,c})
    (nd : [x,y,z,a,b,c,r].Nodup) :
    Side S {x,y,z,a,b} ∧ Side S {x,y,z,a,c} ∧ Side S {x,y,z,b,c} := by
  simp at nd
  refine ⟨?_,?_,?_⟩
  · convert (h.2.2 c (by simp)).flip using 1
    ext i; simp only [mem_insert,mem_compl,mem_union,mem_singleton]; grind
  · convert (h.2.2 b (by simp)).flip using 1
    ext i; simp only [mem_insert,mem_compl,mem_union,mem_singleton]; grind
  convert (h.2.2 a (by simp)).flip using 1
  ext i; simp only [mem_insert,mem_compl,mem_union,mem_singleton]; grind

lemma frameOf (hn : 10 ≤ n) (hs : split_sides_two_weakly_compatible S)
    (hr : ∀ U ∈ S, r ∉ U) (per : ∀ U : Finset (Fin n), U.card ≤ 2 → Side S U)
    (nd : [x,y,z,a,b,c,r].Nodup) (fa : Fan S A {a,b,c})
    (ix : I = {x,y,z}) (ap : A = (I ∪ {a,b,c})ᶜ) :
    Frame S x y z r I {a,b,c} A := by
  refine ⟨hn,hs,hr,per,?_,ix,?_,ap,fa⟩
  · simp at nd ⊢; grind
  rw [ix]
  simp at nd ⊢; grind


set_option maxHeartbeats 6000000 in
lemma ready_of (d : Log n) (r : Fin n)
    (hn : 10 ≤ n) (hs : split_sides_two_weakly_compatible d.S)
    (hr : ∀ U ∈ d.S, r ∉ U)
    (per : ∀ U : Finset (Fin n), U.card ≤ 2 → Side d.S U)
    (lower : ∀ T : Finset (Fin n), 4 ≤ T.card → T.card ≤ 5 →
      (T.filter fun i => T.erase i ∈ d.S ∨ (T.erase i)ᶜ ∈ d.S).card ≤ 2)
    (nd : [d.f 0,d.f 1,d.f 2,d.f 3,d.f 4,d.f 5,r].Nodup)
    (w : Realizes d (univ.map d.f)ᶜ)
    (fa : Fan d.S (({d.f 0,d.f 1,d.f 2} : Finset (Fin n)) ∪ {d.f 3,d.f 4,d.f 5})ᶜ
        {d.f 3,d.f 4,d.f 5})
    (m : Normal d.S (d.f 0) (d.f 1) (d.f 3) (d.f 4) (d.f 5)
      {d.f 0,d.f 1,d.f 2} {d.f 3,d.f 4,d.f 5})
    (hi : ∀ i ∈ ({d.f 0,d.f 1,d.f 2} : Finset (Fin n)), 3*n-6 ≤ (face d.S i).card) :
    Ready d := by
  let I : Finset (Fin n) := {d.f 0,d.f 1,d.f 2}
  let A := (univ.map d.f)ᶜ
  have ap : A = (I ∪ {d.f 3,d.f 4,d.f 5})ᶜ := by
    have e : (univ : Finset (Fin 6)) = {0,1,2,3,4,5} := by decide
    simp only [A,e,map_insert,map_singleton,I,insert_union,singleton_union]
  obtain ⟨ab,ac,bc⟩ := fan_points fa nd
  refine ⟨hn,hs,lower,fun l => mem_compl.mp (w.out l),?_,?_,?_,w.normal m,?_,?_,?_⟩
  · apply (w.hit 31 false {0,1,2,3,4} (by decide +kernel)).mpr
    simpa only [map_insert,map_singleton,pure_has] using ab
  · apply (w.hit 47 false {0,1,2,3,5} (by decide +kernel)).mpr
    simpa only [map_insert,map_singleton,pure_has] using ac
  · apply (w.hit 55 false {0,1,2,4,5} (by decide +kernel)).mpr
    simpa only [map_insert,map_singleton,pure_has] using bc
  · have f := frameOf hn hs hr per nd (ap.symm ▸ fa : Fan d.S A {d.f 3,d.f 4,d.f 5})
      (show I = _ from rfl) ap
    exact check_dir w 0 1 2 1 2 4 (by decide +kernel) f nd ab ac bc (hi _ (by simp))
  · have ny : [d.f 1,d.f 0,d.f 2,d.f 3,d.f 4,d.f 5,r].Nodup := by simp at nd ⊢; grind
    have iy : I = {d.f 1,d.f 0,d.f 2} := insert_comm _ _ _
    have f := frameOf hn hs hr per ny (ap.symm ▸ fa : Fan d.S A {d.f 3,d.f 4,d.f 5}) iy ap
    apply check_dir w 1 0 2 2 1 4 (by decide +kernel) f ny _ _ _ (hi _ (by simp))
    all_goals rw [insert_comm (d.f 1) (d.f 0)]; assumption
  have nz : [d.f 2,d.f 0,d.f 1,d.f 3,d.f 4,d.f 5,r].Nodup := by simp at nd ⊢; grind
  have iz : I = {d.f 2,d.f 0,d.f 1} := by ext; simp [I]; tauto
  have f := frameOf hn hs hr per nz (ap.symm ▸ fa : Fan d.S A {d.f 3,d.f 4,d.f 5}) iz ap
  apply check_dir w 2 0 1 4 1 2 (by decide +kernel) f nz _ _ _ (hi _ (by simp))
  all_goals rw [insert_comm (d.f 2) (d.f 0),insert_comm (d.f 2) (d.f 1)]; assumption

lemma existsReady (hn : 10 ≤ n)
    (S : Finset (Finset (Fin n))) (x y z a b c r : Fin n)
    (hs : split_sides_two_weakly_compatible S)
    (hr : ∀ U ∈ S, r ∉ U)
    (per : ∀ U : Finset (Fin n), U.card ≤ 2 → Side S U)
    (lower : ∀ T : Finset (Fin n), 4 ≤ T.card → T.card ≤ 5 →
      (T.filter fun i => T.erase i ∈ S ∨ (T.erase i)ᶜ ∈ S).card ≤ 2)
    (hd : [x,y,z,a,b,c,r].Nodup)
    (ab : Side S {x,y,z,a,b}) (ac : Side S {x,y,z,a,c}) (bc : Side S {x,y,z,b,c})
    (hi : ∀ i ∈ ({x,y,z} : Finset (Fin n)), 3*n-6 ≤ (face S i).card) :
    ∃ d : Log n, d.S = S ∧ Ready d := by
  obtain ⟨X,Y,Z,L,M,N,nd,eq,ep,norm⟩ := normalize S x y z a b c r hd
  have e : [X,Y,Z,L,M,N].Nodup := by simp at nd ⊢; grind
  let f : Fin 6 ↪ Fin n := ⟨[X,Y,Z,L,M,N].get,e.injective_get⟩
  have non : (univ.map f)ᶜ.Nonempty := by
    rw [← card_pos,card_compl,card_map,card_univ,Fintype.card_fin,Fintype.card_fin]
    omega
  obtain ⟨m,w⟩ := chooseMarkers f S non
  refine ⟨⟨S,f,m⟩,rfl,ready_of _ r hn hs hr per lower nd w ?_ norm ?_⟩
  · change Fan S (({X,Y,Z} : Finset (Fin n)) ∪ {L,M,N})ᶜ {L,M,N}
    rw [eq,ep]
    exact fan_all hd ab ac bc
  change ∀ i ∈ ({X,Y,Z} : Finset (Fin n)), 3*n-6 ≤ (face S i).card
  rwa [eq]
end SplitSix

theorem two_weakly_compatible_six_fan_reduction {n : ℕ} (hn : 10 ≤ n)
    (S : Finset (Finset (Fin n))) (x y z a b c r : Fin n)
    (hs : split_sides_two_weakly_compatible S)
    (hr : ∀ U ∈ S, r ∉ U)
    (per : ∀ U : Finset (Fin n), U.card ≤ 2 → OP2807.Bridge.Side S U)
    (lower : ∀ T : Finset (Fin n), 4 ≤ T.card → T.card ≤ 5 →
      (T.filter fun i => T.erase i ∈ S ∨ (T.erase i)ᶜ ∈ S).card ≤ 2)
    (hd : [x,y,z,a,b,c,r].Nodup)
    (ab : OP2807.Bridge.Side S {x,y,z,a,b})
    (ac : OP2807.Bridge.Side S {x,y,z,a,c})
    (bc : OP2807.Bridge.Side S {x,y,z,b,c})
    (hi : ∀ i ∈ ({x,y,z} : Finset (Fin n)), 3*n-6 ≤ (SplitPuncture.face S i).card) :
    ∃ d : SplitSix.Log n, d.S = S ∧ SplitSix.Ready d := by
  exact SplitSix.existsReady hn S x y z a b c r hs hr per lower hd ab ac bc hi
