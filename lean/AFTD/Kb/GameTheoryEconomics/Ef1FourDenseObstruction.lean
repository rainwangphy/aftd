import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourBalancedObservers
import AFTD.Kb.GameTheoryEconomics.Ef1FourBlockingWalks
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourNestedReservations
import AFTD.Kb.GameTheoryEconomics.Ef1FourCompatibleMajorities

/-!
# ef1_four_dense_obstruction

Topic: fair_division   Node: c40a4228a0ed

Provenance: original. Related work: Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. A necessary density of obstructing comparisons for the four-agent question. This gives existence for three unrestricted observers and a fourth with sparse EF1 failures on near-quarter-size bundles. Compare https://arxiv.org/abs/2612.29275, which studies one deletion per side.

Fix m and any profile V of four arbitrary real valuations of bundles on Fin m. Assume that Fair V fails, so no complete allocation is EF1 with one deletion in total per comparison. Then there exist bundles X and Y satisfying both of the following. They meet EfSparse.Eligible, meaning they are disjoint with both sizes between (m−5)/4 and (m+1)/4+2 inclusive, using truncated subtraction and integer division. The total number of permutations of Fin m is at most 1024 times (m+1) cubed times the cardinality of EfSparse.frequency V X Y. This finset counts exactly those permutations whose images of X and Y give a blocker. The first image is the spare and the second an assigned rival under some allocation acceptable to the first three observers against all four slots, while the fourth fails EF1 from the spare to that rival.
-/

namespace EfSparse
open EfBox
open EfWalk (Board Complete Extends LeftRow Hole unpad)
open EfAlt (FirstCut)

abbrev Code (m : ℕ) :=
  Fin (m+1) × Fin (m+1) × Fin (m+1) × Fin 4 × Fin 4 × Fin 4

def regular (i j k n : ℕ) : Col :=
  if LeftRow i n then (if FirstCut j n then 0 else 1)
  else (if FirstCut k n then 2 else 3)

/-- The three explicit slots override the regular assignment at the
three cut indices. Index m is beyond the end of the real items. -/
def decode {m : ℕ} (c : Code m) : Board m := fun g =>
  some (if g.val = c.1.val then c.2.2.2.1
    else if g.val = c.2.1.val then c.2.2.2.2.1
    else if g.val = c.2.2.1.val then c.2.2.2.2.2
    else regular c.1.val c.2.1.val c.2.2.1.val g.val)

lemma complete_decode {m : ℕ} (c : Code m) : Complete (decode c) :=
  fun _ => ⟨_,rfl⟩

def limit (m : ℕ) (x : Tick) : Fin (m+1) := ⟨min x.1 m,by omega⟩

lemma limit_lt {m : ℕ} (g : Fin m) (x : Tick) :
    g.val < (limit m x).val ↔ g.val < x.1 := by
  change g.val < min x.1 m ↔ _
  have := g.isLt
  omega

lemma limit_clear {m : ℕ} {g : Fin m} {x : Tick}
    (ne : g.val ≠ (limit m x).val) : ¬ Hole x g.val := by
  intro e
  apply ne
  change g.val = min x.1 m
  rw [e.2,min_eq_left g.isLt.le]

lemma regular_at {m : ℕ} (u v w : Tick) (g : Fin m)
    (hu : g.val ≠ (limit m u).val)
    (hv : g.val ≠ (limit m v).val)
    (hw : g.val ≠ (limit m w).val) :
    unpad (EfAlt.board (m+7) u v w) g =
      some (regular (limit m u).val (limit m v).val (limit m w).val g.val) := by
  change (if Hole u g.val then none else if LeftRow u.1 g.val then
    EfAlt.place v g.val 0 1 else EfAlt.place w g.val 2 3) = _
  have row : LeftRow (limit m u).val g.val ↔ LeftRow u.1 g.val := by
    simp only [LeftRow,limit_lt]
  have cut (x : Tick) : FirstCut (limit m x).val g.val ↔ FirstCut x.1 g.val := by
    simp only [FirstCut,limit_lt]
  rw [if_neg (limit_clear hu)]
  by_cases l : LeftRow u.1 g.val
  · rw [if_pos l,EfAlt.place,if_neg (limit_clear hv),regular,if_pos (row.mpr l)]
    simp only [cut]
  rw [if_neg l,EfAlt.place,if_neg (limit_clear hw),regular,if_neg (mt row.mp l)]
  simp only [cut]

lemma cover {m : ℕ} {p : Board m} (hp : Complete p) (sh : EfCap.Shape p) :
    ∃ c : Code m, decode c = p := by
  obtain ⟨u,v,w,hExt⟩ := sh
  unfold Complete at hp
  choose f hf using hp
  let atCut (x : Tick) : Col :=
    if h : (limit m x).val < m then f ⟨(limit m x).val,h⟩ else 0
  have hit (g : Fin m) (x : Tick) (e : g.val = (limit m x).val) :
      some (atCut x) = p g := by
    have bound : (limit m x).val < m := by rw [← e]; exact g.isLt
    rw [hf g]
    dsimp only [atCut]
    rw [dif_pos bound]
    exact congrArg (fun y => some (f y)) (Fin.ext e.symm)
  refine ⟨(limit m u,limit m v,limit m w,atCut u,atCut v,atCut w),?_⟩
  funext g
  dsimp only [decode]
  by_cases a : g.val = (limit m u).val
  · rw [if_pos a]
    exact hit g u a
  rw [if_neg a]
  by_cases b : g.val = (limit m v).val
  · rw [if_pos b]
    exact hit g v b
  rw [if_neg b]
  by_cases c : g.val = (limit m w).val
  · rw [if_pos c]
    exact hit g w c
  rw [if_neg c]
  exact (hExt g _ (regular_at u v w g a b c)).symm

end EfSparse

namespace EfSparse
open EfVacant Finset

/-- A reserved bundle and one rival witnessing failure for the fourth
observer, while all comparisons of the three others pass. -/
def Blocker {m : ℕ} (V : Fin 4 → Bag m → ℝ) (X Y : Bag m) : Prop :=
  (∃ R, Available (fun i => V i.castSucc) X R ∧ ∃ i, R i = Y) ∧ ¬Test (V 3) X Y

lemma map_test {m : ℕ} (σ : Equiv.Perm (Fin m)) (u : Bag m → ℝ) {A B : Bag m}
    (h : Test (fun X => u (X.map σ.toEmbedding)) A B) :
    Test u (A.map σ.toEmbedding) (B.map σ.toEmbedding) := by
  rcases h with e|⟨g,hg,e⟩
  · exact .inl e
  right
  refine ⟨σ.toEmbedding g,?_,?_⟩
  · rw [mem_union,mem_map',mem_map']
    exact mem_union.mp hg
  rw [← map_erase,← map_erase]
  exact e

lemma map_partition {m : ℕ} (σ : Equiv.Perm (Fin m)) {p : EfWalk.Board m}
    (cp : EfWalk.Complete p) (g : Fin m) :
    ∃! a, g ∈ (EfWalk.bag p a).map σ.toEmbedding := by
  obtain ⟨a,ha⟩ := cp (σ.symm g)
  refine ⟨a,mem_map_equiv.mpr (EfWalk.mem_bag.mpr ha),?_⟩
  intro b hb
  have e := EfWalk.mem_bag.mp (mem_map_equiv.mp hb)
  exact Option.some.inj (e.symm.trans ha)

lemma found {m : ℕ} (V : Fin 4 → Bag m → ℝ) (loss : ¬ Fair V)
    (σ : Equiv.Perm (Fin m)) :
    ∃ p : EfWalk.Board m, EfWalk.Complete p ∧ EfCap.Shape p ∧
      (∀ a, (m-5)/4 ≤ (EfWalk.bag p a).card ∧ (EfWalk.bag p a).card ≤ (m+1)/4+2) ∧
      ∃ a b, a ≠ b ∧ Blocker V ((EfWalk.bag p a).map σ.toEmbedding)
        ((EfWalk.bag p b).map σ.toEmbedding) := by
  let v : TripleProfile m := fun i X => V i.castSucc (X.map σ.toEmbedding)
  obtain ⟨p,cp,shape,sizes,f,inj,comparisons⟩ := ef1_four_balanced_observers v
  obtain ⟨a,avoid⟩ := EfPoll.unused f
  let A (s : Fin 4) := (EfWalk.bag p s).map σ.toEmbedding
  let R (i : Fin 3) := A (f i)
  have pass (i : Fin 3) (s : Fin 4) : Test (V i.castSucc) (R i) (A s) :=
    map_test σ (V i.castSucc) (A := EfWalk.bag p (f i)) (B := EfWalk.bag p s)
      (comparisons i s)
  have avail : Available (fun i => V i.castSucc) (A a) R :=
    ⟨⟨A,map_partition σ cp,f,inj,a,avoid,rfl,fun _ => rfl⟩,
      fun i => pass i a,fun i j => pass i (f j)⟩
  have bad : ¬ ∀ i, Test (V 3) (A a) (R i) :=
    fun all => loss ((reindex V).mpr ⟨A a,R,avail,all⟩)
  obtain ⟨i,hi⟩ := not_forall.mp bad
  exact ⟨p,cp,shape,sizes,a,f i,(avoid i).symm,⟨R,avail,i,rfl⟩,hi⟩

end EfSparse

namespace EfSparse
open EfVacant EfWalk Finset
set_option maxHeartbeats 1400000

variable {m : ℕ}

/-- Both sizes lie in a band of constant width, and the slots are disjoint. -/
def Eligible (A B : Bag m) : Prop :=
  Disjoint A B ∧ (m-5)/4 ≤ A.card ∧ A.card ≤ (m+1)/4 + 2 ∧
    (m-5)/4 ≤ B.card ∧ B.card ≤ (m+1)/4 + 2

/-- Count permutations exhibiting a failed comparison of the spare with
an assigned bundle in some allocation acceptable to the other three. -/
noncomputable def frequency (V : Fin 4 → Bag m → ℝ) (A B : Bag m) :
    Finset (Equiv.Perm (Fin m)) := by
  classical
  exact univ.filter fun σ => Blocker V (A.map σ.toEmbedding) (B.map σ.toEmbedding)

abbrev Index (m : ℕ) := Code m × Fin 4 × Fin 4

def left (x : Index m) := bag (decode x.1) x.2.1
def right (x : Index m) := bag (decode x.1) x.2.2

lemma frequent {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    (ok : α → Prop) (events : α → Finset β)
    (hits : ∀ σ, ∃ i, ok i ∧ σ ∈ events i) :
    ∃ i, ok i ∧ Fintype.card β ≤ Fintype.card α * (events i).card := by
  classical
  let U := univ.filter ok
  have someU : U.Nonempty := by
    obtain ⟨i,hi,_⟩ := hits (Classical.arbitrary β)
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨i,hi,best⟩ := exists_max_image U (fun i => (events i).card) someU
  refine ⟨i,(mem_filter.mp hi).2,?_⟩
  have all : (univ : Finset β) ⊆ U.biUnion events := by
    intro σ _
    obtain ⟨j,hj,b⟩ := hits σ
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,b⟩
  rw [← card_univ (α := β)]
  exact (card_le_card all).trans ((card_biUnion_le_card_mul U events _ best).trans
    (Nat.mul_le_mul_right _ (card_le_univ U)))

lemma index_size (m : ℕ) : Fintype.card (Index m) = 1024*(m+1)^3 := by
  simp only [Index,Code,Fintype.card_prod,Fintype.card_fin]
  ring

end EfSparse

open EfVacant EfWalk EfSparse Finset in
theorem ef1_four_dense_obstruction {m : ℕ} (V : Fin 4 → Bag m → ℝ) (loss : ¬ Fair V) :
    ∃ X Y : Bag m, Eligible X Y ∧
      Fintype.card (Equiv.Perm (Fin m)) ≤ 1024*(m+1)^3 * (frequency V X Y).card := by
  classical
  have hits (σ : Equiv.Perm (Fin m)) :
      ∃ x : Index m, Eligible (EfSparse.left x) (EfSparse.right x) ∧
        σ ∈ frequency V (EfSparse.left x) (EfSparse.right x) := by
    obtain ⟨p,hp,sh,band,a,b,ab,bad⟩ := found V loss σ
    obtain ⟨c,rfl⟩ := cover hp sh
    refine ⟨(c,a,b),⟨?_,(band a).1,(band a).2,band b⟩,?_⟩
    · apply disjoint_left.mpr
      intro g hg hf
      exact ab (Option.some.inj ((mem_bag.mp hg).symm.trans (mem_bag.mp hf)))
    exact mem_filter.mpr ⟨mem_univ σ,bad⟩
  obtain ⟨x,ok,big⟩ := frequent (fun x : Index m => Eligible (EfSparse.left x) (EfSparse.right x))
    (fun x => frequency V (EfSparse.left x) (EfSparse.right x)) hits
  rw [index_size] at big
  exact ⟨_,_,ok,big⟩
