import AFTD.Prelude
import AFTD.Kb.Tcs.CslibURMStateExt

/-!
# rank_pair_adjacent_transfer_trap

Topic: social_choice   Node: 17b8f445e99f

Provenance: original. Related work: OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2, https://arxiv.org/pdf/2612.15764#page=17. Experiments 99886, 99908, 99909 and 99919.

There exist four permutations A,B,C,D of Fin 19. For each index i the total at i of A and B is entry i of (2,4,6,9,11,12,14,16,17,18,19,20,22,24,25,27,30,32,34). Both the A,B and the C,D totals are strictly increasing. For each i the C,D total plus the indicator of i=18 equals the A,B total plus the indicator of i=0. There exist two functions rows and ranks from Fin 19 to Bool with the following invariant for every state S reachable in zero or more RankPairAdjacent.Move steps from initial A B 18 0. For each Boolean d, the rows color of the index marked d is d. For each index i and Boolean b, the ranks color of slot b of the pair at i equals the rows color of i. Any two rows with equal points have identical pairs. The indices marked true and false are distinct. For each d, the points at the index marked d equal the C,D total at that index plus one when d is true, and the points there plus one equal that total when d is false.
-/

namespace RankPairAdjacent
set_option maxRecDepth 8192

abbrev Rows (n : ℕ) := Fin n → Fin n × Fin n

/-- A state marks the row carrying the surplus by true and the row
carrying the deficit by false. Ranks within a row are unordered. -/
abbrev State (n : ℕ) := Rows n × (Bool → Fin n)

def ordered {n : ℕ} (r s : Fin n) : Fin n × Fin n :=
  if r ≤ s then (r,s) else (s,r)

def slot {n : ℕ} (p : Fin n × Fin n) (b : Bool) : Fin n :=
  if b then p.2 else p.1

def initial {n : ℕ} (A B : Equiv.Perm (Fin n)) (x y : Fin n) : State n :=
  (fun i => ordered (A i) (B i), fun d => if d then x else y)

def total {n : ℕ} (A B : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  (A i).val + (B i).val

def points {n : ℕ} (p : Fin n × Fin n) : ℕ := p.1.val + p.2.val

def adjacent {n : ℕ} (d : Bool) (r s : Fin n) : Prop :=
  (if d then r.val else s.val) = (if d then s.val else r.val) + 1

def exchange {n : ℕ} (P : Rows n) (x j : Fin n) (a b : Bool) : Rows n :=
  fun i =>
    if i = x then ordered (slot (P x) (!a)) (slot (P j) b)
    else if i = j then ordered (slot (P j) (!b)) (slot (P x) a)
    else P i

/-- A step exchanges one rank of either marked row with an adjacent
rank in another row, moving that mark to the other row. Either rank in
each row may be chosen, even if they came from different columns. -/
def Slide {n : ℕ} (S T : State n) : Prop :=
  ∃ (d a b : Bool) (j : Fin n), j ≠ S.2 d ∧
    adjacent d (slot (S.1 (S.2 d)) a) (slot (S.1 j) b) ∧
    T = (exchange S.1 (S.2 d) j a b, fun e => if e = d then j else S.2 e)

/-- Either slide a mark or redistribute the rank pairs among tied
rows. Redistributing pairs preserves the marks and every row sum. -/
def Move {n : ℕ} (S T : State n) : Prop :=
  Slide S T ∨ ∃ σ : Equiv.Perm (Fin n),
    (∀ i, points (S.1 (σ i)) = points (S.1 i)) ∧
    T = (fun i => S.1 (σ i), S.2)

private noncomputable def perm (f : Fin 19 → Fin 19) (h : ∀ i j, f i = f j → i = j) :
    Equiv.Perm (Fin 19) :=
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp (fun {i j} e => h i j e))

private noncomputable def startA := perm ![1,2,3,4,5,0,14,7,10,8,11,9,18,6,12,13,15,16,17] (by decide +kernel)
private noncomputable def startB := perm ![1,2,3,5,6,12,0,9,7,10,8,11,4,18,13,14,15,16,17] (by decide +kernel)
private noncomputable def endA := perm ![0,3,1,5,4,12,8,7,9,6,2,18,11,14,10,13,17,16,15] (by decide +kernel)
private noncomputable def endB := perm ![3,1,5,4,7,0,6,9,8,12,17,2,11,10,15,14,13,16,18] (by decide +kernel)

-- Each side has seven possible configurations. The two indices can
-- change independently, so this also covers interleaved histories.
private def region : Fin 19 → Bool :=
  ![false,false,false,false,false,true,true,false,false,false,false,false,false,false,true,true,true,true,true]

private def color : Fin 19 → Bool :=
  ![true,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,false]

private def mark (d : Bool) : Fin 7 → Fin 19 :=
  if d then ![18,17,16,6,15,5,14] else ![0,1,2,3,12,4,13]

private def table : Fin 19 → Fin 7 → Fin 19 × Fin 19 := ![
  ![(1,1), (1,2), (1,2), (1,2), (1,2), (1,2), (1,2)],
  ![(2,2), (1,2), (1,3), (1,3), (1,3), (1,3), (1,3)],
  ![(3,3), (3,3), (2,3), (2,4), (2,4), (2,4), (2,4)],
  ![(4,5), (4,5), (4,5), (3,5), (4,5), (3,6), (3,6)],
  ![(5,6), (5,6), (5,6), (5,6), (5,6), (5,5), (5,6)],
  ![(0,12), (0,12), (0,12), (0,12), (0,12), (0,13), (0,12)],
  ![(0,14), (0,14), (0,14), (0,15), (0,14), (0,14), (0,14)],
  ![(7,9), (7,9), (7,9), (7,9), (7,9), (7,9), (7,9)],
  ![(7,10), (7,10), (7,10), (7,10), (7,10), (7,10), (7,10)],
  ![(8,10), (8,10), (8,10), (8,10), (8,10), (8,10), (8,10)],
  ![(8,11), (8,11), (8,11), (8,11), (8,11), (8,11), (8,11)],
  ![(9,11), (9,11), (9,11), (9,11), (9,11), (9,11), (9,11)],
  ![(4,18), (4,18), (4,18), (4,18), (3,18), (4,18), (4,18)],
  ![(6,18), (6,18), (6,18), (6,18), (6,18), (6,18), (5,18)],
  ![(12,13), (12,13), (12,13), (12,13), (12,13), (12,13), (13,13)],
  ![(13,14), (13,14), (13,14), (13,14), (13,15), (12,15), (12,15)],
  ![(15,15), (15,15), (15,16), (14,16), (14,16), (14,16), (14,16)],
  ![(16,16), (16,17), (15,17), (15,17), (15,17), (15,17), (15,17)],
  ![(17,17), (16,17), (16,17), (16,17), (16,17), (16,17), (16,17)]]

private def assemble (f : Bool → Fin 7) : State 19 :=
  (fun i => table i (f (region i)), fun d => mark d (f d))

private lemma base : initial startA startB 18 0 = assemble (fun _ => 0) := by
  apply Prod.ext
  · have h : ∀ i, ordered (startA i) (startB i) = table i 0 := by decide +kernel
    exact funext h
  · funext d
    cases d <;> rfl

private lemma mark_region : ∀ d k, region (mark d k) = d := by decide +kernel

private lemma palette : ∀ i k b, color (slot (table i k) b) = region i := by
  decide +kernel

private lemma barrier : ∀ d k a r,
    adjacent d (slot (table (mark d k) k) a) r → color r = d := by
  unfold adjacent
  decide +kernel

set_option maxHeartbeats 1200000 in
private lemma transitions : ∀ d k j a b, region j = d → j ≠ mark d k →
    adjacent d (slot (table (mark d k) k) a) (slot (table j k) b) →
    ∃ l, mark d l = j ∧ ∀ i, region i = d →
      exchange (fun t => table t k) (mark d k) j a b i = table i l := by
  unfold adjacent
  decide +kernel

private lemma slide_closed (f : Bool → Fin 7) (T : State 19) (step : Slide (assemble f) T) :
    ∃ g, T = assemble g := by
  unfold Slide at step
  obtain ⟨d,a,b,j,hj,ha,rfl⟩ := step
  change j ≠ mark d (f d) at hj
  change adjacent d (slot (table (mark d (f d)) (f (region (mark d (f d))))) a)
    (slot (table j (f (region j))) b) at ha
  rw [mark_region] at ha
  have hz : region j = d :=
    (palette j (f (region j)) b).symm.trans (barrier d (f d) a _ ha)
  rw [hz] at ha
  obtain ⟨l,hl,he⟩ := transitions d (f d) j a b hz hj ha
  let g : Bool → Fin 7 := fun e => if e = d then l else f e
  have hg : g d = l := by simp [g]
  refine ⟨g, Prod.ext ?_ ?_⟩
  · funext i
    by_cases hi : region i = d
    · simpa only [assemble,exchange,mark_region,hz,hi,hg] using he i hi
    · have hn : i ≠ mark d (f d) := fun u =>
        hi ((congrArg region u).trans (mark_region d (f d)))
      have hm : i ≠ j := fun u => hi ((congrArg region u).trans hz)
      simp [assemble,exchange,g,hi,hn,hm]
  · funext e
    change (if e = d then j else mark e (f e)) = mark e (g e)
    by_cases h : e = d
    · subst e
      simp [hg,hl]
    · simp [g,h]

-- A sum determines which of the two configuration indices to use.
private def scoreRegion (s : ℕ) : Bool := decide ((12 ≤ s ∧ s ≤ 15) ∨ 25 ≤ s)

private lemma score_region : ∀ i k, scoreRegion (points (table i k)) = region i := by
  decide +kernel

set_option maxHeartbeats 1200000 in
private lemma same_pair : ∀ k i j, points (table i k) = points (table j k) →
    table i k = table j k := by
  decide +kernel

private lemma ties (f : Bool → Fin 7) (i j : Fin 19)
    (h : points ((assemble f).1 i) = points ((assemble f).1 j)) :
    (assemble f).1 i = (assemble f).1 j := by
  change points (table i (f (region i))) = points (table j (f (region j))) at h
  change table i (f (region i)) = table j (f (region j))
  have z : region i = region j := (score_region i (f (region i))).symm.trans
    ((congrArg scoreRegion h).trans (score_region j (f (region j))))
  rw [z] at h ⊢
  exact same_pair (f (region j)) i j h

private lemma closed (f : Bool → Fin 7) (T : State 19) (step : Move (assemble f) T) :
    ∃ g, T = assemble g := by
  unfold Move at step
  rcases step with h | ⟨σ,h,rfl⟩
  · exact slide_closed f T h
  · exact ⟨f, Prod.ext (funext fun i => ties f (σ i) i (h i)) rfl⟩

private lemma errors : ∀ d k,
    points (table (mark d k) k) + (if d then 0 else 1) =
      total endA endB (mark d k) + (if d then 1 else 0) := by
  decide +kernel

private lemma trapped (S : State 19)
    (h : Relation.ReflTransGen Move (initial startA startB 18 0) S) :
    (∀ d, region (S.2 d) = d) ∧ (∀ i b, color (slot (S.1 i) b) = region i) ∧
    (∀ i j, points (S.1 i) = points (S.1 j) → S.1 i = S.1 j) ∧
    S.2 true ≠ S.2 false ∧
    (∀ d, points (S.1 (S.2 d)) + (if d then 0 else 1) =
      total endA endB (S.2 d) + (if d then 1 else 0)) := by
  have inv : ∃ f, S = assemble f := by
    induction h with
    | refl => exact ⟨_,base⟩
    | tail _ step ih =>
      obtain ⟨f,rfl⟩ := ih
      exact closed f _ step
  obtain ⟨f,rfl⟩ := inv
  refine ⟨fun d => mark_region d (f d), fun i b => palette i (f (region i)) b, ties f, ?_, ?_⟩
  · intro he
    have bad : true = false :=
      (mark_region true (f true)).symm.trans ((congrArg region he).trans (mark_region false (f false)))
    cases bad
  · intro d
    simpa only [assemble,mark_region] using errors d (f d)

end RankPairAdjacent

theorem rank_pair_adjacent_transfer_trap :
    ∃ A B C D : Equiv.Perm (Fin 19),
      (∀ i, RankPairAdjacent.total A B i =
        (![2,4,6,9,11,12,14,16,17,18,19,20,22,24,25,27,30,32,34] : Fin 19 → ℕ) i) ∧
      (∀ i j, i < j → RankPairAdjacent.total A B i < RankPairAdjacent.total A B j) ∧
      (∀ i j, i < j → RankPairAdjacent.total C D i < RankPairAdjacent.total C D j) ∧
      (∀ i, RankPairAdjacent.total C D i + (if i = 18 then 1 else 0) =
        RankPairAdjacent.total A B i + (if i = 0 then 1 else 0)) ∧
      ∃ rows ranks : Fin 19 → Bool, ∀ S : RankPairAdjacent.State 19,
        Relation.ReflTransGen RankPairAdjacent.Move (RankPairAdjacent.initial A B 18 0) S →
        (∀ d, rows (S.2 d) = d) ∧ (∀ i b, ranks (RankPairAdjacent.slot (S.1 i) b) = rows i) ∧
        (∀ i j, RankPairAdjacent.points (S.1 i) = RankPairAdjacent.points (S.1 j) → S.1 i = S.1 j) ∧
        S.2 true ≠ S.2 false ∧
        (∀ d, RankPairAdjacent.points (S.1 (S.2 d)) + (if d then 0 else 1) =
          RankPairAdjacent.total C D (S.2 d) + (if d then 1 else 0)) := by
  exact ⟨RankPairAdjacent.startA,RankPairAdjacent.startB,RankPairAdjacent.endA,RankPairAdjacent.endB,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,RankPairAdjacent.region,RankPairAdjacent.color,RankPairAdjacent.trapped⟩
