import AFTD.Prelude

/-!
# rank_pair_constant_step_trap

Topic: social_choice   Node: 82b32d79660e

Provenance: original. Related work: OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2, https://arxiv.org/pdf/2612.15764#page=17. Experiments 100036, 100047 and 100062 on lifting two rank permutations with distinct sums.

There exist four permutations A,B,C,D of Fin 14. The row totals of A and B are (2,4,6,7,11,12,13,14,15,16,17,20,21,24) in order. Both these totals and those of C and D are strictly increasing. At every index i the C,D total plus the indicator of i=2 equals the A,B total plus the indicator of i=0. For these permutations there is an injective function V from Fin 5 to marked tables such that the states reachable in zero or more Move steps from initial A B 2 are precisely the values of V. Every such reachable state S has its mark different from 0 and row zero equal to (1,1). Its row points at i plus the indicator of i=0 equal the C,D total at i plus the indicator that i is the mark. Moreover, for all Boolean slot choices a at the mark and c at row zero, the integer t equal to 1 plus the rank at c minus the rank at a is nonzero. Form the table exchange S 0 a c by exchanging those slots. For each Boolean u,v and every rank r reachable by zero or more Relay S 0 t steps from slot u of the exchanged marked row, the integer value of r differs from t plus the value of slot v of exchanged row zero. Relay is evaluated on the old table S.
-/

namespace RankPairConstantStep
set_option maxRecDepth 8192

abbrev Rows (n : ℕ) := Fin n → Fin n × Fin n
abbrev Marked (n : ℕ) := Rows n × Fin n

def ordered {n : ℕ} (r s : Fin n) : Fin n × Fin n :=
  if r ≤ s then (r,s) else (s,r)

def slot {n : ℕ} (p : Fin n × Fin n) (b : Bool) : Fin n :=
  if b then p.2 else p.1

/-- If slot b is exchanged, this is the rank in the other slot of the
original row. It stays untouched by that exchange. -/
def untouched {n : ℕ} (p : Fin n × Fin n) (b : Bool) : Fin n :=
  slot p (!b)

def initial {n : ℕ} (A B : Equiv.Perm (Fin n)) (x : Fin n) : Marked n :=
  (fun i => ordered (A i) (B i), x)

def total {n : ℕ} (A B : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  (A i).val + (B i).val

def points {n : ℕ} (p : Fin n × Fin n) : ℕ := p.1.val + p.2.val

def exchange {n : ℕ} (S : Marked n) (j : Fin n) (a b : Bool) : Rows n :=
  fun i =>
    if i = S.2 then ordered (untouched (S.1 S.2) a) (slot (S.1 j) b)
    else if i = j then ordered (untouched (S.1 j) b) (slot (S.1 S.2) a)
    else S.1 i

/-- A forward move passes the surplus from the marked row to another
row by swapping two ranks differing by one. -/
def Move {n : ℕ} (S T : Marked n) : Prop :=
  ∃ (j : Fin n) (a b : Bool), j ≠ S.2 ∧
    (slot (S.1 S.2) a).val = (slot (S.1 j) b).val + 1 ∧
    T = (exchange S j a b, j)

/-- After a swap between the marked row and row y, either post-swap
slot at each endpoint can be used for a constant-step path. Each
intermediate row receives r in place of r - t and passes on its
other rank s. The relation reads the original intermediate pairs
and even allows repeated visits to them. -/
def Relay {n : ℕ} (S : Marked n) (y : Fin n) (t : ℤ) (r s : Fin n) : Prop :=
  ∃ (i : Fin n) (b : Bool), i ≠ S.2 ∧ i ≠ y ∧
    (r.val : ℤ) = ((slot (S.1 i) b).val : ℤ) + t ∧ s = untouched (S.1 i) b

private noncomputable def perm (f : Fin 14 → Fin 14) (h : ∀ i j, f i = f j → i = j) :
    Equiv.Perm (Fin 14) :=
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp (fun {i j} e => h i j e))

private noncomputable def startA := perm ![1,2,6,0,5,9,8,4,7,3,13,11,10,12] (by decide +kernel)
private noncomputable def startB := perm ![1,2,0,7,6,3,5,10,8,13,4,9,11,12] (by decide +kernel)
private noncomputable def endA := perm ![1,4,2,0,6,3,5,13,11,10,7,9,8,12] (by decide +kernel)
private noncomputable def endB := perm ![2,0,3,7,5,9,8,1,4,6,10,11,13,12] (by decide +kernel)

private def table : Fin 5 → Rows 14 := ![
  ![(1,1), (2,2), (0,6), (0,7), (5,6), (3,9), (5,8), (4,10), (7,8), (3,13), (4,13), (9,11), (10,11), (12,12)],
  ![(1,1), (2,2), (0,5), (0,7), (6,6), (3,9), (5,8), (4,10), (7,8), (3,13), (4,13), (9,11), (10,11), (12,12)],
  ![(1,1), (2,2), (0,5), (0,7), (5,6), (3,9), (6,8), (4,10), (7,8), (3,13), (4,13), (9,11), (10,11), (12,12)],
  ![(1,1), (2,2), (0,5), (0,8), (5,6), (3,9), (6,7), (4,10), (7,8), (3,13), (4,13), (9,11), (10,11), (12,12)],
  ![(1,1), (2,2), (0,5), (0,7), (5,6), (3,9), (6,7), (4,10), (8,8), (3,13), (4,13), (9,11), (10,11), (12,12)]]

private def state (k : Fin 5) : Marked 14 :=
  (table k, (![2,4,6,3,8] : Fin 5 → Fin 14) k)

private lemma base : initial startA startB 2 = state 0 := by
  have h : ∀ i, ordered (startA i) (startB i) = table 0 i := by decide +kernel
  exact Prod.ext (funext h) rfl

private lemma distinct : Function.Injective state := by
  have h : ∀ k l, (state k).2 = (state l).2 → k = l := by decide +kernel
  intro k l e
  exact h k l (congrArg Prod.snd e)

private lemma single (k l : Fin 5) (j : Fin 14) (a b : Bool)
    (h : j ≠ (state k).2 ∧
      (slot ((state k).1 (state k).2) a).val = (slot ((state k).1 j) b).val + 1 ∧
      j = (state l).2 ∧ ∀ i, exchange (state k) j a b i = (state l).1 i) :
    Move (state k) (state l) :=
  ⟨j,a,b,h.1,h.2.1,Prod.ext (funext h.2.2.2).symm h.2.2.1.symm⟩

private lemma visits (k : Fin 5) :
    Relation.ReflTransGen Move (initial startA startB 2) (state k) := by
  rw [base]
  have h0 : Relation.ReflTransGen Move (state 0) (state 0) := .refl
  have h1 := h0.tail (single 0 1 4 true false (by decide +kernel))
  have h2 := h0.tail (single 0 2 6 true false (by decide +kernel))
  have h3 := h2.tail (single 2 3 3 true true (by decide +kernel))
  have h4 := h2.tail (single 2 4 8 true false (by decide +kernel))
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

set_option maxHeartbeats 800000 in
private lemma transitions : ∀ (k : Fin 5) (j : Fin 14) (a b : Bool), j ≠ (state k).2 →
    (slot ((state k).1 (state k).2) a).val = (slot ((state k).1 j) b).val + 1 →
    ∃ l, j = (state l).2 ∧ ∀ i, exchange (state k) j a b i = (state l).1 i := by
  decide +kernel

private lemma cover (S : Marked 14)
    (h : Relation.ReflTransGen Move (initial startA startB 2) S) : ∃ k, S = state k := by
  induction h with
  | refl => exact ⟨0,base⟩
  | tail _ step ih =>
    obtain ⟨k,rfl⟩ := ih
    unfold Move at step
    obtain ⟨j,a,b,hj,ha,rfl⟩ := step
    obtain ⟨l,hl,he⟩ := transitions k j a b hj ha
    exact ⟨l,Prod.ext (funext he) hl⟩

private lemma inventory : ∀ k, (state k).2 ≠ 0 ∧ (state k).1 0 = (1,1) ∧
    ∀ i, points ((state k).1 i) + (if i = 0 then 1 else 0) =
      total endA endB i + (if i = (state k).2 then 1 else 0) := by
  decide +kernel

-- Exchange slots a and c between the surplus row and the minimum row.
-- The residual signed amount to be transferred is 2, -4 or -6.
private def residual (k : Fin 5) (a c : Bool) : ℤ :=
  1 + ((slot ((state k).1 0) c).val : ℤ) -
    ((slot ((state k).1 (state k).2) a).val : ℤ)

private lemma nonzero : ∀ k a c, residual k a c ≠ 0 := by decide +kernel

-- The onward ranks avoid 2. For step 2 they also avoid 3, 4, 11 and 12.
-- Recording the bounds rules out negative or oversized arrival ranks.
private def allowed (t r : ℤ) : Bool :=
  decide (0 ≤ r ∧ r < 14 ∧ r ≠ 2 ∧
    (t ≠ 2 ∨ (r ≠ 3 ∧ r ≠ 4 ∧ r ≠ 11 ∧ r ≠ 12)))

private lemma entry : ∀ k a c u,
    allowed (residual k a c)
      ((slot (exchange (state k) 0 a c (state k).2) u).val : ℤ) = true := by
  decide +kernel

private lemma terminal : ∀ k a c v,
    allowed (residual k a c)
      (((slot (exchange (state k) 0 a c 0) v).val : ℤ) + residual k a c) = false := by
  decide +kernel

set_option maxHeartbeats 800000 in
private lemma propagate : ∀ k a c i b,
    allowed (residual k a c)
      (((slot ((state k).1 i) b).val : ℤ) + residual k a c) = true →
    allowed (residual k a c) ((untouched ((state k).1 i) b).val : ℤ) = true := by
  decide +kernel

private lemma cut (k : Fin 5) (a c u : Bool) (r : Fin 14)
    (path : Relation.ReflTransGen (Relay (state k) 0 (residual k a c))
      (slot (exchange (state k) 0 a c (state k).2) u) r) :
    allowed (residual k a c) (r.val : ℤ) = true := by
  induction path with
  | refl => exact entry k a c u
  | tail _ step ih =>
    unfold Relay at step
    obtain ⟨i,b,_,_,hr,hs⟩ := step
    rw [hr] at ih
    rw [hs]
    exact propagate k a c i b ih

private lemma trapped (S : Marked 14)
    (h : Relation.ReflTransGen Move (initial startA startB 2) S) :
    S.2 ≠ 0 ∧ S.1 0 = (1,1) ∧
    (∀ i, points (S.1 i) + (if i = 0 then 1 else 0) =
      total endA endB i + (if i = S.2 then 1 else 0)) ∧
    ∀ (a c : Bool) (t : ℤ),
      t = 1 + ((slot (S.1 0) c).val : ℤ) - ((slot (S.1 S.2) a).val : ℤ) →
      t ≠ 0 ∧ ∀ (u v : Bool) (r : Fin 14),
        Relation.ReflTransGen (Relay S 0 t) (slot (exchange S 0 a c S.2) u) r →
        (r.val : ℤ) ≠ ((slot (exchange S 0 a c 0) v).val : ℤ) + t := by
  obtain ⟨k,rfl⟩ := cover S h
  obtain ⟨hne,hfix,hpts⟩ := inventory k
  refine ⟨hne,hfix,hpts,?_⟩
  intro a c t ht
  change t = residual k a c at ht
  rw [ht]
  refine ⟨nonzero k a c,?_⟩
  intro u v r path he
  have inside := cut k a c u r path
  have bad : true = false := inside.symm.trans
    ((congrArg (allowed (residual k a c)) he).trans (terminal k a c v))
  cases bad

end RankPairConstantStep

theorem rank_pair_constant_step_trap :
    ∃ A B C D : Equiv.Perm (Fin 14),
      (∀ i, RankPairConstantStep.total A B i =
        (![2,4,6,7,11,12,13,14,15,16,17,20,21,24] : Fin 14 → ℕ) i) ∧
      (∀ i j, i < j → RankPairConstantStep.total A B i < RankPairConstantStep.total A B j) ∧
      (∀ i j, i < j → RankPairConstantStep.total C D i < RankPairConstantStep.total C D j) ∧
      (∀ i, RankPairConstantStep.total C D i + (if i = 2 then 1 else 0) =
        RankPairConstantStep.total A B i + (if i = 0 then 1 else 0)) ∧
      (∃ V : Fin 5 → RankPairConstantStep.Marked 14, Function.Injective V ∧
        ∀ S, Relation.ReflTransGen RankPairConstantStep.Move
          (RankPairConstantStep.initial A B 2) S ↔ ∃ k, S = V k) ∧
      ∀ S, Relation.ReflTransGen RankPairConstantStep.Move (RankPairConstantStep.initial A B 2) S →
        S.2 ≠ 0 ∧ S.1 0 = (1,1) ∧
        (∀ i, RankPairConstantStep.points (S.1 i) + (if i = 0 then 1 else 0) =
          RankPairConstantStep.total C D i + (if i = S.2 then 1 else 0)) ∧
        ∀ (a c : Bool) (t : ℤ),
          t = 1 + ((RankPairConstantStep.slot (S.1 0) c).val : ℤ) -
            ((RankPairConstantStep.slot (S.1 S.2) a).val : ℤ) →
          t ≠ 0 ∧ ∀ (u v : Bool) (r : Fin 14),
            Relation.ReflTransGen (RankPairConstantStep.Relay S 0 t)
              (RankPairConstantStep.slot (RankPairConstantStep.exchange S 0 a c S.2) u) r →
            (r.val : ℤ) ≠
              ((RankPairConstantStep.slot (RankPairConstantStep.exchange S 0 a c 0) v).val : ℤ) + t := by
  refine ⟨RankPairConstantStep.startA,RankPairConstantStep.startB,
    RankPairConstantStep.endA,RankPairConstantStep.endB,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    ⟨RankPairConstantStep.state,RankPairConstantStep.distinct,?_⟩,RankPairConstantStep.trapped⟩
  intro S
  refine ⟨RankPairConstantStep.cover S,?_⟩
  rintro ⟨k,rfl⟩
  exact RankPairConstantStep.visits k
