import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelCovers
import AFTD.Kb.Tcs.PinwheelTriplingPeriods

/-!
# pinwheel_tripling_covers

Topic: combinatorics   Node: 703cff26d096

Provenance: helper lemma. OP-4711, IN-3654, arXiv:2612.45509 §8 Problem 2. Tripling family from earlier attempts, including experiments 95312 and 95424. Two forbidden patterns and explicit words from 95622, 95623, 95625 and 95633.

The tripling team with 4+r agents covers 6·3^r consecutive slots for every r.
-/

namespace WheelLower
variable {k n : ℕ} {p : Fin k → ℕ} {q : Fin k} {x : ℕ → Fin k}

/-- Every agent except the common endpoint agent also has the required
spacing across the join of two copies. -/
structure Good (p : Fin k → ℕ) (n : ℕ) (q : Fin k) (x : ℕ → Fin k) : Prop where
  first : x 0 = q
  last : x (n - 1) = q
  gap : ∀ i j, i < j → j < n → x i = x j → i + p (x i) ≤ j
  across : ∀ i j, i < n → j < n → x i = x j → x i ≠ q → i + p (x i) ≤ n + j

def start (i : ℕ) : Fin 4 :=
  if h : i < 6 then ![1,0,2,3,0,1] ⟨i,h⟩ else 0

lemma base : Good (pinwheel_tripling_periods 0) 6 1 start := by
  refine ⟨rfl,rfl,?_,?_⟩
  · have h : ∀ i j : Fin 6, i.val < j.val → start i = start j →
        i.val + pinwheel_tripling_periods 0 (start i) ≤ j.val := by decide
    intro i j lt hj eq
    exact h ⟨i,lt.trans hj⟩ ⟨j,hj⟩ lt eq
  · have h : ∀ i j : Fin 6, start i = start j → start i ≠ 1 →
        i.val + pinwheel_tripling_periods 0 (start i) ≤ 6 + j.val := by decide
    intro i j hi hj eq ne
    exact h ⟨i,hi⟩ ⟨j,hj⟩ eq ne

def extend (p : Fin k → ℕ) (n : ℕ) : Fin (k+1) → ℕ :=
  Fin.snoc p (n + 1)

lemma oldPeriod (i : Fin k) : extend p n i.castSucc = p i := by
  unfold extend
  rw [Fin.snoc_castSucc]

lemma newPeriod : extend p n (Fin.last k) = n + 1 := by
  unfold extend
  rw [Fin.snoc_last]

def pos (n t : ℕ) : ℕ :=
  if t < n then t else if t < n+n then t - n else t - (n+n)

/-- Three copies, replacing the left endpoint of the first join and the
right endpoint of the second join with the new agent. -/
def triple (n : ℕ) (x : ℕ → Fin k) (t : ℕ) : Fin (k+1) :=
  if t+1 = n ∨ t = n+n then Fin.last k else (x (pos n t)).castSucc

lemma positions {t : ℕ} (ht : t < n * 3) :
    pos n t < n ∧ (t = pos n t ∨ t = n + pos n t ∨ t = n+n + pos n t) := by
  unfold pos
  split_ifs <;> omega

lemma Good.between (hx : Good p n q x) {s t i j : ℕ}
    (hi : i < n) (hj : j < n)
    (hs : s = i ∨ s = n+i ∨ s = n+n+i)
    (ht : t = j ∨ t = n+j ∨ t = n+n+j)
    (as' : ¬ (s+1 = n ∨ s = n+n)) (at' : ¬ (t+1 = n ∨ t = n+n))
    (lt : s < t) (eq : x i = x j) :
    s + p (x i) ≤ t := by
  by_cases h : i < j
  · have := hx.gap i j h hj eq
    omega
  have long : s+n+j ≤ t+i := by omega
  by_cases endpt : x i = q
  · by_cases last : i = n-1
    · have positive : 0 < j := by omega
      have u := hx.gap 0 j positive hj (hx.first.trans (endpt.symm.trans eq))
      rw [hx.first, ← endpt] at u
      omega
    · have := hx.gap i (n-1) (by omega) (by omega) (endpt.trans hx.last.symm)
      omega
  · have := hx.across i j hi hj eq endpt
    omega

lemma Good.lift (hx : Good p n q x) (hn : 2 ≤ n) {s t : ℕ}
    (hs : s < n * 3) (ht : t < n * 3) (eq : triple n x s = triple n x t) :
    (s < t → s + extend p n (triple n x s) ≤ t) ∧
    (triple n x s ≠ q.castSucc → s + extend p n (triple n x s) ≤ n * 3 + t) := by
  unfold triple at eq ⊢
  split_ifs at eq with a b b
  · rw [if_pos a, newPeriod]
    omega
  · exact (Fin.castSucc_ne_last _ eq.symm).elim
  · exact (Fin.castSucc_ne_last _ eq).elim
  · rw [if_neg a, oldPeriod]
    have eq' := Fin.castSucc_injective _ eq
    obtain ⟨hi,ei⟩ := positions hs
    obtain ⟨hj,ej⟩ := positions ht
    refine ⟨fun lt => hx.between hi hj ei ej a b lt eq', ?_⟩
    intro ne
    have := hx.across _ _ hi hj eq' (fun h => ne (congrArg Fin.castSucc h))
    omega

lemma Good.next (hx : Good p n q x) (hn : 2 ≤ n) :
    Good (extend p n) (n * 3) q.castSucc (triple n x) := by
  constructor
  · unfold triple pos
    rw [if_neg (by omega), if_pos (by omega), hx.first]
  · have e : pos n (n * 3 - 1) = n - 1 := by unfold pos; split_ifs <;> omega
    unfold triple
    rw [if_neg (by omega), e, hx.last]
  · exact fun _ _ lt hj eq => (hx.lift hn (lt.trans hj) hj eq).1 lt
  · exact fun _ _ hi hj eq => (hx.lift hn hi hj eq).2

lemma words (r : ℕ) :
    ∃ q x, Good (pinwheel_tripling_periods r) (6 * 3 ^ r) q x := by
  induction r with
  | zero => exact ⟨1,start,base⟩
  | succ r ih =>
    obtain ⟨q,x,hx⟩ := ih
    rw [pow_succ, ← mul_assoc]
    have h : 0 < 3 ^ r := by positivity
    exact ⟨q.castSucc, triple (6 * 3 ^ r) x, hx.next (by omega)⟩

end WheelLower

theorem pinwheel_tripling_covers (r : ℕ) :
    pinwheel_covers (pinwheel_tripling_periods r) (6 * 3 ^ r) := by
  obtain ⟨_,x,hx⟩ := WheelLower.words r
  refine ⟨fun i => x i.val, ?_⟩
  intro i j lt eq
  have := hx.gap i.val j.val lt j.isLt eq
  change pinwheel_tripling_periods r (x i.val) ≤ j.val - i.val
  omega
