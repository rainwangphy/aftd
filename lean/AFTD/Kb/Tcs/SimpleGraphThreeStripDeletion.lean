import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphCycleOfInjectiveSequence

/-!
# simple_graph_three_strip_deletion

Topic: graphs   Node: d09201e6d83b

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1. Reconnecting the three strands of a shifted lift.

In a simple graph let an injective closed sequence of length n have r cuts in each of three successive strips. The first two cuts of each triple have length one and the last has length three. In each strip the cuts are ordered, with disjoint interiors. If the start of the first cut is adjacent to the start of the second, its end to the start of the third, and the end of the second to the end of the third, then there is a simple cycle of length n−2r provided this is at least three.
-/

namespace WGThree
variable {V : Type*} (G : SimpleGraph V)
def Loop (n : ℕ) (f : ℕ → V) : Prop :=
  f n = f 0 ∧ Set.InjOn f (Set.Iio n) ∧ ∀ i < n, G.Adj (f i) (f (i+1))

def preCut (a b c i : ℕ) :=
  if i ≤ a then i else if i ≤ b then a+b+1-i else if i ≤ c then b+c+1-i else i+2

def later (a b c i : ℕ) :=
  if i ≤ a then i else if i+b ≤ a+c then a+c+1-i else if i ≤ c then i+b-c else i+2

variable {G} {a b c n : ℕ} {f : ℕ → V}

set_option maxHeartbeats 1000000 in
lemma first_loop (h : Loop G n f) (ha : a < b) (hb : b < c) (hc : c+3 < n)
    (h1 : G.Adj (f a) (f b)) (h2 : G.Adj (f (a+1)) (f c))
    (h3 : G.Adj (f (b+1)) (f (c+3))) :
    Loop G (n-2) (f ∘ preCut a b c) := by
  obtain ⟨he,hi,hf⟩ := h
  refine ⟨?_,?_,?_⟩
  · simp only [Function.comp_apply,preCut]
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
      Nat.sub_add_cancel (by omega),he]
  · intro i h j h' e
    change i < n-2 at h
    change j < n-2 at h'
    have bd (k : ℕ) (hk : k < n-2) : preCut a b c k < n := by
      unfold preCut
      split_ifs <;> omega
    have ee := hi (bd i h) (bd j h') e
    unfold preCut at ee
    split_ifs at ee <;> omega
  · intro i h
    have direct {i j : ℕ} (hi : i < n) (he : i+1=j) : G.Adj (f i) (f j) := he ▸ hf i hi
    have back {i j : ℕ} (hi : j < n) (he : j+1=i) : G.Adj (f i) (f j) := by rw [← he]; exact (hf j hi).symm
    simp only [Function.comp_apply,preCut]
    split_ifs
      <;> first
      | omega
      | apply direct <;> omega
      | apply back <;> omega
      | convert h1 using 2 <;> omega
      | convert h2 using 2 <;> omega
      | convert h3 using 2 <;> omega

set_option maxHeartbeats 1000000 in
lemma later_loop (h : Loop G n f) (ha : a < b) (hb : b < c) (hc : c+3 < n)
    (h1 : G.Adj (f (a+1)) (f (b+1))) (h2 : G.Adj (f a) (f c))
    (h3 : G.Adj (f b) (f (c+3))) :
    Loop G (n-2) (f ∘ later a b c) := by
  obtain ⟨he,hi,hf⟩ := h
  refine ⟨?_,?_,?_⟩
  · simp only [Function.comp_apply,later]
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
      Nat.sub_add_cancel (by omega),he]
  · intro i h j h' e
    change i < n-2 at h
    change j < n-2 at h'
    have bd (k : ℕ) (hk : k < n-2) : later a b c k < n := by
      unfold later
      split_ifs <;> omega
    have ee := hi (bd i h) (bd j h') e
    unfold later at ee
    split_ifs at ee <;> omega
  · intro i h
    have direct {i j : ℕ} (hi : i < n) (he : i+1=j) : G.Adj (f i) (f j) := he ▸ hf i hi
    have back {i j : ℕ} (hi : j < n) (he : j+1=i) : G.Adj (f i) (f j) := by rw [← he]; exact (hf j hi).symm
    have h1' := h1.symm
    simp only [Function.comp_apply,later]
    split_ifs
      <;> first
      | omega
      | apply direct <;> omega
      | apply back <;> omega
      | convert h1' using 2 <;> omega
      | convert h2 using 2 <;> omega
      | convert h3 using 2 <;> omega

set_option maxHeartbeats 1000000 in
lemma iterate (h : Loop G n f) (r : ℕ) (a b c : ℕ → ℕ)
    (ho : ∀ i < r, ∀ j < r, a i < b j ∧ b i < c j)
    (hi : ∀ i < r, ∀ j < r, i < j → a j < a i ∧ b j < b i ∧ c i+3 ≤ c j)
    (hb : ∀ i < r, c i + 3 < n)
    (ha : ∀ i < r, G.Adj (f (a i+1)) (f (b i+1)) ∧
      G.Adj (f (a i)) (f (c i)) ∧ G.Adj (f (b i)) (f (c i+3))) :
    ∃ g, Loop G (n-2*r) g := by
  induction r generalizing f n a b c with
  | zero => exact ⟨f,by simpa using h⟩
  | succ r ih =>
    have hz := Nat.succ_pos r
    obtain ⟨hab,hbc⟩ := ho 0 hz 0 hz
    obtain ⟨h1,h2,h3⟩ := ha 0 hz
    have hl := later_loop h hab hbc (hb 0 hz) h1 h2 h3
    let A := fun i => a (i+1)
    let B := fun i => b (i+1)+c 0-b 0
    let C := fun i => c (i+1)-2
    have bounds (i : ℕ) (hu : i<r) :
        a (i+1) < a 0 ∧ a 0 < b (i+1) ∧ b (i+1) < b 0 ∧ c 0 + 3 ≤ c (i+1) := by
      obtain ⟨h4,h5,h6⟩ := hi 0 hz _ (Nat.succ_lt_succ hu) (by omega)
      exact ⟨h4,(ho 0 hz _ (Nat.succ_lt_succ hu)).1,h5,h6⟩
    rw [show n-2*(r+1) = n-2-2*r by omega]
    apply ih hl A B C
    · intro i hi' j hj
      have := bounds i hi'
      have := bounds j hj
      dsimp [A,B,C]
      omega
    · intro i hi' j hj hij
      have := bounds i hi'
      have := bounds j hj
      obtain ⟨u,v,w⟩ := hi (i+1) (Nat.succ_lt_succ hi') (j+1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij)
      dsimp [A,B,C]
      omega
    · intro i hi'
      have := bounds i hi'
      have := hb (i+1) (Nat.succ_lt_succ hi')
      dsimp [C]
      omega
    · intro i hi'
      have := bounds i hi'
      have eA (k : ℕ) (hk : k ≤ 1) : later (a 0) (b 0) (c 0) (A i + k) = a (i+1)+k := by
        unfold later A
        split_ifs <;> omega
      have eB (k : ℕ) (hk : k ≤ 1) : later (a 0) (b 0) (c 0) (B i + k) = b (i+1)+k := by
        unfold later B
        split_ifs <;> omega
      have eC (k : ℕ) : later (a 0) (b 0) (c 0) (C i + k) = c (i+1)+k := by
        unfold later C
        split_ifs <;> omega
      have EA : later (a 0) (b 0) (c 0) (A i) = a (i+1) := eA 0 (by omega)
      have EB : later (a 0) (b 0) (c 0) (B i) = b (i+1) := eB 0 (by omega)
      have EC : later (a 0) (b 0) (c 0) (C i) = c (i+1) := eC 0
      simp only [Function.comp_apply,eA 1 le_rfl,eB 1 le_rfl,eC 3,EA,EB,EC]
      exact ha _ (Nat.succ_lt_succ hi')

end WGThree

open WGThree

theorem simple_graph_three_strip_deletion {V : Type*} (G : SimpleGraph V)
    (n r : ℕ) (f : ℕ → V) (he : f n = f 0) (hf : Set.InjOn f (Set.Iio n))
    (hs : ∀ i < n, G.Adj (f i) (f (i+1))) (hn : 3 ≤ n-2*r)
    (a b c : ℕ → ℕ)
    (ho : ∀ i < r, ∀ j < r, a i < b j ∧ b i < c j)
    (hi : ∀ i < r, ∀ j < r, i < j → a i < a j ∧ b i < b j ∧ c i+3 ≤ c j)
    (hb : ∀ i < r, c i + 3 < n)
    (ha : ∀ i < r, G.Adj (f (a i)) (f (b i)) ∧
      G.Adj (f (a i+1)) (f (c i)) ∧ G.Adj (f (b i+1)) (f (c i+3))) :
    ∃ x, ∃ w : G.Walk x x, w.IsCycle ∧ w.length = n-2*r := by
  have h : Loop G n f := ⟨he,hf,hs⟩
  suffices ht : ∃ g, Loop G (n-2*r) g by
    obtain ⟨g,hg,hg',hs'⟩ := ht
    exact ⟨g 0,simple_graph_cycle_of_injective_sequence G g _ hn hs' hg hg'⟩
  cases r with
  | zero => exact ⟨f,by simpa using h⟩
  | succ r =>
    have hz := Nat.succ_pos r
    obtain ⟨hab,hbc⟩ := ho 0 hz 0 hz
    obtain ⟨h1,h2,h3⟩ := ha 0 hz
    have hl := first_loop h hab hbc (hb 0 hz) h1 h2 h3
    let A := fun i => a 0+b 0-a (i+1)
    let B := fun i => b 0+c 0-b (i+1)
    let C := fun i => c (i+1)-2
    have bounds (i : ℕ) (hu : i<r) :
        a 0 < a (i+1) ∧ a (i+1) < b 0 ∧ b 0 < b (i+1) ∧
          b (i+1) < c 0 ∧ c 0 + 3 ≤ c (i+1) := by
      obtain ⟨h4,h5,h6⟩ := hi 0 hz _ (Nat.succ_lt_succ hu) (by omega)
      obtain ⟨h7,h8⟩ := ho _ (Nat.succ_lt_succ hu) 0 hz
      exact ⟨h4,h7,h5,h8,h6⟩
    rw [show n-2*(r+1) = n-2-2*r by omega]
    apply WGThree.iterate hl r A B C
    · intro i hu j hv
      have := bounds i hu
      have := bounds j hv
      dsimp [A,B,C]
      omega
    · intro i hu j hv hij
      have := bounds i hu
      have := bounds j hv
      obtain ⟨u,v,w⟩ := hi (i+1) (Nat.succ_lt_succ hu) (j+1) (Nat.succ_lt_succ hv) (Nat.succ_lt_succ hij)
      dsimp [A,B,C]
      omega
    · intro i hu
      have := bounds i hu
      have := hb (i+1) (Nat.succ_lt_succ hu)
      dsimp [C]
      omega
    · intro i hu
      have := bounds i hu
      have eA : preCut (a 0) (b 0) (c 0) (A i) = a (i+1)+1 := by
        unfold preCut A
        split_ifs <;> omega
      have eA' : preCut (a 0) (b 0) (c 0) (A i+1) = a (i+1) := by
        unfold preCut A
        split_ifs <;> omega
      have eB : preCut (a 0) (b 0) (c 0) (B i) = b (i+1)+1 := by
        unfold preCut B
        split_ifs <;> omega
      have eB' : preCut (a 0) (b 0) (c 0) (B i+1) = b (i+1) := by
        unfold preCut B
        split_ifs <;> omega
      have eC (k : ℕ) : preCut (a 0) (b 0) (c 0) (C i + k) = c (i+1)+k := by
        unfold preCut C
        split_ifs <;> omega
      have EC : preCut (a 0) (b 0) (c 0) (C i) = c (i+1) := eC 0
      simp only [Function.comp_apply,eA,eB,eC 3,eA',eB',EC]
      exact ha _ (Nat.succ_lt_succ hu)
