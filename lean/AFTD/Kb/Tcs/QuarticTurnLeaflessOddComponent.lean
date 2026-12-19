import AFTD.Prelude
import AFTD.Kb.Tcs.C

/-!
# quartic_turn_leafless_odd_component

Topic: graphs   Node: dc568e88c911

Provenance: helper lemma. OP-3798, proposed here in campaign IN-2298. Compare https://www.science.smith.edu/~rhaas/cone/abs/cam-paper.html Theorem 5 on parity for fixed degrees and arXiv:2304.05299 Theorem 5.17 on tree partitions. Take the twelve-vertex example from experiments 67725 and 67726. The root uses positions 6,10,14,18. The other omitted vertex uses positions 8,12,22,23. Verify the seven words and show uniqueness for each neighbor by propagating the four fixed bits and a single free bit along the equal-bit pairs at the prescribed sites.

Consider binary words on 24 edge positions. Join two words when each omits positions 6 and 10 and contains positions 14 and 18, and their ordered pairs of bits take four distinct values on each of the ten displayed incident sets in Q3798Seven.sites. There are seven distinct words indexed cyclically, each with exactly the two neighboring words as neighbors among all words. This refutes the proposal that each odd component of this intersection graph has a leaf.
-/

namespace Q3798Seven
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

abbrev E := Fin 24
abbrev W := E → Bool

def sites : List (List E) :=
  [[0,1,2,3], [4,5,6,7], [8,9,10,11], [12,13,14,15], [0,16,17,18],
   [4,19,20,21], [1,5,9,22], [2,16,19,23], [3,13,17,20], [7,11,15,21]]

def pin (x : W) : Bool :=
  decide (x 6 = false ∧ x 10 = false ∧ x 14 = true ∧ x 18 = true)

def adj (x y : W) : Bool :=
  (pin x && pin y) && sites.all fun L =>
    L.all fun a => L.all fun b => decide (a ≠ b → x a = x b → y a ≠ y b)

def check (x : W) (known : List E) : List (E × E) → Bool
  | [] => (List.finRange 24).all fun a => decide (a ∈ known)
  | (a,b) :: rest =>
    decide (a ∈ known ∧ a ≠ b ∧ x a = x b) &&
      (sites.any fun L => decide (a ∈ L ∧ b ∈ L)) &&
        check x (b :: known) rest

lemma determined {x y z : W} (hy : adj x y = true) (hz : adj x z = true)
    (L : List E) (P : List (E × E)) (ok : check x L P = true)
    (agree : ∀ a ∈ L, y a = z a) : y = z := by
  simp only [adj, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hy hz
  induction P generalizing L with
  | nil =>
    simp only [check, List.all_eq_true, decide_eq_true_eq] at ok
    exact funext fun i => agree i (ok i (List.mem_finRange i))
  | cons e P ih =>
    rcases e with ⟨a,b⟩
    simp only [check, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨ha,ne,he⟩,S,hS,as',bs⟩,ok⟩ := ok
    have k := hy.2 S hS a as' b bs ne he
    have t := hz.2 S hS a as' b bs ne he
    rw [agree a ha] at k
    apply ih _ ok
    intro c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · revert k t
      generalize z a = u
      cases u <;> cases y c <;> cases z c <;> decide
    · exact agree _ hc

def w (i : Fin 7) : W :=
  fun j => (![5135004,10273705,879258,3036076,13396633,15096124,11297705] i : ℕ).testBit j.val

def steps : Fin 7 → E × List (E × E) := ![
  (13,[(6,5),(10,8),(13,15),(14,12),(18,17),(5,1),(1,0),(0,16),(16,23),(13,20),(20,21),(17,3),(3,2),(2,19),(19,4),(4,7),(7,11),(11,9),(9,22)]),
  (1,[(1,2),(6,4),(10,11),(14,15),(18,0),(0,3),(4,21),(1,22),(2,16),(16,17),(3,20),(20,19),(19,23),(17,13),(13,12),(15,7),(7,5),(5,9),(9,8)]),
  (0,[(0,2),(6,5),(10,8),(14,13),(0,17),(18,16),(5,22),(2,23),(16,19),(19,4),(4,7),(13,3),(3,1),(1,9),(9,11),(17,20),(20,21),(21,15),(15,12)]),
  (0,[(0,1),(6,4),(10,11),(14,12),(0,16),(18,17),(4,20),(1,22),(16,23),(17,3),(3,2),(2,19),(19,21),(20,13),(13,15),(21,7),(7,5),(5,9),(9,8)]),
  (4,[(4,7),(6,5),(10,8),(14,13),(18,0),(0,3),(4,19),(5,1),(1,2),(2,16),(16,17),(19,23),(17,20),(20,21),(7,11),(11,9),(9,22),(21,15),(15,12)]),
  (4,[(4,5),(6,7),(10,9),(14,12),(18,17),(4,21),(5,22),(9,1),(1,0),(0,16),(16,19),(19,20),(17,3),(3,2),(2,23),(20,13),(13,15),(21,11),(11,8)]),
  (5,[(5,7),(6,4),(10,11),(14,13),(18,0),(0,3),(4,20),(5,9),(9,8),(20,17),(17,16),(16,2),(2,1),(1,22),(7,21),(21,19),(19,23),(11,15),(15,12)])]

lemma names : ∀ i j : Fin 7, i ≠ j → ∃ k, w i k ≠ w j k := by decide +kernel
lemma links : ∀ i : Fin 7, adj (w i) (w (i+1)) = true ∧ adj (w i) (w (i-1)) = true := by
  decide +kernel
lemma good : ∀ i : Fin 7, check (w i) [(steps i).1,6,10,14,18] (steps i).2 = true ∧
    w (i+1) (steps i).1 ≠ w (i-1) (steps i).1 := by decide +kernel

lemma unique_at (i : Fin 7) {y z : W} (hy : adj (w i) y = true) (hz : adj (w i) z = true)
    (a : y (steps i).1 = z (steps i).1) : y = z := by
  apply determined hy hz _ _ (good i).1
  have Y := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hy).1).2
  have Z := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hz).1).2
  simp only [pin, decide_eq_true_eq] at Y Z
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl <;>
    simp_all only [Y.1,Y.2.1,Y.2.2.1,Y.2.2.2,Z.1,Z.2.1,Z.2.2.1,Z.2.2.2]

end Q3798Seven

open Q3798Seven in
theorem quartic_turn_leafless_odd_component :
    ∃ cycle : Fin 7 → W, Function.Injective cycle ∧
      ∀ i y, adj (cycle i) y = true ↔ y = cycle (i+1) ∨ y = cycle (i-1) := by
  refine ⟨w, ?_, ?_⟩
  · intro i j h
    by_contra ne
    obtain ⟨k,hk⟩ := names i j ne
    exact hk (congrFun h k)
  intro i y
  obtain ⟨p,q⟩ := links i
  constructor
  · intro hy
    have dich (a b c : Bool) (h : b ≠ c) : a = b ∨ a = c := by
      revert h
      cases a <;> cases b <;> cases c <;> decide
    rcases dich (y (steps i).1) _ _ (good i).2 with h|h
    · exact Or.inl (unique_at i hy p h)
    · exact Or.inr (unique_at i hy q h)
  · rintro (rfl|rfl)
    · exact p
    · exact q
