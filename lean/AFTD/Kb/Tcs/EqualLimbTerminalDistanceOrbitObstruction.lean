import AFTD.Prelude
import AFTD.Kb.Tcs.EqualLimbDistanceTableCancellation
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.G

/-!
# equal_limb_terminal_distance_orbit_obstruction

Topic: graphs   Node: 066b1268bcd2

Provenance: helper lemma. Obstruction to terminal-distance and regular-shortening shortcuts for arXiv:2612.02091v1, Conjecture 4.4.

There is a twelve-vertex tree with eight terminals, all incident directly to branching vertices, and a nonzero rational terminal weighting invariant under all graph automorphisms which annihilates every terminal-to-terminal distance histogram. Thus terminal distance profiles need not separate terminal orbits, even when all pendant limbs have equal length.
-/

open Finset SimpleGraph

namespace EqualLimbDistanceObstruction
noncomputable def count (G : SimpleGraph (Fin 12)) (t : Fin 8 ↪ Fin 12)
    (x : Fin 12) (d : ℕ) : ℕ := by
  classical
  exact ((univ : Finset (Fin 8)).filter fun i => G.dist x (t i) = d).card

noncomputable def existsObstruction : Prop := by
  classical
  exact ∃ G : SimpleGraph (Fin 12), ∃ t : Fin 8 ↪ Fin 12,
    G.IsTree ∧ (∀ x, G.degree x = 1 ↔ ∃ i, t i = x) ∧
    (∀ i, ∃ h, G.Adj (t i) h ∧ 3 ≤ G.degree h) ∧
    ∃ a : Fin 12 → ℚ,
      (∀ (e : G ≃g G) x, a (e x) = a x) ∧
      (∀ x, G.degree x ≠ 1 → a x = 0) ∧
      (∃ x, a x ≠ 0) ∧
      ∀ d, ∑ x, a x * (count G t x d : ℚ) = 0
end EqualLimbDistanceObstruction

open Finset SimpleGraph

def in1574_adjB (a b : Fin 12) : Bool :=
  ([(0,5),(1,4),(1,5),(2,4),(3,4),(3,6),(3,7),(1,8),(3,9),(4,10),(5,11)] : List (ℕ × ℕ)).any
    fun e => (e.1 == a.val && e.2 == b.val) || (e.1 == b.val && e.2 == a.val)

theorem in1574_symm : ∀ a b : Fin 12, in1574_adjB a b = true → in1574_adjB b a = true := by decide +kernel
theorem in1574_irrefl : ∀ a : Fin 12, in1574_adjB a a = false := by decide +kernel

def in1574_G : SimpleGraph (Fin 12) where
  Adj a b := in1574_adjB a b = true
  symm := ⟨fun a b h => in1574_symm a b h⟩
  loopless := ⟨fun a h => by
    have h' : in1574_adjB a a = true := h
    rw [in1574_irrefl a] at h'; exact Bool.false_ne_true h'⟩

instance in1574_dec : DecidableRel in1574_G.Adj := fun a b =>
  inferInstanceAs (Decidable (in1574_adjB a b = true))

def in1574_D (a b : Fin 12) : ℕ :=
  (([[0, 2, 4, 4, 3, 1, 5, 5, 3, 5, 4, 2], [2, 0, 2, 2, 1, 1, 3, 3, 1, 3, 2, 2],
    [4, 2, 0, 2, 1, 3, 3, 3, 3, 3, 2, 4], [4, 2, 2, 0, 1, 3, 1, 1, 3, 1, 2, 4],
    [3, 1, 1, 1, 0, 2, 2, 2, 2, 2, 1, 3], [1, 1, 3, 3, 2, 0, 4, 4, 2, 4, 3, 1],
    [5, 3, 3, 1, 2, 4, 0, 2, 4, 2, 3, 5], [5, 3, 3, 1, 2, 4, 2, 0, 4, 2, 3, 5],
    [3, 1, 3, 3, 2, 2, 4, 4, 0, 4, 3, 3], [5, 3, 3, 1, 2, 4, 2, 2, 4, 0, 3, 5],
    [4, 2, 2, 2, 1, 3, 3, 3, 3, 3, 0, 4], [2, 2, 4, 4, 3, 1, 5, 5, 3, 5, 4, 0]] :
    List (List ℕ)).getD a.val []).getD b.val 0

def in1574_aZ : Fin 12 → ℤ := ![-1, 0, -2, 0, 0, 0, 1, 1, 3, 1, -2, -1]
def in1574_tf : Fin 8 → Fin 12 := ![0, 2, 6, 7, 8, 9, 10, 11]
theorem in1574_tf_inj : Function.Injective in1574_tf := by decide +kernel
def in1574_t : Fin 8 ↪ Fin 12 := ⟨in1574_tf, in1574_tf_inj⟩

theorem in1574_walk_lower {V : Type*} (G : SimpleGraph V) (f : V → ℕ)
    (hlip : ∀ u v, G.Adj u v → f v ≤ f u + 1) :
    ∀ {u v : V} (p : G.Walk u v), f v ≤ f u + p.length := by
  intro u v p
  induction p with
  | nil => simp
  | cons h p ih => rw [Walk.length_cons]; have := hlip _ _ h; omega

theorem in1574_walk_upper {V : Type*} (G : SimpleGraph V) (s : V) (f : V → ℕ)
    (h00 : ∀ v, f v = 0 → v = s)
    (hpar : ∀ v, f v ≠ 0 → ∃ u, G.Adj u v ∧ f u + 1 = f v) :
    ∀ n, ∀ v, f v = n → ∃ p : G.Walk s v, p.length = n := by
  intro n
  induction n with
  | zero => intro v hv; obtain rfl := h00 v hv; exact ⟨Walk.nil, rfl⟩
  | succ n ih =>
    intro v hv
    obtain ⟨u, huv, hu⟩ := hpar v (by omega)
    obtain ⟨p, hp⟩ := ih u (by omega)
    exact ⟨p.concat huv, by rw [Walk.length_concat, hp]⟩

theorem in1574_dist_eq {V : Type*} (G : SimpleGraph V) (s : V) (f : V → ℕ) (hs : f s = 0)
    (h00 : ∀ v, f v = 0 → v = s) (hlip : ∀ u v, G.Adj u v → f v ≤ f u + 1)
    (hpar : ∀ v, f v ≠ 0 → ∃ u, G.Adj u v ∧ f u + 1 = f v) (v : V) : G.dist s v = f v := by
  obtain ⟨p, hp⟩ := in1574_walk_upper G s f h00 hpar _ v rfl
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  have h1 := dist_le p
  have h2 := in1574_walk_lower G f hlip q
  rw [hs] at h2; omega

theorem in1574_tD0 : ∀ s : Fin 12, in1574_D s s = 0 := by decide +kernel
theorem in1574_tD00 : ∀ s v : Fin 12, in1574_D s v = 0 → v = s := by decide +kernel
theorem in1574_tLip : ∀ s u v : Fin 12, in1574_G.Adj u v → in1574_D s v ≤ in1574_D s u + 1 := by
  decide +kernel
theorem in1574_tPar : ∀ s v : Fin 12, in1574_D s v ≠ 0 →
    ∃ u, in1574_G.Adj u v ∧ in1574_D s u + 1 = in1574_D s v := by decide +kernel

theorem in1574_dist (s v : Fin 12) : in1574_G.dist s v = in1574_D s v :=
  in1574_dist_eq _ s (in1574_D s) (in1574_tD0 s) (in1574_tD00 s) (in1574_tLip s) (in1574_tPar s) v

theorem in1574_conn : in1574_G.Connected := by
  have r : ∀ v, in1574_G.Reachable 0 v := fun v => by
    obtain ⟨p, -⟩ := in1574_walk_upper in1574_G 0 (in1574_D 0) (in1574_tD00 0) (in1574_tPar 0) _ v rfl
    exact p.reachable
  exact ⟨fun u v => (r u).symm.trans (r v)⟩

theorem in1574_degsum : ∑ v, in1574_G.degree v = 22 := by decide +kernel

theorem in1574_tree : in1574_G.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨in1574_conn, ?_⟩
  have h := in1574_G.sum_degrees_eq_twice_card_edges
  rw [in1574_degsum] at h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, Fintype.card_fin]
  omega

theorem in1574_iso_dist (e : in1574_G ≃g in1574_G) (u v : Fin 12) :
    in1574_G.dist (e u) (e v) = in1574_G.dist u v := by
  have key : ∀ (e : in1574_G ≃g in1574_G) (u v : Fin 12),
      in1574_G.dist (e u) (e v) ≤ in1574_G.dist u v := by
    intro e u v
    obtain ⟨p, hp⟩ := in1574_conn.exists_walk_length_eq_dist u v
    have := dist_le (p.map e.toHom)
    rw [Walk.length_map, hp] at this
    exact this
  apply le_antisymm (key e u v)
  have := key e.symm (e u) (e v)
  simpa using this

theorem in1574_sig (e : in1574_G ≃g in1574_G) (x : Fin 12) :
    ∑ y, in1574_D (e x) y = ∑ y, in1574_D x y := by
  simp only [← in1574_dist]
  rw [← Equiv.sum_comp e.toEquiv (fun y => in1574_G.dist (e x) y)]
  exact Finset.sum_congr rfl (fun y _ => in1574_iso_dist e x y)

theorem in1574_tSig : ∀ x y : Fin 12, ∑ z, in1574_D x z = ∑ z, in1574_D y z →
    in1574_aZ x = in1574_aZ y := by decide +kernel

theorem in1574_tDeg : ∀ x : Fin 12, in1574_G.degree x = 1 ↔ ∃ i, in1574_tf i = x := by decide +kernel
theorem in1574_tHub : ∀ i : Fin 8, ∃ h, in1574_G.Adj (in1574_tf i) h ∧ 3 ≤ in1574_G.degree h := by
  decide +kernel
theorem in1574_tZero : ∀ x : Fin 12, in1574_G.degree x ≠ 1 → in1574_aZ x = 0 := by decide +kernel
theorem in1574_tSum : ∀ d : Fin 12, ∑ x, in1574_aZ x *
    (((univ : Finset (Fin 8)).filter fun i => in1574_D x (in1574_tf i) = d.val).card : ℤ) = 0 := by
  decide +kernel
theorem in1574_tBound : ∀ x y : Fin 12, in1574_D x y ≤ 11 := by decide +kernel

theorem equal_limb_terminal_distance_orbit_obstruction :
    EqualLimbDistanceObstruction.existsObstruction := open Finset SimpleGraph in by
  classical
  unfold EqualLimbDistanceObstruction.existsObstruction
  refine ⟨in1574_G, in1574_t, in1574_tree, ?_, ?_, fun x => (in1574_aZ x : ℚ), ?_, ?_, ⟨8, ?_⟩, ?_⟩
  · intro x
    have e2 : (∃ i, in1574_t i = x) ↔ ∃ i, in1574_tf i = x := Iff.rfl
    rw [e2]
    exact Iff.trans (by constructor <;> intro h <;> convert h using 2) (in1574_tDeg x)
  · intro i
    obtain ⟨h, h1, h2⟩ := in1574_tHub i
    exact ⟨h, h1, by convert h2 using 2⟩
  · intro e x
    have := in1574_tSig (e x) x (in1574_sig e x)
    simp only [this]
  · intro x hx
    have hx' : in1574_G.degree x ≠ 1 := by convert hx using 2
    simp [in1574_tZero x hx']
  · decide +kernel
  · intro d
    have hc : ∀ x, (EqualLimbDistanceObstruction.count in1574_G in1574_t x d : ℚ) =
        ((((univ : Finset (Fin 8)).filter fun i => in1574_D x (in1574_tf i) = d).card : ℤ) : ℚ) := by
      intro x
      unfold EqualLimbDistanceObstruction.count
      push_cast
      congr 2
      ext i
      simp only [mem_filter, mem_univ, true_and]
      rw [in1574_dist]
      rfl
    simp only [hc]
    rw [show (∑ x : Fin 12, (in1574_aZ x : ℚ) * ((((univ : Finset (Fin 8)).filter
        fun i => in1574_D x (in1574_tf i) = d).card : ℤ) : ℚ)) =
        ((∑ x : Fin 12, in1574_aZ x * (((univ : Finset (Fin 8)).filter
        fun i => in1574_D x (in1574_tf i) = d).card : ℤ) : ℤ) : ℚ) by push_cast; rfl]
    by_cases hd : d < 12
    · rw [in1574_tSum ⟨d, hd⟩]; simp
    · have : ∀ x : Fin 12, ((univ : Finset (Fin 8)).filter fun i => in1574_D x (in1574_tf i) = d) = ∅ := by
        intro x
        ext i
        simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
        have := in1574_tBound x (in1574_tf i)
        omega
      simp [this]
