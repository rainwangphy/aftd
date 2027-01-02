import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# ulam_three_slot_star

Topic: combinatorics   Node: 72a872914523

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/orders-3959.md

Suppose x belongs to the label pool Q. Let a,b,c,d be words on Fin n with no pair from a,b,c having UBound.Same on Q, but UBound.Same a b (Q.erase x) and UBound.Same a c (Q.erase x). Assume each of UBound.dist d a Q, UBound.dist d b Q and UBound.dist d c Q is at most one. Then UBound.Same a d (Q.erase x).
-/

set_option maxHeartbeats 1200000

namespace UGapStar
open Finset UBound

-- If y precedes z, the two bits for x before y and x before z are
-- increasing. In the opposite background the reference bits decrease.
lemma classify {a b u v : Prop} (ab : a → b) (vu : v → u)
    (match_one : (a ↔ u) ∨ (b ↔ v)) :
    (¬u → ¬a) ∧ (u → (b ↔ (a ∨ v))) := by
  tauto

lemma repeat_bit (a b c : Prop) : (a ↔ b) ∨ (a ↔ c) ∨ (b ↔ c) := by
  tauto

lemma repeat_pair {a b c d e f u v : Prop} (ab : a → b) (cd : c → d) (ef : e → f)
    (vu : v → u) (ha : (a ↔ u) ∨ (b ↔ v)) (hc : (c ↔ u) ∨ (d ↔ v))
    (he : (e ↔ u) ∨ (f ↔ v)) :
    ((a ↔ c) ∧ (b ↔ d)) ∨ ((a ↔ e) ∧ (b ↔ f)) ∨ ((c ↔ e) ∧ (d ↔ f)) := by
  have A := classify ab vu ha
  have C := classify cd vu hc
  have E := classify ef vu he
  by_cases h : u
  · rcases repeat_bit a c e with r | r | r
    · exact Or.inl ⟨r, by rw [A.2 h, C.2 h, r]⟩
    · exact Or.inr (Or.inl ⟨r, by rw [A.2 h, E.2 h, r]⟩)
    · exact Or.inr (Or.inr ⟨r, by rw [C.2 h, E.2 h, r]⟩)
  rcases repeat_bit b d f with r | r | r
  · exact Or.inl ⟨iff_of_false (A.1 h) (C.1 h),r⟩
  · exact Or.inr (Or.inl ⟨iff_of_false (A.1 h) (E.1 h),r⟩)
  · exact Or.inr (Or.inr ⟨iff_of_false (C.1 h) (E.1 h),r⟩)

variable {n : ℕ} {Q : Pool n} {x y z : Fin n} {p q a b c d : Word n}

def bit (x y : Fin n) (p : Word n) : Prop := pos p x < pos p y

structure Trace (Q : Pool n) (x y z : Fin n) (d p : Word n) : Prop where
  pair : (bit x y p ↔ bit x y d) ∨ (bit x z p ↔ bit x z d)
  rest : ∀ w ∈ Q, w ≠ y → w ≠ z → (bit x w p ↔ bit x w d)

-- A deletion repairing the reversed pair must delete one of its endpoints.
lemma getTrace (hx : x ∈ Q) (hy : y ∈ Q.erase x) (hz : z ∈ Q.erase x)
    (pyz : pos p y < pos p z) (dzy : pos d z < pos d y)
    (hp : UBound.dist d p Q ≤ 1) : Trace Q x y z d p := by
  obtain ⟨U,_,size,agree⟩ := deletion d p Q
  have small : U.card ≤ 1 := size.trans_le hp
  obtain ⟨yx,yQ⟩ := mem_erase.mp hy
  obtain ⟨zx,zQ⟩ := mem_erase.mp hz
  have yz : y ≠ z := fun h => pyz.ne (congrArg (pos p) h)
  have hit : y ∈ U ∨ z ∈ U := by
    by_contra! miss
    exact (not_lt_of_ge pyz.le) ((agree z (mem_sdiff.mpr ⟨zQ,miss.2⟩)
      y (mem_sdiff.mpr ⟨yQ,miss.1⟩)).mp dzy)
  have safe (w : Fin n) (hw : w ∈ Q) (wy : w ≠ y) (wz : w ≠ z) : w ∈ Q \ U := by
    refine mem_sdiff.mpr ⟨hw,fun wu => ?_⟩
    rcases hit with h | h
    · exact wy (card_le_one.mp small w wu y h)
    · exact wz (card_le_one.mp small w wu z h)
  have xs := safe x hx yx.symm zx.symm
  refine ⟨?_,fun w hw wy wz => (agree x xs w (safe w hw wy wz)).symm⟩
  by_cases yu : y ∈ U
  · have zu : z ∉ U := fun h => yz (card_le_one.mp small y yu z h)
    exact Or.inr (agree x xs z (mem_sdiff.mpr ⟨zQ,zu⟩)).symm
  exact Or.inl (agree x xs y (mem_sdiff.mpr ⟨yQ,yu⟩)).symm

lemma recover (bg : Same p q (Q.erase x)) (tp : Trace Q x y z d p)
    (tq : Trace Q x y z d q)
    (eq : (bit x y p ↔ bit x y q) ∧ (bit x z p ↔ bit x z q)) : Same p q Q := by
  have side (w : Fin n) (hw : w ∈ Q) : pos p x < pos p w ↔ pos q x < pos q w := by
    by_cases wy : w = y
    · subst w
      exact eq.1
    by_cases wz : w = z
    · subst w
      exact eq.2
    exact (tp.rest w hw wy wz).trans (tq.rest w hw wy wz).symm
  intro i hi j hj
  by_cases ix : i = x
  · subst i
    exact side j hj
  by_cases jx : j = x
  · subst j
    have np : pos p i ≠ pos p x := fun h => ix (p.symm.injective (Fin.ext h))
    have nq : pos q i ≠ pos q x := fun h => ix (q.symm.injective (Fin.ext h))
    have flip := side i hi
    omega
  exact bg i (mem_erase.mpr ⟨ix,hi⟩) j (mem_erase.mpr ⟨jx,hj⟩)

lemma collision (hx : x ∈ Q) (hy : y ∈ Q.erase x) (hz : z ∈ Q.erase x)
    (af : Same a b (Q.erase x)) (ag : Same a c (Q.erase x))
    (da : UBound.dist d a Q ≤ 1) (db : UBound.dist d b Q ≤ 1)
    (dc : UBound.dist d c Q ≤ 1) (ayz : pos a y < pos a z) (dzy : pos d z < pos d y) :
    Same a b Q ∨ Same a c Q ∨ Same b c Q := by
  have byz := (af y hy z hz).mp ayz
  have cyz := (ag y hy z hz).mp ayz
  have ta := getTrace hx hy hz ayz dzy da
  have tb := getTrace hx hy hz byz dzy db
  have tc := getTrace hx hy hz cyz dzy dc
  have step (w : Word n) (h : pos w y < pos w z) : bit x y w → bit x z w :=
    fun hw => lt_trans hw h
  have rev : bit x z d → bit x y d := fun hw => lt_trans hw dzy
  rcases repeat_pair (step a ayz) (step b byz) (step c cyz) rev
      ta.pair tb.pair tc.pair with eq | eq | eq
  · exact Or.inl (recover af ta tb eq)
  · exact Or.inr (Or.inl (recover ag ta tc eq))
  · exact Or.inr (Or.inr (recover (af.symm.trans ag) tb tc eq))

end UGapStar
open UBound

theorem ulam_three_slot_star {n : ℕ} {Q : Pool n} {x : Fin n} (hx : x ∈ Q)
    {a b c d : Word n} (ab : ¬ Same a b Q) (ac : ¬ Same a c Q) (bc : ¬ Same b c Q)
    (af : Same a b (Q.erase x)) (ag : Same a c (Q.erase x))
    (da : UBound.dist d a Q ≤ 1) (db : UBound.dist d b Q ≤ 1)
    (dc : UBound.dist d c Q ≤ 1) : Same a d (Q.erase x) := by
  have no (y : Fin n) (hy : y ∈ Q.erase x) (z : Fin n) (hz : z ∈ Q.erase x)
      (ayz : pos a y < pos a z) (dzy : pos d z < pos d y) : False := by
    rcases UGapStar.collision hx hy hz af ag da db dc ayz dzy with h | h | h
    · exact ab h
    · exact ac h
    · exact bc h
  intro y hy z hz
  by_cases e : y = z
  · subst z
    simp
  have na : pos a y ≠ pos a z := fun h => e (a.symm.injective (Fin.ext h))
  have nd : pos d y ≠ pos d z := fun h => e (d.symm.injective (Fin.ext h))
  constructor
  · intro h
    exact lt_of_le_of_ne (le_of_not_gt (no y hy z hz h)) nd
  · intro h
    exact lt_of_le_of_ne (le_of_not_gt (fun r => no z hz y hy r h)) na
