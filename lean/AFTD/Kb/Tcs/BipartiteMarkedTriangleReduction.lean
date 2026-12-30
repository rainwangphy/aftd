import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteTwoContactReduction
import AFTD.Kb.Tcs.BipartiteTilingOfFourLinkRepair
import AFTD.Kb.Tcs.BipartiteTilingOfOverlappingExtensions

/-!
# bipartite_marked_triangle_reduction

Topic: graphs   Node: d80f7ed84558

Provenance: helper lemma. OP-3897, arXiv:2612.27174 section 6. IN-3425, transport of one marked triangle on the six-link route. See the session 5 triangle note.

On a Boolean matrix with half-true rows and columns match rows vertically at each column by an involution exchanging opposite entries, directing each match from true to false. Pin both vertical matches of an alternating rectangle. The discrepancy on an ordered row pair counts directed matches minus the reverse count. Suppose it equals the signed edge sum of a→b→c→d→a for some rows, repetitions allowed. Mark one of the ordered triples abc, bcd, cda, dab. With any rotation xyz of the current triple, use a column containing the unpinned match x→y where z is present, unpinned and distinct from x and y. Exchange the two partners. If the match at z was z→w, update the triple to xwz. If it was w→z, update to wyz. Transport means every such input has some choice of the initial marking and a finite sequence of these moves reaching zero discrepancy, possibly immediately. For any fixed dimensions, transport implies the general six-link repair property. This requires a path to zero for every such square by rematching a pair of opposite signs in one column and pairing their former partners, preserving the pins and keeping the sum of all positive discrepancies at most six after every move.
-/

namespace LinkSquare.Mobile
open DistantSwitch Finset LinkSquare.Flow
variable {m n : ℕ} {A : Fin m → Fin n → Bool} {i k a b c d : Fin m}
  {p q : Fin n} {r : Fin m → Fin n → Fin m}

abbrev Mark (m n : ℕ) := (Fin m → Fin n → Fin m) × Fin m × Fin m × Fin m

def Live (A : Fin m → Fin n → Bool) (i k : Fin m) (p q : Fin n)
    (r : Fin m → Fin n → Fin m) (a b c : Fin m) (t : Fin n) :=
  LinkSquare.Flow.wt A i k p q a t = 1 ∧ r a t = b ∧ LinkSquare.Flow.wt A i k p q c t ≠ 0 ∧ c ≠ a ∧ c ≠ b

def exchange (A : Fin m → Fin n → Bool) (r : Fin m → Fin n → Fin m)
    (a b c : Fin m) (t : Fin n) : Mark m n :=
  if A c t then (patchColumn r a (r c t) t,a,r c t,c)
  else (patchColumn r a c t,r c t,b,c)

def Pivot (A : Fin m → Fin n → Bool) (i k : Fin m) (p q : Fin n)
    (x y : Mark m n) : Prop :=
  let (f,u,v,w) := x
  ∃ t, (Live A i k p q f u v w t ∧ y = exchange A f u v w t) ∨
    (Live A i k p q f v w u t ∧ y = exchange A f v w u t) ∨
    (Live A i k p q f w u v t ∧ y = exchange A f w u v t)

def Wins (A : Fin m → Fin n → Bool) (i k : Fin m) (p q : Fin n)
    (r : Fin m → Fin n → Fin m) (a b c : Fin m) : Prop :=
  ∃ x, Relation.ReflTransGen (Pivot A i k p q) (r,a,b,c) x ∧ ∀ u v, gap A x.1 u v = 0

def Transport (m n : ℕ) : Prop :=
  ∀ A : Fin m → Fin n → Bool, Regular A → ∀ i k p q, Alt A i k p q →
    ∀ r, State A i k p q r → ∀ a b c d, Form A r a b c d →
    Wins A i k p q r a b c ∨ Wins A i k p q r b c d ∨
    Wins A i k p q r c d a ∨ Wins A i k p q r d a b

def face (a b c u v : Fin m) := edge a b u v + edge b c u v + edge c a u v

def Tracks (A : Fin m → Fin n → Bool) (i k : Fin m) (p q : Fin n)
    (e f g : Fin m) (x : Mark m n) : Prop :=
  State A i k p q x.1 ∧ ∀ u v, gap A x.1 u v =
    face x.2.1 x.2.2.1 x.2.2.2 u v - face e f g u v

variable {e f g : Fin m} {x y : Mark m n}

lemma atMost (h : Tracks A i k p q e f g x) : cost A x.1 ≤ 6 := by
  obtain ⟨s,l,j,o⟩ := x
  let w (i j u v : Fin m) : ℕ := if u = i ∧ v = j then 1 else 0
  have one (i j : Fin m) : ∑ u, ∑ v, w i j u v = 1 := by simp [w,ite_and]
  have le (u v : Fin m) : (gap A s u v).toNat ≤
      w l j u v + w j o u v + w o l u v + w f e u v + w g f u v + w e g u v := by
    have mul (i j : Fin m) : unit u i * unit v j = (w i j u v : ℤ) := by
      by_cases hi : u = i <;> by_cases hj : v = j <;> simp [unit,w,hi,hj]
    have eq := h.2 u v
    simp only [face,edge,mul] at eq
    omega
  unfold cost
  refine le_trans (sum_le_sum (fun u _ => sum_le_sum (fun v _ => le u v))) ?_
  simp only [sum_add_distrib,one]
  decide

lemma spin (h : Tracks A i k p q e f g (r,a,b,c)) :
    Tracks A i k p q e f g (r,b,c,a) := by
  refine ⟨h.1,fun u v => ?_⟩
  have eq := h.2 u v
  simp only [face] at eq ⊢
  omega

lemma one {t : Fin n} (h : Tracks A i k p q e f g (r,a,b,c))
    (ok : Live A i k p q r a b c t) :
    Tracks A i k p q e f g (exchange A r a b c t) ∧
    Step A i k p q 6 r (exchange A r a b c t).1 := by
  obtain ⟨ha,ab,hc,_,_⟩ := ok
  have z : State A i k p q r := h.1
  have pos : A a t = true := by
    unfold LinkSquare.Flow.wt sign at ha
    split_ifs at ha <;> grind
  have pin (j : Fin n) (jt : j = p ∨ j = q) (hj : r i j = k) :
      (exchange A r a b c t).1 i j = k := by
    by_cases et : j = t
    · subst j
      have na : a ≠ i ∧ a ≠ k := by unfold LinkSquare.Flow.wt at ha; split at ha <;> grind
      have nc : c ≠ i ∧ c ≠ k := by unfold LinkSquare.Flow.wt at hc; split at hc <;> grind
      have r1 := (z.1 a t).1
      have r2 := (z.1 c t).1
      unfold exchange
      split <;> simp only [patchColumn,if_true,r2] <;> split_ifs <;> grind
    · unfold exchange
      split <;> simp [patchColumn,et,hj]
  have pp := pin p (.inl rfl) z.2.1
  have qq := pin q (.inr rfl) z.2.2
  suffices hh : Tracks A i k p q e f g (exchange A r a b c t) ∧
      (∃ u v j, A u j ≠ A v j ∧ (exchange A r a b c t).1 = patchColumn r u v j) from
    ⟨hh.1,hh.2,pp,qq,atMost hh.1⟩
  unfold exchange at pp qq ⊢
  split
  next eq =>
    rw [if_pos eq] at pp qq
    have dif : A a t ≠ A (r c t) t := by rw [pos,← eq]; exact (z.1 c t).2.symm
    refine ⟨⟨⟨vertical_change z.1 dif,pp,qq⟩,fun u v => ?_⟩,a,_,t,dif,rfl⟩
    have he := h.2 u v
    dsimp only at he ⊢
    rw [delta z.1 dif,he,(z.1 c t).1,ab,pos]
    simp only [face,edge,sign,if_true]
    ring
  next eq =>
    rw [if_neg eq] at pp qq
    have dif : A a t ≠ A c t := by grind
    refine ⟨⟨⟨vertical_change z.1 dif,pp,qq⟩,fun u v => ?_⟩,a,_,t,dif,rfl⟩
    have he := h.2 u v
    dsimp only at he ⊢
    rw [delta z.1 dif,he,ab,pos]
    simp only [face,edge,sign,if_true]
    ring

lemma advance (h : Tracks A i k p q e f g x) (st : Pivot A i k p q x y) :
    Tracks A i k p q e f g y ∧ Step A i k p q 6 x.1 y.1 := by
  obtain ⟨s,l,j,o⟩ := x
  obtain ⟨t,⟨ok,rfl⟩|⟨ok,rfl⟩|⟨ok,rfl⟩⟩ := st
  · exact one h ok
  · exact one (spin h) ok
  · exact one (spin (spin h)) ok

lemma finish (h : Tracks A i k p q e f g (r,a,b,c)) (won : Wins A i k p q r a b c) :
    ∃ s, Relation.ReflTransGen (Step A i k p q 6) r s ∧ ∀ u v, gap A s u v = 0 := by
  obtain ⟨y,reach,zero⟩ := won
  refine ⟨y.1,?_,zero⟩
  suffices aux : Tracks A i k p q e f g y ∧ Relation.ReflTransGen (Step A i k p q 6) r y.1 from aux.2
  clear zero
  induction reach with
  | refl => exact ⟨h,.refl⟩
  | tail _ mv ih =>
    have step := advance ih.1 mv
    exact ⟨step.1,ih.2.tail step.2⟩

lemma init (z : State A i k p q r) (form : Form A r a b c d) :
    Tracks A i k p q a d c (r,a,b,c) := by
  refine ⟨z,fun u v => ?_⟩
  dsimp only
  rw [form]
  unfold face LinkSquare.Flow.box edge
  ring

lemma rotate (form : Form A r a b c d) : Form A r b c d a := by
  intro u v
  rw [form]
  unfold LinkSquare.Flow.box edge
  ring

end LinkSquare.Mobile

open LinkSquare LinkSquare.Mobile LinkSquare.Flow in
theorem bipartite_marked_triangle_reduction {m n : ℕ} (h : Transport m n) :
    Repair m n := by
  intro A reg i k p q alt r vr pp qq sq
  have z : State A i k p q r := ⟨vr,pp,qq⟩
  obtain ⟨a,b,c,d,f⟩ := to_form sq
  rcases h A reg i k p q alt r z a b c d f with w|w|w|w
  · exact finish (init z f) w
  · exact finish (init z (rotate f)) w
  · exact finish (init z (rotate (rotate f))) w
  · exact finish (init z (rotate (rotate (rotate f)))) w
