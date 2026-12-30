import AFTD.Prelude

/-!
# necklace_three_arc_level_gap

Topic: fair_division   Node: f218ee87e8aa

Provenance: original. Related work: OP-3243, arXiv:2612.09956 §6.1. The paper suggests that the levels of partitions obtained by excising arcs have no gaps. This concerns the suggested induction, not the existence conjecture.

For each natural number d, form a one-color circle from the list [5,3,1,0,0,2,5,3,1,0,0,2] by inserting d zero-valued beads immediately after each listed bead. Put m = 4(d+1). Rotate the list by any natural number of positions, take the first m beads as a bundle and rotate the remaining list by any number of positions. Its first m beads and its last m beads form the other two bundles. A real q is attainable, meaning it lies between the sum minus the largest bead and the sum inclusive in each of the three bundles for some such rotations, if and only if q equals 4 or belongs to [5,7].
-/

namespace ArcGap
open List

def mass (w : List ℕ) : ℕ := w.sum
def largest (w : List ℕ) : ℕ := w.foldr max 0
def left (w : List ℕ) := mass w - largest w
def low (u v w : List ℕ) := max (left u) (max (left v) (left w))
def high (u v w : List ℕ) := min (mass u) (min (mass v) (mass w))

def reach (m : ℕ) (l : List ℕ) (q : ℝ) : Prop :=
  ∃ i j : ℕ, let u := (l.rotate i).take m
             let r := ((l.rotate i).drop m).rotate j
             (low u (r.take m) (r.drop m) : ℝ) ≤ q ∧ q ≤ high u (r.take m) (r.drop m)

def pad (a b : ℕ) (l : List ℕ) : List ℕ :=
  l.flatMap fun x => replicate a 0 ++ x :: replicate b 0

def seed : List ℕ := [5,3,1,0,0,2,5,3,1,0,0,2]

@[simp] lemma pad_nil (a b : ℕ) : pad a b [] = [] := rfl

lemma pad_cons (a b x : ℕ) (w : List ℕ) :
    pad a b (x :: w) = (replicate a 0 ++ x :: replicate b 0) ++ pad a b w := by
  simp [pad]

lemma spin (d i a b : ℕ) (hab : a+b = d) (w : List ℕ) :
    ∃ c e j, c+e = d ∧ (pad a b w).rotate i = pad c e (w.rotate j) := by
  induction i with
  | zero => exact ⟨a,b,0,hab,by simp⟩
  | succ i ih =>
    obtain ⟨c,e,j,hce,h⟩ := ih
    rw [← rotate_rotate, h]
    have aux (c : ℕ) (l : List ℕ) : pad (c+1) e l ++ [0] = 0 :: pad c (e+1) l := by
      induction l with
      | nil => rfl
      | cons x l ih =>
        rw [pad_cons, pad_cons, append_assoc, ih]
        rw [replicate_succ (n := c), replicate_succ' (n := e)]
        simp
    cases c with
    | succ c =>
      refine ⟨c,e+1,j,by omega,?_⟩
      cases hw : w.rotate j with
      | nil => simp
      | cons x l =>
        have t := aux c (x::l)
        rw [pad_cons,replicate_succ] at t ⊢
        simpa [rotate_cons_succ] using t
    | zero =>
      refine ⟨e,0,j+1,by omega,?_⟩
      rw [← rotate_rotate w]
      cases hw : w.rotate j with
      | nil => simp
      | cons x l =>
        have eq (L : List ℕ) : replicate e 0 ++ pad 0 e L = pad e 0 L ++ replicate e 0 := by
          induction L with
          | nil => simp
          | cons y L ih =>
            rw [pad_cons, pad_cons]
            simp [append_assoc, ih]
        rw [pad_cons]
        simp [rotate_cons_succ, pad, append_assoc] at eq ⊢
        simp [← append_assoc, eq]

lemma turn (a b i : ℕ) (w : List ℕ) :
    (pad a b w).rotate (i * (a+b+1)) = pad a b (w.rotate i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_mul, ← rotate_rotate, ih, ← rotate_rotate w]
    cases w.rotate i with
    | nil => simp
    | cons x l =>
      have len : a+b+1 = (replicate a (0:ℕ) ++ x :: replicate b 0).length := by
        simp; omega
      rw [pad_cons,len,rotate_append_length_eq]
      simp [rotate_cons_succ,pad]

lemma pieces (a b m : ℕ) (w : List ℕ) :
    (pad a b w).take (m*(a+b+1)) = pad a b (w.take m) ∧
    (pad a b w).drop (m*(a+b+1)) = pad a b (w.drop m) := by
  induction m generalizing w with
  | zero => simp
  | succ m ih =>
    cases w with
    | nil => simp
    | cons x l =>
      have len : a+b+1 = (replicate a (0:ℕ) ++ x :: replicate b 0).length := by
        simp; omega
      rw [Nat.succ_mul, Nat.add_comm, len, pad_cons]
      rw [take_length_add_append, drop_length_add_append, ← len, (ih l).1, (ih l).2]
      simp [pad_cons]

lemma pad_score (a b : ℕ) (w : List ℕ) :
    mass (pad a b w) = mass w ∧ largest (pad a b w) = largest w := by
  have aux (k z : ℕ) : (replicate k (0:ℕ)).foldr max z = z := by
    induction k with
    | zero => rfl
    | succ k ih => simp [replicate_succ, ih]
  unfold mass largest
  induction w with
  | nil => simp
  | cons x l ih =>
    rw [pad_cons]
    simp [foldr_append, ih,aux]

@[simp] lemma score_lo (a b : ℕ) (u v w : List ℕ) :
    low (pad a b u) (pad a b v) (pad a b w) = low u v w := by
  simp only [low, left, (pad_score a b _).1, (pad_score a b _).2]

@[simp] lemma score_hi (a b : ℕ) (u v w : List ℕ) :
    high (pad a b u) (pad a b v) (pad a b w) = high u v w := by
  simp only [high, (pad_score a b _).1]

lemma drop_pad (a b m : ℕ) (w : List ℕ) (q : ℝ) :
    reach (m*(a+b+1)) (pad a b w) q ↔ reach m w q := by
  constructor
  · rintro ⟨i,j,h⟩
    obtain ⟨c,e,i',hd,he⟩ := spin (a+b) i a b rfl w
    dsimp only at h
    rw [he, ← hd, (pieces c e m _).1, (pieces c e m _).2] at h
    obtain ⟨f,g,j',hf,hg⟩ := spin (c+e) j c e rfl ((w.rotate i').drop m)
    rw [hg, ← hf, (pieces f g m _).1, (pieces f g m _).2] at h
    -- the offsets for the first bundle can differ from the other two
    refine ⟨i',j',?_⟩
    simpa only [low,high,left,(pad_score _ _ _).1,(pad_score _ _ _).2] using h
  · rintro ⟨i,j,h⟩
    refine ⟨i*(a+b+1),j*(a+b+1),?_⟩
    dsimp only
    rw [turn, (pieces a b m _).1, (pieces a b m _).2, turn,
      (pieces a b m _).1, (pieces a b m _).2, score_lo, score_hi]
    exact h

def box (i j : ℕ) : ℕ × ℕ :=
  let u := (seed.rotate i).take 4
  let r := ((seed.rotate i).drop 4).rotate j
  (low u (r.take 4) (r.drop 4), high u (r.take 4) (r.drop 4))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
lemma grid : ∀ i : Fin 12, ∀ j : Fin 8, let b := box i.val j.val
    b.2 < b.1 ∨ (4 ≤ b.1 ∧ b.2 ≤ 4) ∨ (5 ≤ b.1 ∧ b.2 ≤ 7) := by
  decide +kernel

lemma seed_levels (q : ℝ) : reach 4 seed q ↔ q = 4 ∨ 5 ≤ q ∧ q ≤ 7 := by
  have h (i j) :
      (box i j).1 ≤ q ∧ q ≤ (box i j).2 ↔
        let u := (seed.rotate i).take 4
        let r := ((seed.rotate i).drop 4).rotate j
        (low u (r.take 4) (r.drop 4) : ℝ) ≤ q ∧ q ≤ high u (r.take 4) (r.drop 4) := Iff.rfl
  constructor
  · rintro ⟨i,j,m⟩
    let r := (seed.rotate i).drop 4
    have sz : r.length = 8 := by simp [r,seed]
    have hj : r.rotate (j%8) = r.rotate j := sz ▸ rotate_mod r j
    have hi : seed.rotate (i%12) = seed.rotate i := rotate_mod seed i
    have H := grid ⟨i%12,Nat.mod_lt _ (by decide)⟩ ⟨j%8,Nat.mod_lt _ (by decide)⟩
    have e : box (i%12) (j%8) = box i j := by
      unfold box
      simp only [hi, show ((seed.rotate i).drop 4).rotate (j%8) = _ from hj]
      rfl
    dsimp only at H
    rw [e] at H
    obtain ⟨l,u⟩ := (h i j).mpr m
    rcases H with H | ⟨a,b⟩ | ⟨a,b⟩
    · exact False.elim ((not_le_of_gt (Nat.cast_lt.mpr H)) (l.trans u))
    · left
      have a' : (4 : ℝ) ≤ (box i j).1 := by exact_mod_cast a
      have b' : ((box i j).2 : ℝ) ≤ 4 := by exact_mod_cast b
      exact le_antisymm (u.trans b') (a'.trans l)
    · right
      constructor
      · exact le_trans (by exact_mod_cast a) l
      · exact le_trans u (by exact_mod_cast b)
  · rintro (rfl|h')
    · refine ⟨0,2,(h 0 2).mp ?_⟩
      rw [show box 0 2 = (4,4) by decide]
      norm_num
    · refine ⟨3,2,(h 3 2).mp ?_⟩
      rw [show box 3 2 = (5,7) by decide]
      simpa using h'

end ArcGap

theorem necklace_three_arc_level_gap (d : ℕ) (q : ℝ) :
    ArcGap.reach (4 * (d + 1)) (ArcGap.pad 0 d ArcGap.seed) q ↔
      q = 4 ∨ 5 ≤ q ∧ q ≤ 7 := by
  simpa only [zero_add] using
    (ArcGap.drop_pad 0 d 4 ArcGap.seed q).trans (ArcGap.seed_levels q)
