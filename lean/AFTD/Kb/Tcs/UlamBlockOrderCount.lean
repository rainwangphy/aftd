import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_block_order_count

Topic: combinatorics   Node: 23179b9ca17e

Provenance: helper lemma. IN-3731, helper for ulam_anticode_conjecture. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 §6 Problem 2. Ordered interval requirements for the structural approach. Experiment 97437.

For a finite list of families of subsets of the alphabet, count the permutations in which one can find a witnessing subset from each family, all positions of each witness preceding those of the next. Permuting the list of requirements leaves the count unchanged. There are no intersection hypotheses.
-/

namespace USeg
open UBound Finset
variable {n t : ℕ}
abbrev Rules (n t : ℕ) := Fin t → Pool n → Prop

-- Each requirement uses a subset inside its half-open interval of positions.
def Fits (U : Rules n t) (a : Word n) : List (Fin t) → ℕ → ℕ → Prop
  | [], l, r => l ≤ r
  | i :: is, l, r => ∃ k, l ≤ k ∧ (∃ S, U i S ∧ ∀ x ∈ S, l ≤ pos a x ∧ pos a x < k) ∧
      Fits U a is k r

variable {U : Rules n t} {a b : Word n} {p q : List (Fin t)} {l r L R : ℕ}

lemma ends (h : Fits U a p l r) : l ≤ r := by
  induction p generalizing l with
  | nil => exact h
  | cons i p ih =>
    obtain ⟨k,hk,_,hh⟩ := h
    exact hk.trans (ih hh)

lemma enlarge (h : Fits U a p l r) (hl : L ≤ l) (hr : r ≤ R) : Fits U a p L R := by
  induction p generalizing l L with
  | nil => exact hl.trans ((ends h).trans hr)
  | cons i p ih =>
    obtain ⟨k,hk,⟨S,hs,f⟩,hh⟩ := h
    exact ⟨k,hl.trans hk,⟨S,hs,fun x hx => ⟨hl.trans (f x hx).1,(f x hx).2⟩⟩,ih hh le_rfl⟩

lemma together (h : Fits U a p l L) (g : Fits U a q L r) : Fits U a (p ++ q) l r := by
  induction p generalizing l with
  | nil => exact enlarge g (ends h) le_rfl
  | cons i p ih =>
    obtain ⟨k,hk,hs,hh⟩ := h
    exact ⟨k,hk,hs,ih hh⟩

lemma separate (h : Fits U a (p ++ q) l r) : ∃ k, Fits U a p l k ∧ Fits U a q k r := by
  induction p generalizing l with
  | nil => exact ⟨l,le_rfl,h⟩
  | cons i p ih =>
    obtain ⟨k,hk,hs,hh⟩ := h
    obtain ⟨m,u,v⟩ := ih hh
    exact ⟨m,⟨k,hk,hs,u⟩,v⟩

lemma copy (h : Fits U a p l r)
    (he : ∀ x, l ≤ pos a x → pos a x < r → pos b x = pos a x) :
    Fits U b p l r := by
  induction p generalizing l with
  | nil => exact ends h
  | cons i p ih =>
    obtain ⟨k,hk,⟨S,hs,f⟩,hh⟩ := h
    refine ⟨k,hk,⟨S,hs,fun x hx => ?_⟩,ih hh (fun x h => he x (hk.trans h))⟩
    obtain ⟨u,v⟩ := f x hx
    rw [he _ u (v.trans_le (ends hh))]
    exact ⟨u,v⟩

lemma occurs {i : Fin t} (hi : i ∈ p) (h : Fits U a p l r) :
    ∃ S, U i S ∧ ∀ x ∈ S, l ≤ pos a x ∧ pos a x < r := by
  induction p generalizing l with
  | nil => simp at hi
  | cons j p ih =>
    obtain ⟨k,hk,⟨S,hs,f⟩,hh⟩ := h
    rcases List.mem_cons.mp hi with rfl | e
    · exact ⟨S,hs,fun x hx => ⟨(f x hx).1,(f x hx).2.trans_le (ends hh)⟩⟩
    obtain ⟨T,ht,g⟩ := ih e hh
    exact ⟨T,ht,fun x hx => ⟨hk.trans (g x hx).1,(g x hx).2⟩⟩

def Meet (U : Rules n t) : Prop :=
  ∀ i S T, U i S → U i T → ∃ x ∈ S, x ∈ T

lemma unique (meet : Meet U) (hp : Fits U a p l r) (hq : Fits U a q L R)
    (perm : p.Perm q) : p = q := by
  induction p generalizing q l L with
  | nil => simpa using perm
  | cons i p ih =>
    cases q with
    | nil => simp at perm
    | cons j q =>
      obtain ⟨k,_,⟨S,hs,f⟩,ps⟩ := hp
      obtain ⟨m,_,⟨T,ht,g⟩,qs⟩ := hq
      have eq : i = j := by
        by_contra ne
        have ij : i ∈ q := (List.mem_cons.mp (perm.mem_iff.mp List.mem_cons_self)).resolve_left ne
        have ji : j ∈ p := (List.mem_cons.mp (perm.mem_iff.mpr List.mem_cons_self)).resolve_left (Ne.symm ne)
        obtain ⟨A,ha,u⟩ := occurs ij qs
        obtain ⟨B,hb,v⟩ := occurs ji ps
        obtain ⟨x,xs,xa⟩ := meet _ _ _ hs ha
        obtain ⟨y,yt,yb⟩ := meet _ _ _ ht hb
        exact (lt_of_le_of_lt (u x xa).1 (f x xs).2).not_ge
          (le_trans (v y yb).1 (g y yt).2.le)
      subst j
      rw [ih ps qs (List.Perm.cons_inv perm)]
end USeg

namespace USeg
open UBound Finset
variable {n t : ℕ} {U : Rules n t} {a b : Word n} {p q : List (Fin t)} {l r L R : ℕ}

def turnPos (l r : ℕ) (hr : r ≤ n) (x : Fin n) : Fin n :=
  ⟨if l ≤ x.val ∧ x.val < r then l+r-1-x.val else x.val, by
    split <;> omega⟩

lemma twice (l r : ℕ) (hr : r ≤ n) (x : Fin n) : turnPos l r hr (turnPos l r hr x) = x := by
  apply Fin.ext
  simp only [turnPos]
  split_ifs <;> omega

def turn (a : Word n) (l r : ℕ) (hr : r ≤ n) : Word n :=
  (a.symm.trans (⟨turnPos l r hr,turnPos l r hr,twice l r hr,twice l r hr⟩ : Word n)).symm

lemma repeat_turn (hr : r ≤ n) : turn (turn a l r hr) l r hr = a := by
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro x
  exact twice l r hr (a.symm x)

lemma out (hr : r ≤ n) (x : Fin n) (hx : pos a x < l ∨ r ≤ pos a x) :
    pos (turn a l r hr) x = pos a x := by
  change (if l ≤ pos a x ∧ pos a x < r then l+r-1-pos a x else pos a x) = pos a x
  split <;> omega

lemma inside (hr : r ≤ n) (x : Fin n) (hx : l ≤ pos a x) (hy : pos a x < r) :
    pos (turn a l r hr) x = l+r-1-pos a x := by
  change (if l ≤ pos a x ∧ pos a x < r then l+r-1-pos a x else pos a x) = _
  exact if_pos ⟨hx,hy⟩

lemma exchange {i j : Fin t} (hr : r ≤ n) (h : Fits U a [i,j] l r) :
    Fits U (turn a l r hr) [j,i] l r := by
  obtain ⟨k,hk,⟨S,hs,s⟩,m,hm,⟨T,ht,u⟩,endp⟩ := h
  change m ≤ r at endp
  refine ⟨l+r-k,by omega,⟨T,ht,?_⟩,r,by omega,⟨S,hs,?_⟩,le_rfl⟩
  · intro x hx
    obtain ⟨e,f⟩ := u x hx
    rw [inside hr x (hk.trans e) (f.trans_le endp)]
    omega
  · intro x hx
    obtain ⟨e,f⟩ := s x hx
    rw [inside hr x e (f.trans_le (hm.trans endp))]
    omega

structure Frame (U : Rules n t) (p q : List (Fin t)) (a : Word n) (l r : ℕ) : Prop where
  left : Fits U a p 0 l
  right : Fits U a q r n
  minL : ∀ k, Fits U a p 0 k → l ≤ k
  maxR : ∀ k, Fits U a q k n → k ≤ r

lemma frame_turn (fr : Frame U p q a l r) (hr : r ≤ n) :
    Frame U p q (turn a l r hr) l r := by
  refine ⟨copy fr.left (fun x _ h => out hr x (.inl h)),
    copy fr.right (fun x h _ => out hr x (.inr h)),?_,?_⟩
  · intro k h
    by_contra! lt
    apply lt.not_ge
    apply fr.minL
    refine copy h fun x _ e => ?_
    have g := out (a := turn a l r hr) (l:=l) hr x (.inl (e.trans lt))
    rwa [repeat_turn] at g
  · intro k h
    by_contra! lt
    apply lt.not_ge
    apply fr.maxR
    refine copy h fun x e _ => ?_
    have g := out (a := turn a l r hr) (l:=l) hr x (.inr (lt.le.trans e))
    rwa [repeat_turn] at g

open scoped Classical in
noncomputable def accepted (U : Rules n t) (p : List (Fin t)) : Fam n :=
  univ.filter fun a => Fits U a p 0 n

lemma acc {a : Word n} : a ∈ accepted U p ↔ Fits U a p 0 n := by
  classical
  simp [accepted]

lemma step (U : Rules n t) (p q : List (Fin t)) (i j : Fin t) :
    (accepted U (p ++ i :: j :: q)).card ≤ (accepted U (p ++ j :: i :: q)).card := by
  classical
  let P := accepted U (p ++ i :: j :: q)
  let Q := accepted U (p ++ j :: i :: q)
  have choose (a : Word n) (ha : a ∈ P) : ∃ b ∈ Q, ∃ l r, Frame U p q b l r ∧
      ∃ hr : r ≤ n, turn b l r hr = a := by
    obtain ⟨u,s,h⟩ := separate (p:=p) (q:=i::j::q) (acc.mp ha)
    obtain ⟨v,c,e⟩ := separate (p:=[i,j]) (q:=q) h
    have left : ∃ z, Fits U a p 0 z := ⟨u,s⟩
    let right := (range (n+1)).filter fun z => Fits U a q z n
    have mem (z : ℕ) : z ∈ right ↔ Fits U a q z n := by
      simp only [right,mem_filter,mem_range]
      exact ⟨fun h => h.2,fun h => ⟨Nat.lt_succ_of_le (ends h),h⟩⟩
    have ne : right.Nonempty := ⟨v,(mem v).mpr e⟩
    let l := Nat.find left
    let r := right.max' ne
    have frame : Frame U p q a l r :=
      ⟨Nat.find_spec left, (mem _).mp (max'_mem _ ne),fun _ hh => Nat.find_min' left hh,
        fun z hh => le_max' _ z ((mem z).mpr hh)⟩
    have hr := ends frame.right
    have fr := frame_turn frame hr
    refine ⟨turn a l r hr, acc.mpr ?_,l,r,fr,hr,repeat_turn hr⟩
    exact together fr.left (together
      (exchange hr (enlarge c (frame.minL _ s) (frame.maxR _ e))) fr.right)
  choose! f hf h using choose
  apply card_le_card_of_injOn f hf
  intro a ha b hb eq
  have g := h a ha
  rw [eq] at g
  obtain ⟨l,r,fr,hr,ea⟩ := g
  obtain ⟨L,R,FR,hR,eb⟩ := h b hb
  have el := le_antisymm (fr.minL _ FR.left) (FR.minL _ fr.left)
  have er := le_antisymm (FR.maxR _ fr.right) (fr.maxR _ FR.right)
  subst L R
  exact ea.symm.trans eb

lemma same_card (U : Rules n t) (h : p.Perm q) (l : List (Fin t)) :
    (accepted U (l ++ p)).card = (accepted U (l ++ q)).card := by
  induction h generalizing l with
  | nil => rfl
  | cons i _ ih => simpa using ih (l ++ [i])
  | swap i j r => exact le_antisymm (step U l r j i) (step U l r i j)
  | trans _ _ ih jh => exact (ih l).trans (jh l)

end USeg

open UBound Finset USeg

theorem ulam_block_order_count {n t : ℕ} (U : Rules n t) {p q : List (Fin t)} (h : p.Perm q) :
    (accepted U p).card = (accepted U q).card := by
  exact same_card U h []
