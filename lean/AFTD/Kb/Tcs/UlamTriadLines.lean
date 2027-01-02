import AFTD.Prelude

/-!
# ulam_triad_lines

Topic: combinatorics   Node: 93d9a1ca3722

Provenance: helper lemma. OP-4544, IN-4064. Conjecture 1 of arXiv:2403.02276 for common length three and Section 6 of arXiv:2612.40620. Auxiliary step toward ulam_three_anticode. See state/campaigns/ulam_three_anticode/three-marks.md. The auxiliary statement is not asserted by those papers.

Fix a nonempty finite type D and a Boolean b. For any function f from the D-indexed arrays of four tags (D → UTrio.Z) to the three order indices UTrio.I, suppose UTrio.Consistent b f. This means that whenever f(u) ≠ f(v), some coordinate x satisfies UTrio.pass b (f u) (f v) (u x) (v x) = true. Then some x in D has f(u)=f(v) for all u,v with u x = v x. The pass test checks for a preserved two-mark comparison with a further letter in the two gaps indexed by the given tags, using the order and gap tables for b.
-/

set_option maxHeartbeats 580000
namespace UTrio
open Finset Function
abbrev I := Fin 3
abbrev Z := Fin 4

def rank (b : Bool) (i : I) : I → I :=
  if b then ![![0,1,2],![2,0,1],![1,2,0]] i
  else ![![0,1,2],![0,2,1],![1,0,2]] i

def place (b : Bool) (i : I) : Z → Z :=
  if b then ![![0,1,2,3],![1,2,3,0],![2,3,0,1]] i
  else ![![0,1,2,3],![1,3,2,0],![3,1,0,2]] i

def tag (b : Bool) (i : I) : Z → Z :=
  if b then ![![0,1,2,3],![3,0,1,2],![2,3,0,1]] i
  else ![![0,1,2,3],![3,0,2,1],![2,1,3,0]] i

lemma inverse : ∀ (b : Bool) (i : I) (x : Z), place b i (tag b i x) = x := by decide

def pass (b : Bool) (i j : I) (u v : Z) : Bool :=
  decide (∃ k l : I, k ≠ l ∧ (rank b i k < rank b i l ↔ rank b j k < rank b j l) ∧
    ((rank b i k).val < (place b i u).val ↔ (rank b j k).val < (place b j v).val) ∧
    ((rank b i l).val < (place b i u).val ↔ (rank b j l).val < (place b j v).val))

lemma diagonal : ∀ (b : Bool) (i j : I) (u : Z), i ≠ j → pass b i j u u = false := by
  decide +kernel

def shape (k : Fin 6) : Z → I :=
  ![![0,0,0,0],![1,1,1,1],![2,2,2,2],![0,2,2,1],![1,0,0,2],![2,1,1,0]] k

def allowed (b : Bool) (a : Z → I) : Bool :=
  decide (∀ r s : Z, a r ≠ a s → pass b (a r) (a s) r s = true)

def together (b : Bool) (a d : Z → I) (u v : Z) : Bool :=
  decide (∀ r s : Z, a r ≠ d s →
      pass b (a r) (d s) r s = true ∨ pass b (a r) (d s) u v = true)

lemma check1 : ∀ (b : Bool) (i j k l : I), allowed b ![i,j,k,l] = true →
    ∃ t : Fin 6, ∀ r, ![i,j,k,l] r = shape t r := by
  decide +kernel

lemma check2 : ∀ (b : Bool) (t m : Fin 6), allowed b (shape t) = true →
    allowed b (shape m) = true → (∃ r s, shape t r ≠ shape t s) →
    ∀ (u v : Z), u = 0 ∨ v = 0 → together b (shape t) (shape m) u v = true → t = m := by
  decide +kernel

lemma coded {b : Bool} {a : Z → I} (h : allowed b a = true) :
    ∃ t, a = shape t := by
  have eq : a = ![a 0,a 1,a 2,a 3] := by funext x; fin_cases x <;> rfl
  rw [eq] at h ⊢
  obtain ⟨t,e⟩ := check1 b _ _ _ _ h
  exact ⟨t,funext e⟩

variable {D : Type} [Fintype D]
def Consistent (b : Bool) (f : (D → Z) → I) :=
  ∀ u v, f u ≠ f v → ∃ x, pass b (f u) (f v) (u x) (v x) = true

variable [DecidableEq D]
def line (f : (D → Z) → I) (x : D) (u : D → Z) (z : Z) := f (update u x z)

variable {f : (D → Z) → I} {b : Bool} {x y : D} {u v : D → Z}
lemma line_ok (h : Consistent b f) (x : D) (u : D → Z) : allowed b (line f x u) = true := by
  unfold allowed
  apply decide_eq_true
  intro r s ne
  obtain ⟨k,e⟩ := h (update u x r) (update u x s) ne
  by_cases eq : k = x
  · subst k
    simpa only [line,update_self] using e
  have bad := diagonal b _ _ (u k) ne
  simp only [update_of_ne eq] at e
  exact (Bool.false_ne_true (bad.symm.trans e)).elim

lemma swap_zero (h : Consistent b f) (active : ∃ r s, line f x u r ≠ line f x u s)
    (y : D) (z : Z) (zero : u y = 0 ∨ z = 0) :
    line f x (update u y z) = line f x u := by
  let v := update u y z
  have both : together b (line f x u) (line f x v) (u y) z = true := by
    unfold together
    apply decide_eq_true
    intro r s ne
    obtain ⟨k,e⟩ := h (update u x r) (update v x s) ne
    by_cases eq : k = x
    · subst k
      exact Or.inl (by simpa only [line,update_self] using e)
    simp only [update_of_ne eq] at e
    by_cases ky : k = y
    · subst k
      exact Or.inr (by simpa only [line,v,update_self] using e)
    have bad := diagonal b _ _ (u k) ne
    have same : v k = u k := update_of_ne ky _ _
    rw [same] at e
    exact (Bool.false_ne_true (bad.symm.trans e)).elim
  have au := line_ok h x u
  have av := line_ok h x v
  obtain ⟨t,ht⟩ := coded au
  obtain ⟨m,hm⟩ := coded av
  rw [ht] at au active both
  rw [hm] at av both
  have eq := check2 _ _ _ au av active _ _ zero both
  exact hm.trans (by rw [eq] at ht; exact ht.symm)

lemma spread (h : Consistent b f) (active : ∃ r s, line f x u r ≠ line f x u s)
    (y : D) (z : Z) : line f x (update u y z) = line f x u := by
  have eq := swap_zero h active y 0 (Or.inr rfl)
  have act : ∃ r s, line f x (update u y 0) r ≠ line f x (update u y 0) s := by rwa [eq]
  simpa only [update_idem] using (swap_zero h act y z (Or.inl (update_self _ _ _))).trans eq

lemma throughout {P : (D → Z) → Prop} (start : P u)
    (step : ∀ v, P v → ∀ y z, P (update v y z)) (w : D → Z) : P w := by
  have aux (A : Finset D) : P (fun i => if i ∈ A then w i else u i) := by
    induction A using Finset.induction_on with
    | empty => simpa using start
    | @insert y A hy ih =>
      have eq : (fun i => if i ∈ insert y A then w i else u i) =
          update (fun i => if i ∈ A then w i else u i) y (w y) := by
        funext i
        by_cases e : i = y
        · subst i; simp
        simp [e]
      rw [eq]
      exact step _ ih _ _
  simpa using aux univ

end UTrio
open UTrio Function

theorem ulam_triad_lines {D : Type} [Fintype D] [Nonempty D]
    (b : Bool) (f : (D → Z) → I) (h : Consistent b f) :
    ∃ x : D, ∀ u v : D → Z, u x = v x → f u = f v := by
  classical
  by_cases active : ∃ (x : D) (u : D → Z) (r s : Z), line f x u r ≠ line f x u s
  · obtain ⟨x,u,r,s,ne⟩ := active
    have all (v : D → Z) : line f x v = line f x u := by
      apply throughout (P:=fun v => line f x v = line f x u) (u:=u) rfl _ v
      intro a ha y z
      exact (spread h (x:=x) (u:=a) ⟨r,s,by rw [ha]; exact ne⟩ y z).trans ha
    refine ⟨x,fun a d e => ?_⟩
    have val := congrFun ((all a).trans (all d).symm) (a x)
    unfold line at val
    rw [update_eq_self,e,update_eq_self] at val
    exact val
  obtain ⟨x⟩ := ‹Nonempty D›
  refine ⟨x,fun a d _ => ?_⟩
  apply throughout (P:=fun v => f a = f v) (u:=a) rfl _ d
  intro u eq y z
  have vv : line f y u (u y) = line f y u z := by
    by_contra ne
    exact active ⟨y,u,_,_,ne⟩
  exact eq.trans (by simpa only [line,update_eq_self] using vv)
