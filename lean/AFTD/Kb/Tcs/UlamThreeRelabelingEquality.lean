import AFTD.Prelude
import AFTD.Kb.Tcs.UlamRelabelingAnticode
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamMergeOrders

/-!
# ulam_three_relabeling_equality

Topic: combinatorics   Node: a65844a993a1

Provenance: original. Related work: IN-3880, OP-4544. Related work arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. The size bound under relabeling is ulam_relabeling_anticode. This equality result uses the same specified three labels. The n = 4 exclusion is necessary since a single outside label admits only the identity relabeling.

Let n be at least 5 and S a set of exactly three of the n labels. Suppose F is a finite family of permutations of the n labels, of size at least n! / 6. For each p and q in F, possibly equal, and each relabeling e of the n labels that fixes every member of S, assume p and the relabeled word q.trans e have longest common subsequence of length at least three. Then some permutation p of the n labels satisfies F = UBound.cylinder p (Finset.univ ∖ S), the family of all permutations that have exactly the same relative order on S as p.
-/

namespace UTriRig
open Finset UBound
abbrev T := Fin 4
abbrev C := Fin 3

def step (a b : C) := b ≠ a + 1
def cost (a b : C) : ℕ := if a = b then 0 else 1

lemma triangle (a b c : C) (u : step a b) (v : step b c) (w : step a c) :
    cost a b + cost b c = cost a c := by
  revert a b c
  unfold step
  decide

lemma commute (a b c d : C) (u : step a b) (v : step b d) (w : step a c) (z : step c d) :
    cost a b + cost b d = cost a c + cost c d := by
  revert a b c d
  unfold step
  decide

lemma no_turn (a b c d : C) (u : step a b) (v : step b c) (w : step c d) (z : step d a)
    (small : cost a b + cost b c + cost c d + cost d a ≤ 2) :
    a = b ∧ a = c ∧ a = d := by
  revert a b c d
  unfold step
  decide

-- On a symmetric square the diagonal makes twice as many turns as any row.
lemma turn (f : T → T → C) (sym : ∀ i j, f i j = f j i)
    (hor : ∀ i j, step (f i j) (f (i+1) j))
    (diag : ∀ i, step (f i i) (f (i+1) (i+1))) :
    ∀ i j, f i j = f 0 j := by
  let h (i j : T) := cost (f i j) (f (i+1) j)
  let w (j : T) := h 0 j + h 1 j + h 2 j + h 3 j
  have vert (i j : T) : step (f i j) (f i (j+1)) := by
    rw [sym i j, sym i (j+1)]
    exact hor j i
  have sq (i j : T) : h i j + h j (i+1) = h j i + h i (j+1) := by
    have m := commute _ _ _ _ (hor i j) (vert (i+1) j) (vert i j) (hor i (j+1))
    unfold h
    rw [sym j (i+1), sym (j+1) (i+1), sym j i, sym (j+1) i]
    exact m
  have same (j : T) : w j = w (j+1) := by
    have a : h 0 j + h j 1 = h j 0 + h 0 (j+1) := sq 0 j
    have b : h 1 j + h j 2 = h j 1 + h 1 (j+1) := sq 1 j
    have c : h 2 j + h j 3 = h j 2 + h 2 (j+1) := sq 2 j
    have d : h 3 j + h j 0 = h j 3 + h 3 (j+1) := sq 3 j
    unfold w
    omega
  have sm (i : T) : h i i + h i (i+1) ≤ 1 := by
    have tr := triangle _ _ _ (hor i i) (vert (i+1) i) (diag i)
    unfold h
    rw [sym i (i+1), tr]
    unfold cost
    split <;> omega
  have bound : 2*w 0 ≤ 4 := by
    have a : h 0 0 + h 0 1 ≤ 1 := sm 0
    have b : h 1 1 + h 1 2 ≤ 1 := sm 1
    have c : h 2 2 + h 2 3 ≤ 1 := sm 2
    have d : h 3 3 + h 3 0 ≤ 1 := sm 3
    have e : h 1 0 + h 0 2 = h 0 1 + h 1 1 := sq 1 0
    have g : h 2 0 + h 0 3 = h 0 2 + h 2 1 := sq 2 0
    have k : h 2 1 + h 1 3 = h 1 2 + h 2 2 := sq 2 1
    have r : w 0 = w 3 := (same 3).symm
    unfold w at *
    omega
  intro i j
  have eq : w 0 = w j := by
    fin_cases j
    · rfl
    · exact same 0
    · exact (same 0).trans (same 1)
    · exact (same 3).symm
  have m : w j ≤ 2 := by omega
  obtain ⟨u,v,z⟩ := no_turn (f 0 j) (f 1 j) (f 2 j) (f 3 j)
    (hor 0 j) (hor 1 j) (hor 2 j) (hor 3 j) m
  fin_cases i
  · rfl
  · exact u.symm
  · exact v.symm
  · exact z.symm

def edge (b : Bool) (s t : T) : Prop :=
  (s = 3 ∧ t = 0) ∨ (s = 0 ∧ t = 1) ∨ (s = 2 ∧ t = 3) ∨
  (b = true ∧ s = 1 ∧ t = 2) ∨ (b = false ∧ ((s = 0 ∧ t = 2) ∨ (s = 1 ∧ t = 3)))

def path (b : Bool) (s : T) : T := if !b && s == 2 then 3 else s

lemma grid (b : Bool) (f : T → T → C) (sym : ∀ i j, f i j = f j i)
    (hor : ∀ i k j, i = k ∨ edge b i k → step (f i j) (f k j))
    (diag : ∀ i k, i = k ∨ edge b i k → step (f i i) (f k k)) :
    ∀ i j, f i j = f 0 0 := by
  have e : ∀ b i, path b i = path b (i+1) ∨ edge b (path b i) (path b (i+1)) := by
    unfold edge path
    decide
  have t := turn (fun i j => f (path b i) (path b j)) (fun _ _ => sym _ _)
    (fun i j => hor _ _ _ (e b i)) (fun i => diag _ _ (e b i))
  have onp (i j : T) : f (path b i) (path b j) = f 0 0 := by
    rw [t i j,sym,t j 0]
    cases b <;> rfl
  cases b
  · have r : ∀ x y : C, step x y → step y x → y = x := by unfold step; decide
    have all (i j : T) : f i (path false j) = f 0 0 := by
      by_cases h : i = 2
      · subst i
        have a := hor 0 2 (path false j) (by unfold edge; decide)
        have c := hor 2 3 (path false j) (by unfold edge; decide)
        rw [show f 0 (path false j) = f 0 0 from onp 0 j] at a
        rw [show f 3 (path false j) = f 0 0 from onp 3 j] at c
        exact r _ _ a c
      have hi : path false i = i := by simp [path,h]
      simpa only [hi] using onp i j
    intro i j
    by_cases h : i = 2
    · subst i
      have a := hor 0 2 j (by unfold edge; decide)
      have c := hor 2 3 j (by unfold edge; decide)
      rw [sym 0 j,show f j 0 = f 0 0 from all j 0] at a
      rw [sym 3 j,show f j 3 = f 0 0 from all j 3] at c
      exact r _ _ a c
    have hi : path false i = i := by simp [path,h]
    rw [sym,← hi]
    exact all j i
  · exact onp

variable {n : ℕ} {S : Pool n} {F : Fam n}

lemma constant (hn : 5 ≤ n) (hs : S.card = 3) (b : Bool) (f : (Fin n → T) → C)
    (sw : ∀ g h : Fin n → T, ∀ e : Word n, (∀ x ∈ S, e x = x) →
        (∀ x ∉ S, g x = h (e x)) → f g = f h)
    (ob : ∀ g h : Fin n → T, ∀ s t : T, s = t ∨ edge b s t →
        (∀ x ∉ S, g x = h x ∨ (g x = s ∧ h x = t)) → step (f g) (f h))
    (g : Fin n → T) : f g = f (fun _ => 0) := by
  have one (x : Fin n) (hx : x ∉ S) (g h : Fin n → T)
      (agree : ∀ z, z ≠ x → g z = h z) : f g = f h := by
    obtain ⟨y,hy⟩ : ∃ y : Fin n, y ∉ insert x S := by
      by_contra! full
      have z := card_le_card (show univ ⊆ insert x S from fun y _ => full y)
      rw [card_univ,Fintype.card_fin,card_insert_of_notMem hx] at z
      omega
    simp only [mem_insert,not_or] at hy
    let p (i j : T) (z : Fin n) := if z = x then i else if z = y then j else g z
    have sym (i j) : f (p i j) = f (p j i) := by
      apply sw _ _ (Equiv.swap x y)
      · intro z hz
        exact Equiv.swap_apply_of_ne_of_ne (fun e => hx (e ▸ hz)) (fun e => hy.2 (e ▸ hz))
      intro z _
      by_cases zx : z = x
      · simp [zx,p,hy.1]
      by_cases zy : z = y
      · simp [zy,p,hy.1]
      rw [Equiv.swap_apply_of_ne_of_ne zx zy]
      simp [p,zx,zy]
    have k := grid b (fun i j => f (p i j)) sym
      (fun i l j u => ob _ _ i l u (by intro z _; unfold p; split_ifs <;> simp))
      (fun i l u => ob _ _ i l u (by intro z _; unfold p; split_ifs <;> simp))
    have eq (a : Fin n → T) (e : ∀ z, z ≠ x → g z = a z) : p (a x) (a y) = a := by
      funext z
      unfold p
      split_ifs with h1 h2
      · exact congrArg a h1.symm
      · exact congrArg a h2.symm
      exact e z h1
    have r := (k (g x) (g y)).trans (k (h x) (h y)).symm
    change f (p (g x) (g y)) = f (p (h x) (h y)) at r
    rwa [eq g (fun _ _ => rfl),eq h agree] at r
  have erase (U : Pool n) (hu : Disjoint U S) :
      f g = f (fun z => if z ∈ U then 0 else g z) := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert x U hx ih =>
      rw [disjoint_insert_left] at hu
      exact (ih hu.2).trans (one x hu.1 _ _ (by intro z hz; simp [hz]))
  refine (erase (univ \ S) (disjoint_left.mpr (fun _ hx => (mem_sdiff.mp hx).2))).trans (sw _ _ (Equiv.refl _) (by simp) ?_)
  intro x hx
  simp [hx]

def rank (b : Bool) (c i : C) : ℕ :=
  if c = 0 then i.val else if c = 1 then
    (if b then ![2,0,1] else ![0,2,1]) i
  else (if b then ![1,2,0] else ![1,0,2]) i

def At (a : C → Fin n) (b : Bool) (p : Word n) (c : C) :=
  ∀ i j, pos p (a i) < pos p (a j) ↔ rank b c i < rank b c j

def seq3 (p : Word n) (x y z : Fin n) := pos p x < pos p y ∧ pos p y < pos p z

lemma no_rev (hs : S.card = 3) (x y z : Fin n) (set : S = {x,y,z}) (p q : Word n)
    (s : UPoint.Safe p q S) (hp : seq3 p x y z) (hq : seq3 q z y x) : False := by
  have xy : x ≠ y := fun e => hp.1.ne (congrArg (pos p) e)
  have yz : y ≠ z := fun e => hp.2.ne (congrArg (pos p) e)
  have xz : x ≠ z := fun e => (hp.1.trans hp.2).ne (congrArg (pos p) e)
  subst S
  have fail : ¬ Same p q {x,y,z} := fun e =>
    hq.2.asymm ((e x (by simp) y (by simp)).mp hp.1)
  obtain ⟨w,hw,e⟩ := UPoint.puncture s fail
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl|rfl
  · exact hq.1.asymm ((e y (by simp [Ne.symm xy]) z (by simp [Ne.symm xz])).mp hp.2)
  · exact (hq.1.trans hq.2).asymm ((e x (by simp [xy]) z (by simp [Ne.symm yz])).mp
        (hp.1.trans hp.2))
  · exact hq.2.asymm ((e x (by simp [xz]) y (by simp [yz])).mp hp.1)

set_option maxHeartbeats 1500000 in
lemma shape (hs : S.card = 3) (safe : ∀ p ∈ F, ∀ q ∈ F, UPoint.Safe p q S) :
    ∃ (a : C → Fin n) (b : Bool), (∀ x, x ∈ S ↔ ∃ i, a i = x) ∧
      ∀ p ∈ F, ∃ c, At a b p c := by
  let yes (x y z : Fin n) := ∃ p ∈ F, seq3 p x y z
  have ban (x y z : Fin n) (set : S = {x,y,z}) (e : yes x y z) : ¬yes z y x := by
    obtain ⟨p,pf,hp⟩ := e
    rintro ⟨q,qf,hq⟩
    exact no_rev hs x y z set p q (safe _ pf _ qf) hp hq
  obtain ⟨x,y,z,set,no⟩ : ∃ x y z, S = {x,y,z} ∧ ¬yes z y x := by
    obtain ⟨x,y,z,_,_,_,e⟩ := Finset.card_eq_three.mp hs
    by_cases h : yes z y x
    · have eq : S = {z,y,x} := by rw [e]; ext; simp; tauto
      exact ⟨z,y,x,eq,ban _ _ _ eq h⟩
    exact ⟨x,y,z,e,h⟩
  have forms : ∃ x y z, S = {x,y,z} ∧ ¬yes z y x ∧
      ((¬yes y z x ∧ ¬yes z x y) ∨ (¬yes x z y ∧ ¬yes y x z)) := by
    by_cases r : yes x z y
    · have r' := ban x z y (by rw [set]; ext; simp; tauto) r
      by_cases s : yes y x z
      · have s' := ban y x z (by rw [set]; ext; simp; tauto) s
        exact ⟨x,y,z,set,no,Or.inl ⟨r',s'⟩⟩
      exact ⟨x,z,y,by rw [set]; ext; simp; tauto,r',Or.inl ⟨no,s⟩⟩
    by_cases s : yes y x z
    · have s' := ban y x z (by rw [set]; ext; simp; tauto) s
      exact ⟨y,x,z,by rw [set]; ext; simp; tauto,s',Or.inl ⟨r,no⟩⟩
    exact ⟨x,y,z,set,no,Or.inr ⟨r,s⟩⟩
  obtain ⟨i,j,k,set',ne,forms⟩ := forms
  have eq : ∀ x, x ∈ S ↔ ∃ u : C, (![i,j,k] : C → Fin n) u = x := by
    intro t
    rw [set']
    simp only [mem_insert,mem_singleton,Fin.exists_fin_succ]
    simp [eq_comm]
  have cases3 (p : Word n) (pf : p ∈ F) :
      (seq3 p i j k ∨ seq3 p i k j ∨ seq3 p j i k) ∧ (¬ yes j k i ∧ ¬ yes k i j) ∨
      (seq3 p i j k ∨ seq3 p j k i ∨ seq3 p k i j) ∧ (¬ yes i k j ∧ ¬ yes j i k) := by
    have h := hs
    rw [set'] at h
    have ij : i ≠ j := by intro e; rw [e,insert_idem] at h; have := card_le_two (a:=j) (b:=k); omega
    have ik : i ≠ k := by intro e; rw [e,insert_eq_of_mem (by simp : k ∈ ({j,k} : Pool n))] at h; have := card_le_two (a:=j) (b:=k); omega
    have jk : j ≠ k := by intro e; rw [e,insert_eq_of_mem (by simp : k ∈ ({k} : Pool n))] at h; have := card_le_two (a:=i) (b:=k); omega
    have g := mt (pos_inj p) ij
    have m := mt (pos_inj p) ik
    have l := mt (pos_inj p) jk
    have nz : ¬seq3 p k j i := fun e => ne ⟨p,pf,e⟩
    rcases forms with u|u
    · have a : ¬seq3 p j k i := fun e => u.1 ⟨p,pf,e⟩
      have b : ¬seq3 p k i j := fun e => u.2 ⟨p,pf,e⟩
      exact Or.inl ⟨by unfold seq3 at *; omega,u⟩
    · have a : ¬seq3 p i k j := fun e => u.1 ⟨p,pf,e⟩
      have b : ¬seq3 p j i k := fun e => u.2 ⟨p,pf,e⟩
      exact Or.inr ⟨by unfold seq3 at *; omega,u⟩
  rcases forms with u|u
  · refine ⟨![i,j,k],false,eq,fun p pf => ?_⟩
    have v : seq3 p i j k ∨ seq3 p i k j ∨ seq3 p j i k := by
      rcases cases3 p pf with v|⟨v,_⟩
      · exact v.1
      rcases v with v|v|v
      · exact Or.inl v
      · exact (u.1 ⟨p,pf,v⟩).elim
      · exact (u.2 ⟨p,pf,v⟩).elim
    rcases v with v|v|v
    refine ⟨0,?_⟩
    rotate_left
    refine ⟨1,?_⟩
    rotate_left
    refine ⟨2,?_⟩
    all_goals
      intro a b
      unfold seq3 at v
      fin_cases a <;> fin_cases b <;> simp [rank] <;> omega
  · refine ⟨![i,j,k],true,eq,fun p pf => ?_⟩
    have v : seq3 p i j k ∨ seq3 p j k i ∨ seq3 p k i j := by
      rcases cases3 p pf with ⟨v,_⟩|v
      · rcases v with v|v|v
        · exact Or.inl v
        · exact (u.1 ⟨p,pf,v⟩).elim
        · exact (u.2 ⟨p,pf,v⟩).elim
      exact v.1
    rcases v with v|v|v
    refine ⟨0,?_⟩
    rotate_left
    refine ⟨1,?_⟩
    rotate_left
    refine ⟨2,?_⟩
    all_goals
      intro a b
      unfold seq3 at v
      fin_cases a <;> fin_cases b <;> simp [rank] <;> omega


variable {a : C → Fin n} {b : Bool} {p q : Word n} {c d : C}

def slot (c : C) (s : T) : ℕ :=
  if c = 0 then s.val else if c = 1 then ![1,3,2,0] s else ![3,1,0,2] s

def Fits (a : C → Fin n) (b : Bool) (p : Word n) (c : C) (g : Fin n → T) (S : Pool n) :=
  ∀ x ∉ S, ∀ i, pos p (a i) < pos p x ↔ rank b c i < slot c (g x)

lemma entry (b : Bool) (c : C) (v : C → Bool)
    (h : ∀ i j, rank b c i < rank b c j → v j → v i) :
    ∃ s : T, ∀ i, v i ↔ rank b c i < slot c s := by
  have key : ∀ b c (i j k : Bool),
      (∀ x y, rank b c x < rank b c y → (![i,j,k] : C → Bool) y → (![i,j,k] : C → Bool) x) →
      ∃ s, ∀ x, (![i,j,k] : C → Bool) x ↔ rank b c x < slot c s := by decide
  have e : v = ![v 0,v 1,v 2] := by funext i; fin_cases i <;> rfl
  rw [e] at h ⊢
  exact key _ _ _ _ _ h

lemma fitted (hp : At a b p c) (S : Pool n) : ∃ g, Fits a b p c g S := by
  have e (x : Fin n) : ∃ s : T, ∀ i, pos p (a i) < pos p x ↔ rank b c i < slot c s := by
    simpa only [decide_eq_true_eq] using
      entry b c (fun i => decide (pos p (a i) < pos p x)) (by
        simp only [decide_eq_true_eq]
        exact fun i j h r => ((hp i j).mpr h).trans r)
  choose g hg using e
  exact ⟨g,fun x _ => hg x⟩

-- The distinguished letter l forms one class. The other two go together.
def changes (b : Bool) (c l : C) (s t : T) :=
  (∀ i j, (i = l ↔ j = l) →
    (rank b c i < rank b c j ↔ rank b (c+1) j < rank b (c+1) i)) ∧
  ∀ u v, (u = v ∨ (u = s ∧ v = t)) →
    ∃ r : Bool, ∀ i, decide (i = l) = r →
      (rank b c i < slot c u ↔ ¬ rank b (c+1) i < slot (c+1) v)

def lone (b : Bool) (c : C) (s : T) : C :=
  if b then (if c = 1 then 0 else 1)
  else if c = 0 then 0 else if c = 2 then 2 else if s = 0 then 0 else 2

set_option maxHeartbeats 1800000 in
lemma chart : ∀ b c s t, s = t ∨ edge b s t → changes b c (lone b c s) s t := by
  unfold edge changes
  decide


variable {g h : Fin n → T}

lemma forbid (hs : S.card = 3) (aset : ∀ x, x ∈ S ↔ ∃ i, a i = x)
    (safe : UPoint.Safe p q S) (hp : At a b p c) (hq : At a b q (c+1))
    (gp : Fits a b p c g S) (gq : Fits a b q (c+1) h S)
    (s t : T) (st : s = t ∨ edge b s t)
    (move : ∀ x ∉ S, g x = h x ∨ (g x = s ∧ h x = t)) : False := by
  classical
  have ainj : Function.Injective a := by
    have cmp : ∀ b c i j, ¬rank b c i < rank b c j → ¬rank b c j < rank b c i → i = j := by decide
    intro i j eq
    exact cmp b c i j (fun r => (hp _ _ |>.mpr r).ne (congrArg (pos p) eq))
      (fun r => (hp _ _ |>.mpr r).ne (congrArg (pos p) eq.symm))
  let l := lone b c s
  obtain ⟨op,other⟩ := chart b c s t st
  let col (r : Bool) := if r then a 0 else a 1
  have ci : Function.Injective col := by
    have ne := ainj.ne (by decide : (0:C) ≠ 1)
    intro u v eq
    cases u <;> cases v <;> simp [col,ne,ne.symm] at eq ⊢
  have get (x : Fin n) : ∃ r : Bool,
      (∀ i, a i = x → decide (i = l) = r) ∧
      (x ∉ S → ∀ i, decide (i = l) = r → (pos p (a i) < pos p x ↔ pos q x < pos q (a i))) := by
    by_cases hx : x ∈ S
    · obtain ⟨i,rfl⟩ := (aset x).mp hx
      exact ⟨decide (i = l),fun j e => by rw [ainj e],fun z => (z hx).elim⟩
    obtain ⟨r,hr⟩ := other _ _ (move x hx)
    refine ⟨r,fun i e => (hx ((aset x).mpr ⟨i,e⟩)).elim,fun _ i hi => ?_⟩
    have ne := UPoint.npos q hx ((aset (a i)).mpr ⟨i,rfl⟩)
    rw [gp x hx i,hr i hi,← gq x hx i]
    omega
  choose r anchor outside using get
  have ac (i : C) := anchor (a i) i rfl
  have old (x) (hx : x ∈ S) (y) (hy : y ∈ S) (eq : col (r x) = col (r y)) :
      pos p x < pos p y ↔ pos q y < pos q x := by
    obtain ⟨i,rfl⟩ := (aset _).mp hx
    obtain ⟨j,rfl⟩ := (aset _).mp hy
    have same := (ac i).trans ((ci eq).trans (ac j).symm)
    rw [hp i j,hq j i]
    exact op i j (by simpa only [decide_eq_decide] using same)
  have cuts (x) (hx : x ∉ S) :
      (S.filter fun y => col (r y) = col (r x) ∧ pos p y < pos p x).card =
      (S.filter fun y => col (r y) = col (r x) ∧ pos q x < pos q y).card := by
    apply congrArg card
    refine filter_congr fun y hy => and_congr_right fun eq => ?_
    obtain ⟨i,rfl⟩ := (aset _).mp hy
    exact outside x hx i ((ac i).trans (ci eq))
  obtain ⟨e,fix,rev⟩ := reverse_gap_extend p q S (fun x => col (r x)) old cuts
  obtain ⟨V,sz,ord⟩ := UPoint.large (safe _ fix)
  have bd : V.card ≤ (univ : Finset Bool).card :=
    card_le_card_of_injOn r (fun _ _ => mem_univ _)
      (fun x hx y hy eq => UPoint.unique_color _ ord rev hx hy (congrArg col eq))
  simp at bd
  omega


lemma color_eq (hs : S.card = 3) (aset : ∀ x, x ∈ S ↔ ∃ i, a i = x)
    (pq : UPoint.Safe p q S) (qp : UPoint.Safe q p S) (hp : At a b p c) (hq : At a b q d)
    (gp : Fits a b p c g S) (gq : Fits a b q d h S)
    (same : ∀ x ∉ S, g x = h x) : c = d := by
  have rel : ∀ c d : C, c = d ∨ d = c+1 ∨ c = d+1 := by decide
  rcases rel c d with r|rfl|rfl
  · exact r
  · exact (forbid hs aset pq hp hq gp gq 0 0 (Or.inl rfl) (fun x hx => Or.inl (same x hx))).elim
  · exact (forbid hs aset qp hq hp gq gp 0 0 (Or.inl rfl)
      (fun x hx => Or.inl (same x hx).symm)).elim

lemma color_swap (hs : S.card = 3) (aset : ∀ x, x ∈ S ↔ ∃ i, a i = x)
    (pq : UPoint.Safe p q S) (qp : UPoint.Safe q p S) (hp : At a b p c) (hq : At a b q d)
    (gp : Fits a b p c g S) (gq : Fits a b q d h S)
    (e : Word n) (fix : ∀ x ∈ S, e x = x) (same : ∀ x ∉ S, g x = h (e x)) : c = d := by
  have px (x : Fin n) : pos (q.trans e.symm) x = pos q (e x) := rfl
  have pe (i : C) : pos (q.trans e.symm) (a i) = pos q (a i) := by
    rw [px,fix _ ((aset _).mpr ⟨i,rfl⟩)]
  have q' : At a b (q.trans e.symm) d := fun i j => by rw [pe,pe]; exact hq i j
  have fit : Fits a b (q.trans e.symm) d g S := by
    intro x hx i
    rw [pe,px,same x hx]
    exact gq (e x) (fun h => hx (by rwa [← show e x = x from e.injective (fix (e x) h)])) i
  have forward : UPoint.Safe p (q.trans e.symm) S := by
    intro r hr
    exact pq (e.symm.trans r) (fun x hx => by
      have ex : e.symm x = x := by apply e.injective; rw [e.apply_symm_apply,fix _ hx]
      simp [ex,hr x hx])
  have back : UPoint.Safe (q.trans e.symm) p S := by
    intro r hr
    obtain ⟨V,sz,w⟩ := UPoint.large (qp (r.trans e) (fun x hx => by simp [hr x hx,fix x hx]))
    have card : (V.image e.symm).card = V.card := card_image_of_injective _ e.symm.injective
    have sub : Same (q.trans e.symm) (p.trans r) (V.image e.symm) := by
      intro x hx y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      rw [px,px,e.apply_symm_apply,e.apply_symm_apply]
      exact w i hi j hj
    have r₁ := UBound.dist_le (a:=q.trans e.symm) (b:=p.trans r)
      (S:=univ) (U:=univ \ (V.image e.symm)) (by simpa using sub)
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card] at r₁
    rw [UBound.dist_univ] at r₁
    have le := card_le_univ V
    rw [Fintype.card_fin] at le
    omega
  exact color_eq hs aset forward back hp q' gp fit (fun _ _ => rfl)

variable {i j : Word n} {x y : Fin n}

-- Sort ordinary letters by tag and break ties by position, as in UPoint.pack.
def prior (i : Word n) (g : Fin n → T) (x y : Fin n) : Prop :=
  (g x).val < (g y).val ∨ ((g x).val = (g y).val ∧ pos i x < pos i y)
instance (i : Word n) (g : Fin n → T) (x y : Fin n) : Decidable (prior i g x y) := by
  unfold prior
  infer_instance
def front (i : Word n) (S : Pool n) (g : Fin n → T) (x : Fin n) : Pool n :=
  (univ \ S).filter fun y => prior i g y x
def addr (i : Word n) (S : Pool n) (g : Fin n → T) (x : Fin n) := (g x).val + (front i S g x).card
lemma addr_lt (hs : S.card = 3) (hx : x ∉ S) : addr i S g x < n := by
  have cnt : (univ \ S).card + S.card = n := by
    rw [card_sdiff_add_card_eq_card (subset_univ S),card_univ,Fintype.card_fin]
  have lt : (front i S g x).card < (univ \ S).card := by
    refine card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨x,mem_sdiff.mpr ⟨mem_univ _,hx⟩,?_⟩)
    intro m; have l := (mem_filter.mp m).2; unfold prior at l; omega
  have := (g x).isLt
  unfold addr
  omega
lemma addr_order (hx : x ∉ S) (hy : y ∉ S) :
    addr i S g x < addr i S g y ↔ prior i g x y := by
  have mono (u v : Fin n) (hu : u ∉ S) (e : prior i g u v) : addr i S g u < addr i S g v := by
    have sub : front i S g u ⊆ front i S g v := by
      intro z hz
      obtain ⟨m,b⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨m,by unfold prior at *; omega⟩
    have lt : (front i S g u).card < (front i S g v).card := by
      exact card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨u,mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨mem_univ _,hu⟩,e⟩,by intro m; have l := (mem_filter.mp m).2; unfold prior at l; omega⟩)
    unfold addr
    unfold prior at e
    omega
  refine ⟨fun a => ?_,mono _ _ hx⟩
  have ne : pos i x ≠ pos i y := fun m => a.ne (congrArg _ (pos_inj i m))
  have no : ¬ prior i g y x := fun e => a.asymm (mono _ _ hy e)
  unfold prior at *
  omega
def pack (i : Word n) (S : Pool n) (hs : S.card = 3) (g : Fin n → T) : ↥(univ \ S) ↪ Fin n where
  toFun u := ⟨addr i S g u.val,addr_lt hs (mem_sdiff.mp u.property).2⟩
  inj' := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ e
    have h : addr i S g x = addr i S g y := congrArg Fin.val e
    have u := (mem_sdiff.mp hx).2
    have v := (mem_sdiff.mp hy).2
    have a := addr_order (i:=i) (g:=g) u v
    have b := addr_order (i:=i) (g:=g) v u
    have eq : pos i x = pos i y := by unfold prior at a b; omega
    exact Subtype.ext (pos_inj i eq)

lemma pack_info (hs : S.card = 3) (eq : pack i S hs g = pack j S hs h) :
    (∀ x ∉ S, g x = h x) ∧
    ∀ x ∉ S, ∀ y ∉ S, g x = g y → (pos i x < pos i y ↔ pos j x < pos j y) := by
  have val (x : Fin n) (hx : x ∉ S) : addr i S g x = addr j S h x := by
    let w : ↥(univ \ S) := ⟨x,mem_sdiff.mpr ⟨mem_univ _,hx⟩⟩
    change ((pack i S hs g) w).val = ((pack j S hs h) w).val
    rw [eq]
  have ord (x) (hx : x ∉ S) (y) (hy : y ∉ S) :
      prior i g x y ↔ prior j h x y := by
    rw [← addr_order hx hy, ← addr_order hx hy,val _ hx,val _ hy]
  have tags (x) (hx : x ∉ S) : (g x).val = (h x).val := by
    have f : front i S g x = front j S h x :=
      filter_congr fun y hy => ord y (mem_sdiff.mp hy).2 x hx
    have h := val x hx
    unfold addr at h
    rw [f] at h
    omega

  refine ⟨fun x hx => Fin.ext (tags x hx),?_⟩
  intro x hx y hy t
  have a := ord x hx y hy
  have xx := tags x hx
  have yy := tags y hy
  unfold prior at a
  have tt : (g x).val = (g y).val := congrArg Fin.val t
  omega

lemma same_at (aset : ∀ x, x ∈ S ↔ ∃ i, a i = x)
    (hp : At a b p c) (hq : At a b q c) : Same p q S := by
  intro x hx y hy
  obtain ⟨i,rfl⟩ := (aset _).mp hx
  obtain ⟨j,rfl⟩ := (aset _).mp hy
  exact (hp i j).trans (hq i j).symm

lemma decode (hs : S.card = 3) (aset : ∀ x, x ∈ S ↔ ∃ i, a i = x)
    (pq : UPoint.Safe p q S) (qp : UPoint.Safe q p S) (hp : At a b p c) (hq : At a b q d)
    (gp : Fits a b p c g S) (gq : Fits a b q d h S)
    (e : pack p S hs g = pack q S hs h) : p = q := by
  obtain ⟨eq,tie⟩ := pack_info hs e
  obtain rfl := color_eq hs aset pq qp hp hq gp gq eq
  have witha (u) (hu : u ∈ S) (v) (hv : v ∉ S) :
      pos p u < pos p v ↔ pos q u < pos q v := by
    obtain ⟨i,rfl⟩ := (aset _).mp hu
    rw [gp v hv i,gq v hv i,eq _ hv]
  have full : Same p q univ := by
    intro u _ v _
    by_cases hu : u ∈ S
    · by_cases hv : v ∈ S
      · exact same_at aset hp hq u hu v hv
      exact witha u hu v hv
    by_cases hv : v ∈ S
    · have e := witha v hv u hu
      have ep := UPoint.npos p hu hv
      have eq' := UPoint.npos q hu hv
      omega
    by_cases t : g u = g v
    · exact tie u hu v hv t
    have hit : ∃ i, ¬(rank b c i < slot c (g u) ↔ rank b c i < slot c (g v)) := by
      have aux : ∀ b c (s t : T), s ≠ t →
          ∃ i, ¬(rank b c i < slot c s ↔ rank b c i < slot c t) := by decide
      exact aux _ _ _ _ t
    obtain ⟨i,hi⟩ := hit
    have m := (aset (a i)).mpr ⟨i,rfl⟩
    rw [← gp u hu i,← gp v hv i] at hi
    have eu := witha (a i) m u hu
    have ev := witha (a i) m v hv
    omega
  exact fill p q ∅ (by simpa using full) (by simp)

lemma finish (hn : 5 ≤ n) (hs : S.card = 3)
    (safe : ∀ p ∈ F, ∀ q ∈ F, UPoint.Safe p q S)
    (big : n.descFactorial (n-3) ≤ F.card) :
    ∃ p, F = cylinder p (univ \ S) := by
  classical
  obtain ⟨a,b,aset,assign⟩ := shape hs safe
  have exists_tag (p : Word n) : ∃ (c : C) (g : Fin n → T),
      p ∈ F → At a b p c ∧ Fits a b p c g S := by
    by_cases h : p ∈ F
    · obtain ⟨c,hc⟩ := assign p h
      obtain ⟨g,hg⟩ := fitted hc S
      exact ⟨c,g,fun _ => ⟨hc,hg⟩⟩
    exact ⟨0,fun _ => 0,fun m => (h m).elim⟩
  choose k G hk using exists_tag
  let enc (p : Word n) := pack p S hs (G p)
  have inj : Set.InjOn enc (F : Set (Word n)) := by
    intro p hp q hq e
    exact decode hs aset (safe _ hp _ hq) (safe _ hq _ hp) (hk p hp).1 (hk q hq).1
      (hk p hp).2 (hk q hq).2 e
  have sz : (univ \ S).card = n-3 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hs]
  have cov : F.image enc = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn inj,card_univ,Fintype.card_embedding_eq,Fintype.card_fin,
      Fintype.card_coe,sz]
    exact big
  have find (g : Fin n → T) : ∃ p ∈ F, Fits a b p (k p) g S := by
    have mem : pack (Equiv.refl _) S hs g ∈ F.image enc := by rw [cov]; simp
    obtain ⟨p,hp,e⟩ := mem_image.mp mem
    have eq := (pack_info hs (i:=p) (g:=G p) e).1
    exact ⟨p,hp,fun x hx i => by rw [← eq x hx]; exact (hk p hp).2 x hx i⟩
  choose r hr fit using find
  let f := fun g => k (r g)
  have ip (g) : At a b (r g) (f g) := (hk _ (hr g)).1
  have swap' (g h) (e) := color_swap hs aset (safe _ (hr g) _ (hr h)) (safe _ (hr h) _ (hr g))
    (ip g) (ip h) (fit g) (fit h) e
  have avoid (g h : Fin n → T) (s t : T) (st : s = t ∨ edge b s t)
      (m : ∀ x ∉ S, g x = h x ∨ g x = s ∧ h x = t) : step (f g) (f h) := by
    intro next
    have hf : Fits a b (r h) (f g + 1) h S := next ▸ (show Fits a b (r h) (f h) h S from fit h)
    exact forbid hs aset (safe _ (hr g) _ (hr h)) (ip g) (next ▸ ip h) (fit g) hf s t st m
  let z : Fin n → T := fun _ => 0
  refine ⟨r z,eq_of_subset_of_card_le ?_ (by rw [card_cylinder,sz]; exact big)⟩
  intro p hp
  have c1 := color_eq hs aset (safe _ hp _ (hr (G p))) (safe _ (hr (G p)) _ hp)
    (hk p hp).1 (ip (G p)) (hk p hp).2 (fit _) (fun _ _ => rfl)
  have same : k p = f z := c1.trans (constant hn hs b f swap' avoid (G p))
  apply mem_cylinder.mpr
  rw [show univ \ (univ \ S) = S by ext; simp]
  exact same_at aset (same ▸ (hk p hp).1) (ip z)
end UTriRig

theorem ulam_three_relabeling_equality {n : ℕ} (hn : 5 ≤ n) (S : UBound.Pool n) (hs : S.card = 3)
    (F : UBound.Fam n) (big : n.descFactorial (n-3) ≤ F.card)
    (safe : ∀ p ∈ F, ∀ q ∈ F, ∀ e : UBound.Word n,
      (∀ x ∈ S, e x = x) → 3 ≤ ulam_lcs n p (q.trans e)) :
    ∃ p : UBound.Word n, F = UBound.cylinder p (Finset.univ \ S) := by
  exact UTriRig.finish hn hs (fun p hp q hq e fix => by rw [hs]; exact safe p hp q hq e fix) big
