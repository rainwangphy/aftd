import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_three_pivots

Topic: combinatorics   Node: 71b90d68ac68

Provenance: helper lemma. IN-3731, helper for ulam_anticode_conjecture. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 §6 Problem 2. Equality analysis for ordered intersecting blocks. The three ranks are the first winning prefix thresholds of three requirements, with positions numbered from zero.

Suppose three distinct position marks on a permutation can move only inside the pair of positions being swapped in an adjacent exchange. Reversing the permutation reverses the comparisons of the first mark with each other mark. Then in some permutation the three marks are consecutive with the first one in the middle.
-/

namespace UWinding
open UBound Finset
variable {n : ℕ}

def flip (a : Word n) (i j : Fin n) : Word n := (Equiv.swap i j).trans a

@[simp] lemma atL (a : Word n) (i j : Fin n) : flip a i j i = a j := by simp [flip]
@[simp] lemma atR (a : Word n) (i j : Fin n) : flip a i j j = a i := by simp [flip]
lemma away (a : Word n) {i j x : Fin n} (l : x ≠ i) (r : x ≠ j) :
    flip a i j x = a x := by simp [flip,Equiv.swap_apply_of_ne_of_ne l r]
@[simp] lemma twice (a : Word n) (i j : Fin n) : flip (flip a i j) i j = a := by
  apply Equiv.ext
  intro x
  simp [flip]

def score (a : Word n) : ℕ := ∑ x, x.val * (a x).val
def budget (a : Word n) := (∑ x : Fin n, x.val * n) - score a

def Step (a b : Word n) : Prop := ∃ i j, i.val + 1 = j.val ∧ a j < a i ∧ b = flip a i j

lemma decrease {a b : Word n} (h : Step a b) : budget b < budget a := by
  obtain ⟨i,j,adj,lt,rfl⟩ := h
  have bound (w : Word n) : score w ≤ ∑ x : Fin n, x.val * n :=
    sum_le_sum fun x _ => Nat.mul_le_mul_left _ (w x).isLt.le
  have ne : j ≠ i := by omega
  let S := (univ.erase i).erase j
  have e (w : Word n) : score w = (∑ x ∈ S, x.val * (w x).val) +
      j.val * (w j).val + i.val * (w i).val := by
    rw [show S = (univ.erase i).erase j from rfl, sum_erase_add _ _ (by simp [ne]),
      sum_erase_add _ _ (mem_univ i)]
    rfl
  have same : (∑ x ∈ S, x.val * ((flip a i j) x).val) =
      ∑ x ∈ S, x.val * (a x).val := by
    apply sum_congr rfl
    intro x hx
    rw [away _ (mem_erase.mp (mem_erase.mp hx).2).1 (mem_erase.mp hx).1]
  have inc : score a < score (flip a i j) := by
    rw [e a,e (flip a i j),same,atL,atR,← adj]
    change (a j).val < (a i).val at lt
    nlinarith
  unfold budget
  have := bound (flip a i j)
  omega

lemma descend (w : Word n) (ne : w ≠ 1) : ∃ v, Step w v := by
  by_contra! no
  have sm : StrictMono w := by
    cases n with
    | zero => intro i; exact Fin.elim0 i
    | succ n =>
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      rcases lt_trichotomy (w i.castSucc) (w i.succ) with h|h|h
      · exact h
      · have := congrArg Fin.val (w.injective h)
        simp at this
      exact False.elim (no _ ⟨i.castSucc,i.succ,rfl,h,rfl⟩)
  apply ne
  apply Equiv.ext
  intro x
  apply le_antisymm _ (sm.id_le x)
  simpa using ((Fin.rev_strictAnti.comp_strictMono sm).comp Fin.rev_strictAnti).id_le (Fin.rev x)

lemma irreducible {b : Word n} (h : Step 1 b) : False := by
  obtain ⟨i,j,e,g,_⟩ := h
  change j.val < i.val at g
  omega

def reverse (a : Word n) : Word n := Fin.revPerm.trans a

@[simp] lemma rev_rev (a : Word n) : reverse (reverse a) = a := by
  apply Equiv.ext
  intro x
  simp [reverse]

lemma rev_flip (a : Word n) (i j : Fin n) :
    reverse (flip a i j) = flip (reverse a) j.rev i.rev := by
  apply Equiv.ext
  intro x
  change flip a i j x.rev = flip (reverse a) j.rev i.rev x
  by_cases l : x.rev = i
  · subst i
    simp [reverse]
  by_cases r : x.rev = j
  · subst j
    simp [reverse]
  rw [away _ l r, away (reverse a) (show x ≠ j.rev from fun h => r (by rw [h,Fin.rev_rev]))
    (show x ≠ i.rev from fun h => l (by rw [h,Fin.rev_rev]))]
  rfl

variable {a b c : Word n} {D : Word n → Word n → ℤ}

inductive Walk (D : Word n → Word n → ℤ) : Word n → Word n → ℤ → Prop
  | idle (w) : Walk D w w 0
  | go {u v w z} (h : Step u v) (p : Walk D v w z) : Walk D u w (D u v + z)

lemma follow {x y : ℤ} (p : Walk D a b x) (q : Walk D b c y) :
    Walk D a c (x+y) := by
  induction p with
  | idle => simpa using q
  | go h _ ih => rw [add_assoc]; exact .go h (ih q)

lemma sorted_path (D : Word n → Word n → ℤ) (a : Word n) : ∃ x, Walk D a 1 x := by
  by_cases h : a = 1
  · subst a; exact ⟨0,.idle _⟩
  obtain ⟨b,s⟩ := descend a h
  obtain ⟨x,hx⟩ := sorted_path D b
  exact ⟨_,.go s hx⟩
termination_by budget a
decreasing_by exact decrease s

def Diamond (D : Word n → Word n → ℤ) : Prop :=
  ∀ {a b c : Word n}, Step a b → Step a c →
    ∃ w x y, Walk D b w x ∧ Walk D c w y ∧ D a b + x = D a c + y

lemma path_unique (flat : Diamond D) (a : Word n) (x y : ℤ)
    (p : Walk D a 1 x) (q : Walk D a 1 y) : x = y := by
  cases p with
  | idle =>
    cases q with
    | idle => rfl
    | go h _ => exact (irreducible h).elim
  | @go _ b _ v ab pb =>
    cases q with
    | idle => exact (irreducible ab).elim
    | @go _ c _ u ac qc =>
      obtain ⟨w,z,r,hb,hc,eq⟩ := flat ab ac
      obtain ⟨s,hs⟩ := sorted_path D w
      have e := path_unique flat b _ _ pb (follow hb hs)
      have f := path_unique flat c _ _ qc (follow hc hs)
      omega
termination_by budget a
decreasing_by all_goals first | exact decrease ab | exact decrease ac

lemma constant_of_step (f : Word n → ℤ) (h : ∀ a b : Word n, Step a b → f a = f b)
    (a : Word n) : f a = f 1 := by
  by_cases e : a = 1
  · rw [e]
  obtain ⟨b,s⟩ := descend a e
  exact (h _ _ s).trans (constant_of_step f h b)
termination_by budget a
decreasing_by exact decrease s

lemma impossible {f : Word n → ℤ} (anti : ∀ a, f (reverse a) = 1 - f a)
    (flat : Diamond D)
    (neg : ∀ a b, Step a b → D a b + D (reverse b) (reverse a) = f b - f a) :
    False := by
  choose h path using sorted_path D
  have diff (a b : Word n) (e : Step a b) : h a = D a b + h b :=
    path_unique flat a _ _ (path a) (.go e (path b))
  let g (a : Word n) := h a - h (reverse a) + f a
  have same (a b : Word n) (e : Step a b) : g a = g b := by
    have rev : Step (reverse b) (reverse a) := by
      obtain ⟨i,j,d,l,rfl⟩ := e
      refine ⟨j.rev,i.rev,?_,?_,?_⟩
      · simp only [Fin.val_rev]; omega
      · change flip a i j i.rev.rev < flip a i j j.rev.rev
        simpa using l
      · rw [rev_flip,twice]
    have := diff _ _ rev
    have := diff a b e
    have := neg a b e
    unfold g
    omega
  have h0 := constant_of_step g same (reverse 1)
  simp only [g,rev_rev,anti] at h0
  omega

-- The three ranks need only move within the pair of positions being swapped.
def Mobile (P : Word n → ℕ) : Prop :=
  ∀ (a : Word n) (i j : Fin n), i.val+1 = j.val →
    ∀ m, m ≠ i.val → (P a ≤ m ↔ P (flip a i j) ≤ m)

def Mid (p q r : ℕ) : Prop :=
  (q+1=p ∧ p+1=r) ∨ (r+1=p ∧ p+1=q)

structure Marks (P Q R : Word n → ℕ) : Prop where
  p : Mobile P
  q : Mobile Q
  r : Mobile R
  pq : ∀ a, P a ≠ Q a
  pr : ∀ a, P a ≠ R a
  qr : ∀ a, Q a ≠ R a
  no : ∀ a, ¬ Mid (P a) (Q a) (R a)

def cmp (P Q : Word n → ℕ) (a : Word n) : ℤ := if P a < Q a then 1 else 0
def edge (P Q R : Word n → ℕ) (a b : Word n) := (cmp P Q b - cmp P Q a) * cmp P R a

def SameSide (P : Word n → ℕ) (i j : ℕ) (a b : Word n) : Prop :=
  ∀ m, m ≠ i → m ≠ j → (P a ≤ m ↔ P b ≤ m)

variable {P Q R : Word n → ℕ}

lemma move_rank (hp : Mobile P) (a : Word n) {i j : Fin n} (e : i.val+1=j.val) :
    let x := P a
    let y := P (flip a i j)
    x = y ∨ (x=i.val ∧ y=j.val) ∨ (x=j.val ∧ y=i.val) := by
  have h := hp a i j e
  have a1 : P a ≠ i.val → P (flip a i j) ≤ P a := fun ne => (h _ ne).mp le_rfl
  have a2 : P (flip a i j) ≠ i.val → P a ≤ P (flip a i j) := fun ne => (h _ ne).mpr le_rfl
  have a3 := h j.val (by omega)
  dsimp only
  omega

lemma far (m : Marks P Q R) (a : Word n) {i j : Fin n} (e : i.val+1=j.val)
    (ne : cmp P Q (flip a i j) ≠ cmp P Q a) :
    (P a=i.val ∨ P a=j.val) ∧
    (R a + 2 ≤ i.val ∨ j.val + 2 ≤ R a) := by
  have pp := move_rank m.p a e
  have qq := move_rank m.q a e
  have rr := move_rank m.r a e
  have ap := m.pq a
  have bp := m.pq (flip a i j)
  have swap : (P a=i.val ∧ Q a=j.val ∧ P (flip a i j)=j.val ∧ Q (flip a i j)=i.val) ∨
      (P a=j.val ∧ Q a=i.val ∧ P (flip a i j)=i.val ∧ Q (flip a i j)=j.val) := by
    unfold cmp at ne
    split_ifs at ne <;> omega
  have ar := m.pr a
  have br := m.pr (flip a i j)
  have aq := m.qr a
  have bq := m.qr (flip a i j)
  have an := m.no a
  have bn := m.no (flip a i j)
  unfold Mid at an bn
  omega

lemma charge (m : Marks P Q R) (a b : Word n) {x y : ℕ}
    (sp : SameSide P x y a b) (sr : SameSide R x y a b)
    {i j : Fin n} (e : i.val+1=j.val) (use : i.val=x ∨ i.val=y) :
    edge P Q R b (flip b i j) = (cmp P Q (flip b i j) - cmp P Q b) * cmp P R a := by
  unfold edge
  by_cases same : cmp P Q (flip b i j) = cmp P Q b
  · rw [same,sub_self,zero_mul,zero_mul]
  obtain ⟨pair,sep⟩ := far m b e same
  congr 1
  have keep (c : ℕ) (ok : c ≠ x ∧ c ≠ y) :
      (P a ≤ c ↔ P b ≤ c) ∧ (R a ≤ c ↔ R b ≤ c) :=
    ⟨sp c ok.1 ok.2,sr c ok.1 ok.2⟩
  rcases sep with left|right
  · have ⟨c,hc,free⟩ : ∃ c, (R b ≤ c ∧ c < P b) ∧ c ≠ x ∧ c ≠ y := by
      by_cases ok : R b ≠ x ∧ R b ≠ y
      · exact ⟨R b,by omega⟩
      exact ⟨R b+1,by omega⟩
    have := keep c free
    simp [cmp,show ¬ P b < R b by omega,show ¬ P a < R a by omega]
  · have ⟨c,hc,free⟩ : ∃ c, (P b ≤ c ∧ c < R b) ∧ c ≠ x ∧ c ≠ y := by
      by_cases ok : j.val ≠ x ∧ j.val ≠ y
      · exact ⟨j.val,by omega⟩
      exact ⟨j.val+1,by omega⟩
    have := keep c free
    simp [cmp,show P b < R b by omega,show P a < R a by omega]

lemma extend {x y : ℕ} {i j : Fin n} (hp : Mobile P) (h : SameSide P x y a b)
    (e : i.val+1=j.val) (use : i.val=x ∨ i.val=y) : SameSide P x y a (flip b i j) := by
  intro z zx zy
  exact (h z zx zy).trans (hp b i j e z (by omega))

def Route (P Q R : Word n → ℕ) (a b w : Word n) : Prop :=
  ∃ z, Walk (edge P Q R) b w z ∧
     edge P Q R a b + z = (cmp P Q w - cmp P Q a) * cmp P R a

lemma path2 (m : Marks P Q R) (a : Word n) {i j k l : Fin n}
    (s : i.val+1=j.val) (t : k.val+1=l.val) (inv : flip a i j l < flip a i j k) :
    Route P Q R a (flip a i j) (flip (flip a i j) k l) := by
  have eq := charge m a (flip a i j)
    (x:=i.val) (y:=k.val) (fun c ne _ => m.p a i j s c ne)
    (fun c ne _ => m.r a i j s c ne) t (Or.inr rfl)
  refine ⟨_,.go ⟨k,l,t,inv,rfl⟩ (.idle _),?_⟩
  rw [eq]
  unfold edge
  ring

lemma path3 (m : Marks P Q R) (a : Word n) {i j k l : Fin n}
    (s : i.val+1=j.val) (t : k.val+1=l.val) (inv : flip a i j l < flip a i j k)
    (inv' : flip (flip a i j) k l j < flip (flip a i j) k l i) :
    Route P Q R a (flip a i j) (flip (flip (flip a i j) k l) i j) := by
  have p : SameSide P i.val k.val a (flip a i j) := fun c ne _ => m.p a i j s c ne
  have r : SameSide R i.val k.val a (flip a i j) := fun c ne _ => m.r a i j s c ne
  have eq := charge m a _ p r t (Or.inr rfl)
  have eq' := charge m a _ (extend m.p p t (Or.inr rfl)) (extend m.r r t (Or.inr rfl))
    s (Or.inl rfl)
  refine ⟨_,.go ⟨k,l,t,inv,rfl⟩ (.go ⟨i,j,s,inv',rfl⟩ (.idle _)),?_⟩
  rw [eq',eq]
  unfold edge
  ring

lemma join (m : Marks P Q R) (a : Word n) {i j k l : Fin n}
    (s : i.val+1=j.val) (t : k.val+1=l.val) (u : a j < a i) (v : a l < a k)
    (ik : i.val < k.val) : ∃ w, Route P Q R a (flip a i j) w ∧ Route P Q R a (flip a k l) w := by
  have ij : i ≠ j := by omega
  have il : i ≠ l := by omega
  have kl : k ≠ l := by omega
  have ine : i ≠ k := by omega
  have jl : j ≠ l := by omega
  by_cases jk : j = k
  · subst k
    have r1 := path3 m a s t (by rw [atR, away _ il.symm jl.symm]; exact v.trans u) (by
      rw [atL,away _ ij il, atL,away _ il.symm jl.symm]; exact v)
    have r2 := path3 m a t s (by rw [atL,away _ ij il]; exact v.trans u) (by
      rw [atR,away _ il.symm jl.symm,atR,away _ ij il]; exact u)
    refine ⟨_,r1,?_⟩
    have e : flip (flip (flip a i j) j l) i j = flip (flip (flip a j l) i j) j l := by
      apply Equiv.ext
      intro x
      by_cases xi : x = i
      · subst x; simp only [atL,atR,away _ ij il,away _ il.symm jl.symm]
      by_cases xj : x = j
      · subst x; simp only [atL,atR,away _ ij il,away _ il.symm jl.symm]
      by_cases xl : x = l
      · subst x; simp only [atL,atR,away _ ij il,away _ il.symm jl.symm]
      simp only [away _ xi xj,away _ xj xl]
    exact e.symm ▸ r2
  have r1 := path2 m a s t (by rw [away _ il.symm jl.symm,away _ ine.symm (Ne.symm jk)]; exact v)
  have r2 := path2 m a t s (by rw [away _ jk jl,away _ ine il]; exact u)
  refine ⟨_,r1,?_⟩
  have e : flip (flip a i j) k l = flip (flip a k l) i j := by
    apply Equiv.ext
    intro x
    by_cases xi : x = i
    · subst x; rw [away _ ine il,atL,atL,away _ jk jl]
    by_cases xj : x = j
    · subst x; rw [away _ jk jl,atR,atR,away _ ine il]
    by_cases xk : x = k
    · subst x; rw [away _ ine.symm (Ne.symm jk),atL,atL,away _ il.symm jl.symm]
    by_cases xl : x = l
    · subst x; rw [away _ il.symm jl.symm,atR,atR,away _ ine.symm (Ne.symm jk)]
    simp only [away _ xi xj,away _ xk xl]
  exact e.symm ▸ r2

lemma flat (m : Marks P Q R) : Diamond (edge P Q R) := by
  rintro a b c ⟨i,j,s,u,rfl⟩ ⟨k,l,t,v,rfl⟩
  rcases lt_trichotomy i.val k.val with h|h|h
  · obtain ⟨w,⟨x,bx,bz⟩,⟨y,cy,cz⟩⟩ := UWinding.join m a s t u v h
    exact ⟨w,x,y,bx,cy,bz.trans cz.symm⟩
  · have e := Fin.ext h
    have d : j = l := Fin.ext (by omega)
    subst k l
    exact ⟨_,0,0,.idle _,.idle _,rfl⟩
  · obtain ⟨w,⟨y,cy,cz⟩,⟨x,bx,bz⟩⟩ := UWinding.join m a t s v u h
    exact ⟨w,x,y,bx,cy,bz.trans cz.symm⟩

lemma stable (m : Marks P Q R) (a : Word n) {i j : Fin n} (e : i.val+1=j.val)
    (ne : cmp P Q (flip a i j) ≠ cmp P Q a) : cmp P R (flip a i j) = cmp P R a := by
  obtain ⟨h,g⟩ := far m a e ne
  have x := move_rank m.p a e
  have y := move_rank m.r a e
  unfold cmp
  split_ifs <;> omega

end UWinding
open UBound UWinding

theorem ulam_three_pivots {n : ℕ} (P Q R : Word n → ℕ)
    (hp : Mobile P) (hq : Mobile Q) (hr : Mobile R)
    (pq : ∀ a, P a ≠ Q a) (pr : ∀ a, P a ≠ R a) (qr : ∀ a, Q a ≠ R a)
    (pq' : ∀ a, P (UWinding.reverse a) < Q (UWinding.reverse a) ↔ Q a < P a)
    (pr' : ∀ a, P (UWinding.reverse a) < R (UWinding.reverse a) ↔ R a < P a) :
    ∃ a, Mid (P a) (Q a) (R a) := by
  by_contra! no
  have m : Marks P Q R := ⟨hp,hq,hr,pq,pr,qr,no⟩
  have f (a) : UWinding.cmp P Q (UWinding.reverse a) = 1 - UWinding.cmp P Q a := by
    have := pq a
    unfold UWinding.cmp
    simp only [pq']
    split_ifs <;> omega
  have g (a) : UWinding.cmp P R (UWinding.reverse a) = 1 - UWinding.cmp P R a := by
    have := pr a
    unfold UWinding.cmp
    simp only [pr']
    split_ifs <;> omega
  apply impossible f (flat m)
  rintro a b ⟨i,j,e,_,rfl⟩
  unfold edge
  rw [f,f,g]
  by_cases eq : UWinding.cmp P Q (flip a i j) = UWinding.cmp P Q a
  · rw [eq]; ring
  rw [stable m a e eq]
  ring
