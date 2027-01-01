import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RankPairSelectSlots
import AFTD.Kb.GameTheoryEconomics.RankPairFromShifted
import AFTD.Kb.GameTheoryEconomics.RankPairProtectedEntry
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# rank_pair_linked_induction

Topic: social_choice   Node: 19bbe68534a0

Provenance: helper lemma. IN-3896. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2. Component-preserving induction for binary X-rays, https://arxiv.org/pdf/2608.01442 §5. Reuses the protected-entry argument from rank_pair_connected_transfer.

Let S be n strictly increasing natural targets with S(i) equal to 2i plus the increment of a nonnegative integer height path H from zero to zero. Suppose for each length m from 2 through n that any pair of rank permutations joining the extreme ranks admits the transfer of one unit from the last row to the first whenever the new sums are strictly increasing, with a possibly different pairing still joining the extremes. Then S is realized by two rank permutations, which can be chosen to join the extremes if every interior height is positive.
-/

set_option maxHeartbeats 1800000
set_option maxHeartbeats 1600000
open Finset
namespace RankShift

private lemma exceptOne {n} (A B : Equiv.Perm (Fin n)) (x : Fin n) (P : Fin n → Prop)
    (h : ∀ i, i ≠ x → (P (A i) ↔ P (B i))) : ∀ i, P (A i) ↔ P (B i) := by
  classical
  let f (a) : ℤ := if P a then 1 else 0
  have t : (∑ i, (f (A i) - f (B i))) = 0 := by
    rw [Finset.sum_sub_distrib,Equiv.sum_comp A f,Equiv.sum_comp B f,sub_self]
  rw [sum_eq_single x] at t
  · intro i
    by_cases e : i = x
    · subst i
      by_cases a : P (A x) <;> by_cases b : P (B x) <;> simp [f,a,b] at t ⊢
    · exact h i e
  · intro i _ ne
    simp [f,h i ne]
  · simp

lemma guide {n} (A B : Equiv.Perm (Fin n)) (x a b : Fin n)
    (low : a.val = 0) (high : b.val+1=n) (link : Joined A B) :
    ∃ (C D : Equiv.Perm (Fin n)) (y : Fin n),
      (∀ R : Fin n → Prop, (∀ i, R (C i) ↔ R (D i)) → (R (C y) ↔ R b)) ∧
      ∀ i, (C i).val + (D i).val + (if i = x then 1 else 0) =
        (A i).val + (B i).val + (if i = y then 1 else 0) := by
  classical
  have connected := link a b low high
  let K r := ∀ R : Fin n → Prop, (∀ i, R (A i) ↔ R (B i)) → (R a ↔ R r)
  have ka : K a := fun _ _ => Iff.rfl
  have kb : K b := connected
  have edge (i) : K (A i) ↔ K (B i) :=
    ⟨fun c R h => (c R h).trans (h i),fun c R h => (c R h).trans (h i).symm⟩
  by_cases mem : K (A x)
  · exact ⟨A,B,x,fun R h => (mem R h).symm.trans (kb R h),fun _ => rfl⟩
  let Z := univ.filter fun i => K (A i)
  have mark (i) : i ∈ Z ↔ K (A i) := by simp [Z]
  have xy : x ≠ A.symm a := by
    intro e
    apply mem
    rw [e,A.apply_symm_apply]
    exact ka
  have xp : 0 < (A x).val := by
    have := A.injective.ne xy
    rw [A.apply_symm_apply] at this
    omega
  let T i := (A i).val + (B i).val - if i = x then 1 else 0
  have orig (i) : (A i).val + (B i).val = T i + if i = x then 1 else 0 := by
    by_cases e : i = x
    · subst i; simp [T]; omega
    · simp [T,e]
  have fix (i) (hi : i ∈ Z) : (A i).val + (B i).val = T i := by
    have e : i ≠ x := fun h => mem (h ▸ (mark i).mp hi)
    simp [T,e]
  obtain ⟨C,D,p,hit,guard,tot⟩ := rank_pair_protected_entry n T Z
    (fun i => (A i).val) (fun i => (B i).val) fix
    ⟨A,B,x,fun _ _ => .inl rfl,orig⟩
  have link (R : Fin n → Prop) (h : ∀ i, R (C i) ↔ R (D i)) : R (C p) ↔ R b := by
    let P r := K r ∧ R r
    have agree (i) (ne : i ≠ p) : P (A i) ↔ P (B i) := by
      by_cases c : K (A i)
      · have q := (mark i).mpr c
        have g := guard i q
        have old := fix i q
        have new := tot i
        rw [if_neg ne] at new
        have alt : C i = A i ∧ D i = B i ∨ C i = B i ∧ D i = A i := by omega
        have r := h i
        have eq : R (A i) ↔ R (B i) := by
          rcases alt with ⟨e,f⟩|⟨e,f⟩ <;> rw [e,f] at r
          · exact r
          · exact r.symm
        exact and_congr (edge i) eq
      · simp only [P,← edge i,c,false_and]
    have all := exceptOne A B p P agree
    have root (r) (hr : K r) : R r ↔ R b := by
      have e := (hr P all).symm.trans (kb P all)
      simpa only [P,hr,kb,true_and] using e
    rcases hit with m|z
    · have k := (mark p).mp m
      have v := guard p m
      have alt : C p = A p ∨ C p = B p ∨ D p = A p ∨ D p = B p := by omega
      rcases alt with e|e|e|e
      · rw [e]; exact root _ k
      · rw [e]; exact root _ ((edge p).mp k)
      · rw [h p,e]; exact root _ k
      · rw [h p,e]; exact root _ ((edge p).mp k)
    · rw [show C p = a by omega]; exact root _ ka
  exact ⟨C,D,p,link,fun i => by have := tot i; have := orig i; omega⟩

lemma spare {n} (A B : Equiv.Perm (Fin n)) (y b : Fin n)
    (conn : ∀ R : Fin n → Prop, (∀ i, R (A i) ↔ R (B i)) → (R (A y) ↔ R b)) :
    ∃ P : Equiv.Perm (Fin n), P y = b ∧ ∀ i, i ≠ y → P i = A i ∨ P i = B i := by
  classical
  let U i := if i = y then b.val else (A i).val
  let V i := if i = y then b.val else (B i).val
  have cap (S : Finset ℕ) :
      (∑ j : Fin n, if j.val ∈ S then (1 : ℤ) else 0) ≤
        ∑ i, if U i ∈ S ∨ V i ∈ S then (1 : ℤ) else 0 := by
    let f (j : Fin n) : ℤ := if j.val ∈ S then 1 else 0
    let g i : ℤ := if (A i).val ∈ S ∨ (B i).val ∈ S then 1 else 0
    let h i : ℤ := if U i ∈ S ∨ V i ∈ S then 1 else 0
    change ∑ j, f j ≤ ∑ i, h i
    have ag (i) : f (A i) ≤ g i := by by_cases a : (A i).val ∈ S <;> by_cases b : (B i).val ∈ S <;> simp [f,g,a,b]
    have bg (i) : f (B i) ≤ g i := by by_cases a : (A i).val ∈ S <;> by_cases b : (B i).val ∈ S <;> simp [f,g,a,b]
    have pay : (∑ i, h i) + g y = (∑ i, g i) + f b := by
      have a (i) : h i + (if i = y then g i else 0) =
          g i + (if i = y then f b else 0) := by
        by_cases e : i = y
        · subst i; simp [h,U,V,f,add_comm]
        simp [h,g,U,V,e]
      simpa only [sum_add_distrib,sum_ite_eq',mem_univ,if_true] using
        sum_congr (s₁:=univ) rfl (fun i _ => a i)
    have bound (i) : g i ≤ 1 := by unfold g; split <;> omega
    have nonneg (i) : 0 ≤ f i := by unfold f; split <;> omega
    have le := sum_le_sum (s:=univ) (fun i _ => ag i)
    rw [Equiv.sum_comp A f] at le
    by_contra! lt
    have e : ∑ j, f j = ∑ i, g i := by have := bound y; have := nonneg b; omega
    have ea := (sum_eq_sum_iff_of_le (s:=univ) (fun i _ => ag i)).mp
      ((Equiv.sum_comp A f).trans e)
    have eb := (sum_eq_sum_iff_of_le (s:=univ) (fun i _ => bg i)).mp
      ((Equiv.sum_comp B f).trans e)
    have side : f (A y) = f b := by
      exact (conn (fun r => f r = f b) (fun i => by rw [ea i (mem_univ _),eb i (mem_univ _)])).mpr rfl
    have := ea y (mem_univ _)
    omega
  obtain ⟨P,hP⟩ := rank_pair_select_slots n U V Fin.val cap
  refine ⟨P,Fin.ext (by simpa [U,V] using hP y),fun i ne => ?_⟩
  simpa [U,V,ne,Fin.val_inj] using hP i

def Up {n : ℕ} (S : Fin n → ℕ) (x : Fin n) :=
  ∃ U V : Fin n → ℕ, (∀ i, U i < n ∧ V i < n) ∧
    (∀ i, U i + V i + (if i = x then 1 else 0) = S i + 1) ∧
    ∀ f : ℕ → ℤ, (∑ i, (f (U i) + f (V i))) =
      (∑ i : Fin n, f i.val) + ∑ i : Fin n, f (min (i.val+1) (n-1))

def Down {n : ℕ} (S : Fin n → ℕ) (x : Fin n) :=
  ∃ U V : Fin n → ℕ, (∀ i, U i < n ∧ V i < n) ∧
    (∀ i, U i + V i + 1 = S i + (if i = x then 1 else 0)) ∧
    ∀ f : ℕ → ℤ, (∑ i, (f (U i) + f (V i))) =
      (∑ i : Fin n, f i.val) + ∑ i : Fin n, f (i.val-1)

lemma liftTop {n} {A B : Equiv.Perm (Fin n)} (x : Fin n) (link : Joined A B) :
    Up (fun i => (A i).val + (B i).val) x := by
  classical
  have positive := x.isLt
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨n-1,by omega⟩
  have top : b.val+1=n := by simp [b]; omega
  obtain ⟨C,D,y,h,e⟩ := guide A B x a b rfl top link
  obtain ⟨P,py,p⟩ := spare C D y b h
  let shift (r : ℕ) := min (r+1) (n-1)
  let U i := if i = y then (C i).val else if P i = C i then shift (C i).val else (C i).val
  let V i := if i = y then (D i).val else if P i = C i then (D i).val else shift (D i).val
  have test (i) (f : ℕ → ℤ) : f (U i) + f (V i) + f (P i).val =
      f (C i).val + f (D i).val + f (shift (P i).val) := by
    by_cases iy : i = y
    · subst i; simp [U,V,py,shift,b]
    rcases p i iy with u|u
    · simp [U,V,iy,u]; ring
    by_cases r : P i = C i
    · simp [U,V,iy,r]; ring
    simp only [U,V,if_neg iy,if_neg r]
    rw [u]
    ring
  refine ⟨U,V,fun i => ?_,fun i => ?_,fun f => ?_⟩
  · unfold U V shift; split_ifs <;> omega
  · have t := test i (fun r => r)
    have w := e i
    have neq : P i = b ↔ i = y := by rw [← py]; exact P.injective.eq_iff
    unfold shift at t
    dsimp only
    split_ifs at * <;> omega
  have s := sum_congr (s₁:=univ) rfl (fun i _ => test i f)
  rw [sum_add_distrib,sum_add_distrib (f:=fun i => f (C i).val + f (D i).val),sum_add_distrib
    (f:=fun i => f (C i).val),Equiv.sum_comp C (fun i => f i.val),Equiv.sum_comp D (fun i => f i.val),
    Equiv.sum_comp P (fun i => f i.val),Equiv.sum_comp P (fun i => f (shift i.val))] at s
  unfold shift at s
  omega

lemma liftBot {n} {A B : Equiv.Perm (Fin n)} (x : Fin n) (link : Joined A B) :
    Down (fun i => (A i).val + (B i).val) x := by
  have lr : Joined (A.trans Fin.revPerm) (B.trans Fin.revPerm) := by
    intro a b ha hb R t
    simpa only [Equiv.trans_apply,Fin.revPerm_apply,Fin.rev_rev] using
      (link b.rev a.rev (by simp [Fin.val_rev]; omega) (by simp [Fin.val_rev]; omega)
        (fun r => R r.rev) t).symm
  obtain ⟨U,V,bd,w,p⟩ := liftTop x lr
  let f (j : ℕ) := n-1-j
  refine ⟨fun i => f (U i),fun i => f (V i),fun i => ?_,fun i => ?_,fun g => ?_⟩
  · have := bd i; dsimp only [f]; omega
  · have a := w i
    simp only [Equiv.trans_apply,Fin.revPerm_apply,Fin.val_rev] at a
    have := bd i
    dsimp only [f]; omega
  have q := p (fun r => g (f r))
  rw [q,← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin n)) (fun i => g (f i.val)),
    ← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin n)) (fun i => g (f (min (i.val+1) (n-1))))]
  congr 1
  · exact sum_congr rfl fun i _ => by simp [f,Fin.val_rev]; congr 1; omega
  · exact sum_congr rfl fun i _ => by simp [f,Fin.val_rev]; congr 1; omega

end RankShift

namespace RankShift
open Finset

def Regular {n : ℕ} (S : Fin n → ℕ) :=
  ∃ A B : Equiv.Perm (Fin n), ∀ i, (A i).val + (B i).val = S i

def Ready {n : ℕ} (S : Fin n → ℕ) :=
  ∃ A B : Equiv.Perm (Fin n), Joined A B ∧ ∀ i, (A i).val + (B i).val = S i

structure Band {n : ℕ} (S : Fin n → ℕ) : Prop where
  flat : Regular S
  down : ∀ x : Fin n, x.val = 0 → Down S x
  up : ∀ x : Fin n, x.val+1 = n → Up S x

lemma bandOfReady {n} {S : Fin n → ℕ} (h : Ready S) : Band S := by
  obtain ⟨A,B,l,p⟩ := h
  rw [← funext p]
  exact ⟨⟨A,B,fun _ => rfl⟩,fun x _ => liftBot x l,fun x _ => liftTop x l⟩

variable {a b : ℕ} {X : Fin a → ℕ} {Y : Fin b → ℕ} {S : Fin (a+b) → ℕ}

lemma separate {P : Fin (a+b) → Prop}
    (x : ∀ i : Fin a, P (i.castAdd b)) (y : ∀ j : Fin b, P (j.natAdd a)) : ∀ k, P k := by
  intro k
  obtain ⟨i,rfl⟩ := (finSumFinEquiv (m:=a) (n:=b)).surjective k
  cases i with
  | inl i => exact x i
  | inr j => exact y j

lemma flatJoin (p : Regular X) (q : Regular Y)
    (le : ∀ i, S (Fin.castAdd b i) = X i) (ri : ∀ j, S (Fin.natAdd a j) = Y j + 2*a) :
    Regular S := by
  obtain ⟨A,B,h⟩ := p
  obtain ⟨C,D,k⟩ := q
  let e : Fin a ⊕ Fin b ≃ Fin (a+b) := finSumFinEquiv
  let pack (P : Equiv.Perm (Fin a)) (Q : Equiv.Perm (Fin b)) :=
    (e.symm.trans (Equiv.sumCongr P Q)).trans e
  refine ⟨pack A C,pack B D,?_⟩
  intro i
  obtain ⟨i,rfl⟩ := e.surjective i
  cases i with
  | inl i => simpa [pack,e,le] using h i
  | inr i =>
    have hi := k i
    simp [pack,e,ri]
    omega

lemma downJoin (p : Band X) (q : Regular Y) (pa : 0 < a)
    (le : ∀ i, S (Fin.castAdd b i) = X i) (ri : ∀ j, S (Fin.natAdd a j) = Y j + 2*a)
    (x : Fin (a+b)) (hx : x.val = 0) : Down S x := by
  let z : Fin a := ⟨0,pa⟩
  obtain ⟨A,B,bd,h,pool⟩ := p.down z rfl
  obtain ⟨C,D,k⟩ := q
  let U : Fin (a+b) → ℕ := Fin.append A (fun j => a+(C j).val)
  let V : Fin (a+b) → ℕ := Fin.append B (fun j => a-1+(D j).val)
  refine ⟨U,V,separate ?_ ?_,separate ?_ ?_,fun f => ?_⟩
  · intro i; simp only [U,V,Fin.append_left]; have := bd i; omega
  · intro j; simp only [U,V,Fin.append_right]; omega
  · intro i
    have ix : i.castAdd b = x ↔ i = z := by simp [Fin.ext_iff,hx,z]
    simpa only [U,V,Fin.append_left,le,ix] using h i
  · intro j
    have ne : j.natAdd a ≠ x := by simp [Fin.ext_iff,hx]; omega
    simp only [U,V,Fin.append_right,ri,if_neg ne]
    have := k j
    omega
  simp only [Fin.sum_univ_add,U,V,Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd,pool]
  have d (i : Fin b) : a+i.val-1 = a-1+i.val := by omega
  simp only [d]
  rw [sum_add_distrib (f:=fun j => f (a+(C j).val)),
    Equiv.sum_comp C (fun j => f (a+j.val)),Equiv.sum_comp D (fun j => f (a-1+j.val))]
  ring

lemma upJoin (p : Regular X) (q : Band Y) (pb : 0 < b)
    (le : ∀ i, S (Fin.castAdd b i) = X i) (ri : ∀ j, S (Fin.natAdd a j) = Y j + 2*a)
    (x : Fin (a+b)) (hx : x.val+1 = a+b) : Up S x := by
  let z : Fin b := ⟨b-1,by omega⟩
  obtain ⟨A,B,h⟩ := p
  obtain ⟨C,D,bd,k,pool⟩ := q.up z (by dsimp [z]; omega)
  let U : Fin (a+b) → ℕ := Fin.append (fun i => (A i).val) (fun j => a+C j)
  let V : Fin (a+b) → ℕ := Fin.append (fun i => (B i).val+1) (fun j => a+D j)
  refine ⟨U,V,separate ?_ ?_,separate ?_ ?_,fun f => ?_⟩
  · intro i; simp only [U,V,Fin.append_left]; omega
  · intro j; simp only [U,V,Fin.append_right]; have := bd j; omega
  · intro i
    have ne : i.castAdd b ≠ x := by simp only [ne_eq,Fin.ext_iff,Fin.val_castAdd]; omega
    simp only [U,V,Fin.append_left,le,if_neg ne]
    have := h i
    omega
  · intro j
    have jx : j.natAdd a = x ↔ j = z := by simp only [Fin.ext_iff,Fin.val_natAdd,z]; omega
    simp only [U,V,Fin.append_right,ri,jx]
    have := k j
    omega
  simp only [Fin.sum_univ_add,U,V,Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd]
  have l (i : Fin a) : min (i.val+1) (a+b-1) = i.val+1 := by omega
  have r (j : Fin b) : min (a+j.val+1) (a+b-1) = a+min (j.val+1) (b-1) := by omega
  simp only [l,r]
  rw [sum_add_distrib (f:=fun i => f (A i).val),Equiv.sum_comp A (fun i => f i.val),
    Equiv.sum_comp B (fun i => f (i.val+1)),pool (fun j => f (a+j))]
  ring

lemma linkJoin (p : Band X) (q : Band Y) (pa : 0 < a) (pb : 0 < b)
    (le : ∀ i, S (Fin.castAdd b i) = X i + if i.val = 0 then 1 else 0)
    (ri : ∀ j, S (Fin.natAdd a j) + (if j.val+1=b then 1 else 0) = Y j + 2*a) :
    Ready S := by
  let u : Fin a := ⟨0,pa⟩
  let v : Fin b := ⟨b-1,by omega⟩
  obtain ⟨A,B,_,h,lpool⟩ := p.down u rfl
  obtain ⟨C,D,_,k,rpool⟩ := q.up v (by dsimp [v]; omega)
  let U : Fin (a+b) → ℕ := Fin.append A (fun j => a-1+C j)
  let V : Fin (a+b) → ℕ := Fin.append B (fun j => a-1+D j)
  have pool (f : ℕ → ℤ) : (∑ i, (f (U i) + f (V i))) = Stock (a+b) f := by
    simp only [Stock,Fin.sum_univ_add,U,V,Fin.append_left,Fin.append_right,Fin.val_castAdd,
      Fin.val_natAdd,lpool]
    have ll (i : Fin a) : min i.val (a+b-2) = i.val := by omega
    have rl (j : Fin b) : a+j.val-1 = a-1+j.val := by omega
    have rr (j : Fin b) : min (a+j.val) (a+b-2) = a-1+min (j.val+1) (b-1) := by omega
    simp only [ll,rl,rr]
    rw [rpool (fun z => f (a-1+z))]
    ring
  have lift (m : ℕ) (m2 : 2 ≤ m) (U V : Fin m → ℕ)
      (hp : ∀ f : ℕ → ℤ, (∑ i, (f (U i) + f (V i))) = Stock m f) :
      ∃ E F : Equiv.Perm (Fin m), Joined E F ∧ ∀ i, (E i).val + (F i).val = U i+V i+1 := by
    obtain _|m := m
    · omega
    exact rank_pair_from_shifted m (by omega) U V hp
  obtain ⟨E,F,jn,s⟩ := lift (a+b) (by omega) U V pool
  refine ⟨E,F,jn,separate ?_ ?_⟩
  · intro i
    have t : i = u ↔ i.val = 0 := by simp [Fin.ext_iff,u]
    rw [s,le]
    simpa only [U,V,Fin.append_left,t] using h i
  · intro j
    have t : j = v ↔ j.val+1=b := by simp only [Fin.ext_iff,v]; omega
    have w := k j
    simp only [t] at w
    rw [s]
    simp only [U,V,Fin.append_right]
    have := ri j
    omega

end RankShift

namespace RankShift

def Raised {n : ℕ} (X S : Fin n → ℕ) :=
  ∀ i, X i + (if i.val = 0 then 1 else 0) = S i + (if i.val+1=n then 1 else 0)

def Move (n : ℕ) :=
  ∀ (A B : Equiv.Perm (Fin n)) (S : Fin n → ℕ), Joined A B → StrictMono S →
    Raised (fun i => (A i).val + (B i).val) S → Ready S

def Path {n} (S : Fin n → ℕ) (H : ℕ → ℕ) :=
  StrictMono S ∧ H 0 = 0 ∧ H n = 0 ∧ ∀ i, S i + H i.val = 2*i.val + H (i.val+1)

def Contact (n : ℕ) (H : ℕ → ℕ) :=
  ∃ k, 0 < k ∧ k < n ∧ H k = 0

structure Output {n} (S : Fin n → ℕ) (H : ℕ → ℕ) : Prop where
  band : Band S
  joined : ¬Contact n H → Ready S
  link : Contact n H → ∀ T : Fin n → ℕ, Raised S T → Ready T

lemma split {a b : ℕ} (pa : 0 < a) (pb : 0 < b)
    {S : Fin (a+b) → ℕ} {H : ℕ → ℕ} (v : Path S H) (cut : H a = 0)
    (ih : ∀ m, m < a+b → ∀ Z : Fin m → ℕ, ∀ W, Path Z W → Output Z W) : Output S H := by
  obtain ⟨mono,lo,hi,h⟩ := v
  let X (i : Fin a) := S (i.castAdd b)
  let Y (j : Fin b) := S (j.natAdd a) - 2*a
  have le (i) : S (Fin.castAdd b i) = X i := rfl
  have ri (j : Fin b) : S (j.natAdd a) = Y j + 2*a := by
    let i : Fin (a+b) := ⟨a,by omega⟩
    have t := h i
    have u := mono.monotone (show i ≤ j.natAdd a by simp [Fin.le_def,i])
    unfold Y
    simp only [i,cut] at t u
    omega
  have l : Path X H := by
    refine ⟨fun i j lt => mono (show i.castAdd b < j.castAdd b from lt),lo,cut,fun i => h _⟩
  have r : Path Y (fun k => H (a+k)) := by
    refine ⟨?_,by simpa using cut,hi,?_⟩
    · intro i j lt
      have u := mono (show i.natAdd a < j.natAdd a by simp only [Fin.lt_def,Fin.val_natAdd]; omega)
      rw [ri,ri] at u
      omega
    intro j
    have t := h (j.natAdd a)
    simp only [ri,Fin.val_natAdd,← Nat.add_assoc] at t ⊢
    omega
  have u := (ih a (by omega) X H l).band
  have w := (ih b (by omega) Y _ r).band
  refine ⟨⟨flatJoin u.flat w.flat le ri,downJoin u w.flat pa le ri,
    upJoin u.flat w pb le ri⟩,fun h => (h ⟨a,pa,by omega,cut⟩).elim,?_⟩
  intro _ T t
  apply linkJoin u w pa pb
  · intro i
    have d := t (i.castAdd b)
    simp only [Fin.val_castAdd,le] at d
    split_ifs at d ⊢ <;> omega
  · intro j
    have d := t (j.natAdd a)
    simp only [Fin.val_natAdd,ri] at d
    split_ifs at d ⊢ <;> omega

lemma reduced {n} (size : 2 ≤ n) {S : Fin n → ℕ} {H : ℕ → ℕ}
    (h : Path S H) (pos : ¬Contact n H) :
    ∃ X : Fin n → ℕ, Raised X S ∧ Path X (fun k => H k - 1) := by
  obtain ⟨mono,lo,hi,t⟩ := h
  have ht (k) (a : 0 < k) (b : k < n) : 1 ≤ H k := by
    by_contra! bad
    exact pos ⟨k,a,b,by omega⟩
  let X (i : Fin n) := S i + (if i.val+1=n then 1 else 0) - (if i.val=0 then 1 else 0)
  have eq : Raised X S := by
    intro i
    unfold X
    by_cases z : i.val=0
    · have e := t i
      simp only [z,lo,Nat.zero_add] at e
      have := ht 1 (by omega) (by omega)
      split_ifs <;> omega
    simp [z]
  refine ⟨X,eq,?_,by simp [lo],by simp [hi],?_⟩
  · intro i j lt
    have u := eq i
    have w := eq j
    have := mono lt
    split_ifs at * <;> omega
  intro i
  have u := eq i
  have w := t i
  have g : H i.val = 0 ↔ i.val = 0 := by
    by_cases z : i.val=0
    · simp [z,lo]
    have := ht i.val (by omega) i.isLt
    omega
  have p : H (i.val+1) = 0 ↔ i.val+1 = n := by
    by_cases z : i.val+1=n
    · simp [z,hi]
    have := ht (i.val+1) (by omega) (by omega)
    omega
  dsimp only
  split_ifs at * <;> omega

private lemma build {n} (S : Fin n → ℕ) (H : ℕ → ℕ)
    (ok : Path S H) (steps : ∀ m, 2 ≤ m → m ≤ n → Move m) : Output S H := by
  by_cases atCut : Contact n H
  · obtain ⟨a,pa,ha,t⟩ := atCut
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ha.le
    apply split pa (show 0 < b by omega) ok t
    intro m hm Z W v
    exact build Z W v (fun u hu ub => steps u hu (by omega))
  suffices good : Ready S from
    ⟨bandOfReady good,fun _ => good,fun c => (atCut c).elim⟩
  by_cases sm : n ≤ 1
  · refine ⟨Equiv.refl _,Equiv.refl _,?_,fun i => ?_⟩
    · intro a b _ _ R _
      rw [show a=b by omega]
    have e := ok.2.2.2 i
    have t := ok.2.1
    have u := ok.2.2.1
    have ni : i.val = 0 := by omega
    have nn : i.val+1=n := by omega
    rw [nn,ni,t,u] at e
    simp only [Equiv.refl_apply]
    omega
  have hp : 0 < H 1 := Nat.pos_of_ne_zero fun z => atCut ⟨1,by omega,by omega,z⟩
  obtain ⟨X,orig,v⟩ := reduced (by omega) ok atCut
  have r := build X (fun k => H k - 1) v steps
  by_cases c : Contact n (fun k => H k - 1)
  · exact r.link c S orig
  obtain ⟨A,B,h,e⟩ := r.joined c
  exact steps n (by omega) le_rfl A B S h ok.1 (by rw [funext e]; exact orig)
termination_by (n,H 1)
decreasing_by all_goals omega

end RankShift
open RankShift

theorem rank_pair_linked_induction (n : ℕ) (S : Fin n → ℕ) (H : ℕ → ℕ)
    (ok : Path S H) (steps : ∀ m, 2 ≤ m → m ≤ n → Move m) :
    Regular S ∧ ((∀ k, 0 < k → k < n → 0 < H k) → Ready S) := by
  have out := RankShift.build S H ok steps
  refine ⟨out.band.flat,fun pos => out.joined ?_⟩
  rintro ⟨k,h,l,t⟩
  exact (pos k h l).ne' t
