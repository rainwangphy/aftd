import AFTD.Prelude
import AFTD.Kb.Tcs.Delta

/-!
# binary_periodic_product_corner

Topic: elementary_number_theory   Node: 508ad1523030

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Binary operator on normalized words under iterated parity decomposition. Experiments 69933, 69934, 69936, 69942.

Let R be any ring of characteristic two. Take a list of at most N=2^(r+1) rules, each assigning an element of R to the two residues of the row and column indices modulo three and the truth value of row index strictly less than column index. Use each rule to form a square matrix with indices starting at zero. The top-right entries of the ordered products at sizes 4N and N agree.
-/

namespace BinaryCorner
open Finset Function
noncomputable section
variable {R : Type} [Ring R]
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def delta (f : ℕ → R) (i : ℕ) := f (i+3)-f i
def level (d : ℕ) (f : ℕ → R) := ∀ i : ℕ, 0 < i → (delta^[d] f) i=0

lemma more {d : ℕ} {f : ℕ → R} (h : level d f) (e : ℕ) (hd : d ≤ e) : level e f := by
  induction e,hd using Nat.le_induction with
  | base => exact h
  | succ e he ih =>
    intro i hi
    rw [iterate_succ_apply',delta,ih _ (by omega),ih _ hi,sub_self]

lemma add {d : ℕ} {f g : ℕ → R} (h : level d f) (j : level d g) :
    level d (fun i=>f i+g i) := by
  induction d generalizing f g with
  | zero => intro i hi; exact (show f i+g i=0 by rw [show f i=0 from h _ hi,show g i=0 from j _ hi,add_zero])
  | succ d ih =>
    have u : delta (fun i=>f i+g i)=(fun i=>delta f i+delta g i) := by
      funext i; unfold delta;rw [sub_add_sub_comm]
    simp only [level,iterate_succ_apply] at h j ⊢
    rw [u]
    exact ih h j

lemma weighted {d : ℕ} {f : ℕ → R} (h : level d f) (k : ℕ) (g : ℕ → R)
    (hg : ∀ i,g (i+3)=g i) : level d (fun i=>f (i+k)*g i) := by
  induction d generalizing f with
  | zero =>
    intro i hi
    change f (i+k)*g i=0
    rw [show f (i+k)=0 from h _ (by omega),zero_mul]
  | succ d ih =>
    have u : delta (fun i=>f (i+k)*g i)=(fun i=>delta f (i+k)*g i) := by
      funext i
      simp only [delta,hg,sub_mul,show i+3+k=i+k+3 by omega]
    simp only [level,iterate_succ_apply] at h ⊢
    rw [u]
    exact ih h

variable [CharP R 2]
lemma twice (x : R) : x+x=0 := by
  rw [←two_mul,show (2:R)=0 by simpa using CharP.cast_eq_zero R 2,zero_mul]

lemma power (r : ℕ) (f : ℕ → R) (i : ℕ) :
    (delta^[2^r] f) i=f (i+3*2^r)-f i := by
  induction r generalizing f i with
  | zero => rw [pow_zero,mul_one,iterate_one];rfl
  | succ r ih =>
    rw [pow_succ,mul_two,iterate_add_apply,ih,ih,ih]
    have a:=twice (f (i+3*2^r))
    have b:=twice (f i)
    rw [show i+3*2^r+3*2^r=i+3*(2^r+2^r) by omega]
    have e (u : R) : -u=u:=neg_eq_iff_add_eq_zero.mpr (twice _)
    rw [sub_eq_add_neg,sub_eq_add_neg,sub_eq_add_neg,sub_eq_add_neg,e,e,e]
    rw [add_assoc,←add_assoc (f (i+3*2^r)),a,zero_add]

lemma sumPow (r : ℕ) (f : ℕ → R) (i : ℕ) :
    ∑ j ∈ range (2^r), f (i+3*j)=(delta^[2^r-1] f) i := by
  induction r generalizing i with
  | zero => simp
  | succ r ih =>
    have p : 0 < 2^r:=by positivity
    rw [pow_succ,mul_two,sum_range_add,ih,show 2^r+2^r-1=2^r+(2^r-1) by omega,iterate_add_apply,power]
    simp_rw [show ∀ j : ℕ, i+3*(2^r+j)=i+3*2^r+3*j by intro j;omega]
    rw [ih]
    have e:=twice ((delta^[2^r-1] f) i)
    rw [sub_eq_add_neg,show -((delta^[2^r-1] f) i)=(delta^[2^r-1] f) i from neg_eq_iff_add_eq_zero.mpr e,add_comm]

lemma fullSum (r : ℕ) {f : ℕ → R} (h : level (2^r-1) f) (i : ℕ) (hi : 0 < i) :
    ∑ j ∈ range (3*2^r), f (i+j)=0 := by
  have split (n : ℕ) : ∑ j ∈ range (3*n),f (i+j)=
      ∑ j ∈ range n,(f (i+3*j)+f (i+1+3*j)+f (i+2+3*j)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
      simp only [sum_range_succ,sum_range_zero,zero_add,add_zero,
        show i+(3*n+1)=i+1+3*n by omega,show i+(3*n+2)=i+2+3*n by omega]
  rw [split,sum_add_distrib,sum_add_distrib,sumPow,sumPow,sumPow,h i hi,h (i+1) (by omega),
    h (i+2) (by omega),zero_add,zero_add]

end
end BinaryCorner

namespace BinaryCorner
open Finset Function
noncomputable section
variable {R : Type} [Ring R]
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

abbrev Rule (R : Type) := Fin 3 → Fin 3 → Bool → R
def pos (i : ℕ) : Fin 3:=⟨i%3,Nat.mod_lt _ (by decide)⟩
lemma after (i : ℕ) : pos (i+3)=pos i := by
  ext; simp [pos]
def build (n : ℕ) (g : Rule R) := Matrix.of fun i j : Fin n=>
  g (pos i.val) (pos j.val) (decide (i.val < j.val))
def w (g : Rule R) (i j : ℕ) := g (pos i) (pos j) true-g (pos i) (pos j) false
def step (n : ℕ) (f : ℕ → R) (g : Rule R) (j : ℕ) :=
  (∑ i ∈ range n, f i*g (pos i) (pos j) false)+
  ∑ i ∈ range j, f i*w g i j
def start (i : ℕ) : R := if i=0 then 1 else 0
def rows (n : ℕ) (l : List (Rule R)) := l.foldl (step n) start

lemma stepEq (n : ℕ) (g : Rule R) (f : ℕ → R) (j : ℕ) (hj : j < n) :
    step n f g j=∑ i ∈ range n,f i*g (pos i) (pos j) (decide (i < j)) := by
  have h : (range n).filter (fun i=>i < j)=range j := by
    ext i;simp only [mem_filter,mem_range];omega
  unfold step
  rw [←h,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases e : i < j
  · simp only [e,decide_true,if_true,w,mul_sub];abel
  · simp [e]

lemma rowsEq (n : ℕ) (hn : 0 < n) (l : List (Rule R)) (j : Fin n) :
    rows n l j.val = (l.map (build n)).prod (⟨0,hn⟩ : Fin n) j := by
  induction l using List.reverseRecOn generalizing j with
  | nil =>
    change start j.val = (1 : Matrix (Fin n) (Fin n) R) ⟨0,hn⟩ j
    simp [start,Matrix.one_apply,Fin.ext_iff,eq_comm]
  | append_singleton l g ih =>
    rw [List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,Matrix.mul_apply]
    change ((l++[g]).foldl (step n) start) j.val=_
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,stepEq _ _ _ _ j.isLt,
      ←Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    rw [←ih]
    rfl

lemma stepD (n : ℕ) (f : ℕ → R) (g : Rule R) :
    delta (step n f g)=fun j=>
    f (j+0)*w g (j+0) j+f (j+1)*w g (j+1) j+f (j+2)*w g (j+2) j := by
  funext j
  simp only [delta,step,w,after,sum_range_add]
  simp only [sum_range_succ,sum_range_zero,zero_add,add_zero]
  abel

lemma raised {d n : ℕ} {f : ℕ → R} (h : level d f) (g : Rule R) :
    level (d+1) (step n f g) := by
  have a (k : ℕ) := weighted h k (fun j => w g (j+k) j) (by
    intro i;simp only [w,show i+3+k=i+k+3 by omega,after])
  simp only [level,iterate_succ_apply,stepD]
  exact add (add (a 0) (a 1)) (a 2)

lemma levRows (n : ℕ) (l : List (Rule R)) : level l.length (rows n l) := by
  induction l using List.reverseRecOn with
  | nil =>
    intro i hi
    change start i=0
    simp [start,hi.ne']
  | append_singleton l g ih =>
    rw [List.length_append,List.length_singleton]
    unfold rows
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact raised ih g

variable [CharP R 2]

lemma sameStep (r : ℕ) {f : ℕ → R} (h : level (2^r-1) f) (g : Rule R) :
    step (4*2^r) f g=step (2^r) f g := by
  funext j
  have e:=weighted h 0 (fun i=>g (pos i) (pos j) false) (by intro i;rw [after])
  have t:=fullSum r e (2^r) (by positivity)
  simp only [Nat.add_zero] at t
  unfold step
  rw [show 4*2^r=2^r+3*2^r by omega,sum_range_add,t,add_zero]

lemma sameRows (r : ℕ) (l : List (Rule R)) (h : l.length ≤ 2^r) :
    rows (4*2^r) l=rows (2^r) l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l g ih =>
    rw [List.length_append,List.length_singleton] at h
    have e:=ih (by omega)
    unfold rows at e ⊢
    rw [List.foldl_append,List.foldl_append,List.foldl_cons,List.foldl_cons,
      List.foldl_nil,List.foldl_nil,e]
    exact sameStep r (more (levRows _ _) _ (by omega)) g

lemma entry (r : ℕ) (l : List (Rule R)) (h : l.length ≤ 2^(r+1)) :
    rows (4*2^(r+1)) l (4*2^(r+1)-1) = rows (2^(r+1)) l (2^(r+1)-1) := by
  let n:=2^(r+1)
  have hn : 1 < n:=one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega)
  have a:=more (levRows n l) n h (n-1) (by omega)
  rw [power (r+1)] at a
  rw [sameRows _ _ h,show 4*2^(r+1)-1=2^(r+1)-1+3*2^(r+1) by omega]
  exact sub_eq_zero.mp a

end
end BinaryCorner

theorem binary_periodic_product_corner {R : Type} [Ring R] [CharP R 2]
    (r : ℕ) (w : List (Fin 3 → Fin 3 → Bool → R)) (hw : w.length ≤ 2^(r+1)) :
    let M := fun (n : ℕ) (g : Fin 3 → Fin 3 → Bool → R) =>
      Matrix.of fun i j : Fin n =>
        g ⟨i.val%3,Nat.mod_lt _ (by decide)⟩ ⟨j.val%3,Nat.mod_lt _ (by decide)⟩
          (decide (i.val < j.val))
    let entry := fun (n : ℕ) (h : 0 < n) =>
      (w.map (M n)).prod ⟨0,h⟩ ⟨n-1,by omega⟩
    entry (4*2^(r+1)) (by positivity) = entry (2^(r+1)) (by positivity) := by
  intro M e
  have eq (n : ℕ) (hn : 0 < n) : e n hn=BinaryCorner.rows n w (n-1) :=
    (BinaryCorner.rowsEq n hn w ⟨n-1,by omega⟩).symm
  rw [eq,eq]
  exact BinaryCorner.entry r w hw
