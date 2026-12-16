import AFTD.Prelude

/-!
# jacobi_fisher_angular_kernel

Topic: combinatorics   Node: 23ceaf46a778

Provenance: helper lemma. OP-3727. Auxiliary calculation for the all-orders ultraspherical case suggested by arXiv:2612.17520, Section 4. Evaluate the initial value by two finite binomial convolutions for a balanced series. Taking a forward difference reduces the degree by one and retains the balance condition on the new initial value.

For n natural and real D,a>0, E,F>a, b≥D+n, c≤D and D+E+F=1−n+a+b+c, the terminating sum S with upper parameters −n,a,b,c−i and lower parameters D,E,F at argument one is strictly positive, nondecreasing, and for n positive strictly increasing as a function of the natural index i.
-/

open Finset
namespace JFAng
noncomputable section
set_option maxHeartbeats 1200000

def r (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => r a i * (a+i)

@[simp] lemma rz (a : ℝ) : r a 0 = 1 := rfl
lemma rl (a : ℝ) (i : ℕ) : r a (i+1) = r a i * (a+i) := rfl
lemma rf (a : ℝ) (i : ℕ) : r a (i+1) = a*r (a+1) i := by
  induction i with
  | zero => simp [rl]
  | succ i e =>
    rw [rl, e,rl (a+1)]
    push_cast
    ring
lemma ra (a : ℝ) (i j : ℕ) : r a (i+j) = r a i*r (a+i) j := by
  induction j with
  | zero => simp
  | succ j e =>
    rw [← Nat.add_assoc,rl,e,rl (a+i)]
    push_cast
    ring
lemma rev (a b : ℝ) (n : ℕ) (h : b = 1-n-a) : r a n = (-1:ℝ)^n*r b n := by
  subst b
  induction n with
  | zero => simp
  | succ n e =>
    rw [rl,e,rf (1- _ -a),pow_succ]
    push_cast
    rw [show 1-((n:ℝ)+1)-a+1=1-n-a by ring]
    ring
lemma rp {a : ℝ} (h : 0<a) (n : ℕ) : 0 < r a n := by
  induction n with
  | zero => simp
  | succ n e => rw [rl]; positivity
lemma rn {a : ℝ} (h : 0≤a) (n : ℕ) : 0 ≤ r a n := by
  induction n with
  | zero => simp
  | succ n e => rw [rl]; positivity

def B (n : ℕ) (f : ℕ → ℕ → ℝ) :=
  ∑ i ∈ range (n+1), (n.choose i : ℝ)*f i (n-i)

@[simp] lemma bz (f : ℕ → ℕ → ℝ) : B 0 f = f 0 0 := by simp [B]
lemma bc (n : ℕ) {f g : ℕ → ℕ → ℝ} (e : ∀ i j, i+j=n → f i j = g i j) :
    B n f = B n g := by
  apply sum_congr rfl
  intro i hi
  rw [e _ _ (by have := mem_range.mp hi; omega)]
lemma ba (n : ℕ) (f g : ℕ → ℕ → ℝ) :
    B n (fun i j => f i j + g i j) = B n f + B n g := by
  simp [B,mul_add,sum_add_distrib]
lemma bm (n : ℕ) (c : ℝ) (f : ℕ → ℕ → ℝ) :
    c * B n f = B n (fun i j => c*f i j) := by
  simp only [B,mul_sum]
  apply sum_congr rfl
  intros
  ring
lemma bs (n : ℕ) (f : ℕ → ℕ → ℝ) :
    B (n+1) f = B n (fun i j => f i (j+1)) + B n (fun i j => f (i+1) j) := by
  unfold B
  rw [sum_choose_succ_mul]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [show n+1-i=n-i+1 by have := mem_range.mp hi; omega]
lemma swap (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    B n (fun j l => B j (fun i m => f i m l)) =
      B n (fun i j => B j (fun m l => f i m l)) := by
  induction n generalizing f with
  | zero => simp
  | succ n e =>
    rw [bs,bs n (fun i j => B j (fun m l => f i m l))]
    simp only [bs,ba]
    rw [e (fun i m l => f i m (l+1)),e (fun i m l => f i (m+1) l),
      e (fun i m l => f (i+1) m l)]
    ring
lemma vand (a b : ℝ) (n : ℕ) :
    B n (fun i j => r a i*r b j) = r (a+b) n := by
  induction n with
  | zero => simp
  | succ n e =>
    rw [bs,← ba,rl (a+b),← e,mul_comm _ (a+b+_),bm]
    apply bc
    rintro i j rfl
    rw [rl b,rl a]
    push_cast
    ring
lemma ratio (a D : ℝ) (h : 0 < D) (n : ℕ) :
    B n (fun i _ => (-1:ℝ)^i*r a i/r D i) = r (D-a) n/r D n := by
  induction n generalizing a D with
  | zero => simp
  | succ n e =>
    rw [bs,e a D h]
    have p : 0 < D+1 := by linarith
    have t := e (a+1) (D+1) p
    rw [show D+1-(a+1)=D-a by ring] at t
    have s : B n (fun i _ => (-1:ℝ)^(i+1)*r a (i+1)/r D (i+1)) =
        -(a/D)*(r (D-a) n/r (D+1) n) := by
      rw [← t,bm]
      apply bc
      intro i _ _
      rw [pow_succ,rf,rf D]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    rw [s,rl (D-a),rl D]
    have t' : r (D+1) n = r D n*(D+n)/D := by
      rw [← rl,rf]
      field_simp
    rw [t']
    have := rp h n
    field_simp
    ring
lemma conv (a b D : ℝ) (h : 0 < D) (n : ℕ) :
    B n (fun j l => r a j*r b j/r D j*r (D-a-b) l) =
      r (D-a) n*r (D-b) n/r D n := by
  let f := fun i m l => (-1:ℝ)^i*r (D-a) i/r D i*r b (i+m)*r (D-a-b) l
  calc
    _ = B n (fun j l => B j (fun i m => f i m l)) := by
        apply bc
        intro j l _
        have t := ratio (D-a) D h j
        rw [show D-(D-a)=a by ring] at t
        rw [show r a j*r b j/r D j*r (D-a-b) l =
            r b j*r (D-a-b) l*(r a j/r D j) by ring,← t,bm]
        apply bc
        rintro i m rfl
        unfold f
        ring
    _ = _ := by
        rw [swap,show r (D-a) n*r (D-b) n/r D n =
            r (D-a) n*(r (D-b) n/r D n) by ring,← ratio b D h n,bm]
        apply bc
        rintro i j rfl
        have v := vand (b+i) (D-a-b) j
        rw [show b+i+(D-a-b)=D-a+i by ring] at v
        rw [ra (D-a),show r (D-a) i*r (D-a+i) j*((-1:ℝ)^i*r b i/r D i) =
          (r (D-a) i*((-1:ℝ)^i*r b i/r D i))*r (D-a+i) j by ring,← v,bm]
        apply bc
        intro m l _
        unfold f
        rw [ra b]
        ring

def S (n : ℕ) (a b c D E F : ℝ) :=
  B n (fun j _ => (-1:ℝ)^j*r a j*r b j*r c j/(r D j*r E j*r F j))

lemma balance (n : ℕ) (a b c D E F : ℝ) (hd : 0<D) (he : 0<E) (hf : 0<F)
    (h : D+E+F=1-n+a+b+c) :
    (r E n*r F n)*S n a b c D E F = B n (fun i j =>
      (-1:ℝ)^i*r a i*r (D-b) i*r (D-c) i/r D i*r (E-a) j*r (F-a) j) := by
  let f := fun (i m l : ℕ) => (-1:ℝ)^(i+m)*r a (i+m)*r (E+↑(i+m)) l*r (F+↑(i+m)) l*
    (r (D-b) i*r (D-c) i/r D i*r (b+c-D) m)
  unfold S
  rw [bm]
  refine Eq.trans (b := B n (fun j l => B j (fun i m => f i m l))) ?_ ?_
  · apply bc
    rintro j l rfl
    have cv := conv (D-b) (D-c) D hd j
    rw [show D-(D-b)-(D-c)=b+c-D by ring,show D-(D-b)=b by ring,
      show D-(D-c)=c by ring] at cv
    rw [ra E,ra F,show r E j*r (E+j) l*(r F j*r (F+j) l)*
      ((-1:ℝ)^j*r a j*r b j*r c j/(r D j*r E j*r F j)) =
      (-1:ℝ)^j*r a j*r (E+j) l*r (F+j) l*(r b j*r c j/r D j) by
        have eE := rp he j
        have eF := rp hf j
        field_simp,← cv,bm]
    apply bc
    rintro i m rfl
    rfl
  rw [swap]
  apply bc
  rintro i j rfl
  have he' : 0<E+i := by positivity
  have cv := conv (a+i) (b+c-D) (E+i) he' j
  push_cast at h
  rw [show E+i-(a+i)-(b+c-D)=1-(↑i+↑j)-F by linarith,
    show E+i-(a+i)=E-a by ring] at cv
  let C := (-1:ℝ)^(i+j)*r a i*r (D-b) i*r (D-c) i/r D i*r (E+i) j
  refine Eq.trans (b := C*B j (fun m l =>
    r (a+i) m*r (b+c-D) m/r (E+i) m*r (1-(↑i+↑j)-F) l)) ?_ ?_
  · rw [bm]
    apply bc
    intro m l t
    have er : (j:ℝ)=m+(l:ℝ) := by exact_mod_cast t.symm
    have vr := rev (F+↑(i+m)) (1-(↑i+↑j)-F) l (by push_cast; linarith)
    unfold f C
    rw [vr,ra a,← t,ra (E+i)]
    have pp : (-1:ℝ)^(i+(m+l)) = (-1:ℝ)^(i+m)*(-1:ℝ)^l := by rw [← pow_add,Nat.add_assoc]
    rw [pp]
    push_cast
    rw [add_assoc E (↑i) (↑m)]
    have den := rp he' m
    field_simp

  rw [cv,rev (F-a) (E+i-(b+c-D)) j (by linarith)]
  unfold C
  rw [pow_add]
  have den := rp he' j
  field_simp


lemma inc (n : ℕ) (f : ℕ → ℕ → ℝ) :
    B (n+1) (fun i j => (i:ℝ)*f i j) = (n+1:ℝ)*B n (fun i j => f (i+1) j) := by
  rw [bm]
  unfold B
  rw [sum_range_succ']
  simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero]
  apply sum_congr rfl
  intro i _
  have e : (((n+1).choose (i+1)):ℝ)*(↑(i+1:ℕ):ℝ) = (n+1:ℝ)*n.choose i := by
    exact_mod_cast Nat.add_one_mul_choose_eq n i |>.symm
  rw [Nat.add_sub_add_right,← mul_assoc, e]
  ring
lemma step (n : ℕ) (a b c D E F : ℝ) :
    S (n+1) a b (c-1) D E F - S (n+1) a b c D E F =
      (n+1:ℝ) * (a*b/(D*E*F)* S n (a+1) (b+1) c (D+1) (E+1) (F+1)) := by
  unfold S
  rw [bm n]
  have hinc := inc n (fun i _ => a*b/(D*E*F)*((-1:ℝ)^(i-1)*r (a+1) (i-1)*
      r (b+1) (i-1)*r c (i-1)/(r (D+1) (i-1)*r (E+1) (i-1)*r (F+1) (i-1)))) 
  simp only [Nat.add_sub_cancel] at hinc
  rw [← hinc]
  simp only [B,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases i with
  | zero => simp
  | succ i =>
    rw [rf (c-1),sub_add_cancel,rl c i,rf a,rf b,rf D,rf E,rf F,pow_succ]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,div_eq_mul_inv,mul_inv_rev]
    ring
end
end JFAng
set_option maxHeartbeats 2200000
set_option maxRecDepth 3200

open Finset JFAng in
theorem jacobi_fisher_angular_kernel (n : ℕ) (a b c D E F : ℝ)
    (hd : 0<D) (ha : 0<a) (he : a<E) (hf : a<F) (hb : D+n≤b)
    (hc : c≤D) (h : D+E+F=1-n+a+b+c) :
    (∀ i : ℕ, 0 < S n a b (c-i) D E F) ∧ Monotone (fun i : ℕ => S n a b (c-i) D E F) ∧
    (0<n → StrictMono (fun i : ℕ => S n a b (c-i) D E F)) := by
  induction n generalizing a b D E F with
  | zero => simp [S,monotone_const]
  | succ n e =>
    push_cast at h hb
    have hd' : 0<D+1 := by linarith
    have ha' : 0<a+1 := by linarith
    have he' := ha.trans he
    have hf' := ha.trans hf
    have hb' : 0<b := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    have m : StrictMono (fun i : ℕ => S (n+1) a b (c-i) D E F) := by
      apply strictMono_nat_of_lt_succ
      intro i
      apply sub_pos.mp
      push_cast
      rw [← sub_sub,step]
      have p := (e (a+1) (b+1) (D+1) (E+1) (F+1) hd' ha' (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)).1 i
      positivity
    refine ⟨fun i => lt_of_lt_of_le ?_ (m.monotone (Nat.zero_le i)),m.monotone,fun _ => m⟩
    simp only [Nat.cast_zero,sub_zero]
    apply pos_of_mul_pos_right _ (mul_pos (rp he' (n+1)) (rp hf' (n+1))).le
    rw [balance _ _ _ _ _ _ _ hd he' hf' (by push_cast; exact h)]
    refine sum_pos' ?_ ?_
    swap
    · refine ⟨0,mem_range.mpr (by omega),?_⟩
      simp only [Nat.choose_zero_right,Nat.cast_one,pow_zero,rz,one_mul,div_one,Nat.sub_zero]
      exact mul_pos (rp (sub_pos.mpr he) _) (rp (sub_pos.mpr hf) _)
    intro i hi
    have li : (i:ℝ) ≤ (n:ℝ)+1 := by
      exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    have nn : 0 ≤ 1-(i:ℝ)-(D-b) := by linarith
    have p : 0 ≤ (-1:ℝ)^i * r (D-b) i := by
      rw [← rev (1-i-(D-b)) (D-b) i (by ring)]
      exact rn nn _
    have q := rn (sub_nonneg.mpr hc) i
    have u := rn (sub_nonneg.mpr he.le) (n+1-i)
    have v := rn (sub_nonneg.mpr hf.le) (n+1-i)
    have w := rp ha i
    have z := rp hd i
    dsimp only
    rw [mul_right_comm ((-1:ℝ)^i) (r a i)]
    positivity
