import AFTD.Prelude

/-!
# coloring_profile_projection_negative_gap

Topic: information   Node: 5edc4c26c19b

Provenance: helper lemma. OP-4256, IN-3473, experiments 93448 and 93450 toward coloring_profile_nested_shared_optimum. Counterexamples to extending the ordered nominal comparison to negative budgets in the signed relaxation, not to the original question on coloring channels in arXiv:2612.27023. See state/campaigns/color3473/Negative.md.

The lower bound by ordered grid costs need not extend to a negative budget. At z=1/4, three equal offsets have all proper tests nonnegative, yet the three pair supports give a value below the full ordered minimum. At z=1/6 and offsets (13/24,13/24,13/24,1/6) the supports 12,23,24,134 do the same with every proper ordered test strictly positive. This is a signed relaxation with real offsets, outside the nonnegative Safe comparison.
-/

namespace ColoringBelow
noncomputable section

def z : ℝ := 1/6
def b : ℝ := 13/24
def c : ℝ := 1/6
def lift (d : ℝ) (n : ℕ) (V : ℝ) := (d+n*z)*(V+n*z)-n*z
def low (L H : ℝ) (n : ℕ) (V : ℝ) :=
  (n = 0 → 0 < V) ∧ (1 ≤ n → L + (H-L-z)*((n:ℝ)-1) ≤ V + z)

lemma extend {L H d V : ℝ} {n k : ℕ} (p : low L H k V) (le : n ≤ k)
    (pos : 0 < d) (mz : z < L) (s : L+z ≤ H) :
    low ((d+z)*L) ((d+2*z)*H) n (lift d n V) := by
  have a : 0 < z := by norm_num [z]
  have h : 0 < V := by
    rcases Nat.eq_zero_or_pos k with e|e
    · exact p.1 e
    have g : (1:ℝ) ≤ k := by exact_mod_cast e
    linarith only [mz,p.2 e,mul_nonneg (show 0 ≤ H-L-z by linarith) (sub_nonneg.mpr g)]
  constructor
  · intro e; subst n; simpa [lift] using mul_pos pos h
  intro m
  have t : L + (H-L-z)*((n:ℝ)-1) ≤ V + z := by
    apply le_trans _ (p.2 (m.trans le))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (show (n:ℝ)-1 ≤ k-1 from sub_le_sub (Nat.cast_le.mpr le) le_rfl) (by linarith))
  have r : 0 ≤ ((n:ℝ)-1)*((n:ℝ)-2) := by
    by_cases e : n = 1
    · simp [e]
    have g : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    exact mul_nonneg (by linarith) (by linarith)
  have ge := mul_le_mul_of_nonneg_left t (show 0 ≤ d+(n:ℝ)*z by positivity)
  have re := mul_nonneg (mul_nonneg a.le (show 0 ≤ H-L by linarith)) r
  unfold lift
  linarith only [ge,re]

lemma start {d : ℝ} (p : 0 < d) (k : ℕ) : low (d+z) (d+2*z) k d := by
  constructor
  · exact fun _ => p
  intro m
  have l : (1:ℝ) ≤ k := by exact_mod_cast m
  unfold z
  linarith only [l]

def positive (L H : ℝ) (n : ℕ) (V : ℝ) := low L H n V ∧ z < L ∧ L+z ≤ H

lemma positive.val {L H V : ℝ} {k : ℕ} (p : positive L H k V) : 0 < V := by
  rcases Nat.eq_zero_or_pos k with e|e
  · exact p.1.1 e
  have g : (1:ℝ) ≤ k := by exact_mod_cast e
  have s : 0 ≤ H-L-z := by linarith only [p.2.2]
  linarith only [p.2.1,p.1.2 e,mul_nonneg s (sub_nonneg.mpr g)]

lemma pair {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (a : z < (u+z)*(v+z)) (r : (u+z)*(v+z)+z ≤ (u+2*z)*(v+2*z)) (x : ℕ) :
    positive ((u+z)*(v+z)) ((u+2*z)*(v+2*z)) x (lift u x v) :=
  ⟨extend (start hv x) le_rfl hu (by linarith) (by linarith),a,r⟩

lemma cons {d L H V : ℝ} {x y : ℕ} (p : positive L H y V)
    (le : x ≤ y) (q : 0 < d) (a : z < (d+z)*L)
    (r : (d+z)*L+z ≤ (d+2*z)*H) :
    positive ((d+z)*L) ((d+2*z)*H) x (lift d x V) :=
  ⟨extend p.1 le q p.2.1 p.2.2,a,r⟩

def E : ℝ := -1999/41472

lemma final_step {d L H V : ℝ} {x y : ℕ} (p : positive L H y V) (le : x ≤ y)
    (q : 0 < d) (a : E+z = (d+z)*L)
    (r : (d+z)*L+z ≤ (d+2*z)*H) :
    E ≤ lift d x V := by
  have e := extend p.1 le q p.2.1 p.2.2
  rcases Nat.eq_zero_or_pos x with h|h
  · exact le_trans (by norm_num [E] : E ≤ 0) (e.1 h).le
  have g : (1:ℝ) ≤ x := by exact_mod_cast h
  have s : 0 ≤ (d+2*z)*H-(d+z)*L-z := by linarith only [r]
  linarith only [a,e.2 h,mul_nonneg s (sub_nonneg.mpr g)]

def certified : Prop :=
  0 < b ∧ 0 < c ∧
  (∀ k : ℕ, 0 < lift b k b ∧ 0 < lift b k c ∧ 0 < lift c k b) ∧
  (∀ j k : ℕ, j ≤ k →
    0 < lift b j (lift b k b) ∧ 0 < lift b j (lift b k c) ∧
    0 < lift b j (lift c k b) ∧ 0 < lift c j (lift b k b)) ∧
  (∀ i j k : ℕ, i ≤ j → j ≤ k →
    E ≤ lift b i (lift b j (lift b k c)) ∧ E ≤ lift b i (lift b j (lift c k b)) ∧
    E ≤ lift b i (lift c j (lift b k b)) ∧ E ≤ lift c i (lift b j (lift b k b)))

lemma bounds : certified := by
  have h : 0 < b := by norm_num [b]
  have g : 0 < c := by norm_num [c]
  have bb (k : ℕ) := pair h h (by norm_num [b,z]) (by norm_num [b,z]) k
  have bc (k : ℕ) := pair h g (by norm_num [b,c,z]) (by norm_num [b,c,z]) k
  have cb (k : ℕ) := pair g h (by norm_num [b,c,z]) (by norm_num [b,c,z]) k
  have bbb (j k : ℕ) (jk : j ≤ k) :=
    cons (bb k) jk h (by norm_num [b,z]) (by norm_num [b,z])
  have bbc (j k : ℕ) (jk : j ≤ k) :=
    cons (bc k) jk h (by norm_num [b,c,z]) (by norm_num [b,c,z])
  have bcb (j k : ℕ) (jk : j ≤ k) :=
    cons (cb k) jk h (by norm_num [b,c,z]) (by norm_num [b,c,z])
  have cbb (j k : ℕ) (jk : j ≤ k) :=
    cons (bb k) jk g (by norm_num [b,c,z]) (by norm_num [b,c,z])
  refine ⟨h,g,fun k => ⟨(bb k).val,(bc k).val,(cb k).val⟩,fun j k jk =>
    ⟨(bbb j k jk).val,(bbc j k jk).val,(bcb j k jk).val,(cbb j k jk).val⟩,?_⟩
  intro i j k ij jk
  exact ⟨final_step (bbc j k jk) ij h (by norm_num [b,c,z,E]) (by norm_num [b,c,z]),
    final_step (bcb j k jk) ij h (by norm_num [b,c,z,E]) (by norm_num [b,c,z]),
    final_step (cbb j k jk) ij h (by norm_num [b,c,z,E]) (by norm_num [b,c,z]),
    final_step (bbb j k jk) ij g (by norm_num [b,c,z,E]) (by norm_num [b,c,z])⟩
end
end ColoringBelow

theorem coloring_profile_projection_negative_gap :
    (let t : ℝ := 1/4
     (∀ x : ℝ, 0 ≤ (t+x)^2-x) ∧
     (∀ i : ℕ, ∀ y : ℝ, -(1/8) ≤ (t+i*t)*((t+y)^2-y+i*t)-i*t) ∧
     (3*t)^3-3*t*(3*t) < -(1/8)) ∧
    (let d := ColoringBelow.b+2*ColoringBelow.z
     let a := ColoringBelow.b+3*ColoringBelow.z
     let u := ColoringBelow.c+2*ColoringBelow.z
     ColoringBelow.certified ∧ ColoringBelow.E < 0 ∧ ColoringBelow.E = (ColoringBelow.b+ColoringBelow.z)^3*(ColoringBelow.c+ColoringBelow.z)-ColoringBelow.z ∧
       d^2*a*u-ColoringBelow.z*(2*d*u+d^2+a) < ColoringBelow.E) := by
  dsimp only
  refine ⟨⟨?_,?_,by norm_num⟩,ColoringBelow.bounds,by norm_num [ColoringBelow.E],by norm_num [ColoringBelow.b,ColoringBelow.c,ColoringBelow.z,ColoringBelow.E],
    by norm_num [ColoringBelow.b,ColoringBelow.c,ColoringBelow.z,ColoringBelow.E]⟩
  · intro x; linarith only [sq_nonneg (x-1/4)]
  intro i y
  have p : 0 ≤ ((i:ℝ)-1)*((i:ℝ)-2) := by
    by_cases h : i ≤ 1
    · have t : (i:ℝ) ≤ 1 := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have t : (2:ℝ) ≤ i := by exact_mod_cast (by omega : 2 ≤ i)
    exact mul_nonneg (by linarith) (by linarith)
  linarith only [p,mul_nonneg (show (0:ℝ) ≤ 1/4+i*(1/4:ℝ) by positivity) (sq_nonneg (y-1/4))]
