import AFTD.Prelude

/-!
# res_threshold_halving_optimal

Topic: proof_complexity   Node: 0d366ff6d9e2

Provenance: original. Related work: OP-4386, IN-3352. New exact optimality theorem for a numerical recurrence inspired by the integer split construction in arXiv:2612.38111, Section 3.2, Proposition 3.6. Experiments 98049, 98065.

There exists a table F of natural numbers on all pairs of natural numbers with the following properties. F(0,t) = 0 for every t, and F(1,t) equals 1 if t=1 and 0 otherwise. For any natural a,b differing by at most one and every natural t, F(a+b,t) is the sum of F(a,t−i) for 0 ≤ i ≤ b plus the sum of F(b,t−i) for 0 ≤ i ≤ a. For every table C of natural numbers on pairs of natural numbers, assume C(1,1) ≥ 1 and for each m ≥ 2 and 1 ≤ t ≤ m there exist positive a,b with a+b=m such that C(m,t) is at least the sum of C(a,t−i) for 0 ≤ i ≤ b plus the sum of C(b,t−i) for 0 ≤ i ≤ a. Then F(m,t) ≤ C(m,t) for all natural m,t. All subtractions are truncated at zero.
-/

namespace MergeBalance
open Finset

def S (m : ℕ) (f : ℕ → ℕ) (t : ℕ) := ∑ i ∈ range m, f (t-i)

lemma plus (m n : ℕ) (f : ℕ → ℕ) (t : ℕ) :
    S (m+n) f t = S m f t + S n f (t-m) := by
  simp only [S,sum_range_add,Nat.sub_sub]

lemma swap (m n : ℕ) (f : ℕ → ℕ) (t : ℕ) :
    S m (S n f) t = S n (S m f) t := by
  simp only [S,Nat.sub_sub]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [add_comm j i]

lemma extend {i j : ℕ} (h : i ≤ j) (f : ℕ → ℕ) (t : ℕ) :
    S i f t ≤ S j f t :=
  sum_le_sum_of_subset (range_mono h)

lemma rotate (u v h : ℕ) (f : ℕ → ℕ) (t : ℕ) :
    S (u+v) (S (v+h) f) t =
      S (u+v+h) (S v f) t + S h (S u f) (t-v) := by
  rw [swap (u+v), plus v h, plus (u+v) h, swap v (u+v), swap h (u+v),
    plus u v (S h f), swap u h, swap v h, Nat.sub_sub,add_comm v u]
  omega

structure Balanced (F : ℕ → ℕ → ℕ) : Prop where
  zero : ∀ t, F 0 t = 0
  one : ∀ t, F 1 t = if t = 1 then 1 else 0
  recu : ∀ a b, a ≤ b+1 → b ≤ a+1 → ∀ t,
    F (a+b) t = S (b+1) (F a) t + S (a+1) (F b) t

variable {F : ℕ → ℕ → ℕ}

lemma outside (e : Balanced F) (n t : ℕ) (out : t = 0 ∨ n < t) :
    F n t = 0 := by
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    by_cases p : n ≤ 1
    · interval_cases n
      · exact e.zero t
      · rw [e.one, if_neg (by omega)]
    let a := n/2
    let b := n-a
    have eq : n = a+b := by omega
    rw [eq,e.recu a b (by omega) (by omega)]
    have aux (x y : ℕ) (h : n = x+y) (l : x < n) : S (y+1) (F x) t = 0 := by
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      exact ih x l (t-i) (by omega)
    rw [aux a b eq (by omega),aux b a (by omega) (by omega),zero_add]

lemma slide (e : Balanced F) (a b x y t i j : ℕ)
    (_hx : a+i ≤ x) (hy : b+j ≤ y)
    (bound : ∀ q, F a q ≤ F x (q+i)) :
    S (b+1) (F a) t ≤ S (y+1) (F x) (t+(i+j)) := by
  apply le_trans _ (extend (show j+(b+1) ≤ y+1 by omega) _ _)
  rw [plus j (b+1)]
  refine le_trans ?_ (Nat.le_add_left _ _)
  apply sum_le_sum
  intro k _
  by_cases h : k ≤ t
  · rw [show t+(i+j)-j-k = t-k+i by omega]
    exact bound _
  · rw [outside e a (t-k) (by omega)]
    omega

lemma embed (e : Balanced F) (n m t k : ℕ) (h : m+k ≤ n) :
    F m t ≤ F n (t+k) := by
  induction n using Nat.strong_induction_on generalizing m t k with
  | h n ih =>
    by_cases p : n ≤ 1
    · by_cases z : m = 0
      · rw [z,e.zero]
        exact Nat.zero_le _
      rw [show m = n by omega,show k = 0 by omega,Nat.add_zero]
    let a := m/2
    let b := m-a
    let x := n/2
    let y := n-x
    let i := min k (x-a)
    let j := k-i
    have hi : a+i ≤ x := by dsimp [i]; omega
    have hj : b+j ≤ y := by dsimp [j,i]; omega
    rw [show m = a+b by omega, show n = x+y by omega,
      e.recu a b (by omega) (by omega),e.recu x y (by omega) (by omega)]
    apply Nat.add_le_add
    · rw [show k = i+j by dsimp [j,i]; omega]
      exact slide e a b x y _ i j hi hj (fun q => ih x (by omega) a q i hi)
    · rw [show k = j+i by dsimp [j,i]; omega]
      exact slide e b a y x _ j i hj hi (fun q => ih y (by omega) b q j hj)

lemma ratio (e : Balanced F) (n m t : ℕ) (h : m ≤ n) :
    S n (F m) t ≤ S m (F n) t := by
  let l := min (n-m) (t-m)
  let r := n-m-l
  have hl : l ≤ n-m := min_le_left _ _
  have eq : n = l+(m+r) := by dsimp [r]; omega
  have left : S l (F m) t = 0 := by
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    exact outside e m _ (by dsimp [l] at *; omega)
  have right : S r (F m) (t-l-m) = 0 := by
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    exact outside e m _ (by dsimp [r,l] at *; omega)
  calc
    _ = S m (F m) (t-l) := by
      conv => lhs; arg 1; rw [eq]
      rw [plus,plus,left,right,zero_add,add_zero]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      by_cases hi' : l+i ≤ t
      · rw [show t-i = t-l-i+l by omega]
        exact embed e n m _ _ (by omega)
      · rw [outside e m (t-l-i) (by omega)]
        exact Nat.zero_le _

lemma pair (e : Balanced F) (a b c d t : ℕ) (ac : c ≤ a) (bd : d ≤ b) :
    S (c+b+1) (S (d+1) (F a)) t + S (a+d+1) (S (b+1) (F c)) t ≤
    S (c+d+1) (S (b+1) (F a)) t + S (a+b+1) (S (d+1) (F c)) t := by
  have ea := rotate c (d+1) (b-d) (F a) t
  have ec := rotate a (d+1) (b-d) (F c) t
  rw [show c+(d+1)+(b-d) = c+b+1 by omega,
    show c+(d+1) = c+d+1 by omega,show d+1+(b-d) = b+1 by omega] at ea
  rw [show a+(d+1)+(b-d) = a+b+1 by omega,
    show a+(d+1) = a+d+1 by omega,show d+1+(b-d) = b+1 by omega] at ec
  have comp : S (b-d) (S a (F c)) (t-(d+1)) ≤ S (b-d) (S c (F a)) (t-(d+1)) :=
    sum_le_sum fun _ _ => ratio e a c _ ac
  omega

def join (F : ℕ → ℕ → ℕ) (a b t : ℕ) := S (b+1) (F a) t + S (a+1) (F b) t

lemma expand (e : Balanced F) (a b k t : ℕ) (ab : a ≤ b+1) (ba : b ≤ a+1) :
    S k (F (a+b)) t = S k (S (b+1) (F a)) t + S k (S (a+1) (F b)) t := by
  unfold S
  simp only [e.recu a b ab ba, S, sum_add_distrib]

lemma step (e : Balanced F) (a b c d t : ℕ)
    (ac : c ≤ a) (bd : d ≤ b)
    (ab : a ≤ b+1) (ba : b ≤ a+1) (cd : c ≤ d+1) (dc : d ≤ c+1)
    (ad : a+d ≤ c+b+1) (cb : c+b ≤ a+d+1)
    (h₁ : ∀ q, F (a+d) q ≤ join F a d q)
    (h₂ : ∀ q, F (c+b) q ≤ join F c b q) :
    F (a+b+(c+d)) t ≤ join F (a+b) (c+d) t := by
  rw [show a+b+(c+d) = a+d+(c+b) by omega, e.recu _ _ ad cb]
  have x : S (c+b+1) (F (a+d)) t ≤
      S (c+b+1) (S (d+1) (F a)) t + S (c+b+1) (S (a+1) (F d)) t := by
    unfold S
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => h₁ _
  have y : S (a+d+1) (F (c+b)) t ≤
      S (a+d+1) (S (b+1) (F c)) t + S (a+d+1) (S (c+1) (F b)) t := by
    unfold S
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => h₂ _
  have fst := pair e a b c d t ac bd
  have snd := pair e b a d c t bd ac
  rw [add_comm d a,add_comm b c,add_comm d c,add_comm b a] at snd
  unfold join
  rw [expand e a b _ _ ab ba,expand e c d _ _ cd dc]
  omega

lemma best (e : Balanced F) (m a b t : ℕ) (ab : m = a+b) : F m t ≤ join F a b t := by
  induction m using Nat.strong_induction_on generalizing a b t with
  | h m ih =>
    have aux (x y : ℕ) (eq : m = x+y) (xy : y ≤ x) : F m t ≤ join F x y t := by
      by_cases sm : x ≤ y+1
      · rw [eq,e.recu x y sm (by omega)]
        exact le_rfl
      let p := (x+1)/2
      let q := x-p
      let r := (y+1)/2
      let s := y-r
      have xx : x = p+q := by omega
      have yy : y = r+s := by omega
      rw [eq,xx,yy]
      exact step e p q r s t (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
        (fun i => ih (p+s) (by omega) p s i rfl)
        (fun i => ih (r+q) (by omega) r q i rfl)
    rcases le_total b a with ba|ba
    · exact aux a b ab ba
    · have h := aux b a (by omega) ba
      unfold join at h ⊢
      rwa [add_comm]

def canonical (n : ℕ) : ℕ → ℕ :=
  if _h : n ≤ 1 then
    if n = 0 then fun _ => 0 else fun t => if t = 1 then 1 else 0
  else
    fun t => S (n-n/2+1) (canonical (n/2)) t + S (n/2+1) (canonical (n-n/2)) t
termination_by n
decreasing_by all_goals omega

lemma canonicalBalanced : Balanced canonical := by
  have z (t : ℕ) : canonical 0 t = 0 := by rw [canonical]; simp
  have o (t : ℕ) : canonical 1 t = if t = 1 then 1 else 0 := by rw [canonical]; simp
  refine ⟨z,o,?_⟩
  intro a b ab ba t
  by_cases small : a+b ≤ 1
  · have h : a = 0 ∨ b = 0 := by omega
    rcases h with h|h <;> subst_vars <;> simp [S,z]
  rw [canonical,dif_neg small]
  rcases le_total a b with l|l
  · rw [show (a+b)/2 = a by omega,show a+b-a = b by omega]
  · rw [show (a+b)/2 = b by omega,show a+b-b = a by omega,add_comm]

end MergeBalance

open Finset in
/-- Halving minimizes the Boolean leaf count in the two-sum threshold recurrence simultaneously at every width and threshold. The competing table may choose a partition separately at each entry. The recurrence charges each shifted threshold of each child once. This makes no claim about other derivations of integer splits. -/
theorem res_threshold_halving_optimal :
    ∃ F : ℕ → ℕ → ℕ,
    (∀ t, F 0 t = 0) ∧
    (∀ t, F 1 t = if t = 1 then 1 else 0) ∧
    (∀ a b, a ≤ b+1 → b ≤ a+1 → ∀ t, F (a+b) t =
      (∑ i ∈ range (b+1), F a (t-i)) + ∑ i ∈ range (a+1), F b (t-i)) ∧
    ∀ C : ℕ → ℕ → ℕ, 1 ≤ C 1 1 →
    (∀ m t, 2 ≤ m → 1 ≤ t → t ≤ m → ∃ a b : ℕ, m = a+b ∧ 1 ≤ a ∧ 1 ≤ b ∧
      (∑ i ∈ range (b+1), C a (t-i)) + (∑ i ∈ range (a+1), C b (t-i)) ≤ C m t) →
    ∀ m t, F m t ≤ C m t := by
  let F := MergeBalance.canonical
  have e : MergeBalance.Balanced F := MergeBalance.canonicalBalanced
  refine ⟨F,e.zero,e.one,e.recu,?_⟩
  intro C unit branch m t
  induction m using Nat.strong_induction_on generalizing t with
  | h m ih =>
    by_cases out : t = 0 ∨ m < t
    · rw [MergeBalance.outside e m t out]
      exact Nat.zero_le _
    by_cases sm : m ≤ 1
    · rw [show m = 1 by omega,show t = 1 by omega,e.one,if_pos rfl]
      exact unit
    obtain ⟨a,b,eq,pa,pb,c⟩ := branch m t (by omega) (by omega) (by omega)
    exact (MergeBalance.best e m a b t eq).trans ((Nat.add_le_add
      (sum_le_sum fun i _ => ih a (by omega) (t-i))
      (sum_le_sum fun i _ => ih b (by omega) (t-i))).trans c)
