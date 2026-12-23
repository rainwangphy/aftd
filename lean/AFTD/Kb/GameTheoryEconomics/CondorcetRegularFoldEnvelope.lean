import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetLocalDistinctFourthPower
import AFTD.Kb.GameTheoryEconomics.CondorcetFourSingletonGateExpectation
import AFTD.Kb.GameTheoryEconomics.CondorcetLocalTransitionWindow

/-!
# condorcet_regular_fold_envelope

Topic: social_choice   Node: bbca14cb66e9

Provenance: helper lemma. OP-4157, IN-2587. A necessary condition on the regular tree for the four-seat fold certificate condorcet_four_local_gap. The problem comes from https://hexagonmath.org/pdf/2611.00898v1. The mixed block test motivated the estimate.

Take a finite-radius four-child local score satisfying the approximate triangular fold with separated cutoffs. Give all words through radius plus one distinct labels with independent uniform marks. Write H(s) for the fraction of root scores strictly below s and q for the fraction of cutoffs strictly above s. For every positive integer s and every real z from zero to one, z minus q times z to the fourth is at most H(s+9b) minus q times H(s) to the fourth plus 1/N.
-/

open Finset
set_option maxHeartbeats 4500000
set_option maxRecDepth 4000
namespace RegularFold
lemma fourth
    {X : Type} [Fintype X] [DecidableEq X] {r N : ℕ} (hN : 0 < N)
    (f : (List (Fin 4) → Fin N) → ℕ)
    (loc : ∀ u v, (∀ p : List (Fin 4), p.length ≤ r → u p = v p) → f u = f v)
    (c : List (Fin 4) → X)
    (inj : ∀ p w : List (Fin 4), p.length ≤ r+1 → w.length ≤ r+1 → c p = c w → p = w)
    (j : ℕ) :
    (Finset.univ.filter (fun u : X → Fin N => f (fun p => u (c p)) < j)).card ^ 4 =
      (Finset.univ.filter (fun u : X → Fin N =>
        (Finset.univ.sup fun i : Fin 4 => f (fun p => u (c (i::p)))) < j)).card *
          Fintype.card (X → Fin N) ^ 3 := by
  classical
  let V := X → Fin N
  let J := Fin 4 → V
  let A := univ.filter (fun u : V => f (fun p => u (c p)) < j)
  let B := univ.filter (fun u : V => (univ.sup fun i : Fin 4 => f (fun p => u (c (i::p)))) < j)
  let D := Fintype.piFinset (fun _ : Fin 4 => A)
  let mark (x : X) := ∃ p : List (Fin 4), p.length ≤ r ∧ c p = x
  let child (x : X) := ∃ i, ∃ p : List (Fin 4), p.length ≤ r ∧ c (i :: p) = x
  let pack (u : V) (v : J) (x : X) :=
    if h : child x then v h.choose (c h.choose_spec.choose) else u x
  let store (u : V) (v : J) (i : Fin 4) (x : X) :=
    if h : mark x then u (c (i :: h.choose)) else v i x
  have take (u : V) (v : J) (i : Fin 4) (p : List (Fin 4)) (hp : p.length ≤ r) :
      pack u v (c (i::p)) = v i (c p) := by
    have h : child (c (i::p)) := ⟨i,p,hp,rfl⟩
    unfold pack
    rw [dif_pos h]
    obtain ⟨h1,h2⟩ := List.cons.inj (inj _ _ (by simpa using h.choose_spec.choose_spec.1)
      (by simpa using hp) h.choose_spec.choose_spec.2)
    rw [h2,h1]
  have give (u : V) (v : J) (i : Fin 4) (p : List (Fin 4)) (hp : p.length ≤ r) :
      store u v i (c p) = u (c (i::p)) := by
    have h : mark (c p) := ⟨p,hp,rfl⟩
    unfold store
    rw [dif_pos h,inj _ _ (h.choose_spec.1.trans (Nat.le_succ _)) (hp.trans (Nat.le_succ _)) h.choose_spec.2]
  let F : V × J → V × J := fun z => (pack z.1 z.2,store z.1 z.2)
  have inv : Function.Involutive F := by
    rintro ⟨u,v⟩
    apply Prod.ext
    · funext x
      by_cases h : child x
      · obtain ⟨i,p,hp,rfl⟩ := h
        exact (take (pack u v) (store u v) i p hp).trans (give u v i p hp)
      · simp [F,pack,h]
    · funext i x
      by_cases h : mark x
      · obtain ⟨p,hp,rfl⟩ := h
        exact (give (pack u v) (store u v) i p hp).trans (take u v i p hp)
      · simp [F,store,h]
  have fg : (B ×ˢ (univ : Finset J)).card ≤ ((univ : Finset V) ×ˢ D).card := by
    refine card_le_card_of_injOn F ?_ inv.injective.injOn
    rintro ⟨u,v⟩ h
    have hv := (mem_filter.mp (mem_product.mp h).1).2
    refine mem_product.mpr ⟨mem_univ _, Fintype.mem_piFinset.mpr fun i => ?_⟩
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change f (fun p => store u v i (c p)) < j
    rw [loc _ _ (give u v i)]
    exact lt_of_le_of_lt (le_sup (f:=fun i : Fin 4 => f (fun p => u (c (i::p)))) (mem_univ i)) hv
  letI : Nonempty V := ⟨fun _ => ⟨0,hN⟩⟩
  have sz : D.card = A.card ^ 4 := by simp [D,Fintype.card_piFinset]
  rw [card_product,card_product,card_univ,card_univ,sz] at fg
  have sj : Fintype.card J = Fintype.card V ^ 4 := by
    exact (Fintype.card_fun (α:=Fin 4) (β:=V)).trans (by rw [Fintype.card_fin])
  rw [sj,pow_succ (Fintype.card V) 3,← mul_assoc,mul_comm _ (Fintype.card V)] at fg
  exact le_antisymm (condorcet_local_distinct_fourth_power hN f loc c inj j)
    (Nat.le_of_mul_le_mul_left fg Fintype.card_pos)

lemma point (r m t b s j : ℕ) (hb : 0 < b) (hs : 0 < s) (ht : t+2*b ≤ 4*b*b)
    (h : let z := min m (2*t-m)
         Nat.dist r (min (4*b*b) (z+8*b-z/b)) ≤ b) :
    (if r < j+1 then 1 else 0) + (if m < s ∧ s < t then 1 else 0) ≤
    (if r < s+9*b then 1 else 0) + (if m < j ∧ s < t then 1 else 0) +
      (if t ≤ m ∧ m ≤ 2*t then 1 else 0) := by
  dsimp only [Nat.dist] at h
  have a : r ≤ m+9*b := by
    let z := min m (2*t-m)
    have bound : min (4*b*b) (z+8*b-z/b) ≤ m+8*b :=
      (min_le_right _ _).trans ((Nat.sub_le _ _).trans (Nat.add_le_add_right (min_le_left _ _) _))
    have aux (u : ℕ) (he : u ≤ m+8*b) (hv : r-u + (u-r) ≤ b) : r ≤ m+9*b := by omega
    exact aux _ bound h
  have pass (hm : m < t) : m < r := by
    have dm : m / b ≤ 4*b := Nat.div_le_of_le_mul (by rw [mul_comm b (4*b)]; omega)
    rw [show min m (2*t-m) = m by omega] at h
    omega
  have off (hm : 2*t < m) : r ≤ 9*b := by
    rw [show min m (2*t-m) = 0 by omega,Nat.zero_div] at h
    omega
  by_cases hmt : m < t
  · have := pass hmt
    split_ifs <;> omega
  by_cases hmt' : 2*t < m
  · have := off hmt'
    split_ifs <;> omega
  split_ifs <;> omega

lemma joint {X : Type} [Fintype X] [DecidableEq X] {N : ℕ} (x : X) (t : Fin N → ℕ)
    (m : (X → Fin N) → ℕ) (free : ∀ u i, m (Function.update u x i) = m u) (s j : ℕ) :
    N * (univ.filter (fun u => m u < j ∧ s < t (u x))).card =
      (univ.filter (fun i => s < t i)).card * (univ.filter (fun u => m u < j)).card := by
  have h := FoldQuery.reset x (fun u => if m u < j ∧ s < t (u x) then 1 else 0)
  have key (u : X → Fin N) :
      (∑ i, if m u < j ∧ s < t i then (1:ℝ) else 0) =
        ((univ.filter (fun i => s < t i)).card:ℝ) * (if m u < j then 1 else 0) := by
    by_cases hj : m u < j <;> simp [hj]
  simp only [free,Function.update_self,key,←mul_sum] at h
  simp only [←sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  exact_mod_cast h.symm

lemma envelope (H : ℕ → ℝ) (q e : ℝ) (s w : ℕ) (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hq : 0 ≤ q) (h0 : H 0 = 0) (hn : ∀ j, 0 ≤ H j) (h1 : ∃ j, H j = 1)
    (cut : ∀ j, H (j+1) + q * (H s)^4 ≤ H w + q * (H j)^4 + e) :
    z - q*z^4 ≤ H w - q*(H s)^4 + e := by
  have cross (k : ℕ) (hk : z ≤ H (k+1)) : ∃ j, H j ≤ z ∧ z ≤ H (j+1) := by
    induction k with
    | zero => exact ⟨0,by rwa [h0],hk⟩
    | succ k ih =>
      rcases le_total (H (k+1)) z with a|a
      · exact ⟨_,a,hk⟩
      exact ih a
  obtain ⟨k,hk⟩ := h1
  cases k with
  | zero => linarith
  | succ k =>
    obtain ⟨j,lo,hi⟩ := cross k (hz'.trans hk.ge)
    linarith only [cut j,hi,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hn j) lo 4) hq]

end RegularFold

theorem condorcet_regular_fold_envelope{X : Type} [Fintype X] [DecidableEq X] {r N b : ℕ} (hN : 0 < N) (hb : 0 < b)
    (t : Fin N → ℕ) (top : ∀ i, t i + 2*b ≤ 4*b*b) (sep : ∀ i j, i < j → 2*t i < t j)
    (f : (List (Fin 4) → Fin N) → ℕ)
    (loc : ∀ u v, (∀ p : List (Fin 4), p.length ≤ r → u p = v p) → f u = f v)
    (approx : ∀ u, let m := Finset.univ.sup fun i : Fin 4 => f (fun p => u (i :: p))
                    let z := min m (2*t (u []) - m)
                    Nat.dist (f u) (min (4*b*b) (z + 8*b - z/b)) ≤ b)
    (c : List (Fin 4) → X)
    (inj : ∀ p w : List (Fin 4), p.length ≤ r+1 → w.length ≤ r+1 → c p = c w → p = w)
    (s : ℕ) (hs : 0 < s) (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    let H := fun j : ℕ =>
      ((Finset.univ.filter (fun u : X → Fin N => f (fun p => u (c p)) < j)).card:ℝ) /
        Fintype.card (X → Fin N)
    let q := ((Finset.univ.filter (fun i => s < t i)).card:ℝ) / N
    z - q*z^4 ≤ H (s+9*b) - q*(H s)^4 + 1/(N:ℝ) := by
  classical
  intro H q
  let V := X → Fin N
  letI : Nonempty V := ⟨fun _ => ⟨0,hN⟩⟩
  let R (u : V) := f (fun p => u (c p))
  let M (u : V) := univ.sup fun i : Fin 4 => f (fun p => u (c (i::p)))
  let T (u : V) := t (u (c []))
  let K := Fintype.card V
  let B := (univ.filter (fun i => s < t i)).card
  let A (j) := (univ.filter (fun u : V => R u < j)).card
  let C (j) := (univ.filter (fun u : V => M u < j)).card
  let L (j) := (univ.filter (fun u : V => M u < j ∧ s < T u)).card
  let W := (univ.filter (fun u : V => T u ≤ M u ∧ M u ≤ 2*T u)).card
  have kn : 0 < K := Fintype.card_pos
  have nk : (0:ℝ) < K := by exact_mod_cast kn
  have nn : (0:ℝ) < N := by exact_mod_cast hN
  have Hdef (i) : H i = (A i:ℝ)/K := rfl
  have prod (j : ℕ) : (H j)^4 = (C j:ℝ)/K := by
    have e : A j ^ 4 = C j * K^3 := RegularFold.fourth hN f loc c inj j
    have e' : (A j:ℝ)^4 = (C j:ℝ) * (K:ℝ)^3 := by exact_mod_cast e
    rw [Hdef,div_pow,e']
    field_simp
  have fresh (u : V) (i) : M (Function.update u (c []) i) = M u := by
    apply congrArg (fun g : Fin 4 → ℕ => univ.sup g)
    funext k
    apply loc
    intro p hp
    apply Function.update_of_ne
    intro h
    have := inj (k::p) [] (by simpa using hp) (by simp) h
    contradiction
  have mixed (j) : N * L j = B * C j := RegularFold.joint (c []) t M fresh s j
  have rare : N * W ≤ K := condorcet_local_transition_window _ t sep M fresh
  apply RegularFold.envelope H q (1/(N:ℝ)) s (s+9*b) z hz hz'
  · unfold q
    positivity
  · simp [H]
  · intro i
    rw [Hdef]
    positivity
  · refine ⟨univ.sup R+1,?_⟩
    have full : univ.filter (fun u : V => R u < univ.sup R+1) = univ :=
      filter_true_of_mem fun u hu => Nat.lt_succ_of_le (le_sup (f:=R) hu)
    rw [Hdef,show A (univ.sup R+1) = K by unfold A K; rw [full,card_univ]]
    exact div_self nk.ne'
  intro j
  have num : A (j+1)+L s ≤ A (s+9*b)+L j+W := by
    have cmp (u : V) :
        (if R u < j+1 then 1 else 0) + (if M u < s ∧ s < T u then 1 else 0) ≤
        (if R u < s+9*b then 1 else 0) + (if M u < j ∧ s < T u then 1 else 0) +
          (if T u ≤ M u ∧ M u ≤ 2*T u then 1 else 0) :=
      RegularFold.point (R u) (M u) (T u) b s j hb hs (top _) (approx (fun p => u (c p)))
    have hh := sum_le_sum (s:=univ) (fun u _ => cmp u)
    simpa only [A,L,W,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,mul_one,nsmul_eq_mul] using hh
  have h := Nat.mul_le_mul_left N num
  simp only [Nat.mul_add,mixed] at h
  have hi := h.trans (Nat.add_le_add_left rare _)
  have hr : (N:ℝ)*A (j+1)+(B:ℝ)*C s ≤ (N:ℝ)*A (s+9*b)+(B:ℝ)*C j+K := by
    exact_mod_cast hi
  rw [prod,prod,Hdef,Hdef]
  change _ / (K:ℝ) + ((B:ℝ)/N) * _ ≤ _ / (K:ℝ) + ((B:ℝ)/N) * _ + _
  field_simp
  linarith only [hr]
