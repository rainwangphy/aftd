import AFTD.Prelude
import AFTD.Kb.Tcs.UlamConditionedShifts
import AFTD.Kb.Tcs.UlamCouplingExpansion
import AFTD.Kb.Tcs.UlamSparseShifts
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_marked_coupling

Topic: combinatorics   Node: 32c0e8b3a0e9

Provenance: helper lemma. IN-3847, OP-4544. Two-sided comparison in state/campaigns/ulam_anticode_conjecture/coupling.md Sections 1–4, for arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2.

Let n ≤ N, and take two nonempty sets of strings of length n over N cyclic cells, each with log density loss at most J+1. Under the stated conditions on the shifts D, the error b and the exponent s, their uniform laws admit a hypercontractive coupling with at most 18(J+1) marked coordinates in expectation on either side. Outside an exceptional eighth of each set, every doubly unmarked pair of cells in its support sums to one of D fixed shifts. For prescribed values at k marked positions on one side that remain unmarked on the other, the conditional mass on the other side is at most (5/N)^k.
-/

set_option maxHeartbeats 1200000

namespace UPath
open Finset UHyper USeq
open scoped Classical
variable {n N : ℕ} [NeZero N]

abbrev Row (n N : ℕ) := Fin n → ZMod N

def Past {α : Type} (p : Fin n → Row n N → α) : Prop :=
  ∀ i x y, (∀ j, j < i → x j = y j) → p i x = p i y

def drop {α : Type} (p : Fin (n+1) → Row (n+1) N → α) (a : ZMod N) :
    Fin n → Row n N → α := fun i x => p i.succ (Fin.cons a x)

lemma Past.drop {α : Type} {p : Fin (n+1) → Row (n+1) N → α}
    (h : Past p) (a : ZMod N) : Past (UPath.drop p a) := by
  intro i x y e
  apply h
  intro j
  refine Fin.cases ?_ ?_ j
  · simp
  · intro k hk
    simpa using e k (Fin.succ_lt_succ_iff.mp hk)

lemma Past.zero {α : Type} {p : Fin (n+1) → Row (n+1) N → α}
    (h : Past p) (x : Row (n+1) N) : p 0 x = p 0 0 :=
  h _ _ _ fun j hj => (Fin.not_lt_zero j hj).elim

noncomputable def wt (p : Fin n → Row n N → ZMod N → ℝ) (x : Row n N) :=
  ∏ i, p i x (x i)

lemma split {p : Fin (n+1) → Row (n+1) N → ZMod N → ℝ}
    (h : Past p) (a : ZMod N) (x : Row n N) :
    wt p (Fin.cons a x) = p 0 0 a * wt (drop p a) x := by
  rw [wt,Fin.prod_univ_succ,h.zero]
  simp [wt,drop]

lemma total (p : Fin n → Row n N → ZMod N → ℝ) (h : Past p) (c : Fin n → ℝ)
    (eq : ∀ i x, ∑ a, p i x a = c i) : ∑ x, wt p x = ∏ i, c i := by
  induction n with
  | zero => simp [Fintype.sum_unique, wt]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => ZMod N)),
       Fintype.sum_prod_type,Fin.prod_univ_succ,← eq 0 0,sum_mul]
    refine sum_congr rfl fun a _ => ?_
    change (∑ x : Row n N, wt p (Fin.cons a x)) = _
    simp_rw [split h]
    rw [← mul_sum,ih _ (h.drop a) (fun i => c i.succ) (fun i x => eq _ _)]

lemma submass (p : Fin n → Row n N → ZMod N → ℝ) (h : Past p) (c : Fin n → ℝ)
    (pn : ∀ i x a, 0 ≤ p i x a) (cn : ∀ i, 0 ≤ c i)
    (le : ∀ i x, ∑ a, p i x a ≤ c i) : ∑ x, wt p x ≤ ∏ i, c i := by
  induction n with
  | zero => simp [Fintype.sum_unique, wt]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => ZMod N)),
       Fintype.sum_prod_type,Fin.prod_univ_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le 0 0) (prod_nonneg (fun i _ => cn _)))
    rw [sum_mul]
    refine sum_le_sum fun a _ => ?_
    change (∑ x : Row n N, wt p (Fin.cons a x)) ≤ _
    simp_rw [split h]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (ih _ (h.drop a) (fun i => c i.succ) (fun i x b => pn _ _ _)
        (fun i => cn _) (fun i x => le _ _)) (pn _ _ _)

variable {s : ℝ}

noncomputable def joint (p q : Fin n → Row n N → ZMod N → ℝ)
    (L : (ZMod N → ℝ) → (ZMod N → ℝ) → ZMod N → ZMod N → ℝ)
    (x y : Row n N) := ∏ i, L (p i x) (q i y) (x i) (y i)

lemma sequential (p q : Fin n → Row n N → ZMod N → ℝ)
    (L : (ZMod N → ℝ) → (ZMod N → ℝ) → ZMod N → ZMod N → ℝ)
    (hs : 0 < s) (hp : Past p) (hq : Past q)
    (pn : ∀ i x a, 0 ≤ p i x a) (qn : ∀ i y b, 0 ≤ q i y b)
    (ln : ∀ i x y a b, 0 ≤ L (p i x) (q i y) a b)
    (hc : ∀ i x y, HC (p i x) (q i y) (L (p i x) (q i y)) s) :
    HC (wt p) (wt q) (joint p q L) s := by
  induction n with
  | zero =>
    intro f g fn gn
    simp only [Fintype.sum_unique,wt,joint,Fin.prod_univ_zero,one_mul,one_div]
    rw [Real.rpow_rpow_inv (fn _) hs.ne', Real.rpow_rpow_inv (gn _) hs.ne']
  | succ n ih =>
    have step := tensor (p' := fun a => wt (drop p a))
      (q' := fun b => wt (drop q b))
      (L' := fun a b => joint (drop p a) (drop q b) L)
      hs (ln 0 0 0) (fun _ _ => prod_nonneg (fun _ _ => pn _ _ _))
      (fun _ _ => prod_nonneg (fun _ _ => qn _ _ _)) (hc 0 0 0)
      (fun a b => ih _ _ (hp.drop a) (hq.drop b) (fun _ _ _ => pn _ _ _)
        (fun _ _ _ => qn _ _ _) (fun _ _ _ _ _ => ln _ _ _ _ _)
        (fun _ _ _ => hc _ _ _))
    refine transport step (Fin.consEquiv (fun _ : Fin (n+1) => ZMod N))
      (Fin.consEquiv (fun _ : Fin (n+1) => ZMod N)) ?_ ?_ ?_
    · intro i
      exact split hp _ _
    · intro j
      exact split hq _ _
    · intro i j
      rw [joint, Fin.prod_univ_succ,hp.zero,hq.zero]
      simp [joint,drop,Fin.consEquiv]
end UPath


namespace UPath
open Finset UHyper USeq
open scoped Classical
variable {n N : ℕ} [NeZero N]

noncomputable def uniformOn (X : Finset (Row n N)) (x : Row n N) : ℝ :=
  if x ∈ X then 1 / X.card else 0

lemma usum (X : Finset (Row n N)) (F : Row n N → ℝ) :
    (∑ x, uniformOn X x * F x) = (∑ x ∈ X, F x) / X.card := by
  simp [uniformOn,ite_mul,← sum_filter, sum_div, div_eq_inv_mul,mul_sum]

lemma unit (X : Finset (Row n N)) (xn : X.Nonempty) :
    ∑ x, uniformOn X x = 1 := by
  have nz : (X.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr xn).ne'
  simpa [nz] using usum X (fun _ => 1)

lemma un (X : Finset (Row n N)) (x : Row n N) : 0 ≤ uniformOn X x := by
  unfold uniformOn
  split <;> positivity

lemma recover (X : Finset (Row n N)) (xn : X.Nonempty)
    (p : Fin n → Row n N → ZMod N → ℝ)
    (pn : ∀ i x a, 0 ≤ p i x a) (pt : ∀ i x, ∑ a, p i x a = 1) (hp : Past p)
    (pos : ∀ i x, x ∈ X → 0 < p i x (x i))
    (mean : ∀ K : Fin n → (ZMod N → ℝ) → ZMod N → ℝ,
        (∀ i x, ∑ j, p i x j * K i (p i x) j = (1 : ℝ) / N) →
        (∑ x ∈ X, ∏ i, K i (p i x) (x i)) = X.card * ((1 : ℝ) / N)^n) :
    wt p = uniformOn X := by
  have np : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have inside (x) (hx : x ∈ X) : wt p x = 1 / X.card := by
    let K (i : Fin n) (u : ZMod N → ℝ) (j : ZMod N) : ℝ :=
      if 0 < u (x i) then (if j = x i then (1/N)/u j else 0) else 1/N
    have av (i y) : ∑ j, p i y j * K i (p i y) j = (1:ℝ)/N := by
      by_cases h : 0 < p i y (x i)
      · simp [K,h,mul_ite,mul_div_cancel₀ _ h.ne']
      · simp [K,h,← sum_mul,pt]
    have eq := mean K av
    have off (y) (_hy : y ∈ X) (hne : y ≠ x) : ∏ i, K i (p i y) (y i) = 0 := by
      let I := univ.filter fun i => y i ≠ x i
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
      have ex : I.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
      let i := I.min' ex
      have ne : y i ≠ x i := (mem_filter.mp (I.min'_mem ex)).2
      have pre : ∀ k, k < i → y k = x k := by
        intro k hk
        by_contra hk'
        exact hk.not_ge (I.min'_le _ (mem_filter.mpr ⟨mem_univ _,hk'⟩))
      refine prod_eq_zero (mem_univ i) ?_
      rw [hp i y x pre]
      simp [K,pos i x hx,ne]
    rw [sum_eq_single_of_mem x hx off] at eq
    simp only [K,if_pos (pos _ x hx),if_true,prod_div_distrib,prod_const,card_univ,
      Fintype.card_fin] at eq
    have vp : 0 < wt p x := prod_pos fun i _ => pos i x hx
    have eq' := (div_eq_iff vp.ne').mp eq
    rw [← div_pow] at eq'
    have t : 0 < ((1:ℝ)/N)^n := by positivity
    apply (eq_div_iff (show (X.card:ℝ) ≠ 0 by exact_mod_cast (card_pos.mpr xn).ne')).mpr
    exact mul_right_cancel₀ t.ne' (by rw [one_mul]; convert eq'.symm using 1; ring)
  have le (x) (_ : x ∈ univ) : uniformOn X x ≤ wt p x := by
    unfold uniformOn
    split
    · exact (inside _ ‹_›).symm.le
    · exact prod_nonneg fun _ _ => pn _ _ _
  have eq : ∑ x, uniformOn X x = ∑ x, wt p x := by
    rw [unit X xn,total _ hp (fun _ => 1) pt,prod_const_one]
  exact funext fun x => ((sum_eq_sum_iff_of_le le).mp eq x (mem_univ _)).symm
end UPath


namespace UPath
open Finset UHyper USeq
open scoped Classical
variable {n N : ℕ} [NeZero N]

def Cap (S T : Row n N → Finset (Fin n)) (W : Row n N → Row n N → ℝ)
    (P : Row n N → ℝ) : Prop :=
  ∀ x I, I ⊆ S x → ∀ Z : Finset (Row n N),
    (∀ y ∈ Z, ∀ i ∈ I, i ∉ T y) →
    (∀ y ∈ Z, ∀ z ∈ Z, ∀ i ∈ I, y i = z i) →
    (∑ y ∈ Z, W x y) ≤ P x * (5 / (N:ℝ))^I.card

def flags (B : (ZMod N → ℝ) → Finset (ZMod N))
    (p : Fin n → Row n N → ZMod N → ℝ) (x : Row n N) : Finset (Fin n) :=
  univ.filter fun i => x i ∈ B (p i x)

lemma charge (p q : Fin n → Row n N → ZMod N → ℝ)
    (L : (ZMod N → ℝ) → (ZMod N → ℝ) → ZMod N → ZMod N → ℝ)
    (B : (ZMod N → ℝ) → Finset (ZMod N))
    (hq : Past q) (pn : ∀ i x a, 0 ≤ p i x a)
    (ln : ∀ i x y a b, 0 ≤ L (p i x) (q i y) a b)
    (row : ∀ i x y a, ∑ b, L (p i x) (q i y) a b = p i x a)
    (flat : ∀ i x y a b, a ∈ B (p i x) → b ∉ B (q i y) →
      L (p i x) (q i y) a b ≤ p i x a * (5/N)) :
    (∀ x, ∑ y, joint p q L x y = wt p x) ∧
    Cap (flags B p) (flags B q) (joint p q L) (wt p) := by
  let M (x : Row n N) (i : Fin n) (y : Row n N) := L (p i x) (q i y) (x i)
  have hm (x) : Past (M x) := by
    intro i y z h
    unfold M
    rw [hq i y z h]
  refine ⟨fun x => total (M x) (hm x) (fun i => p i x (x i)) (fun i y => row i x y _),?_⟩
  intro x I sub Z good same
  have np : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have nz : 0 ≤ wt p x := prod_nonneg fun _ _ => pn _ _ _
  by_cases ex : Z.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp ex,sum_empty]
    positivity
  obtain ⟨z,hz⟩ := ex
  let R (i : Fin n) (y : Row n N) (j : ZMod N) :=
    if i ∈ I then (if j = z i ∧ j ∉ B (q i y) then M x i y j else 0)
    else M x i y j
  let c (i : Fin n) := p i x (x i) * (if i ∈ I then (5:ℝ)/N else 1)
  have hr : Past R := by
    intro i y t h
    unfold R
    rw [hq i y t h,hm x i y t h]
  have rn (i y j) : 0 ≤ R i y j := by
    unfold R
    split
    · split
      · exact ln i x y _ _
      exact le_rfl
    exact ln i x y _ _
  have cn (i) : 0 ≤ c i := mul_nonneg (pn _ _ _) (by split <;> positivity)
  have le (i y) : ∑ j, R i y j ≤ c i := by
    by_cases hi : i ∈ I
    · simp only [R,c, if_pos hi]
      rw [sum_eq_single (z i)]
      · split
        · exact flat i x y _ _ (mem_filter.mp (sub hi)).2 ‹_ ∧ _›.2
        exact mul_nonneg (pn _ _ _) (by positivity)
      · intro j _ ne
        simp [ne]
      · simp
    · simpa [R,c,hi,M] using (row i x y (x i)).le
  calc
    _ = ∑ y ∈ Z, wt R y := by
      refine sum_congr rfl fun y hy => prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ I
      · have no : y i ∉ B (q i y) := fun h => good y hy i hi (mem_filter.mpr ⟨mem_univ _,h⟩)
        simp only [R,if_pos hi,if_pos (And.intro (same y hy z hz i hi) no), M]
      simp only [R,if_neg hi,M]
    _ ≤ ∑ y, wt R y := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      prod_nonneg fun _ _ => rn _ _ _
    _ ≤ ∏ i, c i := submass R hr c rn cn le
    _ = _ := by
      unfold c wt
      rw [prod_mul_distrib,Fintype.prod_ite_mem I (fun _ => (5:ℝ)/N),prod_const]
end UPath


namespace UPath
open Finset USeq USparse
open scoped Classical
variable {n N D : ℕ} [NeZero N] {b : ℝ}

def nice (b : ℝ) (r : Fin D → ZMod N) (u : ZMod N → ℝ) :=
  Tests b r (testFn u u (fun _ _ => 0))

lemma combine (r : Fin D → ZMod N) (u v : ZMod N → ℝ)
    (hu : nice b r u) (hv : nice b r v) :
    Tests b r (testFn u v (fun _ _ => 0)) := by
  rintro ⟨i,a⟩
  fin_cases i
  · exact hu (0,a)
  · exact hu (1,a)
  · exact hv (2,a)
  · exact hu (3,a)
  · exact hu (4,a)
  · exact hu (5,a)

lemma both (r : Fin D → ZMod N) (u v : ZMod N → ℝ)
    (h : Tests b r (testFn u v (fun _ _ => 0))) : nice b r u ∧ nice b r v := by
  constructor
  · rintro ⟨i,a⟩
    fin_cases i
    · exact h (0,a)
    · exact h (1,a)
    · exact h (3,a)
    · exact h (3,a)
    · exact h (4,a)
    · exact h (5,a)
  · rintro ⟨i,a⟩
    fin_cases i
    · exact h (0,a)
    · exact h (1,a)
    · exact h (2,a)
    · exact h (2,a)
    · exact h (4,a)
    · exact h (5,a)

lemma single (D : ℕ) (bp : 0 < b) (bs : b ≤ 1/20000) (u v : ZMod N → ℝ)
    (up : Law u) (ub : ∀ j, N*u j ≤ 5) (vp : Law v) (vb : ∀ j, N*v j ≤ 5)
    (Z : Finset (Fin D → ZMod N))
    (bad : ∀ r ∈ Z, ¬(nice b r u ∧ nice b r v)) :
    (Z.card:ℝ)*Real.exp ((D:ℝ)*b^2/1024) ≤ 12*N*(N:ℝ)^D := by
  have bd := test_bound u v (fun _ _ => 0) up.1 vp.1 ub vb
    (fun _ _ => ⟨le_rfl,zero_le_one⟩)
  have h := tail D bp (by linarith only [bs]) _ bd Z (fun r hr g => bad r hr (both r u v g))
  rw [Fintype.card_prod,Fintype.card_fin,ZMod.card] at h
  push_cast at h
  exact h.trans_eq (by ring)

lemma twin {α : Type} (X : Finset α) (v w : Fin n → α → ZMod N → ℝ)
    (vp : ∀ i x, Law (v i x)) (vb : ∀ i x j, N*v i x j ≤ 5)
    (wp : ∀ i x, Law (w i x)) (wb : ∀ i x j, N*w i x j ≤ 5)
    (bp : 0 < b) (bs : b ≤ 1/20000)
    (cost : 96*(n:ℝ)*N < Real.exp ((D:ℝ)*b^2/1024)) :
    ∃ r : Fin D → ZMod N, ∃ Z ⊆ X, 8*Z.card ≤ X.card ∧
      ∀ x ∈ X, x ∉ Z → ∀ i, (nice b r (v i x) ∧ nice b r (w i x)) := by
  classical
  let H := Real.exp ((D:ℝ)*b^2/1024)
  let fail (r : Fin D → ZMod N) (x : α) := ∃ i, ¬(nice b r (v i x) ∧ nice b r (w i x))
  let F (x : α) := univ.filter fun r => fail r x
  let G (r : Fin D → ZMod N) := X.filter (fail r)
  let P := (N:ℝ)^D
  have one (x : α) : 8*((F x).card:ℝ) ≤ P := by
    let W := fun i => univ.filter fun r : Fin D → ZMod N => ¬(nice b r (v i x) ∧ nice b r (w i x))
    have sub : F x ⊆ univ.biUnion W := by
      intro r hr
      obtain ⟨i,hi⟩ := (mem_filter.mp hr).2
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    have h : (F x).card ≤ ∑ i, (W i).card := (card_le_card sub).trans card_biUnion_le
    have bound : ((F x).card:ℝ)*H ≤ n*(12*N*P) := by
      calc
        _ ≤ (∑ i, ((W i).card:ℝ))*H :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Real.exp_pos _).le
        _ ≤ ∑ _ : Fin n, 12*N*P := by
          rw [sum_mul]
          exact sum_le_sum fun i _ => single D bp bs (v i x) (w i x) (vp i x) (vb i x) (wp i x) (wb i x) (W i)
            (fun _ hr => (mem_filter.mp hr).2)
        _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply le_of_mul_le_mul_right _ (show 0 < H from Real.exp_pos _)
    have pay : 96*n*(N:ℝ) ≤ H := cost.le
    have pp : 0 ≤ P := by unfold P; positivity
    linarith only [bound,mul_le_mul_of_nonneg_right pay pp]
  have eq : (∑ r, (G r).card) = ∑ x ∈ X, (F x).card := by
    simp only [F,G,card_filter]
    rw [sum_comm]
  obtain ⟨r,_,least⟩ := exists_min_image (univ : Finset (Fin D → ZMod N))
    (fun r => (G r).card) univ_nonempty
  have col : (∑ _ : Fin D → ZMod N, (G r).card) ≤ ∑ x ∈ X, (F x).card := by
    rw [← eq]
    exact sum_le_sum least
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card,smul_eq_mul] at col
  refine ⟨r,G r,filter_subset _ _,?_,?_⟩
  · have pp : 0 < P := by
      have : 0 < N := NeZero.pos _
      unfold P; positivity
    have l : P*((G r).card:ℝ) ≤ ∑ x ∈ X, ((F x).card:ℝ) := by
      unfold P
      exact_mod_cast col
    have a := sum_le_sum (s := X) (fun x _ => one x)
    rw [← mul_sum,sum_const,nsmul_eq_mul] at a
    have b : (8:ℝ)*(G r).card ≤ X.card :=
      le_of_mul_le_mul_right (by linarith only [l,a]) pp
    exact_mod_cast b
  intro x hx ng i
  exact of_not_not fun h => ng (mem_filter.mpr ⟨hx,i,h⟩)


lemma choosePair (X Y : Finset (Row n N)) (xn : X.Nonempty) (yn : Y.Nonempty)
    (v w : Fin n → Row n N → ZMod N → ℝ)
    (vp : ∀ i x, Law (v i x)) (vb : ∀ i x j, N*v i x j ≤ 5)
    (wp : ∀ i x, Law (w i x)) (wb : ∀ i x j, N*w i x j ≤ 5)
    (bp : 0 < b) (bs : b ≤ 1/20000)
    (cost : 96*(n:ℝ)*N < Real.exp ((D:ℝ)*b^2/1024)) :
    ∃ (r : Fin D → ZMod N) (E F : Finset (Row n N)),
      8*E.card ≤ X.card ∧ 8*F.card ≤ Y.card ∧
      ∀ x ∈ X, x ∉ E → ∀ y ∈ Y, y ∉ F →
        ∀ i, Tests b r (testFn (v i x) (w i y) (fun _ _ => 0)) := by
  obtain ⟨r,Z,_,sz,good⟩ := twin (X ×ˢ Y)
    (fun i z => v i z.1) (fun i z => w i z.2)
    (fun i z => vp i _) (fun i z => vb i _) (fun i z => wp i _) (fun i z => wb i _) bp bs cost
  let E := X.filter fun x => ¬∀ i, nice b r (v i x)
  let F := Y.filter fun y => ¬∀ i, nice b r (w i y)
  have e : E ×ˢ Y ⊆ Z := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    obtain ⟨ax,hx⟩ := mem_filter.mp hx
    by_contra hz
    exact hx fun i => (good (x,y) (mem_product.mpr ⟨ax,hy⟩) hz i).1
  have f : X ×ˢ F ⊆ Z := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    obtain ⟨ay,hy⟩ := mem_filter.mp hy
    by_contra hz
    exact hy fun i => (good (x,y) (mem_product.mpr ⟨hx,ay⟩) hz i).2
  have a := (Nat.mul_le_mul_left _ (card_le_card e)).trans sz
  have c := (Nat.mul_le_mul_left _ (card_le_card f)).trans sz
  rw [card_product,card_product,← Nat.mul_assoc] at a
  rw [card_product,card_product,Nat.mul_left_comm] at c
  refine ⟨r,E,F,Nat.le_of_mul_le_mul_right a (card_pos.mpr yn),
    Nat.le_of_mul_le_mul_left c (card_pos.mpr xn),?_⟩
  intro x hx ex y hy fy i
  exact combine r _ _
    (of_not_not (fun h => ex (mem_filter.mpr ⟨hx,fun g => h (g i)⟩)))
    (of_not_not (fun h => fy (mem_filter.mpr ⟨hy,fun g => h (g i)⟩)))
end UPath

section
namespace UCell
open Finset USeq USparse UHyper

variable {N : ℕ} [NeZero N]

structure Prepared (p : ZMod N → ℝ) (S : Finset (ZMod N)) (u : ZMod N → ℝ) : Prop where
  law : Law u
  cap : ∀ i, N*u i ≤ 5
  atom : ∀ i, 0 < u i → 1 ≤ u i * (N:ℝ)^2
  mass : ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ ∀ i, (if i ∈ S then (0:ℝ) else p i) = a*u i
  cost : (∑ i ∈ S, p i) ≤ 16*(∑ i, p i * Real.log (N*p i)) + 2/(N:ℝ)
  bound : ∀ i ∉ S, N*p i ≤ 5

-- Use the same entropy charge for the heavy atoms as in USeq.flags.
private lemma flag_nonneg {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ z * Real.log z - z + 1 := by
  rcases hz.eq_or_lt with h | h
  · rw [← h]
    norm_num
  · have hl := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos h) h.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ h.ne'] at hl
    linarith only [hl]

private lemma flag_large {z : ℝ} (hz : 2 < z) :
    z ≤ 8 * (z * Real.log z - z + 1) := by
  have hp : 0 < z := by linarith only [hz]
  have ht : (5 : ℝ)/8 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have h := Real.log_le_sub_one_of_pos (div_pos (show (0 : ℝ) < 2 by norm_num) hp)
  rw [Real.log_div (by norm_num) hp.ne', le_sub_iff_add_le, le_div_iff₀ hp] at h
  linarith only [hz, h, mul_le_mul_of_nonneg_right ht hp.le]

private lemma flag_mass {N : ℕ} [NeZero N] (p : ZMod N → ℝ) (bad : Finset (ZMod N)) :
    (∑ i, if i ∈ bad then p i else 0) = ∑ i ∈ bad, p i := by
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

private lemma flag_cost {N : ℕ} [NeZero N] (p : ZMod N → ℝ)
    (pn : ∀ i, 0 ≤ p i) (pt : ∑ i, p i = 1)
    (bad : Finset (ZMod N)) (large : ∀ i ∈ bad, 2 < (N : ℝ) * p i) :
    (∑ i ∈ bad, p i) ≤ 8 * (∑ i, p i * Real.log (N * p i)) := by
  have np : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have total :
      (∑ i, ((N : ℝ) * (p i * Real.log (N * p i)) - N * p i + 1)) =
        (N : ℝ) * (∑ i, p i * Real.log (N * p i)) := by
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, pt,
      sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    ring
  refine le_of_mul_le_mul_left ?_ np
  calc
    _ = ∑ i, (N : ℝ) * (if i ∈ bad then p i else 0) := by
      rw [← mul_sum, flag_mass p bad]
    _ ≤ ∑ i, 8 * ((N : ℝ) * (p i * Real.log (N * p i)) - N * p i + 1) := by
      apply sum_le_sum
      intro i _
      by_cases hi : i ∈ bad
      · simpa only [if_pos hi, mul_assoc] using flag_large (large i hi)
      · rw [if_neg hi, mul_zero, ← mul_assoc]
        exact mul_nonneg (by norm_num) (flag_nonneg (mul_nonneg np.le (pn i)))
    _ = _ := by
      rw [← mul_sum, total]
      ring

private lemma cell_cost (p : ZMod N → ℝ) (hp : Law p)
    (S : Finset (ZMod N))
    (bad : ∀ i ∈ S, 2 < (N:ℝ)*p i ∨ p i * (N:ℝ)^2 < 1) :
    (∑ i ∈ S, p i) ≤ 8*(∑ i, p i*Real.log (N*p i)) + 1/(N:ℝ) := by
  classical
  let B := univ.filter fun i => 2 < (N:ℝ)*p i
  have fee := flag_cost p hp.1 hp.2 B (fun _ hi => (mem_filter.mp hi).2)
  have nh : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have price : (∑ _ : ZMod N, 1/(N:ℝ)^2) = 1/(N:ℝ) := by
    rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    field_simp
  calc
    _ = ∑ i, if i ∈ S then p i else 0 := (flag_mass p S).symm
    _ ≤ ∑ i, ((if i ∈ B then p i else 0) + 1/(N:ℝ)^2) := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ S
      · rw [if_pos hi]
        by_cases hb : i ∈ B
        · rw [if_pos hb]
          exact le_add_of_nonneg_right (by positivity)
        rw [if_neg hb, zero_add, le_div_iff₀ (by positivity : 0 < (N:ℝ)^2)]
        exact ((bad i hi).resolve_left (fun h => hb (mem_filter.mpr ⟨mem_univ _, h⟩))).le
      rw [if_neg hi]
      exact add_nonneg (by split; exact hp.1 i; exact le_rfl) (by positivity)
    _ ≤ _ := by
      rw [sum_add_distrib, flag_mass p B, price]
      exact add_le_add fee le_rfl

private lemma trim (p : ZMod N → ℝ) (hp : Law p) :
    ∃ (S : Finset (ZMod N)) (u : ZMod N → ℝ), Prepared p S u := by
  classical
  have np : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have nu : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from NeZero.pos N)
  let S := univ.filter fun i => 2 < (N:ℝ)*p i ∨ p i * (N:ℝ)^2 < 1
  have fee := cell_cost p hp S (fun _ hi => (mem_filter.mp hi).2)
  have good (i) (hi : i ∉ S) : (N:ℝ)*p i ≤ 2 ∧ 1 ≤ p i * (N:ℝ)^2 := by
    have h : ¬ (2 < (N:ℝ)*p i ∨ p i * (N:ℝ)^2 < 1) :=
      fun g => hi (mem_filter.mpr ⟨mem_univ _,g⟩)
    exact ⟨le_of_not_gt (not_or.mp h).1,le_of_not_gt (not_or.mp h).2⟩
  by_cases half : (∑ i ∈ S, p i) ≤ 1/2
  · let y (i : ZMod N) := if i ∈ S then (0:ℝ) else p i
    let a := ∑ i, y i
    have tot : a + (∑ i ∈ S, p i) = 1 := by
      unfold a
      rw [← flag_mass p S, ← sum_add_distrib]
      refine Eq.trans ?_ hp.2
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S <;> simp [y,hi]
    have sn : 0 ≤ ∑ i ∈ S, p i := sum_nonneg fun i _ => hp.1 i
    have ap : 0 < a := by linarith only [half,tot]
    have al : a ≤ 1 := by linarith only [sn,tot]
    have yn (i) : 0 ≤ y i := by
      unfold y
      split
      · exact le_rfl
      · exact hp.1 i
    refine ⟨S,fun i => y i / a, ⟨⟨fun i => div_nonneg (yn i) ap.le,?_⟩, ?_, ?_,
      ⟨a,ap.le,al,fun i => (mul_div_cancel₀ (y i) ap.ne').symm⟩, ?_, ?_⟩⟩
    · rw [← sum_div]
      exact div_self ap.ne'
    · intro i
      have cap : (N:ℝ)*y i ≤ 2 := by
        by_cases hi : i ∈ S
        · simp [y,hi]
        rw [show y i = p i from if_neg hi]
        exact (good i hi).1
      rw [← mul_div_assoc, div_le_iff₀ ap]
      linarith only [cap,tot,half]
    · intro i ui
      have hi : i ∉ S := by
        intro hi
        simp [y,hi] at ui
      rw [show y i = p i from if_neg hi,div_mul_eq_mul_div,le_div_iff₀ ap,one_mul]
      exact al.trans (good i hi).2
    · rw [div_eq_mul_one_div (2 : ℝ)]
      linarith only [fee,sn]
    · intro i hi
      linarith only [(good i hi).1]
  refine ⟨univ,unif,⟨uniform,flat,?_,⟨0,le_rfl,zero_le_one,?_⟩,?_,?_⟩⟩
  · intro i _
    unfold unif
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ np,one_mul,sq]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right nu np.le
  · intro i
    simp
  · rw [hp.2]
    rw [div_eq_mul_one_div (2 : ℝ)]
    linarith only [fee,not_le.mp half]
  · intro i hi
    exact (hi (mem_univ i)).elim

lemma prepare :
    ∃ (B : (ZMod N → ℝ) → Finset (ZMod N)) (u : (ZMod N → ℝ) → ZMod N → ℝ),
      ∀ p, Law p → Prepared p (B p) (u p) := by
  classical
  have h (p : ZMod N → ℝ) :
      ∃ (S : Finset (ZMod N)) (v : ZMod N → ℝ), Law p → Prepared p S v := by
    by_cases hp : Law p
    · obtain ⟨S,v,ok⟩ := trim p hp
      exact ⟨S,v,fun _ => ok⟩
    exact ⟨∅,unif,fun h => (hp h).elim⟩
  choose B u ok using h
  exact ⟨B,u,ok⟩

end UCell
end

section
namespace UCell
open Finset USeq USparse UHyper
variable {N D : ℕ} [NeZero N] {s b a c : ℝ} {p q u v : ZMod N → ℝ}

private noncomputable def level (p f : ZMod N → ℝ) (s : ℝ) :=
  (∑ i, p i * (f i)^s)^(1/s)

private lemma avg_le (hp : Law p) (lo : 1 < s) {f : ZMod N → ℝ} (fn : ∀ i, 0 ≤ f i) :
    ∑ i, p i * f i ≤ level p f s :=
  Real.arith_mean_le_rpow_mean univ p f (fun i _ => hp.1 i) hp.2 (fun i _ => fn i) lo.le

private lemma factor (p q f g : ZMod N → ℝ) :
    (∑ i, ∑ j, p i * q j * f i * g j) = (∑ i, p i * f i) * (∑ j, q j * g j) := by
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

private lemma independent (lo : 1 < s) (pp : Law p) (qq : Law q) :
    HC p q (fun i j => p i * q j) s := by
  intro f g fn gn
  rw [factor]
  have h := avg_le pp lo fn
  have t : 0 ≤ ∑ i, p i * f i := sum_nonneg fun i _ => mul_nonneg (pp.1 i) (fn i)
  exact mul_le_mul h (avg_le qq lo gn)
    (sum_nonneg fun j _ => mul_nonneg (qq.1 j) (gn j)) (t.trans h)

-- Collapse the good part to one point carrying its conditional power mean.
private lemma lift_mean (lo : 1 < s) (pp : Law p) (hu : Law u)
    (an : 0 ≤ a) (au : ∀ i, a*u i ≤ p i)
    (f : ZMod N → ℝ) (fn : ∀ i, 0 ≤ f i) :
    0 ≤ (∑ i, p i * f i) + a * (level u f s - ∑ i, u i * f i) ∧
      (∑ i, p i * f i) + a * (level u f s - ∑ i, u i * f i) ≤ level p f s := by
  let w (o : Option (ZMod N)) := o.elim a (fun i => p i - a*u i)
  let z (o : Option (ZMod N)) := o.elim (level u f s) f
  have nn : 0 ≤ ∑ i, u i * (f i)^s :=
    sum_nonneg fun i _ => mul_nonneg (hu.1 i) (Real.rpow_nonneg (fn i) _)
  have wn (o) : 0 ≤ w o := by
    cases o with
    | none => exact an
    | some i => exact sub_nonneg.mpr (au i)
  have zn (o) : 0 ≤ z o := by
    cases o with
    | none => exact Real.rpow_nonneg nn _
    | some i => exact fn i
  have wt : ∑ o, w o = 1 := by
    rw [Fintype.sum_option]
    change a + (∑ i, (p i - a*u i)) = 1
    rw [sum_sub_distrib, ← mul_sum, pp.2, hu.2]
    ring
  have moment : level u f s ^ s = ∑ i, u i * (f i)^s := by
    unfold level
    rw [one_div, Real.rpow_inv_rpow nn (zero_lt_one.trans lo).ne']
  have m1 : (∑ o, w o * z o) =
      (∑ i, p i * f i) + a * (level u f s - ∑ i, u i * f i) := by
    rw [Fintype.sum_option]
    change a * level u f s + (∑ i, (p i - a*u i) * f i) = _
    simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
    ring
  have ms : (∑ o, w o * (z o)^s) = ∑ i, p i * (f i)^s := by
    rw [Fintype.sum_option]
    change a * level u f s ^ s + (∑ i, (p i - a*u i) * (f i)^s) = _
    rw [moment]
    simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
    ring
  have bound := Real.arith_mean_le_rpow_mean univ w z
    (fun i _ => wn i) wt (fun i _ => zn i) lo.le
  rw [ms] at bound
  rw [← m1]
  exact ⟨sum_nonneg fun i _ => mul_nonneg (wn i) (zn i), bound⟩

private lemma scaled_le (au : ∀ i, a*u i ≤ p i) {f : ZMod N → ℝ} (fn : ∀ i, 0 ≤ f i) :
    a * (∑ i, u i * f i) ≤ ∑ i, p i * f i := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (au i) (fn i)

private lemma scalar {P Q A B U V Z : ℝ} (an : 0 ≤ a) (cn : 0 ≤ c)
    (pa : a*A ≤ P) (qb : c*B ≤ Q) (left : A ≤ U) (right : B ≤ V) (hh : Z ≤ U*V) :
    P*Q + a*c*(Z - A*B) ≤ (P + a*(U-A)) * (Q + c*(V-B)) := by
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg an cn),
    mul_nonneg (sub_nonneg.mpr pa) (mul_nonneg cn (sub_nonneg.mpr right)),
    mul_nonneg (sub_nonneg.mpr qb) (mul_nonneg an (sub_nonneg.mpr left))]

private lemma splice (lo : 1 < s) (pp : Law p) (qq : Law q) (hu : Law u) (hv : Law v)
    (an : 0 ≤ a) (cn : 0 ≤ c) (au : ∀ i, a*u i ≤ p i) (cv : ∀ j, c*v j ≤ q j)
    (M : ZMod N → ZMod N → ℝ) (hc : HC u v M s) :
    HC p q (fun i j => p i*q j + a*c*(M i j - u i*v j)) s := by
  intro f g fn gn
  have lf := lift_mean lo pp hu an au f fn
  have rg := lift_mean lo qq hv cn cv g gn
  have bound := scalar an cn (scaled_le au fn) (scaled_le cv gn)
    (avg_le hu lo fn) (avg_le hv lo gn) (hc f g fn gn)
  refine le_trans ?_ (mul_le_mul lf.2 rg.2 rg.1 (lf.1.trans lf.2))
  refine le_trans (le_of_eq ?_) bound
  have dist (i j) :
      (p i*q j + a*c*(M i j - u i*v j)) * f i * g j =
      p i*q j * f i * g j + a*c*(M i j * f i * g j - u i*v j * f i * g j) := by ring
  simp only [dist, sum_add_distrib, ← mul_sum, sum_sub_distrib, factor]

private lemma marked_zero (an : 0 ≤ a) (x : ZMod N → ℝ) (xn : ∀ i, 0 ≤ x i)
    (z : a * (∑ i, x i) = 0) (i : ZMod N) : a * x i = 0 := by
  have h : x i ≤ ∑ j, x j := single_le_sum (fun j _ => xn j) (mem_univ i)
  exact le_antisymm ((mul_le_mul_of_nonneg_left h an).trans_eq z) (mul_nonneg an (xn i))

lemma couple {S T : Finset (ZMod N)}
    (dp : 0 < D) (bp : 0 < b) (bs : b ≤ 1/20000) (lo : 1 < s) (hi : s < 2)
    (lim : 800*b ≤ (s-1)*(N:ℝ)^(2*(s-2))) (r : Fin D → ZMod N)
    (pp : Law p) (qq : Law q) (hu : Prepared p S u) (hv : Prepared q T v) :
    ∃ L : ZMod N → ZMod N → ℝ, (∀ i j, 0 ≤ L i j) ∧
      (∀ i, ∑ j, L i j = p i) ∧ (∀ j, ∑ i, L i j = q j) ∧ HC p q L s ∧
      (∀ i j, i ∈ S ∨ j ∈ T → L i j = p i*q j) ∧
      (Tests b r (testFn u v (fun _ _ => 0)) →
        ∀ i ∉ S, ∀ j ∉ T, L i j ≠ 0 → ∃ h, r h = i+j) := by
  classical
  by_cases good : Tests b r (testFn u v (fun _ _ => 0))
  swap
  · refine ⟨fun i j => p i*q j, fun i j => mul_nonneg (pp.1 i) (qq.1 j), ?_, ?_,
      independent lo pp qq, fun _ _ _ => rfl, fun h => (good h).elim⟩
    · intro i
      rw [← mul_sum,qq.2,mul_one]
    · intro j
      rw [← sum_mul,pp.2,one_mul]
  have nb : (0:ℝ) ≤ N*b := by positivity
  obtain ⟨M,mn,mz,mr,mc,mix⟩ := USeq.exactWeights dp bp bs r u v (fun _ _ => 0)
    hu.law.1 hv.law.1 hu.law.2 hv.law.2 hu.cap hv.cap
    (fun _ _ => ⟨le_rfl,zero_le_one⟩) (fun _ => by simpa using nb) (fun _ => by simpa using nb) good
  have nh : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from NeZero.pos N)
  have hc := UHyper.of_mixing lo hi nh u v M hu.law.1 hv.law.1 mn hu.law.2 hv.law.2
    mr mc hu.atom hv.atom (show 0 ≤ 800*b by positivity) lim mix
  obtain ⟨a,an,_,da⟩ := hu.mass
  obtain ⟨c,cn,_,dc⟩ := hv.mass
  have au (i) : a*u i ≤ p i := by
    rw [← da]
    split
    · exact pp.1 i
    · exact le_rfl
  have cv (j) : c*v j ≤ q j := by
    rw [← dc]
    split
    · exact qq.1 j
    · exact le_rfl
  let L i j := p i*q j + a*c*(M i j - u i*v j)
  refine ⟨L, ?_, ?_, ?_, splice lo pp qq hu.law hv.law an cn au cv M hc, ?_, ?_⟩
  · intro i j
    have h := mul_le_mul (au i) (cv j) (mul_nonneg cn (hv.law.1 j)) (pp.1 i)
    unfold L
    linarith only [h,mul_nonneg (mul_nonneg an cn) (mn i j)]
  · intro i
    simp only [L, sum_add_distrib, ← mul_sum, sum_sub_distrib, mr, qq.2,
      hv.law.2, mul_one, sub_self, mul_zero, add_zero]
  · intro j
    simp only [L, sum_add_distrib, ← mul_sum, ← sum_mul, sum_sub_distrib, mc, pp.2,
      hu.law.2, one_mul, sub_self, mul_zero, add_zero]
  · intro i j mark
    unfold L
    rcases mark with h | h
    · have z : a*u i = 0 := by rw [← da,if_pos h]
      have t := marked_zero an (M i) (mn i) (by rw [mr,z]) j
      linear_combination c*t - c*v j*z
    · have z : c*v j = 0 := by rw [← dc,if_pos h]
      have t := marked_zero cn (fun k => M k j) (fun k => mn k j) (by rw [mc,z]) i
      linear_combination a*t - a*u i*z
  · intro _ i hiS j hjT nz
    apply (mz i j ?_).2
    intro z
    have ap : p i = a*u i := by simpa only [if_neg hiS] using da i
    have cq : q j = c*v j := by simpa only [if_neg hjT] using dc j
    apply nz
    unfold L
    rw [ap,cq,z]
    ring

end UCell
end


namespace UPath
open Finset USeq USparse UHyper
open scoped Classical
variable {n N J D : ℕ} [NeZero N] {s b : ℝ}

lemma flagged (X : Finset (Row n N)) (xn : X.Nonempty)
    (mass : Real.log ((N:ℝ)^n / X.card) ≤ J+1) (le : n ≤ N)
    (B : (ZMod N → ℝ) → Finset (ZMod N)) (u : (ZMod N → ℝ) → ZMod N → ℝ)
    (ok : ∀ p, Law p → UCell.Prepared p (B p) (u p)) :
    ∃ p : Fin n → Row n N → ZMod N → ℝ, Past p ∧ (∀ i x, Law (p i x)) ∧
      wt p = uniformOn X ∧
      ∑ x, uniformOn X x * ((flags B p x).card:ℝ) ≤ 18*(J+1 : ℝ) := by
  obtain ⟨p,pn,pt,hp,pos,ent,tot,mean⟩ := chain X xn
  have law (i x) : Law (p i x) := ⟨pn i x,pt i x⟩
  refine ⟨p,hp,law,recover X xn p pn pt hp pos mean,?_⟩
  rw [usum]
  have np : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have xp : (0:ℝ) < X.card := by exact_mod_cast card_pos.mpr xn
  apply (div_le_iff₀ xp).mpr
  unfold flags
  rw [tot (fun _ => B)]
  have fee : (n:ℝ)*(2/N) ≤ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ np]
    linarith only [show (n:ℝ) ≤ N by exact_mod_cast le]
  calc
    _ ≤ ∑ x ∈ X, ∑ i, (16 * (∑ j, p i x j * Real.log (N * p i x j)) + 2/N) :=
      sum_le_sum fun x _ => sum_le_sum fun i _ => (ok _ (law i x)).cost
    _ = 16*(X.card * Real.log ((N:ℝ)^n/X.card)) + X.card * (n*(2/(N:ℝ))) := by
      simp only [sum_add_distrib,← mul_sum, ent, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have jm : 0 ≤ (J:ℝ)*X.card := by positivity
      linarith only [mul_le_mul_of_nonneg_left mass xp.le, mul_le_mul_of_nonneg_left fee xp.le,jm]

structure Kernel (B : (ZMod N → ℝ) → Finset (ZMod N)) (u : (ZMod N → ℝ) → ZMod N → ℝ)
    (b s : ℝ) (r : Fin D → ZMod N) (p q : ZMod N → ℝ)
    (L : ZMod N → ZMod N → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ L i j
  row : ∀ i, ∑ j, L i j = p i
  col : ∀ j, ∑ i, L i j = q j
  hc : HC p q L s
  indep : ∀ i j, i ∈ B p ∨ j ∈ B q → L i j = p i*q j
  shifts : Tests b r (testFn (u p) (u q) (fun _ _ => 0)) →
        ∀ i ∉ B p, ∀ j ∉ B q, L i j ≠ 0 → ∃ h, r h = i+j

lemma kernels (B : (ZMod N → ℝ) → Finset (ZMod N)) (u : (ZMod N → ℝ) → ZMod N → ℝ)
    (ok : ∀ p, Law p → UCell.Prepared p (B p) (u p))
    (dp : 0 < D) (bp : 0 < b) (bs : b ≤ 1/20000) (lo : 1 < s) (hi : s < 2)
    (lim : 800*b ≤ (s-1)*(N:ℝ)^(2*(s-2))) (r : Fin D → ZMod N) :
    ∃ L : (ZMod N → ℝ) → (ZMod N → ℝ) → ZMod N → ZMod N → ℝ,
      ∀ p q, Law p → Law q → Kernel B u b s r p q (L p q) := by
  have each (p q : ZMod N → ℝ) : ∃ M, Law p → Law q → Kernel B u b s r p q M := by
    by_cases h : Law p ∧ Law q
    · obtain ⟨M,a,c,d,e,f,g⟩ := UCell.couple dp bp bs lo hi lim r h.1 h.2 (ok p h.1) (ok q h.2)
      exact ⟨M,fun _ _ => ⟨a,c,d,e,f,g⟩⟩
    exact ⟨0,fun hp hq => (h ⟨hp,hq⟩).elim⟩
  choose L legal using each
  exact ⟨L,legal⟩
end UPath


open Finset

theorem ulam_marked_coupling {n N J D : ℕ} [NeZero N] {b s : ℝ}
    (le : n ≤ N) (dp : 0 < D) (bp : 0 < b) (bs : b ≤ 1/20000)
    (cost : 96*(n:ℝ)*N < Real.exp ((D:ℝ)*b^2/1024))
    (lo : 1 < s) (hi : s < 2) (gain : 800*b ≤ (s-1)*(N:ℝ)^(2*(s-2)))
    (X Y : Finset (Fin n → ZMod N)) (xn : X.Nonempty) (yn : Y.Nonempty)
    (mass : Real.log ((N:ℝ)^n/X.card) ≤ J+1) (full : Real.log ((N:ℝ)^n/Y.card) ≤ J+1) :
    let P := fun x => if x ∈ X then (1:ℝ)/X.card else 0
    let Q := fun y => if y ∈ Y then (1:ℝ)/Y.card else 0
    let cap := fun (S T : (Fin n → ZMod N) → Finset (Fin n))
        (W : (Fin n → ZMod N) → (Fin n → ZMod N) → ℝ) (U : (Fin n → ZMod N) → ℝ) =>
      ∀ x I, I ⊆ S x → ∀ Z : Finset (Fin n → ZMod N),
        (∀ y ∈ Z, ∀ i ∈ I, i ∉ T y) →
        (∀ y ∈ Z, ∀ z ∈ Z, ∀ i ∈ I, y i = z i) →
        (∑ y ∈ Z, W x y) ≤ U x * (5 / (N:ℝ))^I.card
    ∃ (r : Fin D → ZMod N) (E F : Finset (Fin n → ZMod N))
        (S T : (Fin n → ZMod N) → Finset (Fin n))
        (W : (Fin n → ZMod N) → (Fin n → ZMod N) → ℝ),
      8*E.card ≤ X.card ∧ 8*F.card ≤ Y.card ∧
      (∑ x, P x * ((S x).card:ℝ)) ≤ 18*(J+1:ℝ) ∧
      (∑ y, Q y * ((T y).card:ℝ)) ≤ 18*(J+1:ℝ) ∧
      (∀ x y, 0 ≤ W x y) ∧ (∀ x, ∑ y, W x y = P x) ∧ (∀ y, ∑ x, W x y = Q y) ∧
      UHyper.HC P Q W s ∧ cap S T W P ∧ cap T S (fun y x => W x y) Q ∧
      ∀ x ∈ X, x ∉ E → ∀ y ∈ Y, y ∉ F → W x y ≠ 0 →
        ∀ i ∉ S x ∪ T y, ∃ h, r h = x i + y i := by
  classical
  obtain ⟨B,u,ok⟩ := UCell.prepare (N := N)
  obtain ⟨p,hp,pl,pe,ps⟩ := UPath.flagged X xn mass le B u ok
  obtain ⟨q,hq,ql,qe,qs⟩ := UPath.flagged Y yn full le B u ok
  have vp (i x) := ok _ (pl i x)
  have vq (i y) := ok _ (ql i y)
  obtain ⟨r,E,F,ex,fy,good⟩ := UPath.choosePair X Y xn yn
    (fun i x => u (p i x)) (fun i y => u (q i y))
    (fun i x => (vp i x).law) (fun i x => (vp i x).cap)
    (fun i y => (vq i y).law) (fun i y => (vq i y).cap) bp bs cost
  obtain ⟨L,legal⟩ := UPath.kernels B u ok dp bp bs lo hi gain r
  have h (i x y) := legal _ _ (pl i x) (ql i y)
  have np : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have flat (p : ZMod N → ℝ) (hp : USeq.Law p) (a) (ha : a ∉ B p) : p a ≤ 5/N :=
    (le_div_iff₀ np).mpr (by rw [mul_comm]; exact (ok p hp).bound a ha)
  obtain ⟨rows,lr⟩ := UPath.charge p q L B hq (fun i x => (pl i x).1)
    (fun i x y => (h i x y).nn) (fun i x y => (h i x y).row)
    (fun i x y a c ha hc => by
      rw [(h i x y).indep a c (.inl ha)]
      exact mul_le_mul_of_nonneg_left (flat _ (ql i y) c hc) ((pl i x).1 a))
  obtain ⟨cols,rl⟩ := UPath.charge q p (fun v w c a => L w v a c) B hp
    (fun i y => (ql i y).1) (fun i y x c a => (h i x y).nn a c)
    (fun i y x => (h i x y).col)
    (fun i y x c a hc ha => by
      rw [(h i x y).indep a c (.inr hc), mul_comm]
      exact mul_le_mul_of_nonneg_left (flat _ (pl i x) a ha) ((ql i y).1 c))
  have hc := UPath.sequential p q L (zero_lt_one.trans lo) hp hq
    (fun i x => (pl i x).1) (fun i y => (ql i y).1)
    (fun i x y => (h i x y).nn) (fun i x y => (h i x y).hc)
  rw [pe] at rows lr hc
  rw [qe] at cols rl hc
  refine ⟨r,E,F,UPath.flags B p,UPath.flags B q,UPath.joint p q L,ex,fy,ps,qs,
    fun x y => prod_nonneg fun i _ => (h i x y).nn _ _,rows,cols,hc,lr,rl,?_⟩
  intro x hx xe y hy yf nz i hi
  have ne : L (p i x) (q i y) (x i) (y i) ≠ 0 :=
    fun eq => nz (prod_eq_zero (mem_univ i) eq)
  exact (h i x y).shifts (good x hx xe y hy yf i) _
    (fun m => hi (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,m⟩))) _
    (fun m => hi (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,m⟩))) ne
