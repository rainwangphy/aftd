import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainWindowAverage
import AFTD.Kb.Tcs.BalancedChainScaleSelection
import AFTD.Kb.Tcs.BalancedChainLocalLaw
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.BalancedChainLocalLosses
import AFTD.Kb.Tcs.BalancedChainEditedWindow
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# balanced_chain_window_gaps

Topic: combinatorics   Node: 08e30c25a984

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444. The size gap in §7 of arXiv:2612.39219. Finite sign edits and counts of paths through central even layers.

For positive integers C,E there is a bound M with the following property. Take a finite collection Γ of signings with balanced paths within the larger collection Ω, under product weights with probabilities between one quarter and three quarters. Suppose the weighted population in Ω at each height of absolute value at most 2Q+4 is at most CU, for Q=8M and U>0. For any ball size cap P there is a valid choice of scales under M with the six small differences in BCWindow.gaps. These concern distances from the path, the time a label is first seen, local widths and counts of incoming times.
-/

namespace BCWindow
open Finset
variable {n : ℕ}

def regular (p : Fin n → ℝ) (Ω G : Family n) (Q C : ℕ) (U : ℝ) : Prop :=
  ∀ j : ℤ, |j| ≤ 2*(Q:ℤ)+4 → wt p Ω (fun Z => (pop G Z j).card) ≤ C*U

def agreement (p : Fin n → ℝ) (Ω G : Family n) (Q P M E : ℕ) (U : ℝ) : Prop :=
  ∀ F : Face n → Face n → ℕ, (∀ y ∈ G, ∀ Z, F y Z ≤ P*Q + P*2 + 1) →
    (∀ y ∈ G, ∃ W : Face n, W.card ≤ P*Q + P*2 + 1 ∧
        ∀ X Y, X ∩ W = Y ∩ W → F y X = F y Y) →
    ∀ j : ℤ, |j| ≤ 2*(Q:ℤ)+4 →
    wt p Ω (fun Z => stat G Z j F) ≤
      2 * wt p Ω (fun Z => stat G Z 0 F) + U/((E:ℝ)*M)

variable {p : Fin n → ℝ} {Ω Γ G : Family n} {Q C : ℕ} {U : ℝ}

lemma regular.subset (W : regular p Ω G Q C U) (hp : Proper p) (sub : Γ ⊆ Ω) :
    regular p Γ G Q C U :=
  fun j hj => (wt_restrict hp sub _).trans (W j hj)

lemma regular.prev (W : regular p Ω G Q C U) (hp : Proper p) (j : ℤ) (hj : |j| ≤ 1) :
    wt p Ω (fun Z => (earlier G Z j).card) ≤ 3*(C:ℝ)*U := by
  have := abs_le.mp hj
  unfold earlier
  refine (wt_union hp _ (fun Z => pop G Z (j-1) ∪ pop G Z j)
      (fun Z => pop G Z (j+1))).trans ?_
  refine le_trans (add_le_add (wt_union hp _ (fun Z => pop G Z (j-1))
    (fun Z => pop G Z j)) (W (j+1) (by rw [abs_le]; omega))) ?_
  exact (add_le_add (add_le_add (W (j-1) (by rw [abs_le]; omega)) (W j (by omega))) le_rfl).trans
    (by apply le_of_eq; ring)

lemma regular.load (W : regular p Ω G Q C U) (hp : Proper p) (T : Finset ℤ)
    (H : ℕ) (hH : H ≤ 2*Q+4) :
    wt p Ω (fun Z => BCWindow.load G Z T H) ≤ (2*(H:ℝ)+1)*C*U := by
  refine (wt_mono hp (fun Z _ => load_count G Z T H)).trans ?_
  refine (wt_sum_le (Icc (-(H:ℤ)) (H:ℤ)) (fun Z j => (pop G Z j).card)
    (C*U) (fun j hj => W j ((abs_le.mpr (mem_Icc.mp hj)).trans (by omega)))).trans ?_
  have eq : (Icc (-(H:ℤ)) (H:ℤ)).card = 2*H+1 := by rw [Int.card_Icc]; omega
  rw [eq]
  push_cast
  apply le_of_eq
  ring

lemma regular.cum (W : regular p Ω G Q C U) (hp : Proper p)
    (X : Face n → ℤ → Face n) (T : Finset ℤ) (h : ℕ) :
    wt p Ω (fun Z => cumulative G Z (X Z) T h) ≤ 8*(C:ℝ)*U := by
  refine (wt_mono hp (fun Z _ => cum_bound G Z (X Z) T h)).trans ?_
  rw [wt_mul,wt_add]
  norm_num
  linarith only [W (-1) (by rw [abs_le]; omega),W.prev hp (-1) (by rw [abs_le]; omega)]

lemma regular.q (W : regular p Ω G Q C U) (hp : Proper p) (P A : ℕ) :
    wt p Ω (fun Z => stat G Z 0 (qLoss G Q P 0 A)) ≤ C*U := by
  refine le_trans (wt_mono hp ?_) (W 0 (by rw [abs_le]; omega))
  intro Z _
  rw [← width]
  exact sum_le_sum fun y _ => ((balanced_chain_local_losses G Q P 0 A 0 0 y).1 Z).1

lemma regular.m (W : regular p Ω G Q C U) (hp : Proper p) (hq : 4 ≤ Q) (P A B : ℕ) :
    wt p Ω (fun Z => stat G Z 0 (mLoss G Q P A 0 B)) ≤ 6*(A:ℝ)*C*U := by
  have hh (Z : Face n) : stat G Z 0 (mLoss G Q P A 0 B) ≤ 2*((earlier G Z 0).card*A) := by
    refine le_trans ?_ (edge_count G Z 0 Q A hq)
    rw [sum_filter]
    refine sum_le_sum fun y _ => ?_
    unfold mLoss
    split
    next h => rw [if_pos h.2]; exact card_filter_le _ _
    next => exact Nat.zero_le _
  refine (wt_mono hp (fun Z _ => hh Z)).trans ?_
  rw [wt_mul,wt_mul']
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (W.prev hp 0 (by rw [abs_le]; omega)) (Nat.cast_nonneg A))
    (Nat.cast_nonneg 2)) ?_
  push_cast
  apply le_of_eq
  ring

def layers (p : Fin n → ℝ) (Ω G : Family n) (f : ℕ → ℕ → Face n → Face n → ℕ)
    (a b : ℕ) := wt p Ω (fun Z => stat G Z 0 (f a b))

def partitioned (f : ℕ → ℕ → Face n → Face n → ℕ) : Prop :=
  (∀ a b, a ≤ b → ∀ y Z, f a b y Z + f 0 a y Z = f 0 b y Z) ∧
  (∀ a b, b ≤ a → ∀ y Z, f a b y Z = 0)

lemma q_split (G : Family n) (Q P : ℕ) : partitioned (qLoss G Q P) := by
  constructor
  · intro a b h y Z
    unfold qLoss
    split_ifs <;> omega
  · intro a b h y Z
    unfold qLoss
    split_ifs <;> omega

lemma m_split (G : Family n) (Q P A : ℕ) : partitioned (mLoss G Q P A) := by
  constructor
  · intro a b h y Z
    unfold mLoss
    split
    next =>
      simp only [card_filter,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      split_ifs <;> omega
    next => rfl
  · intro a b h y Z
    unfold mLoss
    split
    next =>
      refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx => ?_)
      obtain ⟨_,l,u⟩ := mem_filter.mp hx
      omega
    next => rfl

variable {f : ℕ → ℕ → Face n → Face n → ℕ}

lemma partitioned.add (h : partitioned f) (p : Fin n → ℝ) (Ω G : Family n)
    {a b : ℕ} (le : a ≤ b) :
    layers p Ω G f a b + layers p Ω G f 0 a = layers p Ω G f 0 b := by
  unfold layers
  rw [← wt_add]
  congr 1
  funext Z
  unfold stat
  rw [← sum_add_distrib]
  exact sum_congr rfl fun y _ => h.1 a b le y Z

lemma partitioned.mono (h : partitioned f) (hp : Proper p) (Ω G : Family n) :
    Monotone (layers p Ω G f 0) := by
  intro a b le
  rw [← h.add p Ω G le]
  exact le_add_of_nonneg_left (wt_nn hp _ _)

lemma partitioned.gap (h : partitioned f) (p : Fin n → ℝ) (Ω G : Family n)
    {a b : ℕ} {u : ℝ} (nn : 0 ≤ u)
    (d : layers p Ω G f 0 b - layers p Ω G f 0 a ≤ u) :
    layers p Ω G f a b ≤ u := by
  rcases le_total a b with l|l
  · rw [← h.add p Ω G l,add_sub_cancel_right] at d
    exact d
  simpa [layers,wt,stat,h.2 a b l] using nn
end BCWindow

namespace BCWindow
open Finset
variable {n : ℕ}

def around (p : Fin n → ℝ) (Γ G : Family n) (X : Face n → ℤ → Face n) (N H r : ℕ) :=
  wt p Γ (fun Z => tube G Z (X Z) (times N) H r)

def history (p : Fin n → ℝ) (Γ G : Family n) (X : Face n → ℤ → Face n) (N r : ℕ) :=
  wt p Γ (fun Z => cumulative G Z (X Z) (times N) r)

def gaps (p : Fin n → ℝ) (Ω Γ G : Family n) (X : Face n → ℤ → Face n)
    (N Q P M E : ℕ) (U : ℝ) (c : Scale) : Prop :=
  c.gaps E U (around p Γ G X N 0) (history p Γ G X N)
    (layers p Ω G (qLoss G Q P) 0) (fun A => layers p Ω G (mLoss G Q P A) 0)
    (fun H => around p Γ G X N (min H M))

lemma regular.tube {p : Fin n → ℝ} {Γ G : Family n} {Q C : ℕ} {U : ℝ}
    (W : regular p Γ G Q C U) (hp : Proper p) (X : Face n → ℤ → Face n)
    (N H M : ℕ) (q : Q = 8*M) (up : 0 < U) :
    potential ((2*(H:ℝ)+1)*C*U) (around p Γ G X N (min H M)) := by
  apply wt_potential hp (fun Z => BCWindow.tube G Z (X Z) (times N) (min H M))
    (fun Z _ => tube_mono _ _ _ _ _)
  intro i
  refine (wt_mono hp (fun Z _ => tube_le G Z (X Z) (times N) (min H M) i)).trans ?_
  refine (W.load hp (times N) (min H M) (by omega)).trans ?_
  apply mul_le_mul_of_nonneg_right _ up.le
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg C)
  gcongr
  exact min_le_left _ _

end BCWindow

open BCWindow in
set_option maxHeartbeats 1500000 in
theorem balanced_chain_window_gaps (C E : ℕ) (cp : 0 < C) (ep : 0 < E) :
    ∃ M ≥ 1, ∀ (n N Q P : ℕ) (p : Fin n → ℝ) (Ω Γ G : Family n)
      (X : Face n → ℤ → Face n) (U : ℝ), Q = 8*M → 0 < U → BCWindow.Proper p →
      Γ ⊆ Ω → (∀ Z ∈ Γ, BCWindow.path G Z N (3*N-3) (X Z)) → regular p Ω G Q C U →
      ∃ c : Scale, c.bounded M ∧ c.valid C E ∧ gaps p Ω Γ G X N Q P M E U c := by
  obtain ⟨M,hm,sel⟩ := balanced_chain_scale_selection C E cp ep
  refine ⟨M,hm,?_⟩
  intro n N Q P p Ω Γ G X U q up hp sub paths W
  have V := W.subset hp sub
  refine sel U up (around p Γ G X N 0) (history p Γ G X N)
    (layers p Ω G (qLoss G Q P) 0) (fun A => layers p Ω G (mLoss G Q P A) 0)
    (fun H => around p Γ G X N (min H M)) ?_ ?_ ?_ ?_ (fun H => V.tube hp X N H M q up)
  · simpa using V.tube hp X N 0 M q up
  · exact wt_potential hp (fun Z => cumulative G Z (X Z) (times N))
      (fun Z h => cum_mono _ _ _ _ (paths Z h).1) (V.cum hp X (times N))
  · exact ⟨(q_split G Q P).mono hp Ω G,wt_nn hp _ _,W.q hp P⟩
  · intro A
    exact ⟨(m_split G Q P A).mono hp Ω G,wt_nn hp _ _,W.m hp (by omega) P A⟩
