import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainWindowCharges
import AFTD.Kb.Tcs.BalancedChainWindowAverage
import AFTD.Kb.Tcs.BalancedChainLocalLaw
import AFTD.Kb.Tcs.BalancedChainWindowGaps
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.BalancedChainEditedWindow
import AFTD.Kb.Tcs.BalancedChainScaleSelection
import AFTD.Kb.Tcs.BalancedChainLocalLosses
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.BalancedChainWindowFailures

/-!
# balanced_chain_window_barrier

Topic: combinatorics   Node: 50c7af8ea2c6

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444. The size gap in §7 of arXiv:2612.39219. Finite sign edits and counts of paths through central even layers.

Fix natural C,D,B. For all sufficiently large d put n=2d and N=⌈d/4⌉. Take a product law with probabilities in [1/4,3/4] giving the d-slice mass u with Dnu≥1. Let G consist of at most Cn² even sets of sizes between n/4 and 3n/4. If on the d-slice the weighted number of exactly bisected members of G is at most Bnu, no subset of the slice of mass at least u/4 admits increasing paths of bisected members of G at all even ranks 2t for N≤t≤3N−3.
-/

/-
Five exclusions each cost at most U/E in weighted start count.
Use the band load for excessive width, and sum all balls of radius r
along the reference path for excessive marks and ball size. Each marked
site belongs to a difference of at most r sites. For row and occurrence
caps use the deterministic window counts, bounding earlier populations
by a union of three adjacent height populations. Thus the site count
costs 2(1+3) times the uniform single-height bound per tested height.
-/

namespace BCWindow
open Finset
variable {n : ℕ}

lemma wt_scaled_cap {a b d E : ℕ} {U : ℝ} {p : Fin n → ℝ} {Γ : Family n}
    {f g : Face n → ℕ} (hp : Proper p) (ep : 0 < E) (up : 0 < U)
    (pos : 0 < a) (h : ∀ Z ∈ Γ, a * f Z ≤ b * g Z)
    (cost : wt p Γ g ≤ (d:ℝ)*U) (scale : E*b*d ≤ a) :
    wt p Γ f ≤ U/E := by
  refine wt_cap hp pos (by positivity) h cost ?_
  rw [← mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr ep : (0:ℝ) < E)]
  calc
    _ = ((E*b*d : ℕ) : ℝ) * U := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr scale) up.le

lemma wt_adjacent_three {p : Fin n → ℝ} (hp : Proper p) (Γ G : Family n)
    (j : ℤ) (u : ℝ)
    (prev : wt p Γ (fun Z => (pop G Z (j-1)).card) ≤ u)
    (curr : wt p Γ (fun Z => (pop G Z j).card) ≤ u)
    (next' : wt p Γ (fun Z => (pop G Z (j+1)).card) ≤ u) :
    wt p Γ (fun Z => (earlier G Z j).card) ≤ 3*u := by
  have left := wt_union hp Γ (fun Z => pop G Z (j-1)) (fun Z => pop G Z j)
  have both := wt_union hp Γ (fun Z => pop G Z (j-1) ∪ pop G Z j) (fun Z => pop G Z (j+1))
  unfold earlier
  linarith only [left,both,prev,curr,next']

set_option maxHeartbeats 1200000 in
lemma wt_radius {N C Q : ℕ} {p : Fin n → ℝ} {G Γ : Family n} {U : ℝ}
    (hp : Proper p) (X : Face n → ℤ → Face n)
    (paths : ∀ Z ∈ Γ, path G Z N (3*N-3) (X Z))
    (W : ∀ j : ℤ, |j| ≤ 2*(Q:ℤ)+4 → wt p Γ (fun Z => (pop G Z j).card) ≤ (C:ℝ)*U)
    (r : ℕ) (hr : r ≤ 2*Q+4) :
    wt p Γ (fun Z => ∑ t ∈ times N, (ball G (X Z t) r).card) ≤
      (((2*r+1)^2*C : ℕ):ℝ)*U := by
  let I := Icc (-(r:ℤ)) (r:ℤ)
  have ic : I.card = 2*r+1 := by
    unfold I
    rw [Int.card_Icc]
    omega
  have cost := wt_sum_le (p := p) (Ω := Γ) I
    (fun Z j => (pop G Z j).card) ((C:ℝ)*U)
    (fun j hj => W j (by
      have h := mem_Icc.mp hj
      rw [abs_le]
      omega))
  calc
    _ ≤ wt p Γ (fun Z => (2*r+1) * ∑ j ∈ I, (pop G Z j).card) := by
      apply wt_mono hp
      intro Z hz
      refine ball_count G Z (X Z) (times N) r ?_
      intro t ht
      obtain ⟨l,h⟩ := mem_Icc.mp ht
      obtain ⟨tm,lv,_⟩ := path_time (paths Z hz) t l h
      exact ⟨tm,lv⟩
    _ ≤ ((2*r+1:ℕ):ℝ) * (I.card * ((C:ℝ)*U)) := by
      rw [wt_mul]
      exact mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg _)
    _ = _ := by rw [ic]; push_cast; ring

set_option maxHeartbeats 3000000 in
lemma over_costs (N C E M Q P : ℕ) (c : Scale)
    (val : c.valid C E) (bd : c.bounded M) (q : Q = 8*M)
    (pc : E*C*(2*(2*Q+4)+1)^2 ≤ P) (ep : 0 < E) (pp : 0 < P)
    (p : Fin n → ℝ) (G Γ Ω : Family n) (U : ℝ) (up : 0 < U)
    (sub : Γ ⊆ Ω) (hp : Proper p) (X : Face n → ℤ → Face n)
    (paths : ∀ Z ∈ Γ, path G Z N (3*N-3) (X Z))
    (W : ∀ j : ℤ, |j| ≤ 2*(Q:ℤ)+4 → wt p Ω (fun Z => (pop G Z j).card) ≤ (C:ℝ)*U)
    (WL : ∀ H : ℕ, H ≤ 2*Q+4 →
      wt p Γ (fun Z => load G Z (times N) H) ≤ (2*(H:ℝ)+1)*C*U) :
    wt p Γ (fun Z => (excess (times N) (fun t => (band G Z (2*c.H) t).card) c.J).card) ≤ U/E ∧
    wt p Γ (fun Z => (excess (times N) (fun t =>
      (marks G (X Z t) (c.K+2*c.L)).card) c.H).card) ≤ U/E ∧
    wt p Γ (fun Z => (excess (times N) (fun t => (ball G (X Z t) (2*Q+4)).card) P).card) ≤ U/E ∧
    wt p Γ (fun Z => (badRows G Z (times N) c.L c.A').card) ≤ U/E ∧
    wt p Γ (fun Z => (badSites G Z (X Z) (times N) c.L c.R c.B').card) ≤ U/E := by
  obtain ⟨_,_,_,_,hpos,jpos,_,_,_,apos,bpos,_,_,_,hbig,jbig,abig,bbig,_⟩ := val
  obtain ⟨km,_,_,lm,hm,_⟩ := bd
  have wc (j : ℤ) (hj : |j| ≤ 2*(Q:ℤ)+4) :
      wt p Γ (fun Z => (pop G Z j).card) ≤ (C:ℝ)*U :=
    (wt_restrict hp sub (fun Z => (pop G Z j).card)).trans (W j hj)
  have rad := wt_radius hp X paths wc
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine wt_scaled_cap (b := 1) (d := (4*c.H+1)*C)
      (g := fun Z => load G Z (times N) (2*c.H)) hp ep up jpos ?_ ?_ ?_
    · intro Z _
      rw [one_mul]
      exact over_cost _ _ _
    · refine (WL (2*c.H) (by omega)).trans_eq ?_
      push_cast
      ring
    · exact le_trans (le_of_eq (by ring)) jbig
  · let r := c.K+2*c.L
    refine wt_scaled_cap (b := r) hp ep up hpos ?_
      (rad r (by unfold r; omega)) ?_
    · intro Z _
      calc
        _ ≤ ∑ t ∈ times N, (marks G (X Z t) r).card := over_cost _ _ _
        _ ≤ ∑ t ∈ times N, (ball G (X Z t) r).card * r :=
          sum_le_sum fun t _ => marks_size G (X Z t) r
        _ = _ := by rw [← sum_mul,mul_comm]
    · unfold r
      exact le_trans (le_of_eq (by ring)) hbig
  · refine wt_scaled_cap (b := 1) hp ep up pp ?_ (rad (2*Q+4) le_rfl) ?_
    · intro Z _
      rw [one_mul]
      exact over_cost _ _ _
    · exact le_trans (le_of_eq (by ring)) pc
  · refine wt_scaled_cap (b := c.L) (d := (c.L+1)*C)
      (g := fun Z => ∑ k ∈ range (c.L+1), (pop G Z (-(k:ℤ))).card)
      hp ep up apos (fun Z _ => badRows_count G Z _ _ _) ?_ ?_
    · have u := wt_sum_le (p := p) (Ω := Γ) (range (c.L+1))
        (fun Z k => (pop G Z (-(k:ℤ))).card) ((C:ℝ)*U)
        (fun k hk => wc (-(k:ℤ)) (by
          have := mem_range.mp hk
          rw [abs_le]
          omega))
      refine u.trans_eq ?_
      rw [card_range,Nat.cast_mul,mul_assoc]
    · exact le_trans (le_of_eq (by ring)) abig
  · let cost := fun (Z : Face n) (k : ℕ) =>
      2 * ((pop G Z (-(k:ℤ))).card + (earlier G Z (-(k:ℤ))).card)
    have each (k) (hk : k ∈ range (c.L+1)) :
        wt p Γ (fun Z => cost Z k) ≤ ((8*C:ℕ):ℝ)*U := by
      have := mem_range.mp hk
      have w := wc (-(k:ℤ)) (by rw [abs_le]; omega)
      have u := wt_adjacent_three hp Γ G (-(k:ℤ)) ((C:ℝ)*U)
        (wc _ (by rw [abs_le]; omega)) w (wc _ (by rw [abs_le]; omega))
      unfold cost
      rw [wt_mul,wt_add]
      push_cast
      linarith only [w,u]
    refine wt_scaled_cap (b := 2*c.R) (d := (c.L+1)*(8*C))
      (g := fun Z => ∑ k ∈ range (c.L+1), cost Z k) hp ep up bpos
      (fun Z hz => badSites_count G Z (X Z) _ _ _ _ (paths Z hz).1) ?_ ?_
    · refine (wt_sum_le (p := p) (Ω := Γ) (range (c.L+1)) cost _ each).trans_eq ?_
      rw [card_range,Nat.cast_mul (c.L+1) (8*C),mul_assoc]
    · exact le_trans (le_of_eq (by ring)) bbig
end BCWindow

namespace BCWindow
open Finset
variable {n : ℕ} {p : Fin n → ℝ} {Γ G : Family n}

lemma wt_far (hp : Proper p) (X : Face n → ℤ → Face n) (N H D r : ℕ) {u : ℝ}
    (nn : 0 ≤ u) (gap : around p Γ G X N H (8*D) - around p Γ G X N H r ≤ u) :
    wt p Γ (fun Z => (far G Z (X Z) (times N) H D r).card) ≤ u := by
  have h := wt_mono (Ω := Γ) hp (fun Z _ => far_cost G Z (X Z) (times N) H D r)
  rw [wt_add] at h
  rcases le_total r (8*D) with l|l
  · rw [min_eq_left l] at h
    exact (le_sub_iff_add_le.mpr h).trans gap
  rw [min_eq_right l] at h
  exact (le_of_add_le_add_right (h.trans_eq (zero_add _).symm)).trans nn

lemma wt_thick (hp : Proper p) (X : Face n → ℤ → Face n) (N K L D : ℕ)
    (kd : K/8 ≤ 2*D) (paths : ∀ Z ∈ Γ, path G Z N (3*N-3) (X Z)) {u : ℝ}
    (gap : history p Γ G X N (2*D) - history p Γ G X N (K/8) ≤ u) :
    wt p Γ (fun Z => (thick G Z (X Z) (times N) K L D).card) ≤ 8*u := by
  have h := wt_mono (Ω := Γ) hp (fun Z hz =>
    lag_cost G Z (X Z) (times N) _ _ kd (paths Z hz).1)
  rw [wt_add] at h
  have lagBound := (le_sub_iff_add_le.mpr h).trans gap
  refine (wt_mono hp (fun Z hz => thick_cost G Z (X Z) N K L D (paths Z hz))).trans ?_
  rw [wt_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left lagBound (by norm_num)

lemma wt_eight (hp : Proper p) (A B C D E F G H : Face n → Finset ℤ)
    (u : ℝ) (a : wt p Γ (fun Z => (A Z).card) ≤ u)
    (b : wt p Γ (fun Z => (B Z).card) ≤ u)
    (c : wt p Γ (fun Z => (C Z).card) ≤ u)
    (d : wt p Γ (fun Z => (D Z).card) ≤ u)
    (e : wt p Γ (fun Z => (E Z).card) ≤ u)
    (f : wt p Γ (fun Z => (F Z).card) ≤ 8*u)
    (g : wt p Γ (fun Z => (G Z).card) ≤ u)
    (h : wt p Γ (fun Z => (H Z).card) ≤ u) :
    wt p Γ (fun Z => (A Z ∪ B Z ∪ C Z ∪ D Z ∪ E Z ∪ F Z ∪ G Z ∪ H Z).card) ≤ 15*u := by
  have ab := (wt_union hp Γ A B).trans (add_le_add a b)
  have abc := (wt_union hp Γ (fun Z => A Z ∪ B Z) C).trans (add_le_add ab c)
  have abcd := (wt_union hp Γ (fun Z => A Z ∪ B Z ∪ C Z) D).trans (add_le_add abc d)
  have abcde := (wt_union hp Γ (fun Z => A Z ∪ B Z ∪ C Z ∪ D Z) E).trans (add_le_add abcd e)
  have abcdef := (wt_union hp Γ (fun Z => A Z ∪ B Z ∪ C Z ∪ D Z ∪ E Z) F).trans
    (add_le_add abcde f)
  have abcdefg := (wt_union hp Γ (fun Z => A Z ∪ B Z ∪ C Z ∪ D Z ∪ E Z ∪ F Z) G).trans
    (add_le_add abcdef g)
  refine (wt_union hp Γ (fun Z => A Z ∪ B Z ∪ C Z ∪ D Z ∪ E Z ∪ F Z ∪ G Z) H).trans
    ((add_le_add abcdefg h).trans_eq ?_)
  ring

end BCWindow

open BCWindow in
set_option maxHeartbeats 1600000 in
theorem balanced_chain_window_exclusions {n N C E M Q P : ℕ} (p : Fin n → ℝ)
    (Ω Γ G : Family n) (X : Face n → ℤ → Face n) (U : ℝ) (c : Scale)
    (val : c.valid C E) (bd : c.bounded M) (q : Q = 8*M)
    (pc : E*C*(2*(2*Q+4)+1)^2 ≤ P) (ep : 0 < E) (pp : 0 < P)
    (up : 0 < U) (sub : Γ ⊆ Ω) (hp : BCWindow.Proper p)
    (paths : ∀ Z ∈ Γ, BCWindow.path G Z N (3*N-3) (X Z)) (W : regular p Ω G Q C U)
    (gap : gaps p Ω Γ G X N Q P M E U c) :
    wt p Γ (fun Z => (bad G Z (X Z) (times N) c Q P).card) ≤ 15*U/E := by
  obtain ⟨a,b,d,g,h⟩ := over_costs N C E M Q P c val bd q pc ep pp p G Γ Ω U up sub hp X
    paths W ((W.subset hp sub).load hp (times N))
  obtain ⟨v,t,_,_,_,w⟩ := gap
  obtain ⟨_,_,_,_,hm,_⟩ := bd
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,kl,lr,rd,_⟩ := val
  simp only [min_eq_left hm] at w
  rw [mul_div_assoc]
  exact wt_eight hp
    (fun Z => excess (times N) (fun t => (band G Z (2*c.H) t).card) c.J)
    (fun Z => excess (times N) (fun t => (marks G (X Z t) (c.K+2*c.L)).card) c.H)
    (fun Z => excess (times N) (fun t => (ball G (X Z t) (2*Q+4)).card) P)
    (fun Z => far G Z (X Z) (times N) 0 c.D c.K)
    (fun Z => far G Z (X Z) (times N) c.H c.D c.P₀)
    (fun Z => thick G Z (X Z) (times N) c.K c.L c.D)
    (fun Z => badRows G Z (times N) c.L c.A')
    (fun Z => badSites G Z (X Z) (times N) c.L c.R c.B') (U/E) a b d
    (wt_far hp X N 0 c.D c.K (by positivity) v)
    (wt_far hp X N c.H c.D c.P₀ (by positivity) w)
    (wt_thick hp X N c.K c.L c.D (by omega) paths t) g h

namespace BCWindow
open Finset
variable {n : ℕ}

lemma agreement.regular {p : Fin n → ℝ} {Ω G : Family n}
    {Q P M E B : ℕ} {U : ℝ} (law : agreement p Ω G Q P M E U)
    (ep : 0 < E) (mp : 0 < M) (up : 0 < U)
    (small : wt p Ω (fun Z => (pop G Z 0).card) ≤ (B:ℝ)*U) :
    regular p Ω G Q (2*B+1) U := by
  intro j hj
  have h := law (fun _ _ => 1) (fun _ _ _ => by omega)
    (fun _ _ => ⟨∅,by simp,fun _ _ _ => rfl⟩) j hj
  simp only [width] at h
  have one : (1:ℝ) ≤ (E:ℝ)*M := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos ep mp).ne')
  have err := div_le_self up.le one
  push_cast
  linarith only [small,err,h]

set_option maxHeartbeats 1100000 in
lemma large_agreement (C D E M Q P : ℕ) (ep : 0 < E) (mp : 0 < M) :
    ∃ N₀ : ℕ, ∀ (n d : ℕ), n = 2*d → N₀ ≤ d →
    ∀ (p : Fin n → ℝ) (G : Family n), Proper p → central d G → G.card ≤ C*n^2 →
    1 ≤ (D:ℝ)*n*total p (BCWindow.slice n d) →
    agreement p (BCWindow.slice n d) G Q P M E (n*total p (BCWindow.slice n d)) := by
  let ε : ℝ := 1/((E:ℝ)*M)
  obtain ⟨N₀,law⟩ := balanced_chain_local_law C D (2*Q+4) (P*Q+P*2+1) ε
    (by unfold ε; positivity)
  refine ⟨N₀,?_⟩
  intro n d nd big p G hp central size lower
  subst n
  intro F cap test j hj
  have h := law d big p hp G central size lower F cap test j (by omega)
  have eq : ε * ((2*d:ℕ):ℝ) * total p (BCWindow.slice (2*d) d) =
      ((2*d:ℕ):ℝ) * total p (BCWindow.slice (2*d) d) / ((E:ℝ)*M) := by
    unfold ε
    ring
  rw [← eq]
  exact h

end BCWindow

open BCWindow in
set_option maxHeartbeats 1800000 in
theorem balanced_chain_window_barrier (C D B : ℕ) :
    ∃ N₀ : ℕ, ∀ d ≥ N₀, ∀ N : ℕ, 4*N ≤ d+3 → d ≤ 4*N → ∀ (p : Fin (2*d) → ℝ) (G Γ : Family (2*d))
      (X : Face (2*d) → ℤ → Face (2*d)),
    let Ω := BCWindow.slice (2*d) d
    BCWindow.Proper p → central d G → G.card ≤ C*(2*d)^2 →
    1 ≤ (D:ℝ)*(2*d:ℕ)*total p Ω → Γ ⊆ Ω → 4*total p Γ ≥ total p Ω →
    wt p Ω (fun Z => (pop G Z 0).card) ≤ (B:ℝ)*(2*d:ℕ)*total p Ω →
    (∀ Z ∈ Γ, BCWindow.path G Z N (3*N-3) (X Z)) → False := by
  let E : ℕ := 100000
  have ep : 0 < E := by decide
  let C' := 2*B+1
  obtain ⟨M,mp,choose⟩ := balanced_chain_window_gaps C' E (Nat.succ_pos _) ep
  let Q := 8*M
  let P := E*C'*(2*(2*Q+4)+1)^2 + 1
  obtain ⟨T,law⟩ := large_agreement C D E M Q P ep mp
  refine ⟨T + 128*(P*Q+M) + 16,?_⟩
  intro d hN N nd dN p G Γ X Ω hp cent size lower sub uv cost paths
  let u := total p Ω
  let U := (8:ℝ)*N*u
  have np : 0 < N := by omega
  have uP : 0 < u := by
    by_contra! h
    have r := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ (D:ℝ)*(2*d:ℕ) by positivity) h
    exact (not_le_of_gt zero_lt_one) (lower.trans r)
  have up : 0 < U := by unfold U; positivity
  have eq : ((2*d:ℕ):ℝ)*u ≤ U := by
    have lt : ((2*d:ℕ):ℝ) ≤ (8:ℝ)*N := by exact_mod_cast (show 2*d ≤ 8*N by omega)
    exact mul_le_mul_of_nonneg_right lt uP.le
  have agg : agreement p Ω G Q P M E U := by
    intro F cap trace j hj
    refine (law _ d rfl (by omega) p G hp cent size lower F cap trace j hj).trans ?_
    exact add_le_add le_rfl (div_le_div_of_nonneg_right eq (by positivity))
  rw [mul_assoc] at cost
  have W : regular p Ω G Q C' U :=
    agg.regular ep mp up (cost.trans (mul_le_mul_of_nonneg_left eq (Nat.cast_nonneg B)))
  obtain ⟨c,bd,val,gap⟩ := choose _ N Q P p Ω Γ G X U rfl up hp sub paths W
  have dm := bd.2.2.2.2.2.2.2.2.1
  have dn : 2*c.D+3 ≤ N := by omega
  refine balanced_chain_window_average (P := P) nd dN G Γ p X c hp sub paths val bd le_rfl dn
    (show 8*c.D ≤ Q from Nat.mul_le_mul_left _ dm) (by omega) uP uv ?_ ?_
  · exact balanced_chain_window_exclusions p Ω Γ G X U c val bd rfl
      (Nat.le_succ _) ep (Nat.succ_pos _) up sub hp paths W gap
  · exact balanced_chain_window_charges hp sub X paths c agg up ep rfl val bd dn gap
