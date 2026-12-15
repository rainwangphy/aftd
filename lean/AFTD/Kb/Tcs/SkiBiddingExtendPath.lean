import AFTD.Prelude
import AFTD.Kb.Tcs.SkiBiddingLowerWitness
import AFTD.Kb.Tcs.SkiBiddingScaledRowLower
import AFTD.Kb.Tcs.SkiBiddingMaxRadius
import AFTD.Kb.GameTheoryEconomics.Game
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.V

/-!
# ski_bidding_extend_path

Topic: online_algorithms   Node: b7a3cfd56c6f

Provenance: helper lemma. OP-3623 on arXiv:2612.13287, Definitions 6.1 and 6.4, Theorem 6.7 and Section 7. A step in the aligned construction for the sharp deficit.

If a log path reaches X after m transitions and a k-transition piece from X to Y is available at any starting log height, a path reaches Y after m+k transitions, preserving the lower bounds on the remaining predecessors.
-/

namespace SkiWin
open Real SharpSki
noncomputable section
set_option maxHeartbeats 1200000

structure Game where
  ski : Bool
  t : ℝ
  pos : 0 < t
  sm : t < 1/10

namespace Game
variable (G : SkiWin.Game)
def r := radius G.ski G.t
def center := SharpSki.c G.ski
def A := α G.ski G.t
def B := β G.ski G.t
def F (x : ℝ) := G.t^2 + (x-G.center)^2
def V (x : ℝ) := G.B + G.A*x/(G.r-x)
def wall (x : ℝ) := x + G.F x/100

lemma cent : 1 ≤ G.center ∧ G.center ≤ 2 := by
  unfold center SharpSki.c
  split <;> norm_num
lemma rad : G.r = G.center + 2 - G.t^2 := rfl
lemma rp : 2 < G.r := by nlinarith [G.cent.1,G.rad,G.pos,G.sm]
lemma ru : G.r ≤ 4 := by nlinarith [G.cent.2,G.rad]
lemma ap : 0 < G.A := by
  have : 0 < G.r := by linarith [G.rp]
  change 0 < if G.ski then 1+1/G.r else 1
  split <;> positivity
lemma bp : 0 < G.B := by
  have : 0 < G.r := by linarith [G.rp]
  change 0 < if G.ski then 1/G.r else 1
  split <;> positivity
lemma fp (x : ℝ) : 0 < G.F x := by unfold SkiWin.Game.F;have := G.pos; positivity

def hit (x u v : ℝ) := v < u + log (G.r-x)
def pay (x u v w y : ℝ) := y ≤ G.B * exp (v-w) + G.A*x*exp (u-w)

structure Path (m : ℕ) (s x : ℕ → ℝ) : Prop where
  mono : ∀ i j, i ≤ j → j ≤ m → s i ≤ s j
  bounds : ∀ i, i ≤ m → 0 ≤ x i ∧ x i ≤ G.r-1
  start : x 0 = 0
  step : ∀ i j, i ≤ j → j < m → (i = j ∨ G.hit (x i) (s i) (s j)) →
    G.pay (x i) (s i) (s j) (s (j+1)) (x (j+1))

def Reach (m : ℕ) (X : ℝ) := ∃ s x, G.Path m s x ∧ x m = X ∧
  ∀ i, i < m → G.hit (x i) (s i) (s m) → G.wall X ≤ G.V (x i)

lemma init : G.Reach 0 0 := by
  refine ⟨fun _ => 0,fun _ => 0,⟨by simp,?_,rfl,?_⟩,rfl,?_⟩
  · intro i hi; exact ⟨le_rfl,by linarith [G.rp]⟩
  · intro i j _ hj;omega
  · intro i hi;omega

lemma finish {m : ℕ} {s x : ℕ → ℝ} (P : G.Path m s x) (endx : x m = G.r-1)
    (clear : ∀ i, i < m → ¬ G.hit (x i) (s i) (s m)) :
    G.r ≤ ski_bidding_max_radius G.ski (m+1) := by
  classical
  have rp0 : 0 < G.r := by linarith [G.rp]
  have ex (j : ℕ) : ∃ i, i = j ∨ G.hit (x i) (s i) (s j) := ⟨j,Or.inl rfl⟩
  let f := fun j => Nat.find (ex j)
  have fe (j) : f j = j ∨ G.hit (x (f j)) (s (f j)) (s j) := Nat.find_spec (ex j)
  have fl (j) : f j ≤ j := Nat.find_min' (ex j) (Or.inl rfl)
  have fm (i j : ℕ) (ij : i ≤ j) (jm : j ≤ m) : f i ≤ f j := by
    rcases le_total i (f j) with u|u
    · exact (fl i).trans u
    rcases fe j with h|h
    · exact (fl i).trans (by omega)
    · exact Nat.find_min' (ex i) (Or.inr ((P.mono i j ij jm).trans_lt h))

  let p := fun i : ℕ => if i = m+1 then m+1 else f (i-1)
  have pe (j) (hj : j < m) : p (j+1) = f j := by simp [p,hj.ne]
  have pn : p (m+1) = m+1 := by simp [p]
  have p0 : p 0 = 0 := by simp [p,show f 0 = 0 by have := fl 0;omega]
  have plt (j) (hj : 0 < j) (u : j < m+1) : p j < j := by
    rw [show p j = f (j-1) from if_neg u.ne];have := fl (j-1);omega
  have pm (i j) (h : i ≤ j) (hj : j ≤ m+1) : p i ≤ p j := by
    rcases hj.eq_or_lt with h'|h'
    · subst j; rw [pn];unfold p;split
      · exact le_rfl
      · have := fl (i-1);omega
    · rw [show p i = f (i-1) from if_neg (by omega),show p j = f (j-1) from if_neg h'.ne]
      exact fm _ _ (by omega) (by omega)
  have qe (i : ℕ) : ∃ j, i < p j ∨ m+1 ≤ j := ⟨m+1,Or.inr le_rfl⟩
  let q := fun i => Nat.find (qe i)
  have hq (i) (hi : i < m+1) : 1 ≤ q i ∧ q i ≤ m+1 ∧ i < p (q i) ∧
      ∀ j, 1 ≤ j → j < q i → p j ≤ i := by
    have u : q i ≤ m+1 := Nat.find_min' (qe i) (Or.inr le_rfl)
    have l : i < p (q i) := by
      rcases (show i < p (q i) ∨ m+1 ≤ q i from Nat.find_spec (qe i)) with a|a
      · exact a
      · rwa [le_antisymm u a,pn]
    refine ⟨?_,u,l,fun j _ jlt => le_of_not_gt (fun bad => Nat.find_min (qe i) jlt (Or.inl bad))⟩
    by_contra! bad
    rw [show q i = 0 by omega,p0] at l;omega
  let D := fun j : ℕ => exp (s (j-1))
  let U := fun i => x i * exp (s i)
  let H := fun j => (U (p j)+D j)/G.r
  refine ski_bidding_lower_witness (p:=p) (q:=q) rp0 (by omega) p0 pn plt pm hq D H U
    (fun _ _ _ => exp_pos _) ?_ (by simp [U,P.start]) ?_ ?_ ?_
  · intro _ j hj u
    have := (P.bounds _ (show p j ≤ m by have := plt j hj u;omega)).1
    unfold H U D;positivity
  · intro j hj u
    cases j with
    | zero => omega
    | succ j =>
      have jm : j < m := by omega
      have h := P.step _ _ (fl j) jm (fe j)
      unfold pay at h
      rw [exp_sub,exp_sub,← mul_div_assoc,← mul_div_assoc,← add_div] at h
      have e : U (j+1) ≤ G.B*D (j+1) + G.A*U (p (j+1)) := by
        unfold U D
        rw [pe j jm,Nat.succ_sub_one,← mul_assoc]
        exact (le_div_iff₀ (exp_pos _)).mp h
      refine e.trans (le_of_eq ?_)
      change (if G.ski then 1/G.r else 1)*D _ + (if G.ski then 1+1/G.r else 1)*U _ = _
      unfold H
      cases hs : G.ski <;> simp only [↓reduceIte,Bool.false_eq_true] <;> ring
  · intro i hi
    obtain ⟨l,u,k,_⟩ := hq i hi
    have b : ¬G.hit (x i) (s i) (s (q i-1)) := by
      intro bad
      rcases u.eq_or_lt with e|e
      · rw [e,Nat.succ_sub_one] at bad
        rcases (show i ≤ m by omega).eq_or_lt with a|a
        · subst i;simp [hit,endx] at bad
        · exact clear _ a bad
      · rw [show p (q i) = f (q i-1) from if_neg e.ne] at k
        exact k.not_ge (Nat.find_min' (ex (q i-1)) (Or.inr bad))
    unfold hit at b
    have v := exp_le_exp.mpr (le_of_not_gt b)
    have y : 0 < G.r - x i := by linarith [(P.bounds i (by omega)).2]
    rw [exp_add,exp_log y] at v
    unfold D U
    rw [Nat.succ_sub_one]
    nlinarith only [v]
  · intro _ j _ _
    unfold H
    rw [mul_div_cancel₀ _ rp0.ne']

end Game
end
end SkiWin



namespace SkiWin.Game
open Real
noncomputable section
set_option maxHeartbeats 1200000
variable (G : SkiWin.Game)

lemma wall_le {X : ℝ} (l : 0 ≤ X) (u : X ≤ G.r-1) : G.wall X ≤ 4 := by
  have k : (X-G.center)^2 ≤ 4 := by
    nlinarith [G.cent.1,G.cent.2,G.ru]
  unfold wall SkiWin.Game.F
  nlinarith [G.pos,G.sm,G.ru]

lemma wide {x u v : ℝ} (a : 0 ≤ x) (b : x ≤ G.r-1) (h : G.hit x u v) : v < u+4 := by
  unfold hit at h
  linarith [Real.log_le_sub_one_of_pos (show 0 < G.r-x by linarith),G.ru]

lemma pay_loose {x u v w y g Z : ℝ} (a : 0 ≤ x) (b : x ≤ G.r-1)
    (h : v ≤ u + log (G.r-x)) (gain : Z ≤ G.V x) (zp : 0 ≤ Z) (z : Z ≤ 4)
    (slow : w-v ≤ g) (cost : y ≤ Z-4*g) (gp : 0 ≤ g) : G.pay x u v w y := by
  have d : 0 < G.r-x := by linarith
  have hh : exp (v-w)/(G.r-x) ≤ exp (u-w) := by
    rw [← exp_log d, ← exp_sub, exp_le_exp]
    linarith
  unfold pay
  calc
    y ≤ Z*(1-g) := by nlinarith only [cost,mul_nonneg (sub_nonneg.mpr z) gp]
    _ ≤ Z*exp (v-w) := by
      exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (v-w)]) zp
    _ ≤ G.V x * exp (v-w) := mul_le_mul_of_nonneg_right gain (exp_pos _).le
    _ = G.B*exp (v-w) + G.A*x*(exp (v-w)/(G.r-x)) := by unfold SkiWin.Game.V;ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (mul_nonneg G.ap.le a))

structure Piece (X Y : ℝ) (k : ℕ) (s x : ℕ → ℝ) : Prop where
  len : 0 < k
  mono : ∀ i j, i ≤ j → j ≤ k → s i ≤ s j
  bounds : ∀ i, i ≤ k → 0 ≤ x i ∧ x i ≤ G.r-1
  start : x 0 ≤ X
  last : x k = Y
  step : ∀ i j, i ≤ j → j < k → (i = j ∨ G.hit (x i) (s i) (s j)) →
    G.pay (x i) (s i) (s j) (s (j+1)) (x (j+1))
  past : ∀ j, j < k → s j < s 0+4 → ∀ z u, 0 ≤ z → z ≤ G.r-1 →
    G.hit z u (s j) → G.wall X ≤ G.V z → G.pay z u (s j) (s (j+1)) (x (j+1))
  wide : s 0+4 ≤ s k
  next : ∀ i, i < k → G.hit (x i) (s i) (s k) → G.wall Y ≤ G.V (x i)

lemma glue {m k : ℕ} {X Y : ℝ} {s x u y : ℕ → ℝ} (P : G.Path m s x)
    (e : x m = X) (fr : ∀ i, i < m → G.hit (x i) (s i) (s m) → G.wall X ≤ G.V (x i))
    (eq : u 0 = s m) (T : G.Piece X Y k u y) :
    ∃ S Z, G.Path (m+k) S Z ∧ Z (m+k) = Y ∧
      ∀ i, i < m+k → G.hit (Z i) (S i) (S (m+k)) →
        (G.wall Y ≤ G.V (Z i) ∧ ∃ j, j < k ∧ G.hit (y j) (u j) (u k)) := by
  let S := fun i => if i < m then s i else u (i-m)
  let Z := fun i => if i < m then x i else y (i-m)
  have left (i) (h : i < m) : S i = s i ∧ Z i = x i := by simp [S,Z,h]
  have right (j) : S (m+j) = u j ∧ Z (m+j) = y j := by simp [S,Z]
  have atL (i) (h : i ≤ m) : S i = s i ∧ Z i ≤ x i := by
    rcases h.eq_or_lt with rfl|a
    · simp [S,Z,eq,e,T.start]
    exact ⟨(left _ a).1,(left _ a).2.le⟩
  have guard (i j) (hi : i < m) (hj : j ≤ k) (h : G.hit (x i) (s i) (u j)) :
      u j < u 0 + 4 ∧ G.wall X ≤ G.V (x i) := by
    obtain ⟨a,b⟩ := P.bounds _ hi.le
    have l := P.mono _ _ hi.le le_rfl
    have l' := T.mono 0 j (Nat.zero_le _) hj
    rw [eq] at l' ⊢
    refine ⟨by linarith [G.wide a b h],fr _ hi ?_⟩
    exact l'.trans_lt h
  refine ⟨S,Z,⟨?_,?_,?_,?_⟩,(right k).2.trans T.last,?_⟩
  · intro i j ij hj
    by_cases jl : j < m
    · rw [(left _ (ij.trans_lt jl)).1,(left _ jl).1];exact P.mono _ _ ij jl.le
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt jl)
    rw [(right j).1]
    by_cases il : i < m
    · rw [(left _ il).1]
      exact (P.mono _ m il.le le_rfl).trans (eq ▸ T.mono 0 j (Nat.zero_le _) (by omega))
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt il)
    rw [(right i).1];exact T.mono _ _ (by omega) (by omega)
  · intro i hi
    by_cases il : i < m
    · rw [(left _ il).2];exact P.bounds _ il.le
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt il)
    rw [(right i).2];exact T.bounds _ (by omega)
  · by_cases h : 0 < m
    · exact (left _ h).2.trans P.start
    have a := (atL 0 (Nat.zero_le m)).2
    have b := (T.bounds 0 (Nat.zero_le _)).1
    simp [Z,h,P.start] at a ⊢
    exact le_antisymm a b
  · intro i j ij hj hit
    by_cases jl : j < m
    · have il := ij.trans_lt jl
      rw [(left _ il).1,(left _ il).2,(left _ jl).1] at hit
      rw [(left _ il).1,(left _ il).2,(left _ jl).1,(atL _ jl).1]
      exact (atL _ jl).2.trans (P.step i j ij jl hit)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt jl)
    rw [(right j).1] at hit
    rw [(right j).1,Nat.add_assoc,(right (j+1)).1,(right (j+1)).2]
    by_cases il : i < m
    · rw [(left _ il).1,(left _ il).2] at hit ⊢
      have w := hit.resolve_left (by omega)
      have b := guard i j il (by omega) w
      exact T.past j (by omega) b.1 _ _ (P.bounds _ il.le).1 (P.bounds _ il.le).2 w b.2
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt il)
    rw [(right i).1,(right i).2] at hit ⊢
    exact T.step i j (by omega) (by omega) (hit.imp_left (by omega))
  · intro i hi hit
    rw [(right k).1] at hit
    by_cases il : i < m
    · rw [(left _ il).1,(left _ il).2] at hit
      exact ((guard i k il le_rfl hit).1.not_ge T.wide).elim
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt il)
    rw [(right i).1,(right i).2] at hit
    rw [(right i).2]
    exact ⟨T.next _ (by omega) hit,i,by omega,hit⟩

end
end SkiWin.Game

open SkiWin in
theorem ski_bidding_extend_path (G : SkiWin.Game) {m k : ℕ} {X Y : ℝ} (P : G.Reach m X)
    (T : ∀ a, ∃ u y, u 0 = a ∧ G.Piece X Y k u y) : G.Reach (m+k) Y := by
  obtain ⟨s,x,P,e,f⟩ := P
  obtain ⟨u,y,h,T⟩ := T (s m)
  obtain ⟨S,Z,U,v,w⟩ := G.glue P e f h T
  exact ⟨S,Z,U,v, fun i hi hit => (w i hi hit).1⟩
