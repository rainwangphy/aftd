import AFTD.Prelude

/-!
# ejr_three_camp_slots

Topic: social_choice   Node: d119fd1a5573

Provenance: helper lemma. IN-3637. OP-22, arXiv:2007.01795 §7.1 Question 2. All-prefix approval rankings by recursive voter partitions. The two adjacent sizes of arXiv:2302.01989 Proposition 8 and the single-size Droop-EJR+ guarantee in arXiv:2508.00811 Theorem 1 do not require one ranking at every size. The general question remains open in arXiv:2612.35194 pp. 2 and 19.

For ordered weights a ≥ b ≥ c of positive sum and joint pool capacities U,E,F each at least D, four monotone natural schedules fit the pools of sizes D, U−D, E−D and F−D. Their total plus the three remaining strict individual quota deficits fits each prefix. All triple and pair requirements in the statement are covered.
-/

open Finset

namespace EJRThreeCamp

private def tick (N k s : ℕ) := ((k+1)*s-1)/N

private theorem tick_time {N k l s : ℕ} (kl : k ≤ l) :
    tick N k s ≤ tick N l s := by
  exact Nat.div_le_div_right (Nat.sub_le_sub_right
    (Nat.mul_le_mul_right s (Nat.succ_le_succ kl)) 1)

private theorem tick_size {N k s t : ℕ} (st : s ≤ t) :
    tick N k s ≤ tick N k t := by
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_left (k+1) st) 1)

private theorem tick_strict (N k : ℕ) {s : ℕ} (hs : 0 < s) :
    tick N k s * N < (k+1)*s := by
  have h := Nat.div_mul_le_self ((k+1)*s-1) N
  have hpos : 0 < (k+1)*s := Nat.mul_pos (Nat.succ_pos k) hs
  unfold tick
  omega

private theorem tick_add {N : ℕ} (hN : 0 < N) (k s t : ℕ) :
    tick N k s + tick N k t ≤ tick N k (s+t) := by
  by_cases hs : s = 0
  · subst s
    simp [tick]
  have x := tick_strict N k (show 0 < s by omega)
  have y : tick N k t * N ≤ (k+1)*t :=
    (Nat.div_mul_le_self ((k+1)*t-1) N).trans (Nat.sub_le _ _)
  apply (Nat.le_div_iff_mul_le hN).mpr
  rw [Nat.add_mul, Nat.mul_add]
  omega

private theorem tick_total {N : ℕ} (hN : 0 < N) (k : ℕ) : tick N k N ≤ k := by
  have h := tick_strict N k hN
  by_contra bad
  exact h.not_ge (Nat.mul_le_mul_right N (show k+1 ≤ tick N k N by omega))

private theorem tick_double {N : ℕ} (hN : 0 < N) (k s : ℕ) :
    tick N k (s+s) ≤ 2 * tick N k s + 1 := by
  by_cases hs : s = 0
  · subst s
    simp [tick]
  have up : (k+1)*s ≤ (tick N k s+1)*N := by
    have hm := Nat.mod_lt ((k+1)*s-1) hN
    have he := Nat.mod_add_div ((k+1)*s-1) N
    unfold tick
    rw [Nat.add_mul _ 1 N, Nat.one_mul, Nat.mul_comm (_ / N) N]
    omega
  have lo := tick_strict N k (show 0 < s+s by omega)
  rw [Nat.mul_add] at lo
  by_contra bad
  have h := Nat.mul_le_mul_right N
    (show (tick N k s+1)+(tick N k s+1) ≤ tick N k (s+s) by omega)
  rw [Nat.add_mul] at h
  omega

private theorem supplements {k A B C u h x y : ℕ}
    (sum : A+B+C ≤ k) (pq : h+C ≤ k) (pr : x+B ≤ k) (qr : y+A ≤ k)
    (base : u+h+x+y ≤ k) :
    u+h+x+y + (A-(u+h+x)) + (B-(u+h+y)) + (C-(u+x+y)) ≤ k := by
  omega

private theorem base_cost {k D U E B P Q r u h x y : ℕ}
    (pk : P ≤ k) (qp : Q ≤ P) (rq : r ≤ Q) (qb : Q+B ≤ k) (rb : r ≤ 2*B+1)
    (ud : u ≤ D) (uk : u ≤ k) (hh : h = min P U-D) (hx : x = min Q E-U)
    (yr : y ≤ r-U) (ye : y ≤ U-D+(r-E)) (du : D ≤ U) :
    u+h+x+y ≤ k := by
  by_cases y0 : y = 0
  · omega
  have yb : y ≤ B+(r-E) := by omega
  by_cases eu : E ≤ U
  · omega
  have xq : U+x+(r-E) ≤ Q := by omega
  omega

private theorem last_pair {U D E Q r u h x y : ℕ}
    (rq : r ≤ Q) (first : min Q U ≤ u+h) (du : D ≤ U)
    (hh : h ≤ U-D) (hx : x = min Q E-U)
    (hy : y = min (r-U) (U-D+(r-E))) (ud : u ≤ D) :
    r ≤ u+max h x+y := by
  by_cases ru : r ≤ U
  · omega
  have huv : u = D := by omega
  have hxq : r ≤ U+x+(r-E) := by omega
  omega

end EJRThreeCamp

open EJRThreeCamp

theorem ejr_three_camp_slots (a b c D U E F : ℕ) (ab : b ≤ a) (bc : c ≤ b)
    (pos : 0 < a+b+c) (du : D ≤ U) (_de : D ≤ E) (_df : D ≤ F) :
    ∃ u h x y : ℕ → ℕ, Monotone u ∧ Monotone h ∧ Monotone x ∧ Monotone y ∧
    ∀ k, u k ≤ D ∧ h k ≤ U-D ∧ x k ≤ E-D ∧ y k ≤ F-D ∧
      u k + h k + x k + y k + (((k+1)*a-1)/(a+b+c)-(u k+h k+x k)) +
      (((k+1)*b-1)/(a+b+c)-(u k+h k+y k)) + (((k+1)*c-1)/(a+b+c)-(u k+x k+y k)) ≤ k ∧
      min k D ≤ u k ∧ min (((k+1)*(a+b)-1)/(a+b+c)) U ≤ u k+h k ∧
      min (((k+1)*(a+c)-1)/(a+b+c)) E ≤ u k+h k+x k ∧
      min (((k+1)*(b+c)-1)/(a+b+c)) F ≤ u k+max (h k) (x k)+y k := by
  let N := a+b+c
  let P := fun k => tick N k (a+b)
  let Q := fun k => tick N k (a+c)
  let R := fun k => tick N k (b+c)
  let r := fun k => min (R k) F
  let u := fun k : ℕ => min k D
  let h := fun k => min (P k) U-D
  let x := fun k => min (Q k) E-U
  let y := fun k => min (r k-U) (U-D+(r k-E))
  refine ⟨u,h,x,y,?_,?_,?_,?_,?_⟩
  · intro i j ij
    exact min_le_min ij le_rfl
  · intro i j ij
    exact Nat.sub_le_sub_right (min_le_min (tick_time ij) le_rfl) D
  · intro i j ij
    exact Nat.sub_le_sub_right (min_le_min (tick_time ij) le_rfl) U
  · intro i j ij
    have rr : r i ≤ r j := min_le_min (tick_time ij) le_rfl
    exact min_le_min (Nat.sub_le_sub_right rr U)
      (Nat.add_le_add_left (Nat.sub_le_sub_right rr E) (U-D))
  intro k
  let A := tick N k a
  let B := tick N k b
  let C := tick N k c
  have total : tick N k N ≤ k := tick_total pos k
  have pk : P k ≤ k := (tick_size (show a+b ≤ N by unfold N; omega)).trans total
  have qp : Q k ≤ P k := tick_size (show a+c ≤ a+b by omega)
  have rq : R k ≤ Q k := tick_size (show b+c ≤ a+c by omega)
  have rR : r k ≤ R k := min_le_left _ _
  have rF : r k ≤ F := min_le_right _ _
  have rb : r k ≤ 2*B+1 := rR.trans ((tick_size (show b+c ≤ b+b by omega)).trans
    (tick_double pos k b))
  have pc : P k+C ≤ k := (tick_add pos k (a+b) c).trans total
  have qb : Q k+B ≤ k := by
    have hq := tick_add pos k (a+c) b
    rw [show a+c+b = a+b+c by omega] at hq
    exact hq.trans total
  have ra : R k+A ≤ k := by
    have hr := tick_add pos k (b+c) a
    rw [show b+c+a = a+b+c by omega] at hr
    exact hr.trans total
  have abc : A+B+C ≤ k := (Nat.add_le_add_right (tick_add pos k a b) C).trans pc
  have ud : u k ≤ D := min_le_right _ _
  have uk : u k ≤ k := min_le_left _ _
  have hh : h k ≤ U-D := Nat.sub_le_sub_right (min_le_right _ _) _
  have hp : h k ≤ P k := (Nat.sub_le _ _).trans (min_le_left _ _)
  have xe : x k ≤ E-D := (Nat.sub_le_sub_right (min_le_right _ _) _).trans (Nat.sub_le_sub_left du _)
  have xq : x k ≤ Q k := (Nat.sub_le _ _).trans (min_le_left _ _)
  have yr : y k ≤ r k-U := min_le_left _ _
  have ye : y k ≤ U-D+(r k-E) := min_le_right _ _
  have yf : y k ≤ F-D := yr.trans ((Nat.sub_le_sub_right rF _).trans (Nat.sub_le_sub_left du _))
  have lastA : y k + A ≤ k := (Nat.add_le_add_right
    (yr.trans ((Nat.sub_le _ _).trans rR)) A).trans ra
  have cost := base_cost pk qp (rR.trans rq) qb rb ud uk
    (show h k = min (P k) U-D from rfl) (show x k = min (Q k) E-U from rfl) yr ye du
  have budget := supplements abc ((Nat.add_le_add_right hp C).trans pc)
    ((Nat.add_le_add_right xq B).trans qb) lastA cost
  have first : min (P k) U ≤ u k+h k := by
    change min (P k) U ≤ min k D + (min (P k) U-D)
    omega
  have firstQ : min (Q k) U ≤ u k+h k := (min_le_min qp le_rfl).trans first
  have second : min (Q k) E ≤ u k+h k+x k := by
    change min (Q k) E ≤ u k+h k+(min (Q k) E-U)
    omega
  have third : r k ≤ u k+max (h k) (x k)+y k :=
    last_pair (rR.trans rq) firstQ du hh rfl rfl ud
  exact ⟨ud,hh,xe,yf,budget,le_rfl,first,second,third⟩
