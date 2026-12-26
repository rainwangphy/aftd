import AFTD.Prelude
import AFTD.Kb.Tcs.GraphIndepTradeoffThreeRun
import AFTD.Kb.Tcs.GraphIndepTradeoffBranchMono

/-!
# graph_indep_tradeoff_flow

Topic: graphs   Node: 0930815980f9

Provenance: helper lemma. Step toward graph_indep_complement_growth_tradeoff (OP-4254), motivated by arXiv:1808.03932, §8.2 and final Problem 13.7.

Start at positive X,Y. Each true run of length t subtracts t in coordinate one and multiplies coordinate two by exp(−t/Y). A false run multiplies coordinate one by exp(−t/X) and subtracts t in coordinate two. If a finite list of nonnegative real runs ends with both coordinates nonpositive, its total duration is at least min{X+Y exp(−X/Y), Y+X exp(−Y/X)}.
-/

namespace ComplementTrade
noncomputable def step (X Y : ℝ) (v : ℝ × ℝ) (d : Bool × ℝ) : ℝ × ℝ :=
  if d.1 then (v.1 - d.2, v.2 * Real.exp (-(d.2 / Y)))
  else (v.1 * Real.exp (-(d.2 / X)), v.2 - d.2)

noncomputable def run (X Y : ℝ) (v : ℝ × ℝ) (w : List (Bool × ℝ)) :=
  w.foldl (step X Y) v

noncomputable def cost (w : List (Bool × ℝ)) := (w.map Prod.snd).sum
variable {X Y : ℝ}

lemma suffix {a b : ℝ × ℝ} (h : a ≤ b) (w : List (Bool × ℝ)) :
    run X Y a w ≤ run X Y b w := by
  induction w generalizing a b with
  | nil => exact h
  | cons d w ih =>
    apply ih (a := step X Y a d) (b := step X Y b d)
    unfold step
    split
    · exact ⟨sub_le_sub_right h.1 _,mul_le_mul_of_nonneg_right h.2 (Real.exp_pos _).le⟩
    · exact ⟨mul_le_mul_of_nonneg_right h.1 (Real.exp_pos _).le, sub_le_sub_right h.2 _⟩

lemma merge (z : ℝ × ℝ) (i : Bool) (p q : ℝ) :
    step X Y (step X Y z (i,p)) (i,q) = step X Y z (i,p+q) := by
  cases i <;> simp [step, add_div, Real.exp_add, mul_assoc, sub_sub] <;> exact Or.inl (mul_comm ..)

lemma shorten (hx : 0 < X) (hy : 0 < Y) (i j k : Bool) {p q r : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    ∃ (d e : Bool) (u v : ℝ), 0 ≤ u ∧ 0 ≤ v ∧ u+v = p+q+r ∧
      step X Y (step X Y (X,Y) (d,u)) (e,v) ≤
        step X Y (step X Y (step X Y (X,Y) (i,p)) (j,q)) (k,r) := by
  by_cases hij : i = j
  · subst j
    exact ⟨i,k,p+q,r,add_nonneg hp hq,hr,rfl,by rw [merge]⟩
  by_cases hjk : j = k
  · subst k
    exact ⟨i,j,p,q+r,hp,add_nonneg hq hr,(add_assoc ..).symm,by rw [merge]⟩
  cases i <;> cases j <;> cases k <;> try contradiction
  · obtain ⟨u,v,hu,hv,he,h|h⟩ := graph_indep_tradeoff_three_run hy hx hp hq hr
    · exact ⟨false,true,u,v,hu,hv,he,h.2,h.1.le⟩
    · exact ⟨true,false,u,v,hu,hv,he,h.2,h.1.le⟩
  · obtain ⟨u,v,hu,hv,he,h|h⟩ := graph_indep_tradeoff_three_run hx hy hp hq hr
    · exact ⟨true,false,u,v,hu,hv,he,h.1.le,h.2⟩
    · exact ⟨false,true,u,v,hu,hv,he,h.1.le,h.2⟩

lemma base (hx : 0 < X) (hy : 0 < Y) {p q : ℝ}
    (ha : (X-p)*Real.exp (-(q/X)) ≤ 0) (hb : Y*Real.exp (-(p/Y))-q ≤ 0) :
    X+Y*Real.exp (-(X/Y)) ≤ p+q := by
  have h : X ≤ p := sub_nonpos.mp (nonpos_of_mul_nonpos_left ha (Real.exp_pos _))
  exact (graph_indep_tradeoff_branch_mono hx.le hy.le h le_rfl).trans
    (add_le_add_right (sub_nonpos.mp hb) _)

lemma two (hx : 0 < X) (hy : 0 < Y) {p q : ℝ} (i j : Bool)
    (h : step X Y (step X Y (X,Y) (i,p)) (j,q) ≤ (0,0)) :
    min (X + Y * Real.exp (-(X / Y))) (Y + X * Real.exp (-(Y / X))) ≤ p+q := by
  cases i <;> cases j
  · rw [merge] at h
    exact ((mul_pos hx (Real.exp_pos _)).not_ge h.1).elim
  · exact min_le_of_right_le (base hy hx h.2 h.1)
  · exact min_le_of_left_le (base hx hy h.1 h.2)
  · rw [merge] at h
    exact ((mul_pos hy (Real.exp_pos _)).not_ge h.2).elim

end ComplementTrade

open ComplementTrade in
theorem graph_indep_tradeoff_flow {X Y : ℝ} (hx : 0 < X) (hy : 0 < Y)
    (w : List (Bool × ℝ)) (hw : ∀ d ∈ w, 0 ≤ d.2) (he : run X Y (X,Y) w ≤ (0,0)) :
    min (X + Y * Real.exp (-(X / Y))) (Y + X * Real.exp (-(Y / X))) ≤ cost w := by
  induction w using WellFounded.induction (measure (fun t : List (Bool × ℝ) => t.length)).wf with
  | h w ih =>
    rcases w with _ | ⟨⟨i,p⟩,w⟩
    · exact (hx.not_ge he.1).elim
    rcases w with _ | ⟨⟨j,q⟩,w⟩
    · cases i
      · exact ((mul_pos hx (Real.exp_pos _)).not_ge he.1).elim
      · exact ((mul_pos hy (Real.exp_pos _)).not_ge he.2).elim
    rcases w with _ | ⟨⟨k,r⟩,w⟩
    · simpa [cost] using two hx hy (p := p) (q := q) i j he
    have hp : 0 ≤ p := hw (i,p) (by simp)
    have hq : 0 ≤ q := hw (j,q) (by simp)
    have hr : 0 ≤ r := hw (k,r) (by simp)
    obtain ⟨d,e,u,v,hu,hv,hs,h⟩ := shorten hx hy i j k hp hq hr
    let t := (d,u) :: (e,v) :: w
    have lt : t.length < ((i,p)::(j,q)::(k,r)::w).length := by simp [t]
    have ht : ∀ a ∈ t, 0 ≤ a.2 := by
      intro a ha
      simp only [t,List.mem_cons] at ha
      rcases ha with rfl|rfl|ha
      · exact hu
      · exact hv
      · exact hw a (by simp [ha])
    have hcost : cost t = cost ((i,p)::(j,q)::(k,r)::w) := by
      simp only [cost,t,List.map_cons,List.sum_cons]
      linarith only [hs]
    rw [← hcost]
    exact ih t lt ht ((suffix (X := X) (Y := Y) h w).trans he)
