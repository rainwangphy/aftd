import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherSecondRegularTail
import AFTD.Kb.Tcs.JacobiFisherSecondHalfNonneg
import AFTD.Kb.Tcs.JacobiFisherEndpointsNonneg

/-!
# jacobi_fisher_second_subhalf_odd

Topic: combinatorics   Node: c38019a90db8

Provenance: helper lemma. OP-3727. An estimate in the second lowering at a below one half. Split the odd case at the two endpoint thresholds. Bound the regular quadratic and homogeneous derivative near one, control the Jacobi factor by its alternating expansion near zero and use the cubic condition in the determinant estimate in between.

For 1/4≤a<1/2, a≤b, 2a²+2ab+4a−b−1≥0, 0<x<1 and degree n≥3, the second-iterate oddForm evaluated at f(x), f′(x) is nonnegative for every Jacobi eigenpolynomial f of degree at most n in mode n with parameters a+1, b+1.
-/

set_option maxHeartbeats 13000000
set_option maxRecDepth 5500

open Polynomial JacobiFirstIterate JFSecond in
theorem jacobi_fisher_second_subhalf_odd (a b x : ℝ) (n : ℕ) (hn : 3 ≤ n) (ha : 1/4≤ a) (ha2 : a< 1/2)
    (hab : a≤ b) (hc : 0≤ 2*a^2+2*a*b+4*a-b-1) (hx : 0< x) (hx1 : x< 1)
    (f : ℝ[X]) (mode : JF.Mode (a+1) (b+1) n f) :
    0 ≤ oddForm n a b x (f.eval x) ((derivative f).eval x) := by
  let m : ℝ := n
  have hm : 3 ≤ m := by unfold m; exact_mod_cast hn
  have hb : 0 < b+1 := by linarith
  have pa : 0 < a+1 := by linarith
  have py : 0 < 1-x := by linarith
  let t := x/(1-x)
  have ht : 0< t := div_pos hx py
  have tx : t*(1-x)=x := div_mul_cancel₀ _ py.ne'
  have pd : 0≤ 1-2*a := by linarith
  let M := m*(m+a+b+1)
  let R := (a+1)/2
  let G := m*((1-2*a)*(m+1)+5*a-1)
  have pm : 0< M := by unfold M; exact mul_pos (by linarith) (by linarith)
  have hg : (1-2*a)*M ≤ G := by unfold M G; linarith only [mul_nonneg (show 0≤ m by linarith) hc]
  have mb : 2*(b+1) ≤ M := by
    unfold M
    nlinarith [mul_nonneg (show 0≤ m-3 by linarith) (show 0≤ a+b by linarith)]
  let U : ℝ := m*(2*a^2*m+4*a*b*m+4*a*m^2+5*a*m-4*a+2*b^2*m+4*b*m^2+3*b*m-2*b+4*m^3-2*m)
  let V : ℝ := m*(2*a^2+2*a*b+2*a*m+a-b+m-3)
  let W : ℝ := 2*a*b*m+3*a*m-a+2*b^2*m+2*b*m^2+5*b*m-b+m^2+3*m
  let L : ℝ := (a+1)*(2*a-1)
  let N : ℝ := -2*(2*a*b+2*a-b-2*m^2+2*m-1)
  let I : ℝ := 2*a*m*(m-1)
  let J : ℝ := (b+1)*(2*b+5)
  let P := f.eval x
  let D := (derivative f).eval x
  have er : oddForm n a b x P D =
      (1-x)*(1-x)*quad (I+t*U) (t*(V-W*t)) (t*(L+N*t+J*t^2)) P ((1-x)*D)+
      2*x*P*rem m a b 1 x (1-x) P D := by
    change form m a b 1 U V W L N I J x (1-x) x P D = _
    unfold form quad t I
    field_simp
  rcases le_total (M*(1-x)) (b+1) with r0|r0
  · have t1 : 1 ≤ t := by unfold t;rw [le_div_iff₀ py];nlinarith
    have he := rem_eval n hn a b 1 x pa hb hx1.le r0 f mode
    change 0≤ P*rem m a b 1 x (1-x) P D at he
    rw [er,mul_assoc (2*x) P]
    apply add_nonneg _ (mul_nonneg (by positivity) he)
    apply mul_nonneg (by positivity)
    refine jacobi_fisher_second_regular_tail U V W L N I J t t ?_ ?_ ?_ ?_ ?_ ?_ t1 (by positivity) (by unfold I; ring) _ _
    · unfold I
      have : 0< m-1 := (by linarith); have : 0< a := (by linarith); positivity
    · rw [show I*L= -(1-2*a)*(2*a*m*(a+1)*(m-1)) by unfold I L;ring]
      apply mul_nonpos_of_nonpos_of_nonneg (by linarith)
      have : 0< m-1 := (by linarith); have : 0< a := (by linarith); positivity
    · unfold U
      all_goals
        obtain ⟨u₀,hu₀,hm₀⟩ : ∃ u₀, 0≤ u₀ ∧ m=u₀+3 := ⟨m-3,by linarith,by ring⟩
        obtain ⟨v₀,hv₀,hb₀⟩ : ∃ v₀, 0≤ v₀ ∧ b=v₀+a := ⟨b-a,by linarith,by ring⟩
        obtain ⟨t₀,ht₀,ha₀⟩ : ∃ t₀, 0≤ t₀ ∧ a=t₀+1/4 := ⟨a-1/4,by linarith,by ring⟩
        try simp only [hm₀,hb₀,ha₀]
        ring_nf
        all_goals positivity
    · rw [show U*L-V^2+I*N= -(1-2*a)*(m*(4*a^2*m-4*a^2+a*b*m+2*a*b+2*a*m^3-2*a*m^2+3*a*m+3*b^2*m+2*b*m^2+9*b*m-2*b+5*m^3-6*m^2+7*m)) by unfold U L V I N;ring]
      apply mul_nonpos_of_nonpos_of_nonneg (by linarith)
      all_goals
        obtain ⟨u₀,hu₀,hm₀⟩ : ∃ u₀, 0≤ u₀ ∧ m=u₀+3 := ⟨m-3,by linarith,by ring⟩
        obtain ⟨v₀,hv₀,hb₀⟩ : ∃ v₀, 0≤ v₀ ∧ b=v₀+a := ⟨b-a,by linarith,by ring⟩
        obtain ⟨t₀,ht₀,ha₀⟩ : ∃ t₀, 0≤ t₀ ∧ a=t₀+1/4 := ⟨a-1/4,by linarith,by ring⟩
        try simp only [hm₀,hb₀,ha₀]
        ring_nf
        all_goals positivity
    all_goals unfold U W
    all_goals try unfold I L N V
    all_goals unfold J
    all_goals
      obtain ⟨u₀,hu₀,hm₀⟩ : ∃ u₀, 0≤ u₀ ∧ m=u₀+3 := ⟨m-3,by linarith,by ring⟩
      obtain ⟨v₀,hv₀,hb₀⟩ : ∃ v₀, 0≤ v₀ ∧ b=v₀+a := ⟨b-a,by linarith,by ring⟩
      obtain ⟨t₀,ht₀,ha₀⟩ : ∃ t₀, 0≤ t₀ ∧ a=t₀+1/4 := ⟨a-1/4,by linarith,by ring⟩
      try simp only [hm₀,hb₀,ha₀]
      ring_nf
      all_goals positivity
  let U' := U+2*m*(m-1)
  let W' := W+2*(m-1)+a+1
  have eq : oddForm n a b x P D =
      (1-x)*(1-x)*quad (I+t*(U'-2*M*t)) (t*(V-W'*t+(b+1)*t^2))
        (t*(L+N*t+J*t^2)) P ((1-x)*D) := by
    change form m a b 1 U V W L N I J x (1-x) x P D = _
    rw [form_expand]
    unfold quad t I M U' W'
    field_simp
  rw [eq]
  apply mul_nonneg (by positivity)
  rcases le_total (M*t) R with hl|hl
  · refine left_case (a:=a+1) (b:=b+1) (d:=1-2*a) (M:=M) (t:=t) (x:=x)
      (U:=U') (V:=V) (W:=W') (L:=L) (N:=N) (J:=J) (h:=4*m*(m-1)) (I:=I) (Z:=t)
      (R:=R) (T:=0) pa hb pd pm ht hx hx1 tx (by unfold R;linarith)
      (by unfold R;linarith) ?_ ?_ (by positivity) ?_ (by unfold V M;ring) ?_
      (by unfold L;ring) ?_ (by unfold J;have : 0< b := (by linarith); positivity)
      ?_ mode (by change M=m*(m+(a+1)+(b+1)-1);unfold M; ring) hl
    · have : 0< m-1 := (by linarith); positivity
    · unfold I
      have : 0< m-1 := (by linarith); have : 0< a := (by linarith); positivity
    · unfold U' U M R
      rw [←sub_nonneg]
      all_goals
        obtain ⟨u₀,hu₀,hm₀⟩ : ∃ u₀, 0≤ u₀ ∧ m=u₀+3 := ⟨m-3,by linarith,by ring⟩
        obtain ⟨v₀,hv₀,hb₀⟩ : ∃ v₀, 0≤ v₀ ∧ b=v₀+a := ⟨b-a,by linarith,by ring⟩
        obtain ⟨t₀,ht₀,ha₀⟩ : ∃ t₀, 0≤ t₀ ∧ a=t₀+1/4 := ⟨a-1/4,by linarith,by ring⟩
        try simp only [hm₀,hb₀,ha₀]
        ring_nf
        all_goals positivity
    · unfold W' W
      rw [←sub_nonneg]
      all_goals
        obtain ⟨u₀,hu₀,hm₀⟩ : ∃ u₀, 0≤ u₀ ∧ m=u₀+3 := ⟨m-3,by linarith,by ring⟩
        obtain ⟨v₀,hv₀,hb₀⟩ : ∃ v₀, 0≤ v₀ ∧ b=v₀+a := ⟨b-a,by linarith,by ring⟩
        obtain ⟨t₀,ht₀,ha₀⟩ : ∃ t₀, 0≤ t₀ ∧ a=t₀+1/4 := ⟨a-1/4,by linarith,by ring⟩
        try simp only [hm₀,hb₀,ha₀]
        ring_nf
        all_goals positivity
    · unfold N
      nlinarith [mul_nonneg (show 0≤ b by linarith) pd]
    · unfold R M at hl
      linarith only [mul_nonneg pd (show 0 ≤ a+1-2*(m*(m+a+b+1))*t by linarith)]
  have th : (b+1)*t≤ M-(b+1) := by
    apply le_of_mul_le_mul_right _ py
    rw [mul_assoc,tx]
    linarith only [r0]
  refine main_ray (b+1) U' V W' L N I J M (2*a*m+2*b*m+b+4*m^2+1) (m*(4*a^2*m-4*a^2+a*b*m+2*a*b+2*a*m^3-2*a*m^2+5*a*m-2*a+3*b^2*m+2*b*m^2+9*b*m-2*b+5*m^3-6*m^2+9*m-2)) (2*a*m*(a+1)*(m-1)) R G (1-2*a) t t
    ?_ hb ?_ (by linarith) ?_ ?_ (by unfold R;linarith) pd ?_
    (by unfold I L;ring) (by unfold U' U L V I N;ring) (by unfold M J W' W; ring)
    ?_ ?_ ?_ ?_ ht (by positivity) (by unfold I;ring) hl hg th _ _
  all_goals try simp only [U',W',M,G,R,I,J,L,N,U,V,W]
  all_goals try rw [← sub_nonneg]
  all_goals
    obtain ⟨u₀,hu₀,hm₀⟩ : ∃ u₀, 0≤ u₀ ∧ m=u₀+3 := ⟨m-3,by linarith,by ring⟩
    obtain ⟨v₀,hv₀,hb₀⟩ : ∃ v₀, 0≤ v₀ ∧ b=v₀+a := ⟨b-a,by linarith,by ring⟩
    obtain ⟨t₀,ht₀,ha₀⟩ : ∃ t₀, 0≤ t₀ ∧ a=t₀+1/4 := ⟨a-1/4,by linarith,by ring⟩
    try simp only [hm₀,hb₀,ha₀]
    ring_nf
    all_goals positivity
