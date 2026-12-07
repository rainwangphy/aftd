import AFTD.Prelude
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.G

/-!
# ose_square_sum_product_euclidean_card

Topic: algorithms   Node: 9a2904d84fd6

Provenance: helper lemma. OP-1304, arXiv:2611.08546; finite square-sum products and one-strong covers.

Let n,b be naturals. For each i in Fin n let d(i,a,z) be a real array on the alphabet Fin (b+2), and c(i,a) real coefficients with sum over a equal to zero and sum over a,z of c(i,a)c(i,z)d(i,a,z) strictly positive. For any finite set S of words Fin n → Fin (b+2), any real inner product space H, and any f:S→H with squared distances dist(f(x),f(y))² equal to the sum over i of d(i,x(i),y(i)) for all x,y in S, the cardinality of S is at most (b+1)^n.
-/

namespace OSETensor

private theorem negative_type {T H : Type*} [Fintype T] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (w : T → ℝ) (hz : ∑ t,w t=0) (v : T → H) :
    ∑ x,∑ y,w x*w y*dist (v x) (v y)^2 ≤ 0 := by
  let V := ∑ y,w y • v y
  have moment (x : T) : ∑ y,w y*dist (v x) (v y)^2 =
      ∑ y,w y*‖v y‖^2 - 2*inner ℝ (v x) V := by
    dsimp [V]; rw [inner_sum]; simp only [real_inner_smul_right]
    have hh (y : T) : w y*dist (v x) (v y)^2 =
        w y*‖v y‖^2-2*(w y*inner ℝ (v x) (v y))+w y*‖v x‖^2 := by
      rw [dist_eq_norm,norm_sub_sq_real]; ring
    simp_rw [hh]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul,hz,zero_mul,add_zero]
  have hip : ∑ x,w x*inner ℝ (v x) V = ‖V‖^2 := by
    rw [←real_inner_self_eq_norm_sq]
    change _=inner ℝ (∑ x,w x • v x) V
    rw [sum_inner]; simp only [real_inner_smul_left]
  simp_rw [mul_assoc,←Finset.mul_sum,moment,mul_sub]
  rw [Finset.sum_sub_distrib,←Finset.sum_mul,hz,zero_mul]
  simp_rw [show ∀ x,w x*(2*inner ℝ (v x) V)=2*(w x*inner ℝ (v x) V) by intro x; ring]
  rw [←Finset.mul_sum,hip]
  nlinarith [sq_nonneg ‖V‖]

private theorem fiber_sum {T A : Type*} [Fintype T] [Fintype A] [DecidableEq A]
    (w : T → ℝ) (p : T → A) (h : A → ℝ) :
    ∑ a,(∑ x,if p x=a then w x else 0)*h a = ∑ x,w x*h (p x) := by
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; simp [ite_mul]

private theorem marginal_quadratic {I A T : Type*} [Fintype I] [Fintype A] [Fintype T] [DecidableEq A]
    (p : T → I → A) (d : I → A → A → ℝ) (w : T → ℝ) :
    let m := fun i a => ∑ x,if p x i=a then w x else 0
    ∑ i,∑ a,∑ b,m i a*m i b*d i a b =
      ∑ x,∑ y,w x*w y*(∑ i,d i (p x i) (p y i)) := by
  intro m
  have eq (i : I) : ∑ a,∑ b,m i a*m i b*d i a b = ∑ x,∑ y,w x*w y*d i (p x i) (p y i) := by
    simp_rw [mul_assoc,←Finset.mul_sum]
    dsimp [m]
    rw [fiber_sum]
    simp_rw [fiber_sum]
  simp_rw [eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

private theorem word_rank {n b : ℕ} {T : Type*} [Fintype T] (p : T → Fin n → Fin (b+2))
    (o : T) (d : Fin n → Fin (b+2) → Fin (b+2) → ℝ) (c : Fin n → Fin (b+2) → ℝ) (hz : ∀ i,∑ a,c i a=0)
    (hc : ∀ i,0<∑ a,∑ z,c i a*c i z*d i a z)
    (hneg : ∀ w : T → ℝ, (∑ x,w x)=0 →
      ∑ x,∑ y,w x*w y*(∑ i,d i (p x i) (p y i)) ≤ 0) :
    let B : Matrix T (Fin n × Fin (b+2)) ℝ := fun x j =>
      (if p x j.1=j.2 then 1 else 0)-(if p o j.1=j.2 then 1 else 0)
    B.rank ≤ n*b := by
  classical
  intro B
  let R := B.transpose.mulVecLin.range
  let N : (Fin n → ℝ) →ₗ[ℝ] ((Fin n × Fin (b+2)) → ℝ) :=
    { toFun := fun v j => v j.1*c j.1 j.2
      map_add' := by intro x y; ext j; simp [add_mul]
      map_smul' := by intro a x; ext j; simp [mul_assoc] }
  let S : ((Fin n × Fin (b+2)) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun z i => ∑ a,z (i,a)
      map_add' := by intro x y; ext i; simp [Finset.sum_add_distrib]
      map_smul' := by intro s x; ext i; simp [Finset.mul_sum] }
  have hcn (i : Fin n) : ∃ a,c i a≠0 := by
    by_contra! h
    have hbad := hc i
    simp [h] at hbad
  choose a₀ ha₀ using hcn
  have hinj : Function.Injective N := by
    intro v w h
    funext i
    exact mul_right_cancel₀ (ha₀ i) (congrFun h (i,a₀ i))
  have hsur : Function.Surjective S := by
    intro v
    refine ⟨fun j => if j.2=(0 : Fin (b+2)) then v j.1 else 0,?_⟩
    ext i; simp [S]
  have hNR : Module.finrank ℝ N.range=n := by
    rw [LinearMap.finrank_range_of_inj hinj]; simp
  have hSR := S.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur,finrank_top] at hSR
  simp only [Module.finrank_pi,Fintype.card_fin,Fintype.card_prod] at hSR
  have hcenter (u : T → ℝ) :
      let w (x : T) := u x-(if x=o then ∑ y,u y else 0)
      (∑ x,w x)=0 ∧ ∀ i a,(B.transpose.mulVecLin u) (i,a) =
        ∑ x, if p x i=a then w x else 0 := by
    intro w
    refine ⟨by simp [w,Finset.sum_sub_distrib],?_⟩
    intro i a
    change (∑ x,((if p x i=a then (1:ℝ) else 0)-(if p o i=a then 1 else 0))*u x)=_
    have step (x : T) : (if p x i=a then w x else 0) =
        (if p x i=a then u x else 0)-(if x=o then (if p o i=a then ∑ y,u y else 0) else 0) := by
      by_cases hx : x=o
      · subst x; by_cases h : p o i=a <;> simp [w,h]
      · simp [w,hx]
    simp_rw [step]
    by_cases h : p o i=a <;> simp [sub_mul,ite_mul,h,Finset.sum_ite_irrel,Finset.sum_sub_distrib]
  have hrk : R ≤ S.ker := by
    rintro _ ⟨u,rfl⟩
    rw [LinearMap.mem_ker]
    ext i
    change ∑ a,B.transpose.mulVecLin u (i,a)=0
    simp_rw [(hcenter u).2]
    rw [Finset.sum_comm]; simpa using (hcenter u).1
  have hnk : N.range ≤ S.ker := by
    rintro _ ⟨u,rfl⟩
    ext i
    change ∑ a,u i*c i a=0
    rw [←Finset.mul_sum,hz i,mul_zero]
  have hdis : Disjoint R N.range := by
    rw [Submodule.disjoint_def]
    rintro z ⟨u,hu⟩ ⟨v,hv⟩
    let w (x : T) := u x-(if x=o then ∑ y,u y else 0)
    have he := (marginal_quadratic p d w).trans_le (hneg w (hcenter u).1)
    have hm (i : Fin n) (a : Fin (b+2)) : (∑ x,if p x i=a then w x else 0)=v i*c i a := by
      rw [←(hcenter u).2, hu, ←hv]; rfl
    change (∑ i,∑ a,∑ z,(∑ x,if p x i=a then w x else 0)*(∑ x,if p x i=z then w x else 0)*d i a z)≤0 at he
    simp_rw [hm] at he
    have fact (u x y t : ℝ) : u*x*(u*y)*t=u^2*(x*y*t) := by ring
    simp_rw [fact,←Finset.mul_sum] at he
    have hv0 (i : Fin n) : v i=0 := by
      have h := Finset.single_le_sum (f:=fun j => v j^2*(∑ a,∑ z,c j a*c j z*d j a z))
        (fun j _ => mul_nonneg (sq_nonneg _) (hc j).le) (Finset.mem_univ i)
      by_contra ne
      exact (not_le_of_gt (mul_pos (sq_pos_of_ne_zero ne) (hc i))) (h.trans he)
    rw [←hv,show v=0 from funext hv0,N.map_zero]
  have hdim := Submodule.finrank_mono (sup_le hrk hnk)
  have heq := Submodule.finrank_sup_add_finrank_inf_eq R N.range
  rw [hdis.eq_bot,finrank_bot,add_zero,hNR] at heq
  have hBR : B.rank=Module.finrank ℝ R := by rw [←Matrix.rank_transpose]; rfl
  rw [hBR]
  nlinarith

private theorem prod_bound {n b : ℕ} (r : Fin n → ℕ) (h : ∑ i,r i ≤ n*b) :
    ∏ i,(r i+1) ≤ (b+1)^n := by
  cases n with
  | zero => simp
  | succ n =>
    let z (i : Fin (n+1)) : ℝ := r i+1
    have hg := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin (n+1) => (1:ℝ)) z
      (by intros; norm_num) (by simp; positivity) (by intros; dsimp [z]; positivity)
    simp only [Real.rpow_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,one_mul] at hg
    have hn : (0:ℝ)<(n+1:ℕ) := by positivity
    have hz : (∑ i,z i)/(n+1:ℕ) ≤ (b:ℝ)+1 := by
      rw [div_le_iff₀ hn]
      have h' : (∑ i,(r i:ℝ)) ≤ ((n+1:ℕ):ℝ)*(b:ℝ) := by exact_mod_cast h
      dsimp [z]; rw [Finset.sum_add_distrib]; simp; push_cast at *; nlinarith
    have hp := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg (by intro i _; dsimp [z]; positivity)) _)
      (hg.trans hz) (n+1)
    rw [Real.rpow_inv_natCast_pow (by dsimp [z]; positivity) (by omega : n+1≠0)] at hp
    dsimp [z] at hp
    exact_mod_cast hp

private theorem word_count {n b : ℕ} {T : Type*} [Fintype T] (p : T → Fin n → Fin (b+2))
    (hinj : Function.Injective p) (o : T)
    (B : Matrix T (Fin n × Fin (b+2)) ℝ)
    (hB : ∀ t i a,B t (i,a)=(if p t i=a then 1 else 0)-(if p o i=a then 1 else 0))
    (hrank : B.rank ≤ n*b) : Fintype.card T ≤ (b+1)^n := by
  classical
  obtain ⟨K,g,hg,hspan,hind⟩ := exists_linearIndependent' ℝ B.col
  letI : Fintype K := Fintype.ofInjective g hg
  let L (i : Fin n) := {q : K // (g q).1=i}
  let r (i : Fin n) := Fintype.card (L i)
  have hcard : ∑ i,r i=Fintype.card K := by
    rw [←Fintype.card_sigma]; exact Fintype.card_congr (Equiv.sigmaFiberEquiv (fun q => (g q).1))
  have hb : Fintype.card K = B.rank := by
    rw [Matrix.rank_eq_finrank_span_cols,←hspan]
    exact linearIndependent_iff_card_eq_finrank_span.mp hind
  let code (x : T) (i : Fin n) : Option (L i) :=
    if h : ∃ q : L i, (g q.val).2=p x i then some h.choose else none
  have det (x y : T) (h : code x=code y) (q : K) : B.col (g q) x = B.col (g q) y := by
    let i := (g q).1
    let a := (g q).2
    have one (z : T) (hz : p z i=a) : ∃ q : L i, (g q.val).2=p z i := ⟨⟨q,rfl⟩,hz.symm⟩
    have eqv (x y : T) (hh : code x i=code y i) (hx : p x i=a) : p y i=a := by
      have ex := one x hx
      dsimp [code] at hh
      rw [dif_pos ex] at hh
      split at hh
      next ey =>
        have hq := Option.some.inj hh
        exact ey.choose_spec.symm.trans ((congrArg (fun z : L i => (g z.val).2) hq).symm.trans (ex.choose_spec.trans hx))
      next => contradiction
    have equiv := Iff.intro (eqv x y (congrFun h i)) (eqv y x (congrFun h.symm i))
    change B x (i,a)=B y (i,a)
    rw [hB,hB]; simp only [equiv]
  have hcode : Function.Injective code := by
    intro x y h
    let ev := (LinearMap.proj (R:=ℝ) (φ:=fun _ : T => ℝ) x - LinearMap.proj (R:=ℝ) (φ:=fun _ : T => ℝ) y : (T→ℝ) →ₗ[ℝ] ℝ)
    have hle : Submodule.span ℝ (Set.range B.col) ≤ ev.ker := by
      rw [←hspan,Submodule.span_le]
      rintro _ ⟨q,rfl⟩
      exact sub_eq_zero.mpr (det x y h q)
    apply hinj; funext i
    have hh := hle (Submodule.subset_span (Set.mem_range_self (f:=B.col) (i,p x i)))
    change B x (i,p x i)-B y (i,p x i)=0 at hh
    rw [hB,hB] at hh
    by_contra ne
    simp [Ne.symm ne] at hh <;> linarith
  calc Fintype.card T ≤ Fintype.card (∀ i,Option (L i)) := Fintype.card_le_of_injective code hcode
       _ = ∏ i,(r i+1) := by simp [r,Fintype.card_pi]
       _ ≤ _ := prod_bound r (by rw [hcard,hb]; exact hrank)
end OSETensor

theorem ose_square_sum_product_euclidean_card (n b : ℕ)
    (d : Fin n → Fin (b+2) → Fin (b+2) → ℝ) (c : Fin n → Fin (b+2) → ℝ)
    (hz : ∀ i,∑ a,c i a=0) (hc : ∀ i,0<∑ a,∑ z,c i a*c i z*d i a z)
    (S : Finset (Fin n → Fin (b+2)))
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : S → H) (hf : ∀ x y,dist (f x) (f y)^2=∑ i,d i (x.val i) (y.val i)) :
    S.card ≤ (b+1)^n := by
  classical
  by_cases h : S.Nonempty
  · let o : S := ⟨h.choose,h.choose_spec⟩
    let B : Matrix S (Fin n × Fin (b+2)) ℝ := fun x j =>
      (if x.val j.1=j.2 then 1 else 0)-(if o.val j.1=j.2 then 1 else 0)
    have hr := OSETensor.word_rank (fun x : S => x.val) o d c hz hc (fun w hw => by
      simpa only [hf] using OSETensor.negative_type w hw f)
    simpa using OSETensor.word_count (fun x : S => x.val) Subtype.val_injective o B (fun _ _ _ => rfl) hr
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]
