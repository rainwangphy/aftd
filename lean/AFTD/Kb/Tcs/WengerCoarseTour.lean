import AFTD.Prelude
import AFTD.Kb.Tcs.PGroupCayleyCycle

/-!
# wenger_coarse_tour

Topic: graphs   Node: 615ffd63ecb5

Provenance: helper lemma. OP-4398, arXiv:2612.38329, construction from (7) and Lemma 3.7. Apply arXiv:2611.13415 Corollary 2.6 after passing to the projected levels.

Consider words in n+1 coordinates over a finite field of characteristic p with n+1 at most the field order. Project levels by an additive idempotent l, and take an additive subgroup V with zero first coordinate invariant under binomial shifts. Move each word x along its moment direction to level l(x₀), then reduce it modulo V. The resulting classes have a cyclic listing, once each, represented at projected levels, with every link witnessed by adding a scalar multiple of the current moment direction to a word in the first class to reach the next class.
-/

namespace WGCoarse

lemma regular {p : ℕ} [Fact p.Prime] {C : Type*} [Finite C]
    (o : C) (mul : C → C → C)
    (assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (lo : ∀ x, mul o x = x) (ro : ∀ x, mul x o = x)
    (period : ∀ x, (mul x)^[p^2] o = o)
    (R : C → C → Prop)
    (inv : ∀ g x y, R x y → R (mul g x) (mul g y)) (ne : ∃ d, R o d)
    (tr : ∀ Q : C → Prop, (∀ x y, R x y → Q x → Q y) → Q o → ∀ y, Q y) :
    ∃ (m : ℕ) (x : ℕ → C), 0 < m ∧ x m = x 0 ∧ Set.InjOn x (Set.Iio m) ∧
      (∀ i < m, R (x i) (x (i+1))) ∧ ∀ y, ∃ i < m, x i = y := by
  have step (x : C) (n : ℕ) : mul ((mul x)^[n] o) x = (mul x)^[n+1] o := by
    induction n with
    | zero => exact (lo x).trans (ro x).symm
    | succ n ih =>
      rw [Function.iterate_succ_apply' (mul x) n o,assoc,ih]
      exact (Function.iterate_succ_apply' (mul x) (n+1) o).symm
  have pos : 1 ≤ p^2 := pow_pos (Fact.out : p.Prime).pos 2
  have left (x : C) : mul ((mul x)^[p^2-1] o) x = o := by
    rw [step,Nat.sub_add_cancel pos,period]
  let : Group C :=
    { mul := mul
      one := o
      inv := fun x => (mul x)^[p^2-1] o
      mul_assoc := assoc
      one_mul := lo
      mul_one := ro
      inv_mul_cancel := left }
  have hp : IsPGroup p C := by
    intro x
    refine ⟨2,?_⟩
    rw [← mul_left_iterate_apply_one]
    exact period x
  exact p_group_cayley_cycle hp R inv ne tr

end WGCoarse

namespace WGCoarse

variable {F : Type*} [Field F] {n : ℕ}

def v (n : ℕ) (t : F) : Fin (n+1) → F := fun i => t ^ i.val

noncomputable def shear (n : ℕ) (b : F) :
    (Fin (n+1) → F) →ₗ[F] (Fin (n+1) → F) where
  toFun x i := ∑ j ∈ Finset.range (i.val+1),
    x (Fin.ofNat (n+1) j) * b ^ (i.val-j) * (i.val.choose j : F)
  map_add' := by
    intro x y
    funext i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma shear_zero_coord (b : F) (x : Fin (n+1) → F) : shear n b x 0 = x 0 := by
  change (∑ j ∈ Finset.range (0+1),
    x (Fin.ofNat (n+1) j) * b ^ (0-j) * (Nat.choose 0 j : F)) = x 0
  have hz : Fin.ofNat (n+1) 0 = 0 := by
    apply Fin.ext
    simp [Fin.ofNat]
  simp

lemma shear_v (n : ℕ) (b t : F) : shear n b (v n t) = v n (t+b) := by
  funext i
  change (∑ j ∈ Finset.range (i.val+1),
    t ^ (Fin.ofNat (n+1) j).val * b ^ (i.val-j) * (i.val.choose j : F)) = (t+b) ^ i.val
  rw [add_pow]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have h := Finset.mem_range.mp hj
  simp only [Fin.ofNat, Nat.mod_eq_of_lt (show j < n+1 by omega)]

end WGCoarse

namespace WGCoarse

variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

open Matrix in
lemma span_v (hn : n+1 ≤ Fintype.card F) :
    Submodule.span F (Set.range (v (F := F) n)) = ⊤ := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin (n+1) ↪ F) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hn)
  let A := vandermonde (fun i => e i)
  have unit : IsUnit A.det := isUnit_iff_ne_zero.mpr
    (det_vandermonde_ne_zero_iff.mpr e.injective)
  refine eq_top_iff.mpr ?_
  intro x _
  have he : (x ᵥ* A⁻¹) ᵥ* A = x := by
    rw [vecMul_vecMul,nonsing_inv_mul A unit,vecMul_one]
  rw [← he,vecMul_eq_sum]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  apply Submodule.subset_span
  refine ⟨e i,?_⟩
  funext j
  simp only [A,v,vandermonde_apply]

lemma connected (hn : n+1 ≤ Fintype.card F) (Q : (Fin (n+1) → F) → Prop)
    (step : ∀ (x : Fin (n+1) → F) (a : F), Q x → Q (x + a • v n (x 0)))
    (zero : Q 0) (x : Fin (n+1) → F) : Q x := by
  classical
  have shift (t : F) (y : Fin (n+1) → F) (c : F) (hy : Q y) :
      Q (y + c • v n t) := by
    let a := y 0 - t
    let S : {z // Q z} → {z // Q z} := fun z =>
      ⟨z.val + a • v n (z.val 0),step z.val a z.property⟩
    have level (z : {z // Q z}) : (S z).val 0 = z.val 0 + a := by
      simp [S,v]
    have hi : Function.Injective S := by
      intro z w e
      have k : z.val 0 + a = w.val 0 + a := by rw [← level,e,level]
      have eq : z.val + a • v n (z.val 0) = w.val + a • v n (w.val 0) :=
        congrArg Subtype.val e
      rw [add_right_cancel k] at eq
      exact Subtype.ext (add_right_cancel eq)
    obtain ⟨z,hz⟩ := (Finite.injective_iff_surjective.mp hi) ⟨y,hy⟩
    have k : z.val 0 + a = y 0 := by rw [← level,hz]
    have ha : y 0 = t + a := by dsimp only [a]; ring
    have ht : z.val 0 = t := add_right_cancel (k.trans ha)
    have he : z.val + a • v n (z.val 0) = y := congrArg Subtype.val hz
    have h := step z.val (a+c) z.property
    rw [add_smul,← add_assoc,he,ht] at h
    exact h
  have hx : x ∈ Submodule.span F (Set.range (v (F := F) n)) := by
    rw [span_v hn]
    exact Submodule.mem_top
  have move : ∀ (y : Fin (n+1) → F) (c : F), Q y → Q (y + c • x) := by
    refine Submodule.span_induction
      (p := fun z _ => ∀ (y : Fin (n+1) → F) (c : F), Q y → Q (y + c • z)) ?_ ?_ ?_ ?_ hx
    · rintro z ⟨t,rfl⟩
      exact shift t
    · intro y c hy
      simpa using hy
    · intro z w _ _ hz hw y c hy
      rw [smul_add,← add_assoc]
      exact hw _ c (hz y c hy)
    · intro a z _ hz y c hy
      rw [smul_smul]
      exact hz y (c*a) hy
  simpa using move 0 1 zero

end WGCoarse

namespace WGCoarse
variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

lemma shear_sum (hn : n+1 ≤ Fintype.card F) (a b : F) (x : Fin (n+1) → F) :
    shear n (b+a) x = shear n a (shear n b x) := by
  have h : x ∈ Submodule.span F (Set.range (v (F := F) n)) := by
    rw [span_v hn]
    exact Submodule.mem_top
  refine Submodule.span_induction (p := fun y _ =>
    shear n (b+a) y = shear n a (shear n b y)) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨t,rfl⟩
    rw [shear_v,shear_v,shear_v,add_assoc]
  · simp
  · intro u w _ _ h1 h2
    simp [h1,h2]
  · intro c y _ hy
    simp [hy]

lemma shear_id (hn : n+1 ≤ Fintype.card F) (x : Fin (n+1) → F) : shear n 0 x = x := by
  have h : x ∈ Submodule.span F (Set.range (v (F := F) n)) := by
    rw [span_v hn]
    exact Submodule.mem_top
  refine Submodule.span_induction (p := fun y _ => shear n 0 y = y) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨t,rfl⟩
    rw [shear_v,add_zero]
  · simp
  · intro u w _ _ h1 h2
    simp [h1,h2]
  · intro c y _ hy
    simp [hy]

def base (l : F →+ F) (x : Fin (n+1) → F) :=
  x - (x 0 - l (x 0)) • v n (x 0)

omit [Fintype F] in
lemma base_level (l : F →+ F) (x : Fin (n+1) → F) : base l x 0 = l (x 0) := by
  simp [base,v]

omit [Fintype F] in
lemma fixed_base (l : F →+ F) (x : Fin (n+1) → F) (hx : l (x 0)=x 0) : base l x = x := by
  simp [base,hx]

noncomputable def act (x y : Fin (n+1) → F) := x + shear n (x 0) y

omit [Fintype F] in
lemma level (x y : Fin (n+1) → F) : act x y 0 = x 0 + y 0 := by
  rw [act,Pi.add_apply,shear_zero_coord]

lemma act_assoc (hn : n+1 ≤ Fintype.card F) (x y z : Fin (n+1) → F) :
    act (act x y) z = act x (act y z) := by
  change act x y + shear n (act x y 0) z = _
  rw [level,add_comm (x 0),shear_sum hn]
  simp [act,add_assoc]

omit [Fintype F] in
lemma base_act (l : F →+ F) (x y : Fin (n+1) → F) (hx : l (x 0)=x 0) :
    base l (act x y) = act x (base l y) := by
  rw [base,level,map_add,hx,add_sub_add_left_eq_sub]
  simp only [act,base,map_sub,map_smul,shear_v,add_sub_assoc,add_comm (x 0)]

omit [Fintype F] in
lemma equivariant (x y : Fin (n+1) → F) (a : F) :
    act x (y + a • v n (y 0)) = act x y + a • v n (act x y 0) := by
  rw [level,add_comm (x 0)]
  simp [act,shear_v,add_assoc]

lemma exponent (p : ℕ) [CharP F p] (hn : n+1 ≤ Fintype.card F) (x : Fin (n+1) → F) :
    (act x)^[p^2] 0 = 0 := by
  have rep (i : ℕ) (y : Fin (n+1) → F) : (act x)^[i] y = act ((act x)^[i] 0) y := by
    induction i with
    | zero => simp [act,shear_id hn]
    | succ i ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' _ i 0,ih,act_assoc hn]
  have lv (i : ℕ) : ((act x)^[i] 0) 0 = i • (x 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply',level,ih,add_comm,add_nsmul,one_nsmul]
  let y := (act x)^[p] 0
  have y0 : y 0=0 := by simp [y,lv,nsmul_eq_mul]
  have times (j : ℕ) : (act x)^[p*j] 0 = j • y := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, Nat.add_comm (p*j) p,Function.iterate_add_apply,ih,rep p]
      change act y _ = _
      rw [act,y0,shear_id hn,add_comm y,add_nsmul,one_nsmul]
  rw [sq,times]
  funext i
  simp [nsmul_eq_mul]

lemma representatives {W : Type*} [AddCommGroup W] (V : AddSubgroup W) :
    ∃ q : W → W, q 0=0 ∧ (∀ x, q x - x ∈ V) ∧ ∀ x y, x-y ∈ V → q x = q y := by
  let u (x : W) := (x : W ⧸ V)
  have ok (x : W) : (u x).out - x ∈ V :=
    QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq (u x))
  refine ⟨fun x => (u x).out - (u 0).out,sub_self _,?_,?_⟩
  · intro x
    rw [sub_right_comm]
    exact V.sub_mem (ok x) (by simpa using ok 0)
  · intro x y h
    dsimp only
    rw [show u x = u y from QuotientAddGroup.eq_iff_sub_mem.mpr h]

end WGCoarse

open WGCoarse in
theorem wenger_coarse_tour (F : Type*) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime]
    [CharP F p] (n : ℕ) (hn : n+1 ≤ Fintype.card F)
    (l : F →+ F) (hl : ∀ t, l (l t) = l t) (V : AddSubgroup (Fin (n+1) → F))
    (hz : ∀ x ∈ V, x 0=0) (hs : ∀ a : F, ∀ x ∈ V, shear n a x ∈ V) :
    ∃ (m : ℕ) (s : ℕ → Fin (n+1) → F), 0 < m ∧ s m=s 0 ∧
      (∀ i < m, l (s i 0)=s i 0) ∧
      (∀ i < m, ∀ j < m, s i - s j ∈ V → i=j) ∧
      (∀ x, ∃ i < m, s i - base l x ∈ V) ∧
      ∀ i < m, ∃ (x : Fin (n+1) → F) (a : F), s i - base l x ∈ V ∧ s (i+1) - base l (x + a • v n (x 0)) ∈ V := by
  classical
  obtain ⟨q,q0,qsub,qeq⟩ := representatives V
  let P (x : Fin (n+1) → F) := q (base l x)
  have lev (x : Fin (n+1) → F) : P x 0 = l (x 0) := by
    have z := hz _ (qsub (base l x))
    rw [Pi.sub_apply,base_level,sub_eq_zero] at z
    exact z
  have P0 : P 0=0 := by rw [show P 0=q 0 by simp [P,base],q0]
  have fixed (x : Fin (n+1) → F) : base l (P x)=P x := fixed_base _ _ (by rw [lev,hl])
  have idem (x : Fin (n+1) → F) : P (P x) = P x := by
    change q (base l (P x)) = q (base l x)
    rw [fixed]
    exact qeq _ _ (qsub _)
  let C := {x : Fin (n+1) → F // P x=x}
  let c (x : Fin (n+1) → F) : C := ⟨P x,idem x⟩
  have ff (x : C) : l (x.val 0) = x.val 0 := (lev x.val).symm.trans (congrFun x.property 0)
  have fq (x : C) : q x.val = x.val := by
    have h := x.property
    change q (base l x.val)=x.val at h
    rwa [fixed_base _ _ (ff x)] at h
  have right (x : C) (y : Fin (n+1) → F) :
      P (act x.val (P y))=P (act x.val y) := by
    unfold P
    rw [base_act _ _ _ (ff x),base_act _ _ _ (ff x),fixed y]
    apply qeq
    rw [act,act,add_sub_add_left_eq_sub,← map_sub]
    exact hs _ _ (qsub _)
  have left (x : Fin (n+1) → F) (hx : l (x 0)=x 0) (z : Fin (n+1) → F) :
      P (act (P x) z) = P (act x z) := by
    have e : P x 0=x 0 := (lev x).trans hx
    apply qeq
    rw [base_act _ _ _ (by rw [e,hx]),base_act _ _ _ hx,act,act,e,add_sub_add_right_eq_sub]
    unfold P
    rw [fixed_base _ _ hx]
    exact qsub _
  let mul (x y : C) := c (act x.val y.val)
  let R (x y : C) := ∃ (z : Fin (n+1) → F) (a : F), c z=x ∧ c (z+a • v n (z 0))=y
  let o : C := c 0
  have actC (x : C) (y : Fin (n+1) → F) :
      mul x (c y)=c (act x.val y) := Subtype.ext (right x y)
  have fixC (x : C) : c x.val=x := Subtype.ext x.property
  have assoc (x y z : C) : mul (mul x y) z = mul x (mul y z) := by
    apply Subtype.ext
    change P (act (P (act x.val y.val)) z.val) = P (act x.val (P (act y.val z.val)))
    rw [left _ (by rw [level,map_add,ff,ff]),right,act_assoc hn]
  have lo (x : C) : mul o x = x := by
    change c (act (P 0) x.val)=x
    simpa [P0,act,shear_id hn] using fixC x
  have ro (x : C) : mul x o = x := by
    change mul x (c 0)=x
    rw [actC]
    simpa [act] using fixC x
  have period (x : C) : (mul x)^[p^2] o = o := by
    have it (j : ℕ) : (mul x)^[j] o = c ((act x.val)^[j] 0) := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply',ih,actC,Function.iterate_succ_apply' (act x.val)]
    rw [it,exponent p hn]
  have inv (g x y : C) (h : R x y) : R (mul g x) (mul g y) := by
    obtain ⟨z,a,rfl,rfl⟩ := h
    exact ⟨act g.val z,a,(actC g _).symm,by rw [← equivariant,actC]⟩
  have tr (Q : C → Prop) (step : ∀ x y, R x y → Q x → Q y) (zero : Q o) (y : C) : Q y := by
    rw [← fixC y]
    exact connected hn (fun x => Q (c x)) (fun x a => step _ _ ⟨x,a,rfl,rfl⟩) zero y.val
  obtain ⟨m,s,hm,cl,inj,edge,cov⟩ := regular (p := p) o mul assoc lo ro period R inv
    ⟨o,0,0,rfl,by simp [o]⟩ tr
  refine ⟨m,fun i => (s i).val,hm,congrArg Subtype.val cl,fun i _ => ff _,?_,?_,?_⟩
  · intro i hi j hj e
    apply inj hi hj
    exact Subtype.ext ((fq (s i)).symm.trans ((qeq _ _ e).trans (fq (s j))))
  · intro x
    obtain ⟨i,hi,h⟩ := cov (c x)
    exact ⟨i,hi,by dsimp only; rw [h]; exact qsub _⟩
  · intro i hi
    obtain ⟨x,a,he,hf⟩ := edge i hi
    exact ⟨x,a,by dsimp only; rw [← he]; exact qsub _,by dsimp only; rw [← hf]; exact qsub _⟩
