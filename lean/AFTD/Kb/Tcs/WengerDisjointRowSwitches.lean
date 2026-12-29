import AFTD.Prelude
import AFTD.Kb.Tcs.WengerCoarseTour
import AFTD.Kb.Tcs.WengerRowEmbedding
import AFTD.Kb.Tcs.BinomialLargeProjectionFibres
import AFTD.Kb.Tcs.PGroupDisjointSlotTree
import AFTD.Kb.Tcs.PGroupOrbitTree
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.PGroupCayleyCycle
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# wenger_disjoint_row_switches

Topic: graphs   Node: c6e1ab3c132b

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1 and the regular action in Section 3. Auxiliary to the short row construction over nonprime fields.

Over a finite field of odd prime characteristic p and size at least p², in dimensions 1≤n≤p−2 there is a bijective organization of the moment-curve words into cyclic rows of p unit jumps. A connected collection of p-way switches has tree size, uses distinct rows within each switch and never reuses a position. The next row entry after each cut is accessible from the preceding cut by a single moment jump. Switches at a fixed slot with jump length two cover every row.
-/

namespace WGPorts

lemma curve_basis {F : Type*} [Field F] [Fintype F] (p : ℕ) [Fact p.Prime]
    [CharP F p] (hp : 3 ≤ p) [Algebra (ZMod p) F] :
    ∃ (J : Set (F × F)) (b : Module.Basis J (ZMod p) (F × F)) (h a : J),
      h ≠ a ∧ b h = (1,-1) ∧ b a = ((1:F),-2*1-1^2) ∧
      ∀ i, i ≠ h → ∃ c : F, b i = (c,-2*c-c^2) := by
  classical
  have two : (2 : F) ≠ 0 := by
    rw [← Nat.cast_two,Ne,CharP.cast_eq_zero_iff F p]
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  let H : F × F := (1,-1)
  let D : F → F × F := fun c => (c,-2*c-c^2)
  let T := insert H (Set.range D)
  have hn : H ≠ 0 := fun e => one_ne_zero (show (1 : F) = 0 from congrArg Prod.fst e)
  have avoid (r : ZMod p) : r • H ≠ D 1 := by
    intro e
    have h₁ : r • (1 : F) = 1 := congrArg Prod.fst e
    have h₂ : r • (-(1 : F)) = -2*1-1^2 := congrArg Prod.snd e
    rw [smul_neg,h₁] at h₂
    apply two
    linear_combination h₂
  have ne : H ≠ D 1 := by simpa only [one_smul] using avoid 1
  have li : LinearIndepOn (ZMod p) id {H,D 1} := linearIndepOn_id_pair hn avoid
  have sub : ({H,D 1} : Set (F × F)) ⊆ T := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with e|e
    · exact Set.mem_insert_iff.mpr (Or.inl e)
    exact Set.mem_insert_of_mem H ⟨1,(Set.mem_singleton_iff.mp e).symm⟩
  have full : ⊤ ≤ Submodule.span (ZMod p) T := by
    let V := Submodule.span (ZMod p) T
    have curve (u : F) : D u ∈ V :=
      Submodule.subset_span (Set.mem_insert_of_mem H (show D u ∈ Set.range D from ⟨u,rfl⟩))
    -- A second difference gives an arbitrary vertical vector.
    have vert (y : F) : (0,y) ∈ V := by
      let u := -(y/2)
      have hu : -2*u = y := by
        unfold u
        rw [neg_mul_neg,mul_comm,div_mul_cancel₀ _ two]
      have eq : ((0 : F),y) = D (u+1) - D u - D 1 := by
        apply Prod.ext
        · change (0 : F) = u+1-u-1
          ring
        · change y = (-2*(u+1)-(u+1)^2) - (-2*u-u^2) - (-2*1-1^2)
          linear_combination -hu
      rw [eq]
      exact V.sub_mem (V.sub_mem (curve _) (curve _)) (curve _)
    rintro ⟨x,y⟩ _
    have eq : (x,y) = D x + (0,y - (D x).2) := by
      apply Prod.ext
      · exact (add_zero x).symm
      · change y = (D x).2 + (y - (D x).2)
        ring
    rw [eq]
    exact V.add_mem (curve x) (vert _)
  let J := li.extend sub
  let b : Module.Basis J (ZMod p) (F × F) := Module.Basis.extendLe li sub full
  have val (i : J) : b i = i.val := Module.Basis.extendLe_apply_self li sub full i
  let h : J := ⟨H,li.subset_extend sub (Set.mem_insert _ _)⟩
  let a : J := ⟨D 1,li.subset_extend sub (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  refine ⟨J,b,h,a,fun e => ne (congrArg Subtype.val e),val h,val a,?_⟩
  intro i hi
  have hit : i.val ∈ insert H (Set.range D) := li.extend_subset sub i.property
  rcases Set.mem_insert_iff.mp hit with e|⟨c,hc⟩
  · exact (hi (Subtype.ext e)).elim
  exact ⟨c,(val i).trans hc.symm⟩

end WGPorts

namespace WGPorts

lemma wide_plane {F : Type*} [Field F] [Fintype F] {p : ℕ} [Fact p.Prime]
    [CharP F p] [Algebra (ZMod p) F] {I : Type*}
    (b : Module.Basis I (ZMod p) (F × F)) (A : AddSubgroup (F × F)) (J : Finset I)
    (hu : ∀ j ∈ J, ∃ x ∈ A, ∀ i, b.repr x i ≠ 0 ↔ i = j) :
    p ^ J.card ≤ Nat.card A ∧
      ∀ x : F × F, (∀ i ∉ J, b.repr x i = 0) → x ∈ A := by
  classical
  have hb : ∀ j ∈ J, b j ∈ A := by
    intro j hj
    obtain ⟨x, hx, hs⟩ := hu j hj
    have hn : b.repr x j ≠ 0 := (hs j).mpr rfl
    have he : (b.repr x j)⁻¹ • x = b j := by
      apply b.repr.injective
      apply Finsupp.ext
      intro i
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self_apply]
      by_cases hi : i = j
      · subst i
        rw [if_pos rfl, inv_mul_cancel₀ hn]
      · have hz : b.repr x i = 0 := by
          by_contra h
          exact hi ((hs i).mp h)
        rw [if_neg (Ne.symm hi), hz, mul_zero]
    rw [← he]
    exact ZMod.smul_mem hx (b.repr x j)⁻¹
  have hA : ∀ x : F × F, (∀ i ∉ J, b.repr x i = 0) → x ∈ A := by
    intro x hx
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    apply A.sum_mem
    intro i hi
    have hij : i ∈ J := by
      by_contra hn
      exact (Finsupp.mem_support_iff.mp hi) (hx i hn)
    exact ZMod.smul_mem (hb i hij) _
  refine ⟨?_, hA⟩
  let proj : A → (J → ZMod p) := fun x i => b.repr x.val i.val
  have hproj : Function.Surjective proj := by
    intro f
    let v : I →₀ ZMod p := Finsupp.onFinset J
      (fun i => if hi : i ∈ J then f ⟨i, hi⟩ else 0) (by
        intro i hi
        by_contra hn
        exact hi (dif_neg hn))
    have hv : b.repr.symm v ∈ A := by
      apply hA
      intro i hi
      rw [b.repr.apply_symm_apply]
      simp [v, hi]
    refine ⟨⟨b.repr.symm v, hv⟩, ?_⟩
    funext i
    change b.repr (b.repr.symm v) i.val = f i
    rw [b.repr.apply_symm_apply]
    simp [v, i.property]
  calc
    p ^ J.card = Nat.card (J → ZMod p) := by
      rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ Nat.card A := Nat.card_le_card_of_surjective proj hproj

end WGPorts

namespace WGCoarse

lemma short_exponent {F : Type*} [Field F] [Fintype F]
    (p : ℕ) [Fact p.Prime] [CharP F p] {n : ℕ} (hn : n+1 < p)
    (hf : n+1 ≤ Fintype.card F) (x : Fin (n+1) → F) :
    (act x)^[p] 0 = 0 := by
  obtain ⟨P,hP⟩ := prime_row_antiderivative (F := F) p n (by omega)
  have moments (a t : F) (j : ℕ) (hj : j < n+1) :
      (∑ i ∈ Finset.range p, (t+(i:F)*a)^j) = 0 := by
    by_cases ha : a = 0
    · simp [ha,nsmul_eq_mul]
    cases j with
    | zero => simp [nsmul_eq_mul]
    | succ j =>
      let z : Fin n := ⟨j,by omega⟩
      let Q (i : ℕ) := P (t/a+(i:F)) z * a^(j+1)
      calc
        _ = ∑ i ∈ Finset.range p, (Q (i+1) - Q i) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          have eq : (t/a+(i:F))*a = t+(i:F)*a := by
            rw [add_mul,div_mul_cancel₀ _ ha]
          unfold Q
          rw [Nat.cast_succ,← add_assoc,hP,add_mul,add_sub_cancel_left]
          change (t+(i:F)*a)^(j+1) = (t/a+(i:F))^(j+1)*a^(j+1)
          rw [← mul_pow,eq]
        _ = Q p - Q 0 := Finset.sum_range_sub Q p
        _ = 0 := by simp [Q]
  have rep (i : ℕ) (y : Fin (n+1) → F) : (act x)^[i] y = act ((act x)^[i] 0) y := by
    induction i with
    | zero => simp [act,shear_id hf]
    | succ i ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' _ i 0,ih,act_assoc hf]
  have lv (i : ℕ) : ((act x)^[i] 0) 0 = i • (x 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply',level,ih,add_comm,add_nsmul,one_nsmul]
  have terms (m : ℕ) : (act x)^[m] 0 =
      ∑ i ∈ Finset.range m, shear n ((i:F)*x 0) x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply,rep m,show act x 0 = x by simp [act],
        Finset.sum_range_succ]
      change (act x)^[m] 0 + shear n (((act x)^[m] 0) 0) x = _
      rw [lv,nsmul_eq_mul,ih]
  have hx : x ∈ Submodule.span F (Set.range (v (F := F) n)) := by
    rw [span_v hf]
    exact Submodule.mem_top
  rw [terms]
  refine Submodule.span_induction (p := fun y _ =>
    (∑ i ∈ Finset.range p, shear n ((i:F)*x 0) y) = 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨t,rfl⟩
    funext j
    simp only [Finset.sum_apply,shear_v,Pi.zero_apply]
    exact moments (x 0) t j.val j.isLt
  · simp
  · intro u w _ _ h1 h2
    simp only [map_add,Finset.sum_add_distrib,h1,h2,add_zero]
  · intro c y _ hy
    simp only [map_smul,← Finset.smul_sum,hy,smul_zero]

end WGCoarse

namespace WGPorts
open WGPGroup

variable {p : ℕ} [Fact p.Prime]

def nextIdx (i : Fin p) : Fin p :=
  ⟨(i.val+1)%p,Nat.mod_lt _ (Fact.out : p.Prime).pos⟩

def Layout {X : Type*} (p : ℕ) [Fact p.Prime] (T : X → X) (R L : X → X → Prop) :=
  ∃ (r : ℕ) (port : Fin r × Fin p ≃ X) (B : Finset (Fin p → Fin r × Fin p)) (s : Fin p),
    B.card*(p-1)+1 = r ∧
    (∀ x i, port (x,nextIdx i) = T (port (x,i))) ∧
    (∀ u ∈ B, ∀ v ∈ B, ∀ i j, u i = v j → u=v ∧ i=j) ∧
    (∀ u ∈ B, ∀ i j, (u i).1=(u j).1 → i=j) ∧
    (∀ u ∈ B, ∀ i, R (port (u i)) (port (u (nextIdx i)))) ∧
    (∀ x, ∃ u ∈ B, (∃ i, (u i).1=x) ∧
      ∀ i, (u i).2=s ∧ L (port (u i)) (port (u (nextIdx i)))) ∧
    (∀ Q : Fin r → Prop, (∀ u ∈ B, ∀ i j, Q (u i).1 → Q (u j).1) →
      ∀ x y, Q x → Q y)

variable {G : Type*} [Group G] [Finite G] {I : Type*} [Fintype I]
    {X : Type*} {T : X → X} {R L : X → X → Prop}

omit [Finite G] in
lemma advance_pow (x : G) (hx : x ^ p = 1) (i : Fin p) :
    x ^ (nextIdx i).val = x ^ i.val * x := by
  rw [← pow_succ]
  change x ^ ((i.val+1)%p) = _
  by_cases h : i.val+1=p
  · rw [h,Nat.mod_self,hx,pow_zero]
  rw [Nat.mod_eq_of_lt (show i.val+1 < p by omega)]

lemma layout_of_slots (hp : IsPGroup p G) (hp3 : 3 ≤ p) {e : ℕ} (he : 2 ≤ e)
    (hi : Fintype.card I=2*e) (χ : I → G →* Multiplicative (ZMod p))
    (wide : Wide e χ) (d : I → G) (ord : ∀ i, d i ^ p=1)
    (orth : ∀ i j, χ i (d j) ≠ 1 ↔ i=j)
    (h a : I) (ne : h ≠ a) (g : G ≃ X)
    (step : ∀ x, g (x*d h)=T (g x))
    (link : ∀ x i, i ≠ h → R (g x) (g (x*d i)))
    (good : ∀ x, L (g x) (g (x*d a))) :
    Layout p T R L := by
  classical
  have nz := (orth h h).mpr rfl
  have sp : Spans p (d h) {x | x ∈ Set.range d ∧ χ h x=1} := by
    intro ψ hh hd
    apply kills χ wide (by omega) d orth
    intro i
    by_cases eq : i=h
    · subst i
      exact hh
    exact hd _ ⟨⟨i,rfl⟩,by_contra fun h' => eq ((orth h i).mp h').symm⟩
  obtain ⟨sur,_⟩ := slices hp nz sp
  let J := {i // i ≠ h}
  let K := (χ h).ker
  let _ := Fintype.ofFinite K
  let φ (i : J) := (χ i.val).comp K.subtype
  have wide' : Wide e φ := descend χ wide h
  have coeJ : Fintype.card J+1=Fintype.card I := by
    simp only [J,Fintype.card_subtype_compl,Fintype.card_subtype_eq]
    omega
  let f (u : Fin p × J) : K :=
    ⟨d h^u.1.val * d u.2.val * (d h^u.1.val)⁻¹,by
      have hh : χ h (d u.2.val)=1 := by
        by_contra bad
        exact u.2.property ((orth _ _).mp bad).symm
      simp [K,MonoidHom.mem_ker,hh]⟩
  have fo (u : Fin p × J) : f u ^ p=1 := by
    apply Subtype.ext
    rw [Subgroup.coe_pow]
    simp [f,conj_pow,ord]
  have basis (i : J) (u : Fin p × J) : φ i (f u) ≠ 1 ↔ i=u.2 := by
    have val : φ i (f u)=χ i.val (d u.2.val) := by
      change χ i.val (d h^u.1.val * d u.2.val * (d h^u.1.val)⁻¹) = _
      rw [map_mul,map_mul,map_inv,mul_comm (χ _ (d h^_)),mul_inv_cancel_right]
    rw [val,orth]
    exact Subtype.ext_iff.symm
  let A : J := ⟨a,ne.symm⟩
  obtain ⟨P,s,pl,tile⟩ := p_group_disjoint_slot_tree hp3 (hp.to_subgroup K) e
    (show e < Fintype.card J by omega) (show 3 ≤ Fintype.card (Fin p) by simpa)
    (by rw [Fintype.card_fin]; omega) φ wide' f fo basis A
  let r := Fintype.card K
  let k : K ≃ Fin r := Fintype.equivFin K
  let port0 (z : Fin r × Fin p) : G := (k.symm z.1).val*d h^z.2.val
  have bij : Function.Bijective port0 := by
    constructor
    · rintro ⟨x,i⟩ ⟨y,j⟩ eq
      obtain ⟨e,ex⟩ := distinct nz _ _ i.isLt j.isLt (k.symm x) (k.symm y) eq
      exact Prod.ext (k.symm.injective ex) (Fin.ext e)
    · intro x
      obtain ⟨i,hi,y,ey⟩ := sur x
      exact ⟨(k y,⟨i,hi⟩),by simp [port0,ey]⟩
  let port := (Equiv.ofBijective port0 bij).trans g
  let line (u : (Fin p × J) × K) (i : Fin p) := (k (atRow f u i.val),u.1.1)
  have eq (u : (Fin p × J) × K) (i : Fin p) :
      port0 (line u (nextIdx i))=port0 (line u i)*d u.1.2.val := by
    simp only [port0,line,Equiv.symm_apply_apply,atRow,advance_pow _ (fo _),
      Subgroup.coe_mul]
    rw [show (f u.1).val = d h^u.1.1.val * d u.1.2.val * (d h^u.1.1.val)⁻¹ from rfl]
    group
  have unique (u) (hu : u ∈ P) (v) (hv : v ∈ P) (i j : Fin p)
      (same : line u i=line v j) : u=v ∧ i=j := by
    have row := k.injective (congrArg Prod.fst same)
    obtain ⟨e,e'⟩ := pl.disjoint _ hu _ hv _ i.isLt _ j.isLt (congrArg Prod.snd same) row
    exact ⟨e,Fin.ext e'⟩
  refine ⟨r,port,P.image line,s,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Finset.card_image_of_injOn (show Set.InjOn line ↑P from
      fun u hu v hv h => (unique _ hu _ hv ⟨0,by omega⟩ _ (congrFun h _)).1),
      pl.count,Nat.card_eq_fintype_card]
  · intro x i
    change g ((k.symm x).val*d h^(nextIdx i).val) = T (g ((k.symm x).val*d h^i.val))
    rw [advance_pow _ (ord h),← mul_assoc,step]
  · intro u hu v hv i j e
    obtain ⟨u',hu',rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v',hv',rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨rfl,rfl⟩ := unique _ hu' _ hv' i j e
    exact ⟨rfl,rfl⟩
  · intro u hu i j e
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    exact (unique _ hv _ hv i j (Prod.ext e rfl)).2
  · intro u hu i
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    change R (g (port0 (line v i))) (g (port0 (line v (nextIdx i))))
    rw [eq]
    exact link _ _ v.1.2.property
  · intro x
    obtain ⟨u,hu,ea,j,hj,ex⟩ := tile (k.symm x)
    refine ⟨line u,Finset.mem_image_of_mem _ hu,⟨⟨j,hj⟩,?_⟩,?_⟩
    · exact (congrArg k ex).trans (k.apply_symm_apply x)
    intro i
    refine ⟨congrArg Prod.fst ea,?_⟩
    change L (g (port0 (line u i))) (g (port0 (line u (nextIdx i))))
    rw [eq,ea]
    exact good _
  · intro Q prop x y
    have h := pl.connected (fun z => Q (k z))
      (fun u hu i hi j hj => prop (line u) (Finset.mem_image_of_mem _ hu) ⟨i,hi⟩ ⟨j,hj⟩)
      (k.symm x) (k.symm y)
    simpa using h

end WGPorts

namespace WGPorts

lemma raw_layout {X : Type*} [Finite X] {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {T : X → X} {R L : X → X → Prop} {I : Type*} [Fintype I] (e : ℕ) (he : 2 ≤ e)
    (hi : Fintype.card I=2*e) (o : X) (mul : X → X → X)
    (assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (lo : ∀ x, mul o x = x) (ro : ∀ x, mul x o = x)
    (period : ∀ x, (mul x)^[p] o = o) (w : I → X → ZMod p)
    (add : ∀ i x y, w i (mul x y) = w i x + w i y)
    (wide : ∀ (U : Set X), o ∈ U → (∀ x ∈ U, ∀ y ∈ U, mul x y ∈ U) →
      ∀ J : Finset I, e < J.card →
      (∀ j ∈ J, ∃ x ∈ U, ∀ i, w i x ≠ 0 ↔ i=j) →
      ∀ x, (∀ i ∉ J, w i x=0) → x ∈ U)
    (d : I → X) (orth : ∀ i j, w i (d j) ≠ 0 ↔ i=j)
    (h a : I) (ne : h ≠ a)
    (step : ∀ x, mul x (d h)=T x)
    (link : ∀ x i, i ≠ h → R x (mul x (d i)))
    (good : ∀ x, L x (mul x (d a))) :
    Layout p T R L := by
  have move (x : X) (n : ℕ) : mul ((mul x)^[n] o) x = (mul x)^[n+1] o := by
    induction n with
    | zero => exact (lo x).trans (ro x).symm
    | succ n ih =>
      rw [Function.iterate_succ_apply' (mul x) n o,assoc,ih]
      exact (Function.iterate_succ_apply' (mul x) (n+1) o).symm
  have left (x : X) : mul ((mul x)^[p-1] o) x = o := by
    rw [move,Nat.sub_add_cancel (show 1 ≤ p by omega),period]
  let : Group X :=
    { mul := mul
      one := o
      inv := fun x => (mul x)^[p-1] o
      mul_assoc := assoc
      one_mul := lo
      mul_one := ro
      inv_mul_cancel := left }
  have ord (x : X) : x^p=1 := by
    rw [← mul_left_iterate_apply_one]
    exact period x
  have pg : IsPGroup p X := fun x => ⟨1,by rw [pow_one]; exact ord x⟩
  let χ (i : I) : X →* Multiplicative (ZMod p) :=
    { toFun := fun x => Multiplicative.ofAdd (w i x)
      map_mul' := fun x y => congrArg Multiplicative.ofAdd (add i x y)
      map_one' := by
        have h0 := add i o o
        rw [lo] at h0
        exact congrArg Multiplicative.ofAdd (add_left_cancel
          (show w i o+w i o=w i o+0 by rw [← h0,add_zero])) }
  have hw : Wide e χ := by
    intro U
    exact wide (↑U) U.one_mem (fun _ hx _ hy => U.mul_mem hx hy)
  exact layout_of_slots pg hp he hi χ hw d (fun i => ord _) orth h a ne
    (Equiv.refl _) step link good

end WGPorts

namespace WGPorts
open WGCoarse

variable {F : Type*} [Field F] {n : ℕ}

def jump (c : F) (x : Fin (n+1) → F) := x+c • v n (x 0)

def cut (n : ℕ) (c : F) := (1+c) • v n (0:F)-v n c

lemma cut_level (n : ℕ) (c : F) : cut n c 0=c := by simp [cut,v]

lemma cut_plane (hn : 1 ≤ n) (c : F) : plane hn (cut n c)=(c,-2*c-c^2) := by
  apply Prod.ext
  · exact cut_level n c
  · simp [plane,cut,v]

lemma cut_link (c : F) (x : Fin (n+1) → F) :
    jump 1 (act x (cut n c))=jump (1+c) x := by
  unfold jump
  rw [level,cut_level]
  simp only [act,cut,map_sub,map_smul,shear_v,zero_add,one_smul,add_comm c (x 0)]
  abel

end WGPorts

open WGPorts WGCoarse in
theorem wenger_disjoint_row_switches (F : Type*) [Field F] [Fintype F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (hp : 3 ≤ p) (hq : p^2 ≤ Fintype.card F)
    (n : ℕ) (hn : 1 ≤ n) (hnp : n+1 < p) :
    Layout p (jump (n := n) (1:F))
      (fun x y => ∃ c : F, jump 1 y = jump c x)
      (fun x y => jump 1 y = jump 2 x) := by
  classical
  let := ZMod.algebra F p
  let e := Module.finrank (ZMod p) F
  have size : Fintype.card F=p^e := by
    rw [Module.card_eq_pow_finrank (K := ZMod p),ZMod.card]
  have he : 2 ≤ e := by
    rw [size] at hq
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < p)).mp hq
  have hf : n+1 ≤ Fintype.card F := by nlinarith
  obtain ⟨I,b,h,a,ne,bh,ba,other⟩ := curve_basis (F := F) p hp
  have hi : Fintype.card I=2*e := by
    rw [← Module.finrank_eq_card_basis b,Module.finrank_prod,two_mul]
  let w (i : I) (x : Fin (n+1) → F) := b.repr (plane hn x) i
  let d (i : I) : Fin (n+1) → F :=
    if i=h then v n 0 else cut n (b i).1
  have coord (i : I) : plane hn (d i)=b i := by
    by_cases eq : i=h
    · subst i
      simp [d,plane,bh,v]
    obtain ⟨c,hc⟩ := other i eq
    simpa only [d,if_neg eq,hc] using cut_plane hn c
  refine raw_layout hp e he hi 0 act (act_assoc hf) (fun x => ?_) (fun x => ?_)
    (short_exponent p hnp hf) w ?_ ?_ d ?_ h a ne ?_ ?_ ?_
  · simp [act,shear_id hf]
  · simp [act]
  · intro i x y
    simp [w,act_plane]
  · intro U zero closed J big hu x hx
    let A := imagePlane hn U zero closed
    have gens : ∀ j ∈ J, ∃ y ∈ A, ∀ i, b.repr y i ≠ 0 ↔ i=j := by
      intro j hj
      obtain ⟨y,hy,ey⟩ := hu j hj
      exact ⟨plane hn y,⟨y,hy,rfl⟩,ey⟩
    obtain ⟨many,all⟩ := wide_plane b A J gens
    have bound : Nat.card F < Nat.card (plane hn '' U) := by
      rw [Nat.card_eq_fintype_card,size]
      exact (Nat.pow_lt_pow_right (by omega : 1 < p) big).trans_le many
    obtain ⟨z,hz,hz'⟩ := all (plane hn x) hx
    exact binomial_large_projection_fibres p hp n hn (by omega) hf U zero closed bound z hz x hz'.symm
  · intro i j
    by_cases eq : i=j
    · subst j
      simp [w,coord]
    simp [w,coord,eq]
  · intro x
    simp [d,act,shear_v,jump]
  · intro x i ni
    exact ⟨1+(b i).1,by simpa only [d,if_neg ni] using cut_link (b i).1 x⟩
  · intro x
    simpa only [d,if_neg ne.symm,ba,one_add_one_eq_two] using cut_link 1 x
