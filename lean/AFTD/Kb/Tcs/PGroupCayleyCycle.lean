import AFTD.Prelude

/-!
# p_group_cayley_cycle

Topic: graphs   Node: 0fc8f2ce1737

Provenance: formalization of a published result. Source: arXiv:2611.13415, Corollary 2.6 and Lemma 2.4, used in OP-4398. Includes the singleton case with a loop.

For every natural number p with Fact p.Prime and every finite group G with IsPGroup p G, let R be a binary relation on G preserved by simultaneous left multiplication. Suppose some d satisfies R 1 d, and every predicate true of 1 and propagated by R holds throughout G. Then for some positive natural number m and function x from the natural numbers to G, x m equals x 0, x is injective on indices below m, the pair x i and x (i+1) is in R for each i below m, and every group element is x i for some i below m.
-/

namespace WGPGroup

lemma detect {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hp : IsPGroup p G) (K : Subgroup G) (hk : K ≠ ⊤) :
    ∃ χ : G →* Multiplicative (ZMod p), χ ≠ 1 ∧ ∀ x ∈ K, χ x = 1 := by
  obtain ⟨M,hM,hKM⟩ := (eq_top_or_exists_le_coatom K).resolve_left hk
  have : Group.IsNilpotent G := hp.isNilpotent
  have : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M
    Group.normalizerCondition_of_isNilpotent hM
  have : Nontrivial (G ⧸ M) := QuotientGroup.nontrivial_iff.mpr hM.1
  have dvd : p ∣ Nat.card (G ⧸ M) :=
    (hp.to_quotient M).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne'
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ M) p dvd
  have ne : z ≠ 1 := fun e =>
    (Fact.out (p := p.Prime)).ne_one (hz.symm.trans (orderOf_eq_one_iff.mpr e))
  have more : (⊥ : Subgroup (G ⧸ M)) < Subgroup.zpowers z :=
    bot_lt_iff_ne_bot.mpr (mt Subgroup.zpowers_eq_bot.mp ne)
  have lt := (Subgroup.comap_lt_comap_of_surjective
    (QuotientGroup.mk'_surjective M)).mpr more
  rw [MonoidHom.comap_bot, QuotientGroup.ker_mk'] at lt
  have gen : Subgroup.zpowers z = ⊤ := by
    refine Subgroup.comap_injective (QuotientGroup.mk'_surjective M) ?_
    rw [Subgroup.comap_top]
    exact hM.2 _ lt
  have size : Nat.card (G ⧸ M) = p := by
    have h := (Nat.card_zpowers z).trans hz
    rwa [gen, Subgroup.card_top] at h
  have target : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let e : (G ⧸ M) ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq size target
  refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' M), ?_, ?_⟩
  · intro h
    obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective M z
    have he : e (QuotientGroup.mk' M x) = 1 := DFunLike.congr_fun h x
    rw [hx] at he
    exact ne (e.injective (he.trans e.map_one.symm))
  · intro x hx
    change e (x : G ⧸ M) = 1
    rw [(QuotientGroup.eq_one_iff (N := M) x).mpr (hKM hx), e.map_one]

end WGPGroup

namespace WGPGroup

lemma select {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (b : G) (D : Set G)
    (avoid : ∃ χ : G →* Multiplicative (ZMod p), χ b ≠ 1)
    (sep : ∀ ψ : G →* Multiplicative (ZMod p), ψ b = 1 →
      (∀ d ∈ D, ψ d = 1) → ψ = 1) :
    ∃ χ : G →* Multiplicative (ZMod p), χ b ≠ 1 ∧
      ∀ ψ : G →* Multiplicative (ZMod p), ψ b = 1 →
        (∀ d ∈ D, χ d = 1 → ψ d = 1) → ψ = 1 := by
  classical
  let := Fintype.ofFinite G
  have : Finite (G →* Multiplicative (ZMod p)) :=
    Finite.of_injective _ DFunLike.coe_injective
  let S := {χ : G →* Multiplicative (ZMod p) | χ b ≠ 1}
  let H (χ : G →* Multiplicative (ZMod p)) :=
    Finset.univ.filter fun x => x ∈ D ∧ χ x = 1
  obtain ⟨χ,hχ,top⟩ := Set.exists_max_image S (fun χ => (H χ).card) (Set.toFinite S) avoid
  change χ b ≠ 1 at hχ
  refine ⟨χ,hχ,?_⟩
  intro ψ hb hk
  apply sep ψ hb
  intro d hd
  by_contra hn
  have nz : (ψ d).toAdd ≠ 0 := fun h => hn (toAdd_eq_zero.mp h)
  let a : ZMod p := (χ d).toAdd / (ψ d).toAdd
  -- Subtract a multiple of ψ to make d trivial without changing b or any old zero.
  let θ : G →* Multiplicative (ZMod p) :=
    { toFun := fun x => Multiplicative.ofAdd ((χ x).toAdd - a * (ψ x).toAdd)
      map_one' := by simp
      map_mul' := by
        intro x y
        apply Multiplicative.ext
        simp only [toAdd_ofAdd,map_mul,toAdd_mul]
        ring }
  have same (x : G) (hx : ψ x = 1) : θ x = χ x := by
    change Multiplicative.ofAdd ((χ x).toAdd - a * (ψ x).toAdd) = χ x
    simp [hx]
  have ok : θ ∈ S := by
    change θ b ≠ 1
    rwa [same b hb]
  have sub : H χ ⊆ H θ := by
    intro x hx
    obtain ⟨hu,hm,he⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hu,hm,(same x (hk x hm he)).trans he⟩
  have eq : H χ = H θ := Finset.eq_of_subset_of_card_le sub (top θ ok)
  have hit : θ d = 1 := by
    change Multiplicative.ofAdd ((χ d).toAdd - a * (ψ d).toAdd) = 1
    rw [show a * (ψ d).toAdd = (χ d).toAdd from div_mul_cancel₀ _ nz,sub_self,ofAdd_zero]
  have mem : d ∈ H χ := by
    rw [eq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd,hit⟩
  exact hn (hk d hd (Finset.mem_filter.mp mem).2.2)

end WGPGroup

namespace WGPGroup

lemma propagate {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hp : IsPGroup p G) (b : G) (D : Set G)
    (sep : ∀ ψ : G →* Multiplicative (ZMod p), ψ b = 1 →
      (∀ d ∈ D, ψ d = 1) → ψ = 1)
    (P : G → Prop) (one : P 1) (hb : ∀ g, P g → P (g*b))
    (hd : ∀ d ∈ D, ∀ g, P g → P (g*d)) (g : G) : P g := by
  let Q (x : G) := ∀ y, P y → P (y*x)
  have h1 : Q 1 := fun y hy => by simpa only [mul_one] using hy
  have mul (x y : G) (hx : Q x) (hy : Q y) : Q (x*y) := by
    intro z hz
    rw [← mul_assoc]
    exact hy _ (hx _ hz)
  have inv (x : G) (hx : Q x) : Q x⁻¹ := by
    have powers (n : ℕ) : Q (x^n) := by
      induction n with
      | zero => simpa only [pow_zero] using h1
      | succ n ih => rw [pow_succ]; exact mul _ _ ih hx
    have he : x^(orderOf x - 1)*x = x⁻¹*x := by
      rw [← pow_succ,Nat.sub_add_cancel (orderOf_pos x),pow_orderOf_eq_one,inv_mul_cancel]
    rw [← mul_right_cancel he]
    exact powers _
  let K : Subgroup G :=
    { carrier := {x | Q x}
      one_mem' := h1
      mul_mem' := fun {x y} => mul x y
      inv_mem' := fun {x} => inv x }
  have top : K = ⊤ := by
    by_contra hk
    obtain ⟨χ,ne,hχ⟩ := detect hp K hk
    exact ne (sep χ (hχ b hb) (fun d h => hχ d (hd d h)))
  have hg : g ∈ K := by rw [top]; exact Subgroup.mem_top _
  change Q g at hg
  simpa only [one_mul] using hg 1 one

end WGPGroup

namespace WGPGroup
variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] {X : Type*}
def moves (R : X → X → Prop) (L : ℕ) (s : ℕ → G → X) : Set G :=
  {d | ∃ i < L, ∀ g, R (s i g) (s (i+1) (g*d))}

structure Frame (R : X → X → Prop) (L : ℕ) (s : ℕ → G → X) (b : G) : Prop where
  pos : 0 < L
  close : ∀ g, s L g = s 0 (g*b)
  edge : ∀ i < L, ∀ g, R (s i g) (s (i+1) g)
  inj : ∀ i < L, ∀ j < L, ∀ g h, s i g = s j h → i = j ∧ g = h
  cov : ∀ x, ∃ i < L, ∃ g, s i g = x

def Spans (p : ℕ) (b : G) (D : Set G) :=
  ∀ ψ : G →* Multiplicative (ZMod p), ψ b = 1 → (∀ d ∈ D, ψ d = 1) → ψ = 1

variable [Finite G] {R : X → X → Prop} {L : ℕ} {s : ℕ → G → X} {b : G}

lemma rebase [Nontrivial G] (hp : IsPGroup p G) (fr : Frame R L s b)
    (hs : Spans p b (moves R L s)) :
    ∃ (t : ℕ → G → X) (a : G), Frame R L t a ∧ Spans p a (moves R L t) ∧
      ∃ χ : G →* Multiplicative (ZMod p), χ a ≠ 1 := by
  obtain ⟨χ,hχ,_⟩ := detect hp ⊥ bot_ne_top
  by_cases hb : χ b ≠ 1
  · exact ⟨s,b,fr,hs,χ,hb⟩
  have hz := not_not.mp hb
  have ex : ∃ d ∈ moves R L s, χ d ≠ 1 := by
    by_contra! no
    exact hχ (hs χ hz no)
  obtain ⟨d,⟨k,hk,hstep⟩,hd⟩ := ex
  let a (i : ℕ) : G := if i ≤ k then 1 else d
  let t (i : ℕ) (g : G) := s i (g * a i)
  have alt (i : ℕ) (hi : i < L) (e : G) (he : ∀ g, R (s i g) (s (i+1) (g*e))) :
      a i * e * (a (i+1))⁻¹ ∈ moves R L t := by
    refine ⟨i,hi,?_⟩
    intro g
    dsimp only [t]
    rw [← mul_assoc g, inv_mul_cancel_right, ← mul_assoc]
    exact he _
  refine ⟨t,d*b,⟨fr.pos,?_,?_,?_,?_⟩,?_,χ,?_⟩
  · intro g
    simp [t,a,not_le.mpr hk,fr.close,mul_assoc]
  · intro i hi g
    by_cases e : i = k
    · subst i
      simpa [t,a] using hstep g
    have ae : a (i+1) = a i := by simp only [a,show i+1 ≤ k ↔ i ≤ k by omega]
    unfold t
    rw [ae]
    exact fr.edge i hi _
  · intro i hi j hj g h he
    obtain ⟨rfl,eq⟩ := fr.inj i hi j hj _ _ he
    exact ⟨rfl,mul_right_cancel eq⟩
  · intro x
    obtain ⟨i,hi,g,hg⟩ := fr.cov x
    exact ⟨i,hi,g*(a i)⁻¹,by simp [t,hg]⟩
  · intro ψ ha hm
    have h := hm _ (alt k hk 1 (by intro g; simpa using fr.edge k hk g))
    have hd' : ψ d = 1 := by simpa [a] using h
    have all (i : ℕ) : ψ (a i) = 1 := by simp [a,apply_ite ψ,hd']
    apply hs ψ (by simpa [hd'] using ha)
    rintro u ⟨i,hi,hu⟩
    simpa only [map_mul,all,map_inv,one_mul,inv_one,mul_one] using hm _ (alt i hi u hu)
  · simpa [hz] using hd

end WGPGroup

namespace WGPGroup
variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    {X : Type*} {R : X → X → Prop} {L : ℕ} {s : ℕ → G → X} {b : G}
    {χ : G →* Multiplicative (ZMod p)}

def blocks (L : ℕ) (s : ℕ → G → X) (b : G) (χ : G →* Multiplicative (ZMod p))
    (i : ℕ) (h : χ.ker) := s (i % L) (h.val * b^(i/L))

omit [Finite G] in
lemma roll (fr : Frame R L s b) (i : ℕ) (h : χ.ker) :
    blocks L s b χ (i+1) h = s (i%L+1) (h.val * b^(i/L)) := by
  have pos := fr.pos
  have rem := Nat.mod_lt i pos
  unfold blocks
  have e : i+1 = i%L+1 + L*(i/L) := by have := Nat.mod_add_div i L; omega
  rw [e, Nat.add_mul_div_left _ _ pos,Nat.add_mul_mod_self_left]
  by_cases eq : i%L+1 = L
  · rw [eq, Nat.mod_self, Nat.div_self pos, Nat.add_comm 1, fr.close, pow_succ, mul_assoc]
  · have lt : i%L+1 < L := by omega
    rw [Nat.mod_eq_of_lt lt, Nat.div_eq_of_lt lt, zero_add]

omit [Finite G] in
lemma bp (χ : G →* Multiplicative (ZMod p)) (b : G) : b^p ∈ χ.ker := by
  rw [MonoidHom.mem_ker,map_pow]
  have size : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  simpa only [size] using (show (χ b) ^ Nat.card (Multiplicative (ZMod p)) = 1 from pow_card_eq_one')

omit [Finite G] in
lemma distinct (hc : χ b ≠ 1) (i j : ℕ) (hi : i < p) (hj : j < p)
    (g h : χ.ker) (eq : g.val*b^i=h.val*b^j) : i=j ∧ g=h := by
  have he := congrArg χ eq
  have hg : χ g.val=1 := g.property
  have hh : χ h.val=1 := h.property
  simp only [map_mul,hg,hh,one_mul,map_pow] at he
  have ho : orderOf (χ b) = p := orderOf_eq_prime (by rw [← map_pow]; exact bp χ b) hc
  have same : i=j := pow_injOn_Iio_orderOf (Set.mem_Iio.mpr (by rwa [ho]))
      (Set.mem_Iio.mpr (by rwa [ho])) he
  subst j
  exact ⟨rfl,Subtype.ext (mul_right_cancel eq)⟩

lemma decompose (hp : IsPGroup p G) (D : Set G)
    (sep : Spans p b {d | d ∈ D ∧ χ d = 1})
    (ψ : χ.ker →* Multiplicative (ZMod p)) (ha : ψ ⟨b^p,bp χ b⟩=1)
    (hd : ∀ j < p, ∀ d ∈ D, χ d=1 → ∀ z : χ.ker, z.val = b^j*d*(b^j)⁻¹ → ψ z=1) :
    ∀ g : G, ∃ j < p, ∃ h : χ.ker, ψ h=1 ∧ g=h.val*b^j := by
  let P (g : G) := ∃ j < p, ∃ h : χ.ker, ψ h=1 ∧ g=h.val*b^j
  have pos : 0 < p := Fact.out (p := p.Prime) |>.pos
  apply propagate hp b _ sep P
  · exact ⟨0,pos,1,map_one ψ,by simp⟩
  · rintro g ⟨j,hj,h,hh,rfl⟩
    by_cases eq : j+1=p
    · exact ⟨0,pos,h*⟨b^p,bp χ b⟩,by rw [map_mul,hh,ha,one_mul],
        by rw [mul_assoc,← pow_succ,eq,pow_zero,mul_one]; rfl⟩
    exact ⟨j+1,by omega,h,hh,by rw [pow_succ,mul_assoc]⟩
  · rintro d ⟨hd',he⟩ g ⟨j,hj,h,hh,rfl⟩
    let z : χ.ker := ⟨b^j*d*(b^j)⁻¹,by simp [MonoidHom.mem_ker, he]⟩
    refine ⟨j,hj,h*z,by rw [map_mul,hh,hd j hj d hd' he z rfl,one_mul],?_⟩
    change h.val * b^j * d = h.val * (b^j * d * (b^j)⁻¹) * b^j
    group

end WGPGroup

namespace WGPGroup
variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    {X : Type*} {R : X → X → Prop} {L : ℕ} {s : ℕ → G → X} {b : G}
    {χ : G →* Multiplicative (ZMod p)}

lemma arrange (hp : IsPGroup p G) (fr : Frame R L s b) (hc : χ b ≠ 1)
    (hs : Spans p b {d | d ∈ moves R L s ∧ χ d=1}) :
    Frame R (p*L) (blocks L s b χ) ⟨b^p,bp χ b⟩ ∧
    Spans p (⟨b^p,bp χ b⟩ : χ.ker) (moves R (p*L) (blocks L s b χ)) := by
  have pos := fr.pos
  have bound (i j : ℕ) (hi : i < L) (hj : j < p) : i+L*j < p*L := by
    calc
      _ < L + L*j := Nat.add_lt_add_right hi _
      _ = (j+1)*L := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hj
  have val (i j : ℕ) (hi : i < L) (h : χ.ker) :
      blocks L s b χ (i+L*j) h = s i (h.val*b^j) := by
    unfold blocks
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt hi,
      Nat.mod_eq_of_lt hi,zero_add]
  constructor
  · refine ⟨Nat.mul_pos (Fact.out (p := p.Prime)).pos pos,?_,?_,?_,?_⟩
    · intro h
      simp [blocks,Nat.mul_div_cancel _ pos]
    · intro i hi h
      rw [roll fr]
      exact fr.edge _ (Nat.mod_lt _ pos) _
    · intro i hi j hj g h he
      obtain ⟨em,ev⟩ := fr.inj _ (Nat.mod_lt i pos) _ (Nat.mod_lt j pos) _ _ he
      obtain ⟨ed,eq⟩ := distinct hc _ _ ((Nat.div_lt_iff_lt_mul pos).mpr hi)
        ((Nat.div_lt_iff_lt_mul pos).mpr hj) _ _ ev
      exact ⟨by rw [← Nat.mod_add_div i L, em,ed,Nat.mod_add_div],eq⟩
    · intro x
      obtain ⟨i,hi,g,e⟩ := fr.cov x
      obtain ⟨j,hj,h,_,rfl⟩ := decompose hp _ hs 1 rfl (by intros; rfl) g
      exact ⟨i+L*j,bound i j hi hj,h,(val i j hi h).trans e⟩
  · intro ψ ha hd
    have hm : ∀ j < p, ∀ d ∈ moves R L s, χ d=1 →
        ∀ z : χ.ker, z.val = b^j*d*(b^j)⁻¹ → ψ z=1 := by
      rintro j hj d ⟨i,hi,hm⟩ _ z hz
      apply hd z
      refine ⟨i+L*j,bound i j hi hj,?_⟩
      intro h
      rw [val i j hi,roll fr,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ pos,
        Nat.mod_eq_of_lt hi,Nat.div_eq_of_lt hi,zero_add]
      have e : (h*z).val * b^j = h.val * b^j * d := by
        rw [Subgroup.coe_mul,hz]
        group
      rw [e]
      exact hm _
    ext g
    obtain ⟨j,hj,h,hh,he⟩ := decompose hp _ hs ψ ha hm g.val
    obtain ⟨_,rfl⟩ := distinct hc 0 j (Fact.out (p := p.Prime)).pos hj g h
      (by rw [pow_zero,mul_one]; exact he)
    exact hh

end WGPGroup

namespace WGPGroup
universe u v

lemma solve {p : ℕ} [Fact p.Prime] {X : Type v} (R : X → X → Prop)
    (n : ℕ) (G : Type u) [Group G] [Finite G] (hp : IsPGroup p G) (hn : Nat.card G = n)
    (L : ℕ) (s : ℕ → G → X) (b : G) (fr : Frame R L s b) (hs : Spans p b (moves R L s)) :
    ∃ (m : ℕ) (x : ℕ → X), 0 < m ∧ x m = x 0 ∧ Set.InjOn x (Set.Iio m) ∧
      (∀ i < m, R (x i) (x (i+1))) ∧ ∀ y, ∃ i < m, x i = y := by
  classical
  induction n using Nat.strong_induction_on generalizing G L with
  | h n ih =>
    cases subsingleton_or_nontrivial G with
    | inl h =>
      refine ⟨L,fun i => s i 1,fr.pos,?_,?_,fun i hi => fr.edge i hi 1,?_⟩
      · exact (fr.close 1).trans (congrArg (s 0) (h.elim _ _))
      · intro i hi j hj e
        exact (fr.inj _ hi _ hj _ _ e).1
      · intro y
        obtain ⟨i,hi,g,hg⟩ := fr.cov y
        exact ⟨i,hi,(congrArg (s i) (h.elim _ _)).trans hg⟩
    | inr h =>
      obtain ⟨t,a,ft,ht,avoid⟩ := rebase hp fr hs
      obtain ⟨χ,hc,gen⟩ := select a _ avoid ht
      obtain ⟨f',s'⟩ := arrange (χ := χ) hp ft hc
        (fun ψ he hd => gen ψ he (fun d hm hz => hd d ⟨hm,hz⟩))
      have small : Nat.card χ.ker < n := by
        let := Fintype.ofFinite G
        let := Fintype.ofFinite χ.ker
        rw [← hn,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
        apply Fintype.card_lt_of_injective_of_notMem (b := a)
          (fun h : χ.ker => h.val) Subtype.coe_injective
        rintro ⟨g,eq⟩
        exact hc (eq ▸ (show χ g.val = 1 from g.property))
      exact ih _ small χ.ker (hp.to_subgroup _) rfl _ _ _ f' s'

end WGPGroup

open WGPGroup in
theorem p_group_cayley_cycle {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hp : IsPGroup p G) (R : G → G → Prop)
    (inv : ∀ g x y, R x y → R (g*x) (g*y)) (ne : ∃ d, R 1 d)
    (tr : ∀ Q : G → Prop, (∀ x y, R x y → Q x → Q y) → Q 1 → ∀ y, Q y) :
    ∃ (m : ℕ) (x : ℕ → G), 0 < m ∧ x m = x 0 ∧ Set.InjOn x (Set.Iio m) ∧
      (∀ i < m, R (x i) (x (i+1))) ∧ ∀ y, ∃ i < m, x i = y := by
  obtain ⟨b,hb⟩ := ne
  let s (i : ℕ) (g : G) := if i=0 then g else g*b
  refine solve R _ G hp rfl 1 s b ⟨by decide,?_,?_,?_,?_⟩ ?_
  · intro g
    simp [s]
  · intro i hi g
    have : i=0 := by omega
    simpa [s,this] using inv g 1 b hb
  · intro i hi j hj g h he
    have : i=0 := by omega
    have : j=0 := by omega
    subst i j
    exact ⟨rfl,he⟩
  · exact fun g => ⟨0,by decide,g,rfl⟩
  · intro ψ hψ hd
    apply DFunLike.ext
    apply tr (fun y => ψ y=1) _ (map_one ψ)
    intro x y hxy hx
    have h := hd (x⁻¹*y*b⁻¹) (by
      refine ⟨0,by decide,?_⟩
      intro g
      simpa [s,mul_assoc] using inv (g*x⁻¹) x y hxy)
    simpa [hx,hψ] using h
