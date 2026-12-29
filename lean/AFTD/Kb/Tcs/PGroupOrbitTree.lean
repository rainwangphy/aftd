import AFTD.Prelude
import AFTD.Kb.Tcs.PGroupCayleyCycle

/-!
# p_group_orbit_tree

Topic: graphs   Node: 96c8565941cb

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1 and the regular action in Section 3. Auxiliary to the short row construction over nonprime fields.

A family of elements of exponent dividing p in a finite p-group, detected as generating by its characters to the cyclic group of order p, admits a connected tree of p-element orbits disjoint per index. A preferred generator separated from the rest by a character supplies a partition.
-/

namespace WGPorts
open WGPGroup
variable {G : Type*} [Group G] {I C : Type*} {p : ℕ}

def atRow (d : I → G) (a : I × G) (i : ℕ) := a.2 * d a.1 ^ i

structure Plan (p : ℕ) (d : I → G) (c : I → C) (B : Finset (I × G)) : Prop where
  count : B.card*(p-1)+1 = Nat.card G
  disjoint : ∀ u ∈ B, ∀ v ∈ B, ∀ i < p, ∀ j < p, c u.1=c v.1 →
    atRow d u i=atRow d v j → u=v ∧ i=j
  connected : ∀ Q : G → Prop,
    (∀ a ∈ B, ∀ i < p, ∀ j < p, Q (atRow d a i) → Q (atRow d a j)) →
    ∀ x y, Q x → Q y

def Tiled (p : ℕ) (d : I → G) (B : Finset (I × G)) (a : I) :=
  ∀ x, ∃ u ∈ B, u.1=a ∧ ∃ i < p, atRow d u i=x

variable [Finite G] [Fact p.Prime] {d : I → G} {c : I → C} {a : I}
    {χ : G →* Multiplicative (ZMod p)}

lemma slices (hp : IsPGroup p G) {b : G} (hb : χ b ≠ 1)
    (gen : Spans p b {g | g ∈ Set.range d ∧ χ g=1}) :
    (∀ x : G, ∃ i < p, ∃ h : χ.ker, x=h.val*b^i) ∧
      Nat.card G = Nat.card χ.ker * p := by
  have sur (x : G) : ∃ i < p, ∃ h : χ.ker, x=h.val*b^i := by
    obtain ⟨i,hi,h,_,e⟩ := decompose hp _ gen 1 rfl (by intros; rfl) x
    exact ⟨i,hi,h,e⟩
  let f (x : χ.ker × Fin p) := x.1.val*b^x.2.val
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨h,i⟩ ⟨k,j⟩ e
      obtain ⟨eg,ek⟩ := distinct hb _ _ i.isLt j.isLt h k e
      exact Prod.ext ek (Fin.ext eg)
    · intro x
      obtain ⟨i,hi,h,e⟩ := sur x
      exact ⟨(h,⟨i,hi⟩),e.symm⟩
  refine ⟨sur,?_⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_prod,Nat.card_fin]

lemma lift_plan {J C' : Type*} {d' : J → χ.ker} {c' : J → C'}
    (hb : χ (d a) ≠ 1)
    (sur : ∀ x : G, ∃ i < p, ∃ h : χ.ker, x=h.val*d a^i)
    (size : Nat.card G = Nat.card χ.ker * p)
    (pr : J → I) (slot : J → Fin p)
    (proj : ∀ t, (d' t).val = d a^(slot t).val * d (pr t) * (d a^(slot t).val)⁻¹)
    (other : ∀ t, c (pr t) ≠ c a)
    (classes : ∀ t u, c (pr t)=c (pr u) → slot t=slot u → c' t=c' u)
    (P : Finset (J × χ.ker)) (hp : Plan p d' c' P) :
    ∃ B, Plan p d c B ∧ Tiled p d B a := by
  classical
  let := Fintype.ofFinite χ.ker
  let tree (h : χ.ker) := (a, h.val)
  let place (x : J × χ.ker) := (pr x.1,x.2.val * d a ^ (slot x.1).val)
  let L := Finset.univ.image tree
  let U := P.image place
  have e (x : J × χ.ker) (i : ℕ) :
      atRow d (place x) i = (atRow d' x i).val * d a ^ (slot x.1).val := by
    simp only [atRow,place,Subgroup.coe_mul,Subgroup.coe_pow,proj,conj_pow]
    group
  have unique (x : J × χ.ker) (hx : x ∈ P) (y : J × χ.ker) (hy : y ∈ P)
      (i : ℕ) (hi : i < p) (j : ℕ) (hj : j < p) (co : c (pr x.1) = c (pr y.1))
      (eq : atRow d (place x) i=atRow d (place y) j) : x=y ∧ i=j := by
    rw [e,e] at eq
    obtain ⟨hs,he⟩ := distinct hb _ _ (slot x.1).isLt (slot y.1).isLt _ _ eq
    exact hp.disjoint _ hx _ hy i hi j hj (classes _ _ co (Fin.ext hs)) he
  have pos := (Fact.out : p.Prime).pos
  have mem (h : χ.ker) : tree h ∈ L ∪ U :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem tree (Finset.mem_univ _))
  have all (x : G) : ∃ u ∈ L ∪ U, u.1=a ∧ ∃ i < p, atRow d u i=x := by
    obtain ⟨i,hi,h,he⟩ := sur x
    exact ⟨tree h,mem h,rfl,i,hi,he.symm⟩
  refine ⟨L ∪ U,⟨?_,?_,?_⟩,all⟩
  · have cardL : L.card = Nat.card χ.ker := by
      rw [Nat.card_eq_fintype_card]
      exact (Finset.card_image_of_injective _ (show Function.Injective tree from
        fun x y eq => Subtype.ext (congrArg Prod.snd eq))).trans Finset.card_univ
    have cardU : U.card=P.card := by
      apply Finset.card_image_iff.mpr
      intro x hx y hy eq
      exact (unique x hx y hy 0 pos 0 pos (congrArg (fun z : I × G => c z.1) eq)
        (by rw [eq])).1
    have dis : Disjoint L U := by
      apply Finset.disjoint_left.mpr
      rintro t ht hu
      obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨x,_,ex⟩ := Finset.mem_image.mp hu
      exact other x.1 (congrArg (fun z : I × G => c z.1) ex)
    rw [Finset.card_union_of_disjoint dis,cardL,cardU,Nat.add_mul,add_assoc,hp.count,size]
    have e := Nat.sub_add_cancel (show 1 ≤ p by omega)
    simpa only [Nat.mul_add,Nat.mul_one] using congrArg (fun k => Nat.card χ.ker * k) e
  · intro u hu v hv i hi j hj co eq
    rcases Finset.mem_union.mp hu with hu|hu
    · obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp hu
      rcases Finset.mem_union.mp hv with hv|hv
      · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨ei,eh⟩ := distinct hb i j hi hj h k eq
        exact ⟨congrArg tree eh,ei⟩
      · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hv
        exact (other x.1 co.symm).elim
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
      rcases Finset.mem_union.mp hv with hv|hv
      · obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp hv
        exact (other x.1 co).elim
      · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨rfl,rfl⟩ := unique _ hx _ hy i hi j hj co eq
        exact ⟨rfl,rfl⟩
  · intro Q q x y qx
    have full (h : χ.ker) (i : ℕ) (hi : i < p) : Q (h.val*d a^i) ↔ Q h.val := by
      have hz : atRow d (tree h) 0=h.val := by simp [atRow,tree]
      change Q (atRow d (tree h) i) ↔ _
      simpa only [hz] using (show Q (atRow d (tree h) i) ↔ Q (atRow d (tree h) 0) from
        ⟨q _ (mem h) _ hi 0 pos,q _ (mem h) 0 pos _ hi⟩)
    obtain ⟨i,hi,h,rfl⟩ := sur x
    obtain ⟨j,hj,k,rfl⟩ := sur y
    apply (full k j hj).mpr
    refine hp.connected (fun z => Q z.val) ?_ h k ((full h i hi).mp qx)
    intro z hz r hr t ht qr
    have qr' := (full (atRow d' z r) _ (slot z.1).isLt).mpr qr
    rw [← e] at qr'
    have qt := q (place z) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)) r hr t ht qr'
    rw [e] at qt
    exact (full (atRow d' z t) _ (slot z.1).isLt).mp qt

end WGPorts

namespace WGPorts
open WGPGroup
universe u v

variable {p : ℕ} [Fact p.Prime]

def Generates {G : Type*} [Group G] {I : Type*} (p : ℕ) (d : I → G) :=
  ∀ ψ : G →* Multiplicative (ZMod p), (∀ t, ψ (d t)=1) → ψ=1

lemma plain {G : Type u} [Group G] [Finite G] (hp : IsPGroup p G)
    {I C : Type v} (d : I → G) (c : I → C) (hc : Function.Injective c)
    (a : I) (χ : G →* Multiplicative (ZMod p)) (hb : χ (d a) ≠ 1)
    (ord : ∀ i, d i ^ p=1)
    (gen : Spans p (d a) {g | g ∈ Set.range d ∧ χ g=1})
    (ih : ∀ (J : Type v) (f : J → χ.ker), (∀ j, f j ^ p=1) →
      Generates p f → ∃ P, Plan p f id P) :
    ∃ B, Plan p d c B ∧ Tiled p d B a := by
  let J := {z : I × Fin p // χ (d z.1)=1}
  let pr (z : J) := z.val.1
  let slot (z : J) := z.val.2
  let f (z : J) : χ.ker :=
    ⟨d a^(slot z).val * d (pr z) * (d a^(slot z).val)⁻¹,by
      have h : χ (d (pr z))=1 := z.property
      simp [MonoidHom.mem_ker,h]⟩
  have fo (z : J) : f z ^ p=1 := by
    apply Subtype.ext
    change (f z ^ p).val = (1:G)
    rw [Subgroup.coe_pow]
    simp [f,conj_pow,ord]
  have fg : Generates p f := by
    intro ψ hz
    have h1 : (⟨d a^p,bp χ (d a)⟩ : χ.ker) = 1 := Subtype.ext (ord a)
    have hd : ∀ j < p, ∀ b ∈ Set.range d, χ b=1 →
        ∀ z : χ.ker, z.val=(d a)^j*b*((d a)^j)⁻¹ → ψ z=1 := by
      rintro j hj _ ⟨i,rfl⟩ hi z e
      have eq : z=f ⟨(i,⟨j,hj⟩),hi⟩ := Subtype.ext e
      rw [eq,hz]
    apply DFunLike.ext
    intro g
    obtain ⟨j,hj,h,hh,he⟩ := decompose hp _ gen ψ (by rw [h1,map_one]) hd g.val
    obtain ⟨_,rfl⟩ := distinct hb 0 j (Fact.out (p := p.Prime)).pos hj g h
      (by rw [pow_zero,mul_one]; exact he)
    exact hh
  obtain ⟨P,hP⟩ := ih J f fo fg
  obtain ⟨sur,size⟩ := slices hp hb gen
  refine lift_plan hb sur size pr slot (fun _ => rfl) ?_ ?_ P hP
  · intro z eq
    apply hb
    rw [← hc eq]
    exact z.property
  · intro x y e es
    exact Subtype.ext (Prod.ext (hc e) es)

lemma solve (n : ℕ) (G : Type u) [Group G] [Finite G] (hp : IsPGroup p G) (hn : Nat.card G=n)
    (I : Type v) (d : I → G) (ord : ∀ i, d i ^ p=1) (gen : Generates p d) :
    ∃ P, Plan p d id P := by
  classical
  induction n using Nat.strong_induction_on generalizing G I with
  | h n ih =>
    cases subsingleton_or_nontrivial G with
    | inl s =>
      refine ⟨∅,?_,?_,?_⟩
      · simp
      · simp
      · intro Q _ x y h
        exact s.elim x y ▸ h
    | inr s =>
      obtain ⟨ψ,hψ,_⟩ := detect hp ⊥ bot_ne_top
      obtain ⟨a,ha⟩ : ∃ i, ψ (d i) ≠ 1 := by
        by_contra! no
        exact hψ (gen ψ no)
      obtain ⟨χ,hb,hg⟩ := select (d a) (Set.range d) ⟨ψ,ha⟩
        (fun ρ _ h => gen ρ (fun i => h _ ⟨i,rfl⟩))
      have sp : Spans p (d a) {g | g ∈ Set.range d ∧ χ g=1} :=
        fun ρ he hd => hg ρ he (fun b hm hz => hd b ⟨hm,hz⟩)
      obtain ⟨_,sz⟩ := slices hp hb sp
      have lt : Nat.card χ.ker < n := by
        rw [← hn,sz]
        simpa using Nat.mul_lt_mul_of_pos_left (Fact.out : p.Prime).one_lt
          (show 0 < Nat.card χ.ker from Nat.card_pos)
      obtain ⟨B,hB,_⟩ := plain hp d id Function.injective_id a χ hb ord sp
        (fun J f => ih _ lt χ.ker (hp.to_subgroup _) rfl J f)
      exact ⟨B,hB⟩

end WGPorts

open WGPorts in
theorem p_group_orbit_tree {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hp : IsPGroup p G) {I : Type*} (d : I → G) (ord : ∀ t, d t ^ p=1)
    (gen : ∀ ψ : G →* Multiplicative (ZMod p), (∀ t, ψ (d t)=1) → ψ=1)
    (a : I) (χ : G →* Multiplicative (ZMod p)) (hb : χ (d a) ≠ 1)
    (rest : ∀ t, t ≠ a → χ (d t)=1) :
    ∃ B, Plan p d id B ∧ Tiled p d B a := by
  have sp : WGPGroup.Spans p (d a) {g | g ∈ Set.range d ∧ χ g=1} := by
    intro ψ he hd
    apply gen
    intro i
    by_cases h : i=a
    · rwa [h]
    exact hd _ ⟨⟨i,rfl⟩,rest i h⟩
  exact plain hp d id Function.injective_id a χ hb ord sp
    (fun J f => solve _ χ.ker (hp.to_subgroup _) rfl J f)
