import AFTD.Prelude
import AFTD.Kb.Tcs.PGroupCayleyCycle
import AFTD.Kb.Tcs.PGroupOrbitTree

/-!
# p_group_disjoint_slot_tree

Topic: graphs   Node: bacb4b6e06cf

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1 and the regular action in Section 3. Auxiliary to the short row construction over nonprime fields.

In a finite group of odd prime power order, suppose each slot offers one element of order p in each direction, with directions separated by characters. Suppose subgroups realizing more than e coordinate axes contain the whole preimage supported there. With more than e directions, at least three slots, and combined count at least 2e+2, a connected orbit tree can use each group element in each slot at most once and cover the group by the preferred direction in a fixed slot.
-/

namespace WGPorts
open WGPGroup
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {I S : Type*} [Fintype I] [Fintype S]

def Wide (e : ℕ) (χ : I → G →* Multiplicative (ZMod p)) :=
  ∀ (U : Subgroup G) (J : Finset I), e < J.card →
  (∀ j ∈ J, ∃ x ∈ U, ∀ i : I, χ i x ≠ 1 ↔ i=j) →
  ∀ x : G, (∀ i ∉ J, χ i x=1) → x ∈ U

omit [Finite G] in
lemma kills {e : ℕ} (χ : I → G →* Multiplicative (ZMod p)) (wide : Wide e χ)
    (big : e < Fintype.card I) (d : I → G) (basis : ∀ i j, χ i (d j) ≠ 1 ↔ i=j) :
    Generates p d := by
  intro ψ hψ
  have h := wide ψ.ker Finset.univ (by simpa)
    (fun j _ => ⟨d j,hψ j,fun i => basis i j⟩)
  exact DFunLike.ext _ _ (fun x => h x (by simp))

omit [Finite G] [Fintype I] in
lemma descend {e : ℕ} (χ : I → G →* Multiplicative (ZMod p)) (wide : Wide e χ)
    (a : I) [DecidableEq I] :
    Wide e (fun i : {i // i ≠ a} => (χ i.val).comp (χ a).ker.subtype) := by
  let f : {i // i ≠ a} ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
  intro U J hj hu x hx
  have gen : ∀ j ∈ J.map f, ∃ y ∈ U.map (χ a).ker.subtype, ∀ i : I, χ i y ≠ 1 ↔ i=j := by
    intro j hm
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hm
    obtain ⟨y,hy,he⟩ := hu k hk
    refine ⟨y.val,Subgroup.mem_map.mpr ⟨y,hy,rfl⟩,?_⟩
    intro i
    by_cases h : i=a
    · subst i
      exact iff_of_false (not_not.mpr y.property) (Ne.symm k.property)
    change _ ↔ i=k.val
    rw [show i=k.val ↔ (⟨i,h⟩ : {i // i ≠ a})=k from
      ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩]
    exact he ⟨i,h⟩
  have mem : x.val ∈ U.map (χ a).ker.subtype := by
    apply wide _ (J.map f) (by rwa [Finset.card_map]) gen
    intro i hi
    by_cases h : i=a
    · subst i
      exact x.property
    exact hx ⟨i,h⟩ (fun h' => hi (Finset.mem_map.mpr ⟨⟨i,h⟩,h',rfl⟩))
  obtain ⟨y,hy,he⟩ := Subgroup.mem_map.mp mem
  exact (show y=x from Subtype.ext he) ▸ hy

lemma assign {e : ℕ} (hp : IsPGroup p G) (χ : I → G →* Multiplicative (ZMod p))
    (wide : Wide e χ) (big : e < Fintype.card I)
    (d : S × I → G) (ord : ∀ u, d u ^ p = 1)
    (basis : ∀ i u, χ i (d u) ≠ 1 ↔ i=u.2) (a : I)
    (enough : Fintype.card I ≤ Fintype.card S) :
    ∃ B s, Plan p d Prod.fst B ∧ Tiled p d B (s,a) := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le enough
  let v (i : I) := d (f i,i)
  have orth (i j : I) : χ i (v j) ≠ 1 ↔ i=j := basis _ _
  have gen := kills χ wide big v orth
  obtain ⟨T,hT,base⟩ := p_group_orbit_tree hp v (fun i => ord _) gen a (χ a)
    ((orth a a).mpr rfl) (fun i hi => by_contra fun h => hi ((orth a i).mp h).symm)
  let lift (z : I × G) := ((f z.1,z.1),z.2)
  have inj : Function.Injective lift := by rintro ⟨i,x⟩ ⟨j,y⟩ eq; simpa [lift] using eq
  refine ⟨T.image lift,f a,⟨?_,?_,?_⟩,?_⟩
  · rw [Finset.card_image_of_injective _ inj,hT.count]
  · intro u hu w hw i hi j hj same eq
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨rfl,rfl⟩ := hT.disjoint _ hr _ hs i hi j hj (f.injective same) eq
    exact ⟨rfl,rfl⟩
  · intro Q h
    exact hT.connected Q (fun z hz => h (lift z) (Finset.mem_image_of_mem _ hz))
  · intro x
    obtain ⟨z,hz,he,h⟩ := base x
    exact ⟨lift z,Finset.mem_image_of_mem _ hz,by simp [lift,he],h⟩

end WGPorts

open WGPorts in
theorem p_group_disjoint_slot_tree {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {G : Type*} [Group G] [Finite G] (hp : IsPGroup p G)
    {S I : Type*} [Fintype S] [Fintype I] (e : ℕ)
    (big : e < Fintype.card I) (ns : 3 ≤ Fintype.card S)
    (sum : 2*e+2 ≤ Fintype.card S + Fintype.card I)
    (χ : I → G →* Multiplicative (ZMod p)) (wide : Wide e χ)
    (d : S × I → G) (ord : ∀ u, d u ^ p = 1)
    (basis : ∀ i u, χ i (d u) ≠ 1 ↔ i=u.2) (a : I) :
    ∃ B s, Plan p d Prod.fst B ∧ Tiled p d B (s,a) := by
  classical
  induction h : Fintype.card I using Nat.strong_induction_on generalizing S I G with
  | h n ih =>
    by_cases enough : Fintype.card I ≤ Fintype.card S
    · exact assign hp χ wide big d ord basis a enough
    obtain ⟨s⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card S by omega)
    let A := (s,a)
    let b := d A
    have nz : χ a b ≠ 1 := (basis a A).mpr rfl
    have sp : WGPGroup.Spans p b {g | g ∈ Set.range d ∧ χ a g=1} := by
      intro ψ he hv
      apply kills χ wide big (fun i => d (s,i)) (fun i j => basis _ _)
      intro i
      by_cases eq : i=a
      · subst i
        exact he
      exact hv _ ⟨⟨(s,i),rfl⟩,by_contra fun h => eq ((basis a (s,i)).mp h).symm⟩
    obtain ⟨sur,size⟩ := slices hp nz sp
    let J := {i // i ≠ a}
    let T := {t // t ≠ s} × Fin p
    let pr (z : T × J) : S × I := (z.1.1.val,z.2.val)
    let slot (z : T × J) : Fin p := z.1.2
    let φ (i : J) := (χ i.val).comp (χ a).ker.subtype
    have wide' : Wide e φ := descend χ wide a
    have coeJ : Fintype.card J+1=Fintype.card I := by
      simp only [J,Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      omega
    have coeT : Fintype.card T=(Fintype.card S-1)*p := by
      simp [T,Fintype.card_subtype_compl]
    have more : Fintype.card S < Fintype.card T := by
      rw [coeT]
      have := Nat.mul_le_mul_left (Fintype.card S-1) hp3
      omega
    let f (z : T × J) : (χ a).ker :=
      ⟨b^(slot z).val * d (pr z) * (b^(slot z).val)⁻¹,by
        have hh : χ a (d (pr z)) = 1 := by
          by_contra h
          exact z.2.property ((basis a _).mp h).symm
        simp [MonoidHom.mem_ker,hh]⟩
    have ord' (z : T × J) : f z ^ p = 1 := by
      apply Subtype.ext
      rw [Subgroup.coe_pow]
      simp [f,conj_pow,ord]
    have basis' (i : J) (z : T × J) : φ i (f z) ≠ 1 ↔ i=z.2 := by
      have val : φ i (f z)=χ i.val (d (pr z)) := by
        change χ i.val (b^(slot z).val * d (pr z) * (b^(slot z).val)⁻¹) = _
        rw [map_mul,map_mul,map_inv,mul_comm (χ _ (b^_)),mul_inv_cancel_right]
      rw [val,basis]
      exact Subtype.ext_iff.symm
    obtain ⟨r⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
    obtain ⟨P,_,plan,_⟩ := ih (Fintype.card J) (by omega) (hp.to_subgroup _)
      (show e < Fintype.card J by omega) (show 3 ≤ Fintype.card T by omega)
      (by omega) φ wide' f ord' basis' r rfl
    obtain ⟨B,hB,tile⟩ := lift_plan (c := Prod.fst) (a := A) nz sur size pr slot
      (fun _ => rfl) (fun z => z.1.1.property)
      (fun t u h g => Prod.ext (Subtype.ext h) g) P plan
    exact ⟨B,s,hB,tile⟩
