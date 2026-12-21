import AFTD.Prelude
import AFTD.Kb.Tcs.IsDifferenceSet
import AFTD.Kb.Tcs.C

/-!
# cyclic_five_root_difference_set

Topic: combinatorics   Node: dc0d1847882c

Provenance: helper lemma. Classical cyclic plane construction in polynomial form, formalized directly for OP-3750, arXiv:2612.23273, Question 3.

For q a positive power of five and ζ a primitive root of unity of order q²+q+1 in an algebraically closed field of characteristic five, the exponents x for which ζ^x is a root of X^(q+1)+X+1 form a cyclic (q²+q+1,q+1,1) difference set.
-/

namespace CyclicPlaneFive
open Finset Polynomial

lemma planar {q : ℕ} (D : Finset (ZMod (q^2+q+1))) (hc : D.card = q+1)
    (hi : ∀ a b c d, a ∈ D → b ∈ D → c ∈ D → d ∈ D →
      a ≠ b → a-b = c-d → b=d) :
    is_difference_set D (q^2+q+1) (q+1) 1 := by
  classical
  let G := ZMod (q^2+q+1)
  let diff (p : G × G) := p.1 - p.2
  have hin : Set.InjOn diff ↑D.offDiag := by
    rintro ⟨a,b⟩ ha ⟨c,d⟩ hb he
    obtain ⟨aD,bD,ab⟩ := mem_offDiag.mp ha
    obtain ⟨cD,dD,_⟩ := mem_offDiag.mp hb
    change a - b = c - d at he
    have h : b = d := hi a b c d aD bD cD dD ab he
    subst d
    exact Prod.ext (sub_left_inj.mp he) rfl
  have he : D.offDiag.image diff = (univ : Finset G).erase 0 := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact mem_erase.mpr ⟨sub_ne_zero.mpr (mem_offDiag.mp hp).2.2,mem_univ _⟩
    · rw [card_image_of_injOn hin,offDiag_card,hc,card_erase_of_mem (mem_univ _),card_univ]
      dsimp [G]
      rw [ZMod.card]
      rw [show (q+1)*(q+1) = q^2+q+(q+1) by ring]
      omega
  refine ⟨ZMod.card _,hc,?_⟩
  intro x hx
  have hm : x ∈ D.offDiag.image diff := he.symm ▸ mem_erase.mpr ⟨hx,mem_univ _⟩
  obtain ⟨p,hp,ep⟩ := mem_image.mp hm
  apply card_eq_one.mpr
  refine ⟨p,?_⟩
  ext u
  simp only [mem_singleton,mem_filter,mem_product]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,hu⟩
    exact hin (mem_offDiag.mpr ⟨h₁,h₂,fun h => hx (hu.symm.trans (sub_eq_zero.mpr h))⟩) hp
      (hu.trans ep.symm)
  · rintro rfl
    exact ⟨⟨(mem_offDiag.mp hp).1,(mem_offDiag.mp hp).2.1⟩,ep⟩

variable {K : Type*} [Field K] [CharP K 5]

lemma toUnity {q : ℕ} (hq : ∃ h : ℕ, q = 5^h) {u : K}
    (hu : u^(q+1)+u+1=0) : u^(q^2+q+1) = 1 := by
  have e : (u^(q+1))^q + u^q + 1 = 0 := by
    obtain ⟨h,rfl⟩ := hq
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    have he := congrArg (iterateFrobenius K 5 h) hu
    simpa only [map_add,map_one,map_zero,iterateFrobenius_def] using he
  rw [pow_add, pow_one, show q^2+q=(q+1)*q by ring, pow_mul]
  rw [pow_succ] at hu
  linear_combination u * e - hu

omit [CharP K 5] in
lemma roots_card [IsAlgClosed K] {q : ℕ} (hq : 0 < q) (hc : (q : K) = 0) :
    ∃ R : Finset K, R.card = q+1 ∧ ∀ u, u ∈ R ↔ u^(q+1)+u+1 = 0 := by
  classical
  let P : K[X] := X^(q+1)+X+1
  have hd : P.natDegree = q+1 := by
    unfold P
    rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow]
    have h : (X+(1 : K[X])).natDegree ≤ 1 :=
      natDegree_add_le_of_degree_le (by simp) (by simp)
    omega
  have hp : P ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at hd
    omega
  have sep : P.Separable := by
    refine ⟨1,-X,?_⟩
    unfold P
    rw [map_add,map_add,derivative_X_pow,derivative_X,derivative_one]
    simp only [Nat.cast_add, Nat.cast_one,hc,zero_add,map_one, Nat.add_sub_cancel,pow_succ]
    ring
  refine ⟨P.roots.toFinset, ?_, ?_⟩
  · rw [Multiset.toFinset_card_eq_card_iff_nodup.mpr (nodup_roots sep),
      ← (IsAlgClosed.splits P).natDegree_eq_card_roots,hd]
  · intro u
    rw [Multiset.mem_toFinset, mem_roots hp]
    simp [IsRoot,P]

omit [CharP K 5] in
lemma ratio {q : ℕ} {a u v : K} (ha : a ≠ 1)
    (hu : u^(q+1)+u+1=0) (hv : v^(q+1)+v+1=0)
    (hx : (a*u)^(q+1)+a*u+1=0) (hy : (a*v)^(q+1)+a*v+1=0) :
    u = v := by
  rw [mul_pow] at hx hy
  have eu : (a-a^(q+1))*u = a^(q+1)-1 := by linear_combination hx - a^(q+1)*hu
  have ev : (a-a^(q+1))*v = a^(q+1)-1 := by linear_combination hy - a^(q+1)*hv
  apply mul_left_cancel₀ _ (eu.trans ev.symm)
  intro h
  rw [h,zero_mul] at eu
  exact ha (by linear_combination h - eu)

end CyclicPlaneFive

open CyclicPlaneFive

theorem cyclic_five_root_difference_set {K : Type*} [Field K] [CharP K 5] [IsAlgClosed K]
    {q : ℕ} (hq : ∃ h : ℕ, 0 < h ∧ q = 5^h) {ζ : K}
    (hζ : IsPrimitiveRoot ζ (q^2+q+1)) :
    ∃ D : Finset (ZMod (q^2+q+1)),
      is_difference_set D (q^2+q+1) (q+1) 1 ∧
      ∀ x, x ∈ D ↔ (ζ^x.val)^(q+1) + ζ^x.val + 1 = 0 := by
  classical
  have pos : 0 < q := by obtain ⟨h,_,rfl⟩ := hq; positivity
  have hc : (q : K) = 0 := by
    obtain ⟨h,hh,rfl⟩ := hq
    rw [Nat.cast_pow,CharP.cast_eq_zero K 5,zero_pow hh.ne']
  obtain ⟨R,hR,hr⟩ := roots_card pos hc
  let f : ZMod (q^2+q+1) → K := fun x => ζ^x.val
  have hi : Function.Injective f := fun a b e =>
    ZMod.val_injective _ (hζ.pow_inj a.val_lt b.val_lt e)
  have hf (a b) : f (a+b) = f a * f b := by
    unfold f
    rw [ZMod.val_add, ← pow_add]
    simpa only [← hζ.eq_orderOf] using pow_mod_orderOf ζ (a.val+b.val)
  let D := Finset.univ.filter fun x => f x ∈ R
  have mem (x) : x ∈ D ↔ (f x)^(q+1)+f x+1=0 := by simp [D,hr]
  refine ⟨D, planar D ?_ ?_, mem⟩
  · rw [← hR]
    apply Finset.card_bij (fun a _ => f a)
    · intro a ha; exact (Finset.mem_filter.mp ha).2
    · exact fun _ _ _ _ e => hi e
    · intro u hu
      obtain ⟨h,_,eq⟩ := hq
      have he := toUnity (q:=q) ⟨h,eq⟩ ((hr u).mp hu)
      obtain ⟨i,hit,hi'⟩ := hζ.eq_pow_of_pow_eq_one he
      have hval : f i = u := by unfold f; rw [ZMod.val_natCast_of_lt hit,hi']
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hval.symm ▸ hu⟩,hval⟩
  · intro a b c d ha hb hc' hd hab he
    have hn : f (a-b) ≠ 1 := by
      have hz : f 0 = 1 := by simp [f]
      exact fun h => hab (sub_eq_zero.mp (hi (h.trans hz.symm)))
    apply hi
    apply ratio hn ((mem b).mp hb) ((mem d).mp hd)
    · rw [← hf,sub_add_cancel]
      exact (mem a).mp ha
    · rw [← hf,he,sub_add_cancel]
      exact (mem c).mp hc'
