import AFTD.Prelude

/-!
# finite_translate_forest_orbits

Topic: graphs   Node: fd815e904e99

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1. Orbits of the switching permutation in a tight forest of translates.

Over a field of prime order p, suppose a family of translates of a negative curve in a finite abelian row group has p connected components specified by a surjection to the field. Assume constancy on each translate, propagation within each fibre and the tight count |B|(p−1)+p equal to the number of rows. Move each level forward by one, first moving to the next parameter position in the same translate whenever the row and level select a center in B. This gives a permutation whose orbits are precisely the fibres of the row map.
-/

namespace WGForest
open Finset Function
variable {V F : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    [Field F] [Fintype F]

def nextRow (c : F → V) (B : Finset V) (x : V × F) : V × F :=
  if x.1+c x.2 ∈ B then (x.1+c x.2-c (x.2+1),x.2+2) else (x.1,x.2+1)

omit [Fintype V] [Fintype F] in
lemma injective (c : F → V) (B : Finset V) : Injective (nextRow c B) := by
  let back := fun (x : V × F) =>
    if x.1+c (x.2-1) ∈ B then (x.1+c (x.2-1)-c (x.2-2),x.2-2) else (x.1,x.2-1)
  have h : LeftInverse back (nextRow c B) := by
    rintro ⟨r,t⟩
    by_cases hb : r+c t ∈ B
    · simp [back,nextRow,hb,show t+2-1=t+1 by ring]
    · simp [back,nextRow,hb]
  exact h.injective

omit [DecidableEq V] in
lemma potentials (c : F → V) (B : Finset V) (π : V → F)
    (surj : Surjective π)
    (hc : B.card*(Fintype.card F-1)+Fintype.card F = Fintype.card V)
    (conn : ∀ P : V → Prop,
      (∀ b ∈ B, ∀ s t, P (b-c s) → P (b-c t)) → ∀ x y, π x = π y → P x → P y)
    (D : V → F → F) :
    ∃ (f g : V → F), ∀ b ∈ B, ∀ t, D (b-c t) t = f (b-c t)-g b := by
  classical
  choose r hr using surj
  let L : ((V → F) × (↥B → F)) → ((F → F) × (↥B → F → F)) :=
    fun x => (fun i => x.1 (r i), fun b t => x.1 (b.val-c t) - x.2 b)
  have hin : Injective L := by
    rintro ⟨f,g⟩ ⟨f',g'⟩ e
    have e0 (i : F) : f (r i) = f' (r i) := congrFun (congrArg Prod.fst e) i
    have e1 (b : ↥B) (t : F) : f (b.val-c t)-g b = f' (b.val-c t)-g' b :=
      congrFun (congrFun (congrArg Prod.snd e) b) t
    have eq (v : V) : f v = f' v := by
      apply conn (fun u => f u = f' u) _ (r (π v)) v (hr _) (e0 _)
      intro b hb s t h
      specialize e1 ⟨b,hb⟩
      have es : f (b-c s)-g ⟨b,hb⟩ = f' (b-c s)-g' ⟨b,hb⟩ := e1 s
      rw [h] at es
      have eg : g ⟨b,hb⟩ = g' ⟨b,hb⟩ := sub_right_inj.mp es
      have et : f (b-c t)-g ⟨b,hb⟩ = f' (b-c t)-g' ⟨b,hb⟩ := e1 t
      rw [eg] at et
      exact sub_left_inj.mp et
    have eqg : g = g' := by
      funext b
      have es := e1 b 0
      rw [eq] at es
      exact sub_right_inj.mp es
    exact Prod.ext (funext eq) eqg
  have cards : Fintype.card ((V → F) × (↥B → F)) =
      Fintype.card ((F → F) × (↥B → F → F)) := by
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,← pow_mul,← pow_add]
    have hq : 1 ≤ Fintype.card F := Fintype.card_pos
    rw [Nat.mul_sub,Nat.mul_one] at hc
    have := Nat.le_mul_of_pos_right B.card hq
    rw [Nat.mul_comm (Fintype.card F) B.card]
    congr 1
    omega
  obtain ⟨⟨f,g⟩,h⟩ := ((Fintype.bijective_iff_injective_and_card L).2 ⟨hin,cards⟩).surjective
    (0,fun b t => D (b.val-c t) t)
  refine ⟨f,fun v => if hv : v ∈ B then g ⟨v,hv⟩ else 0,?_⟩
  intro b hb t
  simp only [dif_pos hb]
  exact (congrFun (congrFun (congrArg Prod.snd h) ⟨b,hb⟩) t).symm

lemma constant (c : F → V) (B : Finset V) (π : V → F) (surj : Surjective π)
    (hc : B.card*(Fintype.card F-1)+Fintype.card F = Fintype.card V)
    (conn : ∀ P : V → Prop,
      (∀ b ∈ B, ∀ s t, P (b-c s) → P (b-c t)) → ∀ x y, π x = π y → P x → P y)
    (w : V × F → F) (hw : ∀ x, w (nextRow c B x) = w x) (x : V) (s : F) :
    w (x,s+1) = w (x,s) := by
  classical
  let d (v : V) (t : F) := w (v,t+1) - w (v,t)
  have row (v : V) : ∑ t, d v t = 0 := by
    simp only [d,sum_sub_distrib,sub_eq_zero]
    exact Equiv.sum_comp (Equiv.addRight (1:F)) (fun t => w (v,t))
  have out (v : V) (t : F) (hv : v+c t ∉ B) : d v t = 0 := by
    simpa [d,nextRow,hv,sub_eq_zero] using hw (v,t)
  have col (b : V) : ∑ t, d (b-c t) t = 0 := by
    by_cases hb : b ∈ B
    · have e (t : F) : w (b-c (t+1),t+1+1) = w (b-c t,t) := by
        simpa [nextRow,hb,show t+2=t+1+1 by ring] using hw (b-c t,t)
      have h0 := Equiv.sum_comp (Equiv.addRight (1:F)) (fun t => w (b-c t,t+1))
      simp only [d,sum_sub_distrib,sub_eq_zero]
      refine h0.symm.trans (sum_congr rfl fun t _ => e t)
    · apply sum_eq_zero
      intro t _
      apply out
      simpa using hb
  let D (v : V) (t : F) : F := if t=s then (if v=x then 1 else 0) else 0
  obtain ⟨f,g,hfg⟩ := potentials c B π surj hc conn D
  have hdot : (∑ t, ∑ v, D v t * d v t) =
      (∑ t, ∑ v, (f v - g (v+c t))*d v t) := by
    refine sum_congr rfl fun t _ => sum_congr rfl fun v _ => ?_
    by_cases hb : v+c t ∈ B
    · have h := hfg _ hb t
      rw [add_sub_cancel_right] at h
      rw [h]
    · rw [out v t hb,mul_zero,mul_zero]
  have hrow : (∑ t, ∑ v, f v * d v t) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun v _ => by rw [← mul_sum,row,mul_zero]
  have hcol : (∑ t, ∑ v, g (v+c t)*d v t) = 0 := by
    calc
      _ = ∑ t, ∑ b, g b*d (b-c t) t := by
        apply sum_congr rfl
        intro t _
        simpa using Equiv.sum_comp (Equiv.addRight (c t)) (fun b => g b*d (b-c t) t)
      _ = 0 := by
        rw [sum_comm]
        exact sum_eq_zero fun b _ => by rw [← mul_sum,col,mul_zero]
  simp only [sub_mul,sum_sub_distrib,hrow,hcol,sub_self] at hdot
  have hd : d x s = 0 := by simpa [D,ite_mul] using hdot
  exact sub_eq_zero.mp hd

end WGForest

open WGForest Function

theorem finite_translate_forest_orbits {V F : Type*} [AddCommGroup V] [Fintype V]
    [DecidableEq V] [Field F] [Fintype F] (p : ℕ) [CharP F p] (hf : Fintype.card F=p)
    (c : F → V) (B : Finset V) (π : V → F) (surj : Surjective π)
    (hc : B.card*(Fintype.card F-1)+Fintype.card F = Fintype.card V)
    (level : ∀ b ∈ B, ∀ s t, π (b-c s) = π (b-c t))
    (conn : ∀ P : V → Prop,
      (∀ b ∈ B, ∀ s t, P (b-c s) → P (b-c t)) → ∀ x y, π x = π y → P x → P y) :
    ∃ σ : Equiv.Perm (V × F), (∀ x, σ x = nextRow c B x) ∧
      (∀ x, π (σ x).1 = π x.1) ∧ (∀ x y, π x.1 = π y.1 → ∃ k : ℕ, σ^[k] x = y) := by
  classical
  let S := nextRow c B
  have hin : Injective S := WGForest.injective c B
  let σ := Equiv.ofBijective S (Finite.injective_iff_bijective.mp hin)
  refine ⟨σ,fun _ => rfl,?_,?_⟩
  · rintro ⟨v,t⟩
    change π (nextRow c B (v,t)).1 = π v
    by_cases h : v+c t ∈ B
    · simpa [nextRow,h] using level _ h (t+1) t
    · simp [nextRow,h]
  intro x y hxy
  let P (z : V × F) := ∃ k : ℕ, S^[k] x = z
  have closed (z : V × F) (hz : P z) : P (S z) := by
    obtain ⟨k,rfl⟩ := hz
    exact ⟨k+1,iterate_succ_apply' _ _ _⟩
  have inv (z : V × F) : P (S z) ↔ P z := by
    refine ⟨?_,closed z⟩
    intro hz
    let f : {v // P v} → {v // P v} := fun v => ⟨S v.val,closed _ v.property⟩
    have fi : Injective f := fun _ _ e => Subtype.ext (hin (congrArg Subtype.val e))
    obtain ⟨v,he⟩ := (Finite.injective_iff_surjective.mp fi) ⟨S z,hz⟩
    have ee : v.val = z := hin (congrArg Subtype.val he)
    exact ee ▸ v.property
  let w (v : V × F) : F := if P v then 1 else 0
  have matchS (z : V × F) : w (nextRow c B z) = w z := by
    change w (S z) = _
    simp only [w,inv]
  have allF (Q : F → Prop) (h : ∀ s : F, Q s → Q (s+1)) (s t : F) (hs : Q s) : Q t := by
    let f (j : Fin p) : F := s+(j.val:F)
    have hi : Injective f := by
      intro i j he
      exact Fin.ext (CharP.natCast_injOn_Iio F p i.isLt j.isLt (add_left_cancel he))
    obtain ⟨j,hj⟩ := (Fintype.bijective_iff_injective_and_card f).2 ⟨hi,by simp [hf]⟩ |>.surjective t
    have hh (k : ℕ) : Q (s+(k:F)) := by
      induction k with
      | zero => simpa using hs
      | succ k ih => rw [Nat.cast_succ,← add_assoc]; exact h _ ih
    rw [← hj]
    exact hh _
  have same (v : V) (s t : F) (h : P (v,s)) : P (v,t) := by
    apply allF (fun z => P (v,z)) _ s t h
    intro z hz
    have he := WGForest.constant c B π surj hc conn w matchS v z
    have h0 : w (v,z) = 1 := by simp [w,hz]
    have ht : w (v,z+1) = 1 := he.trans h0
    simpa [w] using ht
  let Q (v : V) := ∀ t, P (v,t)
  have links (b : V) (hb : b ∈ B) (s t : F) (h : Q (b-c s)) : Q (b-c t) := by
    apply allF (fun z => Q (b-c z)) _ s t h
    intro r ih
    have hr := closed (b-c r,r) (ih r)
    have he : S (b-c r,r) = (b-c (r+1),r+2) := by simp [S,nextRow,hb]
    rw [he] at hr
    exact fun a => same _ _ a hr
  have h0 : Q x.1 := fun t => same _ x.2 t ⟨0,rfl⟩
  exact conn Q links x.1 y.1 hxy h0 y.2
