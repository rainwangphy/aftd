import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteTranslateForestOrbits
import AFTD.Kb.Tcs.ParallelDoubleSwitchOrbit

/-!
# finite_translate_restricted_orbit

Topic: graphs   Node: 668d1ebaa6ce

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1. Used in the pruned forest construction for prime boundary dimensions.

Let V be a finite abelian row group and F a prime field of odd order p. Fix a curve c, a set R of active rows and a forest B of centers with |B|(p−1)+p=|R|. The translates of B and those of two further centers u and v lie in R. A map π to F is constant on each translate from B and those translates connect each fibre within R. Along the two further translates its values at s are s and s+1 respectively. Then the row successor for B augmented by both centers reaches any active row and level from any other.
-/

namespace WGRestrict
open Finset Function WGForest
variable {V F : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    [Field F] [Fintype F]

omit [Fintype V] [DecidableEq V] in
lemma potentials (c : F → V) (B R : Finset V) (π : V → F)
    (surj : ∀ i : F, ∃ x ∈ R, π x = i)
    (inside : ∀ b ∈ B, ∀ s, b-c s ∈ R)
    (hc : B.card*(Fintype.card F-1)+Fintype.card F = R.card)
    (conn : ∀ P : V → Prop, (∀ b ∈ B, ∀ s t, P (b-c s) → P (b-c t)) →
      ∀ x ∈ R, ∀ y ∈ R, π x = π y → P x → P y)
    (D : V → F → F) :
    ∃ (f g : V → F), ∀ b ∈ B, ∀ t, D (b-c t) t = f (b-c t)-g b := by
  classical
  choose r hr hπ using surj
  let extR (f : ↥R → F) (v : V) := if h : v ∈ R then f ⟨v,h⟩ else 0
  let L : ((↥R → F) × (↥B → F)) → ((F → F) × (↥B → F → F)) :=
    fun x => (fun i => extR x.1 (r i), fun b t => extR x.1 (b.val-c t) - x.2 b)
  have hin : Injective L := by
    rintro ⟨f,g⟩ ⟨f',g'⟩ e
    have e0 (i : F) : extR f (r i) = extR f' (r i) := congrFun (congrArg Prod.fst e) i
    have e1 (b : ↥B) (t : F) : extR f (b.val-c t)-g b = extR f' (b.val-c t)-g' b :=
      congrFun (congrFun (congrArg Prod.snd e) b) t
    have eq (v : V) (hv : v ∈ R) : extR f v = extR f' v := by
      apply conn (fun u => extR f u = extR f' u) _ (r (π v)) (hr _) v hv (hπ _) (e0 _)
      intro b hb s t h
      specialize e1 ⟨b,hb⟩
      have es : extR f (b-c s)-g ⟨b,hb⟩ = extR f' (b-c s)-g' ⟨b,hb⟩ := e1 s
      rw [h] at es
      have eg : g ⟨b,hb⟩ = g' ⟨b,hb⟩ := sub_right_inj.mp es
      have et : extR f (b-c t)-g ⟨b,hb⟩ = extR f' (b-c t)-g' ⟨b,hb⟩ := e1 t
      rw [eg] at et
      exact sub_left_inj.mp et
    have eqf : f = f' := by
      funext v
      simpa only [extR,dif_pos v.property] using eq v.val v.property
    have eqg : g = g' := by
      funext b
      have es := e1 b 0
      rw [eq _ (inside b.val b.property 0)] at es
      exact sub_right_inj.mp es
    exact Prod.ext eqf eqg
  have cards : Fintype.card ((↥R → F) × (↥B → F)) =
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
  refine ⟨extR f,fun v => if hv : v ∈ B then g ⟨v,hv⟩ else 0,?_⟩
  intro b hb t
  simp only [dif_pos hb]
  exact (congrFun (congrFun (congrArg Prod.snd h) ⟨b,hb⟩) t).symm

lemma constant (c : F → V) (B R : Finset V) (π : V → F)
    (surj : ∀ i : F, ∃ x ∈ R, π x = i)
    (inside : ∀ b ∈ B, ∀ s, b-c s ∈ R)
    (hc : B.card*(Fintype.card F-1)+Fintype.card F = R.card)
    (conn : ∀ P : V → Prop, (∀ b ∈ B, ∀ s t, P (b-c s) → P (b-c t)) →
      ∀ x ∈ R, ∀ y ∈ R, π x = π y → P x → P y)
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
  obtain ⟨f,g,hfg⟩ := WGRestrict.potentials c B R π surj inside hc conn D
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

lemma reach (p : ℕ) [CharP F p] (hf : Fintype.card F = p)
    (c : F → V) (B R : Finset V) (π : V → F)
    (surj : ∀ i : F, ∃ x ∈ R, π x = i)
    (inside : ∀ b ∈ B, ∀ s, b-c s ∈ R)
    (hc : B.card*(Fintype.card F-1)+Fintype.card F = R.card)
    (conn : ∀ P : V → Prop, (∀ b ∈ B, ∀ s t, P (b-c s) → P (b-c t)) →
      ∀ x ∈ R, ∀ y ∈ R, π x = π y → P x → P y)
    (x y : V × F) (hx : x.1 ∈ R) (hy : y.1 ∈ R) (hxy : π x.1 = π y.1) :
    ∃ k : ℕ, (nextRow c B)^[k] x = y := by
  classical
  let S := nextRow c B
  have hin : Injective S := WGForest.injective c B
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
    have he := WGRestrict.constant c B R π surj inside hc conn w matchS v z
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
  exact conn Q links x.1 hx y.1 hy hxy h0 y.2

lemma switch {α : Type*} [Finite α]
    (p : ℕ) [CharP F p] (hp : p.Prime) (ho : Odd p) (hf : Fintype.card F = p)
    (P : α → Prop) (S T : α → α) (π : α → F)
    (inj : Injective S) (sin : ∀ x, P x → P (S x)) (tin : ∀ x, P x → P (T x))
    (hs : ∀ x, π (S x) = π x)
    (hc : ∀ x y, P x → P y → π x = π y → ∃ k : ℕ, S^[k] x = y)
    (u v : F → α) (pu : ∀ i, P (u i)) (pv : ∀ i, P (v i))
    (hu : ∀ i, π (u i) = i) (hv : ∀ i, π (v i) = i+1)
    (hd : ∀ i j, u i ≠ v j)
    (htu : ∀ i, T (u i) = S (u (i+1))) (htv : ∀ i, T (v i) = S (v (i+1)))
    (ht : ∀ x, (∀ i, x ≠ u i) → (∀ i, x ≠ v i) → T x = S x) :
    ∀ x y, P x → P y → ∃ k : ℕ, T^[k] x = y := by
  classical
  let s : {x // P x} → {x // P x} := fun x => ⟨S x.val,sin _ x.property⟩
  let τ : {x // P x} → {x // P x} := fun x => ⟨T x.val,tin _ x.property⟩
  have si : Injective s := fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
  let σ := Equiv.ofBijective s (Finite.injective_iff_bijective.mp si)
  have it (g : {x // P x} → {x // P x}) (f : α → α)
      (h : ∀ x, (g x).val = f x.val) (x : {x // P x}) (n : ℕ) :
      (g^[n] x).val = f^[n] x.val := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',h,ih]
  have hc' (x y : {x // P x}) (h : π x.val = π y.val) : ∃ k : ℕ, σ^[k] x = y := by
    obtain ⟨k,hk⟩ := hc _ _ x.property y.property h
    exact ⟨k,Subtype.ext ((it σ S (fun _ => rfl) x k).trans hk)⟩
  let U : F → {x // P x} := fun i => ⟨u i,pu i⟩
  let W : F → {x // P x} := fun i => ⟨v i,pv i⟩
  have dis (i j : F) : U i ≠ W j := fun h => hd i j (congrArg Subtype.val h)
  have rest (x : {x // P x}) (a : ∀ i, x ≠ U i) (b : ∀ i, x ≠ W i) :
      τ x = σ x := by
    apply Subtype.ext
    exact ht x.val (fun i h => a i (Subtype.ext h)) (fun i h => b i (Subtype.ext h))
  have all := parallel_double_switch_orbit p hp ho hf σ (fun x => π x.val)
    (fun x => hs x.val) hc' U W hu hv dis τ
    (fun i => Subtype.ext (htu i)) (fun i => Subtype.ext (htv i)) rest
  intro x y hx hy
  obtain ⟨k,hk⟩ := all ⟨x,hx⟩ ⟨y,hy⟩
  exact ⟨k,(it τ T (fun _ => rfl) ⟨x,hx⟩ k).symm.trans (congrArg Subtype.val hk)⟩

end WGRestrict

open WGForest Function in
theorem finite_translate_restricted_orbit {V F : Type*} [AddCommGroup V] [Fintype V]
    [DecidableEq V] [Field F] [Fintype F] (p : ℕ) [CharP F p]
    (hp : p.Prime) (ho : Odd p) (hf : Fintype.card F = p)
    (c : F → V) (B R : Finset V) (u v : V) (π : V → F)
    (hc : B.card*(p-1)+p=R.card)
    (inside : ∀ w ∈ insert u (insert v B), ∀ s, w - c s ∈ R)
    (level : ∀ w ∈ B, ∀ s t, π (w - c s) = π (w - c t))
    (conn : ∀ P : V → Prop, (∀ w ∈ B, ∀ s t, P (w-c s) → P (w-c t)) →
      ∀ x ∈ R, ∀ y ∈ R, π x = π y → P x → P y)
    (hu : ∀ s, π (u-c s)=s) (hv : ∀ s, π (v-c s)=s+1) :
    ∀ x y : V × F, x.1 ∈ R → y.1 ∈ R →
      ∃ k : ℕ, (WGForest.nextRow c (insert u (insert v B)))^[k] x = y := by
  classical
  have nu : u ∉ B := by
    intro h
    have e := level u h 0 1
    rw [hu,hu] at e
    exact zero_ne_one e
  have nv : v ∉ B := by
    intro h
    have e := level v h 0 1
    rw [hv,hv] at e
    exact zero_ne_one (add_right_cancel e)
  have ne : u ≠ v := by
    intro e
    have hz := hu 0
    rw [e,hv,zero_add] at hz
    exact one_ne_zero hz
  let D := insert u (insert v B)
  have ub : u ∈ D := by simp [D]
  have vb : v ∈ D := by simp [D]
  have ib (w : V) (hw : w ∈ B) : ∀ s, w-c s ∈ R :=
    inside w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
  have close (C : Finset V) (h : ∀ w ∈ C, ∀ s, w-c s ∈ R)
      (x : V × F) (hx : x.1 ∈ R) : (nextRow c C x).1 ∈ R := by
    unfold nextRow
    split
    · exact h (x.1+c x.2) (by assumption) (x.2+1)
    · exact hx
  have hπ (x : V × F) : π (nextRow c B x).1 = π x.1 := by
    rcases x with ⟨r,t⟩
    by_cases h : r+c t ∈ B
    · simpa [nextRow,h] using level _ h (t+1) t
    · simp [nextRow,h]
  have horb := WGRestrict.reach p hf c B R π (fun i => ⟨u-c i,inside u ub i,hu i⟩)
    ib (by simpa only [hf] using hc) conn
  let X := fun i => (u-c i,i)
  let Y := fun i => (v-c i,i)
  have dis (i j : F) : X i ≠ Y j := by
    intro e
    have h : i=j := congrArg Prod.snd e
    subst j
    exact ne (sub_left_inj.mp (show u-c i = v-c i from congrArg Prod.fst e))
  have step (b : V) (hb : b ∉ B) (hb' : b ∈ D) (s : F) :
      nextRow c D (b-c s,s) = nextRow c B (b-c (s+1),s+1) := by
    simp [nextRow,hb,hb',show s+1+1=s+2 by ring]
  have rest (x : V × F) (hx : ∀ i, x ≠ X i) (hy : ∀ i, x ≠ Y i) :
      nextRow c D x = nextRow c B x := by
    rcases x with ⟨r,t⟩
    have a : r+c t ≠ u := fun e => hx t (Prod.ext (eq_sub_iff_add_eq.mpr e) rfl)
    have b : r+c t ≠ v := fun e => hy t (Prod.ext (eq_sub_iff_add_eq.mpr e) rfl)
    simp [nextRow,D,a,b]
  exact WGRestrict.switch p hp ho hf (fun x : V × F => x.1 ∈ R)
    (nextRow c B) (nextRow c D) (fun x => π x.1) (WGForest.injective c B)
    (close B ib) (close D inside) hπ horb X Y (inside u ub) (inside v vb) hu hv dis
    (step u nu ub) (step v nv vb) rest
