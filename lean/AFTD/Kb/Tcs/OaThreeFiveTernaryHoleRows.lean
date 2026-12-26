import AFTD.Prelude
import AFTD.Kb.Tcs.HasIndexOneOa

/-!
# oa_three_five_ternary_hole_rows

Topic: combinatorics   Node: afa7007915f9

Provenance: helper lemma. Helper for OP-4505. A ternary construction for the starred incomplete design of arXiv:2612.40199, Section 2, replacing the seed in Lemma 4.1.

Let F be a finite field over the field of three elements, of size at least nine and three times the size of a finite set H. There is a five-column array over the disjoint union of F and H, indexed by a possible hole position, one H label and two F parameters. Each triple of columns separates the indices, and entries outside the designated hole are in F.
-/

set_option maxHeartbeats 800000

namespace OAternary
noncomputable section

variable {E : Type} [Field E]

def poly (d : E × E × E) (t : E) : E := d.1 + t*d.2.1 + t^2*d.2.2

lemma slope {x y : E} (hxy : x ≠ y) {d e : E × E × E}
    (hx : poly d x = poly e x) (hy : poly d y = poly e y) :
    d.2.1 + (x+y)*d.2.2 = e.2.1 + (x+y)*e.2.2 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hxy)
  unfold poly at hx hy
  linear_combination hx - hy

lemma poly_pair {x y : E} (hxy : x ≠ y) {d e : E × E × E}
    (hx : poly d x = poly e x) (hy : poly d y = poly e y)
    (hc : d.2.2 = e.2.2) : d = e := by
  have hb := slope hxy hx hy
  rw [hc] at hb
  have h := add_right_cancel hb
  unfold poly at hx
  rw [h, hc] at hx
  exact Prod.ext (add_right_cancel (add_right_cancel hx)) (Prod.ext h hc)

lemma poly_inj {x y z : E} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {d e : E × E × E} (hx : poly d x = poly e x) (hy : poly d y = poly e y)
    (hz : poly d z = poly e z) : d = e := by
  apply poly_pair hxy hx hy
  apply mul_left_cancel₀ (sub_ne_zero.mpr hyz)
  linear_combination slope hxy hx hy - slope hxz hx hz

def separates {D X : Type} (R : D → Fin 5 → X) : Prop :=
  ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → ∀ d e : D,
    R d i = R e i → R d j = R e j → R d k = R e k → d = e

lemma to_array {D X : Type} [Fintype D] [Fintype X] {v : ℕ}
    (R : D → Fin 5 → X) (h : separates R)
    (hv : 2 ≤ v) (hc : Fintype.card X = v) (hd : Fintype.card D = v^3) :
    has_index_one_oa 3 5 v := by
  let e := Fintype.equivFinOfCardEq hc
  let W : D → Fin 5 → Fin v := fun d i => e (R d i)
  refine ⟨hv, by decide, Set.range W, ?_⟩
  intro c hi y
  let proj : D → Fin 3 → Fin v := fun d i => W d (c i)
  have hb : Function.Bijective proj := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [hd]⟩
    intro d f he
    apply h (c 0) (c 1) (c 2) (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide)) d f
    · exact e.injective (congrFun he 0)
    · exact e.injective (congrFun he 1)
    · exact e.injective (congrFun he 2)
  obtain ⟨d, hy⟩ := hb.2 y
  refine ⟨W d, ⟨⟨d,rfl⟩, fun i => congrFun hy i⟩, ?_⟩
  rintro _ ⟨⟨f,rfl⟩, hf⟩
  exact congrArg W (hb.1 ((show proj f = y from funext hf).trans hy.symm))

end
end OAternary

namespace OAternary
noncomputable section

theorem signs (F H : Type) [Field F] [Algebra (ZMod 3) F] [Fintype F] [Fintype H]
    (hf : 9 ≤ Fintype.card F) (hh : Fintype.card F = 3 * Fintype.card H) :
    ∃ (p : F →ₗ[ZMod 3] ZMod 3) (t A B : Fin 5 → F) (e : H → F),
      Function.Injective t ∧ Function.Injective e ∧ (∀ h, p (e h) = 0) ∧
      ∀ i j, i ≠ j → p (A i + B i * t j) ≠ 0 ∧
        p (A i + B i * t j) ≠ p (A j + B j * t i) := by
  classical
  obtain ⟨p, hp⟩ := Module.Projective.exists_dual_eq_one (ZMod 3) (one_ne_zero : (1 : F) ≠ 0)
  let K := {x : F // p x = 0}
  let splitMap : F → K × ZMod 3 := fun x =>
    (⟨x - p x • (1 : F), by simp [map_smul, hp]⟩, p x)
  have hinj : Function.Injective splitMap := by
    intro x y h
    have he : p x = p y := congrArg Prod.snd h
    have hx : x - p x • (1 : F) = y - p y • (1 : F) :=
      congrArg (fun z : K × ZMod 3 => z.1.val) h
    rw [he] at hx
    exact sub_left_injective hx
  have hK := Fintype.card_le_of_injective splitMap hinj
  rw [Fintype.card_prod, ZMod.card] at hK
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card H ≤ Fintype.card K by omega)
  obtain ⟨z, hz⟩ := Fintype.exists_ne_of_one_lt_card
    (show 1 < Fintype.card K by omega) (⟨0, map_zero p⟩ : K)
  let y : F := z.val
  have hy : y ≠ 0 := fun h => hz (Subtype.ext h)
  have hpy : p y = 0 := z.property
  let w := y⁻¹ - p (y⁻¹) • (1 : F)
  have hpw : p w = 0 := by simp [w, map_smul, hp]
  have hpwy : p (w * y) = 1 := by
    dsimp only [w]
    rw [sub_mul, inv_mul_cancel₀ hy, smul_mul_assoc, one_mul, map_sub,
      map_smul, hpy, smul_zero, sub_zero, hp]
  let u : Fin 5 → ZMod 3 := ![-1, 0, 1, -1, 1]
  let v : Fin 5 → ZMod 3 := ![-1, -1, 0, 1, 1]
  let a : Fin 5 → ZMod 3 := ![1, 0, 0, 0, -1]
  let b : Fin 5 → ZMod 3 := ![0, 1, 0, -1, 0]
  let c : Fin 5 → ZMod 3 := ![0, 0, 1, -1, 0]
  let t (i : Fin 5) := u i • (1 : F) + v i • y
  let A (i : Fin 5) := a i • (1 : F)
  let B (i : Fin 5) := b i • (1 : F) + c i • w
  let D (i j : Fin 5) := a i + (b i * u j + c i * v j)
  have hu (i : Fin 5) : p (t i) = u i := by
    simp only [t, map_add, map_smul, hp, hpy, smul_eq_mul, mul_one, mul_zero, add_zero]
  have hv (i : Fin 5) : p (w * t i) = v i := by
    simp only [t, mul_add, mul_smul_comm, mul_one, map_add, map_smul, hpw, hpwy,
      smul_eq_mul, mul_zero, zero_add]
  have heval (i j : Fin 5) : p (A i + B i * t j) = D i j := by
    simp only [A, B, D, add_mul, smul_mul_assoc, one_mul, map_add, map_smul, hp,
      hu, hv, smul_eq_mul, mul_one]
  have hcoord : ∀ i j, u i = u j → v i = v j → i = j := by
    unfold u v
    decide
  have hsign : ∀ i j, i ≠ j → D i j ≠ 0 ∧ D i j ≠ D j i := by
    unfold D a b c u v
    decide
  refine ⟨p, t, A, B, fun h => (emb h).val, ?_, ?_, fun h => (emb h).property, ?_⟩
  · intro i j h
    apply hcoord i j
    · rw [← hu, ← hu, h]
    · rw [← hv, ← hv, h]
  · exact fun _ _ h => emb.injective (Subtype.ext h)
  · intro i j h
    rw [heval, heval]
    exact hsign i j h

end
end OAternary

namespace OAternary
noncomputable section
variable {F : Type} [Field F]

def cubic (a b c d x : F) : F := a + x*b + x^2*(c + d*x)

lemma cubic_slope {x y a b c d A B C D : F} (hxy : x ≠ y)
    (hx : cubic a b c d x = cubic A B C D x)
    (hy : cubic a b c d y = cubic A B C D y) :
    b + (x+y)*c + (x^2+x*y+y^2)*d = B + (x+y)*C + (x^2+x*y+y^2)*D := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hxy)
  unfold cubic at hx hy
  linear_combination hx - hy

lemma cubic_lead {x y z a b c d A B C D : F} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : cubic a b c d x = cubic A B C D x)
    (hy : cubic a b c d y = cubic A B C D y)
    (hz : cubic a b c d z = cubic A B C D z) :
    c + d*(x+y+z) = C + D*(x+y+z) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hyz)
  linear_combination cubic_slope hxy hx hy - cubic_slope hxz hx hz

lemma remaining (t : Fin 5 → F) {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ u v : Fin 5, u ≠ v ∧ (∑ l, t l) = t i + t j + t k + t u + t v ∧
      ∀ l, l ≠ i → l ≠ j → l ≠ k → l = u ∨ l = v := by
  have hc : ({i,j,k} : Finset (Fin 5)).card < (Finset.univ : Finset (Fin 5)).card := by
    simp [hij,hik,hjk]
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  have hc' : ({u,i,j,k} : Finset (Fin 5)).card < (Finset.univ : Finset (Fin 5)).card := by
    rw [Finset.card_insert_of_notMem hu]
    simp [hij,hik,hjk]
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hc'
  have all : ({v,u,i,j,k} : Finset (Fin 5)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem hv, Finset.card_insert_of_notMem hu]
    simp [hij,hik,hjk]
  refine ⟨u, v, fun h => hv (by simp [h]), ?_, ?_⟩
  · rw [← all, Finset.sum_insert hv, Finset.sum_insert hu]
    simp [hij,hik,hjk]
    ring
  · intro l hl hl' hl''
    have h : l ∈ ({v,u,i,j,k} : Finset (Fin 5)) := by rw [all]; simp
    simpa [hl,hl',hl'',or_comm] using h

def shiftA (t A B : Fin 5 → F) (s : Option (Fin 5)) : F :=
  match s with
  | none => 0
  | some i => A i + B i * ((∑ l, t l) - t i)

def shiftB (B : Fin 5 → F) (s : Option (Fin 5)) : F :=
  match s with
  | none => 0
  | some i => -B i

lemma distinguish [Algebra (ZMod 3) F] (p : F →ₗ[ZMod 3] ZMod 3)
    (t A B : Fin 5 → F)
    (sig : ∀ i j, i ≠ j → p (A i + B i * t j) ≠ 0 ∧
        p (A i + B i * t j) ≠ p (A j + B j * t i))
    {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (s r : Option (Fin 5))
    (si : s ≠ some i) (sj : s ≠ some j) (sk : s ≠ some k)
    (ri : r ≠ some i) (rj : r ≠ some j) (rk : r ≠ some k)
    (he : p (shiftA t A B s + shiftB B s * (t i + t j + t k)) =
          p (shiftA t A B r + shiftB B r * (t i + t j + t k))) : s = r := by
  obtain ⟨u,v,huv,hs,rest⟩ := remaining t hij hik hjk
  have cases3 (w : Option (Fin 5)) (hi : w ≠ some i) (hj : w ≠ some j) (hk : w ≠ some k) :
      w = none ∨ w = some u ∨ w = some v := by
    cases w with
    | none => exact .inl rfl
    | some l =>
      simp only [Option.some.injEq, ne_eq] at hi hj hk
      simpa using rest l hi hj hk
  have eu : shiftA t A B (some u) + shiftB B (some u) * (t i + t j + t k) =
      A u + B u * t v := by simp only [shiftA,shiftB,hs]; ring
  have ev : shiftA t A B (some v) + shiftB B (some v) * (t i + t j + t k) =
      A v + B v * t u := by simp only [shiftA,shiftB,hs]; ring
  have en : shiftA t A B none + shiftB B none * (t i + t j + t k) = 0 := by simp [shiftA,shiftB]
  have a := (sig u v huv).1
  have b := (sig v u huv.symm).1
  have c := (sig u v huv).2
  rcases cases3 s si sj sk with rfl | rfl | rfl <;>
    rcases cases3 r ri rj rk with rfl | rfl | rfl <;>
    first | rfl | (simp only [eu,ev,en,map_zero] at he; first | contradiction | exact (a he.symm).elim | exact (b he.symm).elim | exact (c he.symm).elim)

end
end OAternary

open OAternary in
theorem oa_three_five_ternary_hole_rows (F H : Type)
    [Field F] [Algebra (ZMod 3) F] [Fintype F] [Fintype H]
    (hf : 9 ≤ Fintype.card F) (hh : Fintype.card F = 3 * Fintype.card H) :
    ∃ R : (Option (Fin 5) × H × F × F) → Fin 5 → F ⊕ H,
      separates R ∧ ∀ d i, d.1 ≠ some i → ∃ x, R d i = Sum.inl x := by
  obtain ⟨p,t,A,B,e,ht,he,hp,sig⟩ := signs F H hf hh
  let D := Option (Fin 5) × H × F × F
  let V (d : D) (i : Fin 5) :=
    cubic d.2.2.1 d.2.2.2 (e d.2.1 + shiftA t A B d.1) (shiftB B d.1) (t i)
  let R (d : D) (i : Fin 5) : F ⊕ H :=
    if d.1 = some i then Sum.inr d.2.1 else Sum.inl (V d i)
  refine ⟨R, ?_, fun d i h => ⟨_, if_neg h⟩⟩
  intro i j k hij hik hjk d f hi hj hk
  have ordinary (l : Fin 5) (h : R d l = R f l) (hd : d.1 ≠ some l) :
      f.1 ≠ some l ∧ V d l = V f l := by
    by_cases hfl : f.1 = some l
    · simp [R,hd,hfl] at h
    exact ⟨hfl, by simpa [R,hd,hfl] using h⟩
  have finish (l m : Fin 5) (hlm : l ≠ m) (hs : d.1 = f.1)
      (hh' : d.2.1 = f.2.1) (hl : V d l = V f l) (hm : V d m = V f m) : d = f := by
    simp only [V,cubic,hs,hh',add_left_inj] at hl hm
    have eq : (d.2.2.1,d.2.2.2,(0 : F)) = (f.2.2.1,f.2.2.2,(0 : F)) := by
      apply poly_pair (ht.ne hlm)
      · simpa [poly] using hl
      · simpa [poly] using hm
      · rfl
    exact Prod.ext hs (Prod.ext hh' (Prod.ext (congrArg (fun x : F × F × F => x.1) eq)
      (congrArg (fun x : F × F × F => x.2.1) eq)))
  have visible (o l m : Fin 5) (hol : o ≠ l) (hom : o ≠ m) (hlm : l ≠ m)
      (ho : R d o = R f o) (hl : R d l = R f l) (hm : R d m = R f m)
      (hd : d.1 = some o) : d = f := by
    by_cases hfo : f.1 = some o
    · apply finish l m hlm (hd.trans hfo.symm)
      · simpa [R,hd,hfo] using ho
      · exact (ordinary l hl (by simp [hd,hol])).2
      · exact (ordinary m hm (by simp [hd,hom])).2
    · simp [R,hd,hfo] at ho
  by_cases di : d.1 = some i
  · exact visible i j k hij hik hjk hi hj hk di
  by_cases dj : d.1 = some j
  · exact visible j i k hij.symm hjk hik hj hi hk dj
  by_cases dk : d.1 = some k
  · exact visible k i j hik.symm hjk.symm hij hk hi hj dk
  obtain ⟨fi,ei⟩ := ordinary i hi di
  obtain ⟨fj,ej⟩ := ordinary j hj dj
  obtain ⟨fk,ek⟩ := ordinary k hk dk
  have lead := cubic_lead (ht.ne hij) (ht.ne hik) (ht.ne hjk) ei ej ek
  rw [add_assoc (e d.2.1), add_assoc (e f.2.1)] at lead
  have s : d.1 = f.1 := by
    apply distinguish p t A B sig hij hik hjk d.1 f.1 di dj dk fi fj fk
    simpa only [map_add,hp,zero_add] using congrArg p lead
  rw [s] at lead
  exact finish i j hij s (he (add_right_cancel lead)) ei ej
