import AFTD.Prelude
import AFTD.Kb.Tcs.OaThreeFiveTernaryHoleRows

/-!
# oa_three_five_projection_rows

Topic: combinatorics   Node: 376829bfd3dc

Provenance: helper lemma. Generalization of the OP-4505 ternary starred incomplete design to all odd characteristics. Related to arXiv:2612.40199, Section 2 and Construction 3.3.

Let K be a finite field of odd characteristic, F a finite field that is a K-algebra, and H a finite set with at least two elements and |F| = |K||H|. There exists a family of five-entry rows over the disjoint union of F and H, indexed by a tag, an element of H and two elements of F. Tags are either one of the five positions or a scalar of K other than 1 and −1. Any three different columns determine the row index. Every entry is in F except possibly at a position specified by the tag.
-/

set_option maxHeartbeats 1500000
namespace OAprojection
open OAternary
open scoped Classical
noncomputable section
variable {K F : Type} [Field K] [Field F]
abbrev Spare (K : Type) [Field K] := {x : K // x ≠ 1 ∧ x ≠ -1}
abbrev Tag (K : Type) [Field K] := Fin 5 ⊕ Spare K

def pos : Tag K → Option (Fin 5)
  | .inl i => some i
  | .inr _ => none

def off [Algebra K F] (t A B : Fin 5 → F) : Tag K → F
  | .inl i => A i + B i * ((∑ l, t l) - t i)
  | .inr x => x.val • (1 : F)

theorem spare_card (K : Type) [Field K] [Fintype K] (odd : (2 : K) ≠ 0) :
    Fintype.card (Tag K) = Fintype.card K + 3 := by
  classical
  have hne : (1 : K) ≠ -1 := fun e => odd (by linear_combination e)
  let s : Finset K := {1, -1}
  have hs : s.card = 2 := by simp [s,hne]
  let equiv : Spare K ≃ ↥(sᶜ : Finset K) :=
    Equiv.subtypeEquivRight (fun x => by simp [s])
  have hle := Finset.card_le_univ s
  rw [hs] at hle
  unfold Tag
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_congr equiv,
    Fintype.card_coe, Finset.card_compl, hs]
  omega

theorem signs (K F H : Type) [Field K] [Field F] [Algebra K F]
    [Fintype K] [Fintype F] [Fintype H]
    (odd : (2 : K) ≠ 0) (hh : 2 ≤ Fintype.card H)
    (hf : Fintype.card F = Fintype.card K * Fintype.card H) :
    ∃ (p : F →ₗ[K] K) (t A B : Fin 5 → F) (e : H → F),
      Function.Injective t ∧ Function.Injective e ∧ (∀ h, p (e h) = 0) ∧ p 1 = 1 ∧
      ∀ i j, i ≠ j → (p (A i + B i * t j) = 1 ∨ p (A i + B i * t j) = -1) ∧
        p (A i + B i * t j) ≠ p (A j + B j * t i) := by
  classical
  obtain ⟨p, hp⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : F) ≠ 0)
  let Kern := {x : F // p x = 0}
  let splitMap : F → Kern × K := fun x =>
    (⟨x - p x • (1 : F), by simp [map_smul, hp]⟩, p x)
  have hinj : Function.Injective splitMap := by
    intro x y h
    have he : p x = p y := congrArg Prod.snd h
    have hx : x - p x • (1 : F) = y - p y • (1 : F) :=
      congrArg (fun z : Kern × K => z.1.val) h
    rw [he] at hx
    exact sub_left_injective hx
  have hK := Fintype.card_le_of_injective splitMap hinj
  rw [Fintype.card_prod, hf, mul_comm (Fintype.card Kern)] at hK
  have le := Nat.le_of_mul_le_mul_left hK (Fintype.card_pos (α := K))
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card H ≤ Fintype.card Kern by omega)
  obtain ⟨z, hz⟩ := Fintype.exists_ne_of_one_lt_card
    (show 1 < Fintype.card Kern by omega) (⟨0, map_zero p⟩ : Kern)
  let y : F := z.val
  have hy : y ≠ 0 := fun h => hz (Subtype.ext h)
  have hpy : p y = 0 := z.property
  let w := y⁻¹ - p (y⁻¹) • (1 : F)
  have hpw : p w = 0 := by simp [w, map_smul, hp]
  have hpwy : p (w * y) = 1 := by
    dsimp only [w]
    rw [sub_mul, inv_mul_cancel₀ hy, smul_mul_assoc, one_mul, map_sub,
      map_smul, hpy, smul_zero, sub_zero, hp]
  let u : Fin 5 → K := ![0, 0, -1, 1, 1]
  let v : Fin 5 → K := ![0, 2, 2, -1, 0]
  let a : Fin 5 → K := ![1, -1, -1, -1, -1]
  let b : Fin 5 → K := ![0, 2, 2, 2, 0]
  let c : Fin 5 → K := ![0, 2, 0, 1, 0]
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

  have n : (1 : K) ≠ -1 := fun e => odd (by linear_combination e)
  have hcoord : ∀ i j, u i = u j → v i = v j → i = j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [u,v,n,Ne.symm n,odd,Ne.symm odd]
  have hsign : ∀ i j, i ≠ j → (D i j = 1 ∨ D i j = -1) ∧ D i j ≠ D j i := by
    let t₀ : Fin 5 → Fin 5 → Bool :=
      ![![false,true,true,true,true], ![false,false,true,false,true],
        ![false,false,false,true,true], ![false,true,false,false,true],
        ![false,false,false,false,false]]
    have ht₀ : ∀ i j, i ≠ j → t₀ i j ≠ t₀ j i := by unfold t₀; decide
    have eq (i j) (h : i ≠ j) : D i j = if t₀ i j then 1 else -1 := by
      fin_cases i <;> fin_cases j <;> try contradiction
      all_goals simp [D,a,b,c,u,v,t₀] <;> ring
    intro i j h
    rw [eq i j h, eq j i (Ne.symm h)]
    have hn := ht₀ i j h
    cases ha : t₀ i j <;> cases hb : t₀ j i <;> simp [ha,hb,n,Ne.symm n] at hn ⊢
  refine ⟨p, t, A, B, fun h => (emb h).val, ?_, ?_, fun h => (emb h).property, hp, ?_⟩
  · intro i j h
    apply hcoord i j
    · rw [← hu, ← hu, h]
    · rw [← hv, ← hv, h]
  · exact fun _ _ h => emb.injective (Subtype.ext h)
  · intro i j h
    rw [heval, heval]
    exact hsign i j h

lemma distinguish [Algebra K F] (p : F →ₗ[K] K) (hp1 : p 1 = 1)
    (t A B : Fin 5 → F)
    (sig : ∀ i j, i ≠ j → (p (A i + B i * t j) = 1 ∨ p (A i + B i * t j) = -1) ∧
        p (A i + B i * t j) ≠ p (A j + B j * t i))
    {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (s r : Tag K)
    (si : pos s ≠ some i) (sj : pos s ≠ some j) (sk : pos s ≠ some k)
    (ri : pos r ≠ some i) (rj : pos r ≠ some j) (rk : pos r ≠ some k)
    (he : p (off t A B s + shiftB B (pos s) * (t i + t j + t k)) =
          p (off t A B r + shiftB B (pos r) * (t i + t j + t k))) : s = r := by
  obtain ⟨u,v,huv,hs,rest⟩ := remaining t hij hik hjk
  let d (w : Tag K) := p (off t A B w + shiftB B (pos w) * (t i + t j + t k))
  change d s = d r at he
  have eu : d (.inl u) = p (A u + B u * t v) := by
    unfold d
    congr 1
    simp only [off, pos, shiftB, hs]
    ring
  have ev : d (.inl v) = p (A v + B v * t u) := by
    unfold d
    congr 1
    simp only [off, pos, shiftB, hs]
    ring
  have en (x : Spare K) : d (.inr x) = x.val := by
    simp [d, off, pos, shiftB, map_smul, hp1]
  have avoid (x : Spare K) (a b) (hab : a ≠ b) : p (A a + B a * t b) ≠ x.val := by
    rcases (sig a b hab).1 with h|h
    · exact fun h' => x.property.1 (h'.symm.trans h)
    · exact fun h' => x.property.2 (h'.symm.trans h)
  have cases3 (w : Tag K) (hi : pos w ≠ some i) (hj : pos w ≠ some j)
      (hk : pos w ≠ some k) : w = .inl u ∨ w = .inl v ∨ ∃ x, w = .inr x := by
    cases w with
    | inr x => exact .inr (.inr ⟨x,rfl⟩)
    | inl l =>
      simp only [pos, Option.some.injEq, ne_eq] at hi hj hk
      rcases rest l hi hj hk with h|h
      · exact .inl (congrArg Sum.inl h)
      · exact .inr (.inl (congrArg Sum.inl h))
  have c := (sig u v huv).2
  rcases cases3 s si sj sk with rfl | rfl | ⟨x,rfl⟩ <;>
    rcases cases3 r ri rj rk with rfl | rfl | ⟨y,rfl⟩ <;> try rfl
  · rw [eu,ev] at he
    exact (c he).elim
  · rw [eu,en] at he
    exact (avoid y u v huv he).elim
  · rw [ev,eu] at he
    exact (c he.symm).elim
  · rw [ev,en] at he
    exact (avoid y v u huv.symm he).elim
  · rw [en,eu] at he
    exact (avoid x u v huv he.symm).elim
  · rw [en,ev] at he
    exact (avoid x v u huv.symm he.symm).elim
  · rw [en,en] at he
    exact congrArg Sum.inr (Subtype.ext he)

end
end OAprojection

open OAternary OAprojection in
theorem oa_three_five_projection_rows (K F H : Type)
    [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F] [Fintype H]
    (odd : (2 : K) ≠ 0) (hh : 2 ≤ Fintype.card H)
    (hf : Fintype.card F = Fintype.card K * Fintype.card H) :
    ∃ R : (Tag K × H × F × F) → Fin 5 → F ⊕ H,
      separates R ∧ ∀ d i, pos d.1 ≠ some i → ∃ x, R d i = Sum.inl x := by
  obtain ⟨p,t,A,B,e,ht,he,hp,hp1,sig⟩ := OAprojection.signs K F H odd hh hf
  let D := Tag K × H × F × F
  let V (d : D) (i : Fin 5) :=
    cubic d.2.2.1 d.2.2.2 (e d.2.1 + off t A B d.1) (shiftB B (pos d.1)) (t i)
  let R (d : D) (i : Fin 5) : F ⊕ H :=
    if pos d.1 = some i then Sum.inr d.2.1 else Sum.inl (V d i)
  refine ⟨R, ?_, fun d i h => ⟨_, if_neg h⟩⟩
  intro i j k hij hik hjk d f hi hj hk
  have ordinary (l : Fin 5) (h : R d l = R f l) (hd : pos d.1 ≠ some l) :
      pos f.1 ≠ some l ∧ V d l = V f l := by
    by_cases hfl : pos f.1 = some l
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
      (hd : pos d.1 = some o) : d = f := by
    by_cases hfo : pos f.1 = some o
    · have tag (w : Tag K) (hw : pos w = some o) : w = .inl o := by
        cases w with
        | inl a => exact congrArg Sum.inl (Option.some.inj hw)
        | inr x => contradiction
      apply finish l m hlm ((tag _ hd).trans (tag _ hfo).symm)
      · simpa [R,hd,hfo] using ho
      · exact (ordinary l hl (by simp [hd,hol])).2
      · exact (ordinary m hm (by simp [hd,hom])).2
    · simp [R,hd,hfo] at ho
  by_cases di : pos d.1 = some i
  · exact visible i j k hij hik hjk hi hj hk di
  by_cases dj : pos d.1 = some j
  · exact visible j i k hij.symm hjk hik hj hi hk dj
  by_cases dk : pos d.1 = some k
  · exact visible k i j hik.symm hjk.symm hij hk hi hj dk
  obtain ⟨fi,ei⟩ := ordinary i hi di
  obtain ⟨fj,ej⟩ := ordinary j hj dj
  obtain ⟨fk,ek⟩ := ordinary k hk dk
  have lead := cubic_lead (ht.ne hij) (ht.ne hik) (ht.ne hjk) ei ej ek
  rw [add_assoc (e d.2.1), add_assoc (e f.2.1)] at lead
  have s : d.1 = f.1 := by
    apply OAprojection.distinguish p hp1 t A B sig hij hik hjk d.1 f.1 di dj dk fi fj fk
    simpa only [map_add,hp,zero_add] using congrArg p lead
  rw [s] at lead
  exact finish i j hij s (he (add_right_cancel lead)) ei ej
