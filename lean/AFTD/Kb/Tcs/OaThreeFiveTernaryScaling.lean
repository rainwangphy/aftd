import AFTD.Prelude
import AFTD.Kb.Tcs.HasIndexOneOa
import AFTD.Kb.Tcs.HasIndexOneOaThreeFiveFourDvd
import AFTD.Kb.Tcs.OaThreeFiveTernaryInflation
import AFTD.Kb.Tcs.OaThreeFiveTernaryHoleRows
import AFTD.Kb.Tcs.ZmodDiffIsUnitOfCoprimeSix

/-!
# oa_three_five_ternary_scaling

Topic: combinatorics   Node: 5518fe1f54a6

Provenance: helper lemma. OP-4505. Extends the order-198 construction https://rainwangphy.github.io/aftd-platform/blog/2026-12-26-op-4505/ using the starred design from oa_three_five_ternary_hole_rows. Compare arXiv:2612.40199, Section 1, Lemma 3.2 and Construction 3.3, and J. Combin. Theory Ser. A 204 (2024), Theorems 1.5 and 1.6, https://doi.org/10.1016/j.jcta.2024.105864. Experiments 91298 and 91357.

For natural numbers k and g with g at least five and coprime to six, the existence of index-one orthogonal arrays of strength three and degree five at both orders k and 3k implies existence at order 3k times (3g+1).
-/

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
namespace OAweave
open OAternary
noncomputable section
open scoped Classical

-- Turn any array into rows indexed by three letters.
theorem rows (X : Type) [Fintype X] (base : has_index_one_oa 3 5 (Fintype.card X)) :
    ∃ r : X × X × X → Fin 5 → X, separates r := by
  classical
  obtain ⟨_,_,A,hA⟩ := base
  let D := ↥A
  let R (d : D) (i : Fin 5) := d.val i
  have sep : separates R := by
    intro i j k hij hik hjk d e hi hj hk
    let u : Fin 3 → Fin 5 := ![i,j,k]
    have hu : Function.Injective u := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [u,hij,hik,hjk,Ne.symm hij,Ne.symm hik,Ne.symm hjk]
    apply Subtype.ext
    apply (hA u hu (fun x => R d (u x))).unique ⟨d.property,fun _ => rfl⟩
    refine ⟨e.property,?_⟩
    intro x
    fin_cases x
    · exact hi.symm
    · exact hj.symm
    · exact hk.symm
  let u : Fin 3 → Fin 5 := ![0,1,2]
  let π (d : D) (i : Fin 3) := R d (u i)
  have hπ : Function.Bijective π := by
    constructor
    · intro d e he
      exact sep 0 1 2 (by decide) (by decide) (by decide) d e
        (congrFun he 0) (congrFun he 1) (congrFun he 2)
    · intro y
      have hu : Function.Injective u := by
        intro a b
        fin_cases a <;> fin_cases b <;> simp [u]
      obtain ⟨d,hd,hy⟩ := (hA u hu y).exists
      exact ⟨⟨d,hd⟩,funext hy⟩

  let e := Equiv.ofBijective π hπ
  let t := Fintype.equivFin X
  let l : X × X × X ≃ (Fin 3 → Fin (Fintype.card X)) :=
    Fintype.equivOfCardEq (by simp; ring)
  refine ⟨fun d i => t.symm (R (e.symm (l d)) i), ?_⟩
  intro i j k hij hik hjk d f hi hj hk
  exact l.injective (e.symm.injective (sep i j k hij hik hjk _ _
    (t.symm.injective hi) (t.symm.injective hj) (t.symm.injective hk)))

theorem full (F H : Type) [Fintype F] [Fintype H]
    (hf : Fintype.card F = 3 * Fintype.card H) (W : H × H × H → Fin 5 → H) (sep : separates W) :
    ∃ (D : Type) (inst : Fintype D), letI := inst;
      ∃ R : D → Fin 5 → F ⊕ H,
        Fintype.card D = (Fintype.card F + Fintype.card H)^3 - (Fintype.card H)^3 ∧
        (∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → ∀ d e : D,
          R d i = R e i → R d j = R e j → R d k = R e k → d = e) ∧
        (∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → ∀ d : D,
          (∃ x, R d i = Sum.inl x) ∨ (∃ x, R d j = Sum.inl x) ∨
          (∃ x, R d k = Sum.inl x)) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := GaloisField 2 2
  let : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 2 (by decide)
  let u : Fin 5 ≃ Option K := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_option, hK])
  let ev (d : K × K × K) (x : Option K) : K := x.elim d.2.2 (poly d)
  have uniq (d e : K × K × K) (x y z : Option K)
      (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (hx : ev d x = ev e x) (hy : ev d y = ev e y) (hz : ev d z = ev e z) :
      d = e := by
    have ne {a b : K} (hne : some a ≠ some b) : a ≠ b :=
      fun h => hne (congrArg some h)
    cases x <;> cases y <;> cases z <;> try contradiction
    · exact poly_pair (ne hyz) hy hz hx
    · exact poly_pair (ne hxz) hx hz hy
    · exact poly_pair (ne hxy) hx hy hz
    · exact poly_inj (ne hxy) (ne hxz) (ne hyz) hx hy hz
  let enc : ({a : K // ¬a = 0} × H) ≃ F := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_subtype_compl (fun a : K => a = 0),
      Fintype.card_subtype_eq, hK, hf])
  let pair (a : K) (b : H) : F ⊕ H :=
    if h : a = 0 then Sum.inr b else Sum.inl (enc (⟨a,h⟩, b))
  have inj {a c : K} {b d : H} (he : pair a b = pair c d) : a = c ∧ b = d := by
    by_cases ha : a = 0
    · by_cases hc : c = 0
      · exact ⟨ha.trans hc.symm, by simpa [pair, ha, hc] using he⟩
      · simp [pair, ha, hc] at he
    · by_cases hc : c = 0
      · simp [pair, ha, hc] at he
      · simp only [pair, dif_neg ha, dif_neg hc, Sum.inl.injEq] at he
        have eq := enc.injective he
        exact ⟨congrArg Subtype.val (congrArg Prod.fst eq), congrArg Prod.snd eq⟩
  let D := {d : K × K × K // ¬d = 0} × (H × H × H)
  let R (d : D) (i : Fin 5) := pair (ev d.1.val (u i)) (W d.2 i)
  refine ⟨D, inferInstance, R, ?_, ?_, ?_⟩
  · unfold D
    rw [Fintype.card_prod, Fintype.card_subtype_compl (fun d : K × K × K => d = 0),
      Fintype.card_subtype_eq]
    simp only [Fintype.card_prod, hK, hf]
    apply Nat.eq_sub_of_add_eq
    ring
  · intro i j k hij hik hjk d e hi hj hk
    exact Prod.ext (Subtype.ext (uniq d.1.val e.1.val (u i) (u j) (u k)
      (u.injective.ne hij) (u.injective.ne hik) (u.injective.ne hjk)
      (inj hi).1 (inj hj).1 (inj hk).1))
      (sep i j k hij hik hjk _ _
        (inj hi).2 (inj hj).2 (inj hk).2)
  · intro i j k hij hik hjk d
    have vanish (l : Fin 5) (h : ¬ ∃ x, R d l = Sum.inl x) :
        ev d.1.val (u l) = ev 0 (u l) := by
      have hz : ev 0 (u l) = 0 := by cases u l <;> simp [ev, poly]
      rw [hz]
      by_contra hn
      exact h ⟨enc (⟨_, hn⟩, W d.2 l), dif_neg hn⟩
    by_contra he
    obtain ⟨hi, hj, hk⟩ := (show (¬ ∃ x, R d i = Sum.inl x) ∧
        (¬ ∃ x, R d j = Sum.inl x) ∧ (¬ ∃ x, R d k = Sum.inl x) from
      by simpa only [not_or] using he)
    exact d.1.property (uniq d.1.val 0 (u i) (u j) (u k)
      (u.injective.ne hij) (u.injective.ne hik) (u.injective.ne hjk)
      (vanish i hi) (vanish j hj) (vanish k hk))

variable {E : Type} [CommRing E]

def poly (d : E × E × E) (t : E) : E := d.1 + t*d.2.1 + t^2*d.2.2

lemma slope {x y : E} (hxy : IsUnit (x - y)) {d e : E × E × E}
    (hx : poly d x = poly e x) (hy : poly d y = poly e y) :
    d.2.1 + (x+y)*d.2.2 = e.2.1 + (x+y)*e.2.2 := by
  apply hxy.mul_right_inj.mp
  unfold poly at hx hy
  linear_combination hx - hy

lemma poly_pair {x y : E} (hxy : IsUnit (x - y)) {d e : E × E × E}
    (hx : poly d x = poly e x) (hy : poly d y = poly e y)
    (hc : d.2.2 = e.2.2) : d = e := by
  have hb := slope hxy hx hy
  rw [hc] at hb
  have h := add_right_cancel hb
  unfold poly at hx
  rw [h, hc] at hx
  exact Prod.ext (add_right_cancel (add_right_cancel hx)) (Prod.ext h hc)

lemma poly_inj {x y z : E} (hxy : IsUnit (x - y)) (hxz : IsUnit (x - z)) (hyz : IsUnit (y - z))
    {d e : E × E × E} (hx : poly d x = poly e x) (hy : poly d y = poly e y)
    (hz : poly d z = poly e z) : d = e := by
  apply poly_pair hxy hx hy
  apply hyz.mul_right_inj.mp
  linear_combination slope hxy hx hy - slope hxz hx hz

lemma realign {F H G : Type} {s : Option (Fin 5)} {r : Fin 5 → F ⊕ H}
    (ordinary : ∀ i, s ≠ some i → ∃ x, r i = Sum.inl x)
    [CommRing G] (u : Fin 5 → G) (un : ∀ i j, i ≠ j → IsUnit (u i - u j))
    {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {d e : G × G × G} (hc : d.2.2 = e.2.2)
    (h : permits r (fun l => poly d (u l)) (fun l => poly e (u l)) i j k) :
    d = e := by
  obtain ⟨hi,hj,hk⟩ := h
  by_cases hs : s = some i
  · exact poly_pair (un _ _ hjk) (hj (ordinary j (by simp [hs,hij])))
      (hk (ordinary k (by simp [hs,hik]))) hc
  by_cases ht : s = some j
  · exact poly_pair (un _ _ hik) (hi (ordinary i hs)) (hk (ordinary k (by simp [ht,hjk]))) hc
  exact poly_pair (un _ _ hij) (hi (ordinary i hs)) (hj (ordinary j ht)) hc


theorem compose (G F H : Type) [CommRing G]
    [Fintype G] [Fintype F] [Fintype H]
    (hg : 5 ≤ Fintype.card G) (hh : 2 ≤ Fintype.card H)
    (hf : Fintype.card F = 3 * Fintype.card H)
    (u : Fin 5 → G) (un : ∀ i j, i ≠ j → IsUnit (u i - u j))
    (hR : has_index_one_oa 3 5 (Fintype.card F))
    (hW : has_index_one_oa 3 5 (Fintype.card H))
    (S : (Option (Fin 5) × H × F × F) → Fin 5 → F ⊕ H)
    (hS : separates S)
    (ord : ∀ d i, d.1 ≠ some i → ∃ x, S d i = Sum.inl x) :
    has_index_one_oa 3 5 (Fintype.card G * Fintype.card F + Fintype.card H) := by
  classical
  obtain ⟨V,hV⟩ := rows F hR
  obtain ⟨W,hW⟩ := rows H hW
  obtain ⟨D,inst,T,ct,ht,cover⟩ := full F H hf W hW
  let P := G × G × {x : G // ¬x = 0}
  let L := G × {x : G // ¬x = 0}
  let q (a : P) := (a.1, a.2.1, a.2.2.val)
  let l (a : L) := (a.1, a.2.val, (0 : G))
  let c (a : G) := (a, (0 : G), (0 : G))
  let Q (a : P) (i : Fin 5) := poly (q a) (u i)
  let M (a : L) (i : Fin 5) := poly (l a) (u i)
  let C (a : G) (i : Fin 5) := poly (c a) (u i)
  let R (d : F × F × F) (i : Fin 5) : F ⊕ H := Sum.inl (V d i)
  let U (d : H × H × H) (i : Fin 5) : (G × F) ⊕ H := Sum.inr (W d i)
  have quad {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (d : F × F × F) (a b : G × G × G)
      (h : permits (R d) (fun i => poly a (u i)) (fun i => poly b (u i)) i j k) :
      a = b :=
    poly_inj (un _ _ hij) (un _ _ hik) (un _ _ hjk)
      (h.1 ⟨_,rfl⟩) (h.2.1 ⟨_,rfl⟩) (h.2.2 ⟨_,rfl⟩)
  have first : separates (attach Q R) := by
    apply attach_sep
    · intro i j k hij hik hjk d e hi hj hk
      exact hV i j k hij hik hjk _ _
        (Sum.inl.inj hi) (Sum.inl.inj hj) (Sum.inl.inj hk)
    intro i j k hij hik hjk a b d h
    have heq := quad hij hik hjk d (q a) (q b) h
    exact Prod.ext (congrArg (fun x : G × G × G => x.1) heq) (Prod.ext (congrArg (fun x : G × G × G => x.2.1) heq)
      (Subtype.ext (congrArg (fun x : G × G × G => x.2.2) heq)))
  have second : separates (attach M S) := by
    apply attach_sep M S hS
    intro i j k hij hik hjk a b d h
    have heq := realign (ord d) u un hij hik hjk (d := l a) (e := l b) rfl h
    exact Prod.ext (congrArg (fun x : G × G × G => x.1) heq) (Subtype.ext (congrArg (fun x : G × G × G => x.2.1) heq))
  have third : separates (attach C T) := by
    apply attach_sep C T ht
    intro i j k hij hik hjk a b d h
    rcases cover i j k hij hik hjk d with hi | hj | hk
    · simpa [C,c,poly] using h.1 hi
    · simpa [C,c,poly] using h.2.1 hj
    · simpa [C,c,poly] using h.2.2 hk
  have fourth : separates U := by
    intro i j k hij hik hjk d e hi hj hk
    exact hW i j k hij hik hjk _ _
      (Sum.inr.inj hi) (Sum.inr.inj hj) (Sum.inr.inj hk)
  have last : separates (Sum.elim (attach C T) U) := by
    apply union_sep third fourth
    intro i j k hij hik hjk d e hi hj hk
    rcases cover i j k hij hik hjk d.2 with h | h | h
    · exact no_holes (r := T d.2) (i := i) (a := C d.1 i) (y := W e i) hi h
    · exact no_holes (r := T d.2) (i := j) (a := C d.1 j) (y := W e j) hj h
    · exact no_holes (r := T d.2) (i := k) (a := C d.1 k) (y := W e k) hk h
  have tailSep : separates (Sum.elim (attach M S) (Sum.elim (attach C T) U)) := by
    apply union_sep second last
    rintro i j k hij hik hjk d (e|e) hi hj hk
    · have heq := realign (ord d.2) u un hij hik hjk (d := l d.1) (e := c e.1) rfl
        (attach_cross M S C T d e hi hj hk)
      exact d.1.2.property (congrArg (fun x : G × G × G => x.2.1) heq)
    · have hn (o : Fin 5) (ho : attach M S d o = U e o) : d.2.1 = some o := by
        by_contra h
        exact no_holes (r := S d.2) (i := o) (a := M d.1 o) (y := W e o) ho (ord d.2 o h)
      exact hij (Option.some.inj ((hn i hi).symm.trans (hn j hj)))
  have total : separates (Sum.elim (attach Q R)
      (Sum.elim (attach M S) (Sum.elim (attach C T) U))) := by
    apply union_sep first tailSep
    rintro i j k hij hik hjk d (e|e|e) hi hj hk
    · have heq := quad hij hik hjk d.2 (q d.1) (l e.1) (attach_cross Q R M S d e hi hj hk)
      exact d.1.2.2.property (congrArg (fun x : G × G × G => x.2.2) heq)
    · have heq := quad hij hik hjk d.2 (q d.1) (c e.1) (attach_cross Q R C T d e hi hj hk)
      exact d.1.2.2.property (congrArg (fun x : G × G × G => x.2.2) heq)
    · exact no_holes (r := R d.2) (i := i) (a := Q d.1 i) (y := W e i) hi ⟨_,rfl⟩
  apply to_array _ total (by omega) (by simp)
  simp only [P,L,Fintype.card_sum,Fintype.card_prod,Fintype.card_subtype_compl,
    Fintype.card_subtype_eq,Fintype.card_option,Fintype.card_fin]
  have he : Fintype.card D + Fintype.card H ^ 3 =
      (Fintype.card F + Fintype.card H)^3 := by
    rw [ct, Nat.sub_add_cancel (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)]
  have ha : Fintype.card G - 1 + 1 = Fintype.card G := Nat.sub_add_cancel (by omega)
  zify at hf he ha ⊢
  linear_combination (Fintype.card G : ℤ) * he +
    ((Fintype.card G : ℤ)^2 * (Fintype.card F : ℤ)^3 +
      (Fintype.card G : ℤ) * 6 * (Fintype.card H : ℤ) * (Fintype.card F : ℤ)^2) * ha -
    (Fintype.card G : ℤ) * ((Fintype.card G : ℤ) - 1) * (Fintype.card F : ℤ)^2 * hf

-- The independent array on X is adjoined in every column. Its entries
-- stay attached to hole letters as well as to the ordinary letters.
theorem star (F H X : Type)
    (R : (Option (Fin 5) × H × F × F) → Fin 5 → F ⊕ H)
    (hR : separates R) (ord : ∀ d i, d.1 ≠ some i → ∃ x, R d i = Sum.inl x)
    (W : X × X × X → Fin 5 → X) (hW : separates W) :
    ∃ S : (Option (Fin 5) × (H × X) × (F × X) × (F × X)) → Fin 5 → (F × X) ⊕ (H × X),
      separates S ∧ ∀ d i, d.1 ≠ some i → ∃ x, S d i = Sum.inl x := by
  let D := Option (Fin 5) × (H × X) × (F × X) × (F × X)
  let a (d : D) := (d.1, d.2.1.1, d.2.2.1.1, d.2.2.2.1)
  let b (d : D) := (d.2.1.2, d.2.2.1.2, d.2.2.2.2)
  let t (y : F ⊕ H) (x : X) : (F × X) ⊕ (H × X) :=
    y.map (fun z => (z,x)) (fun z => (z,x))
  have inj {y z : F ⊕ H} {m n : X} (e : t y m = t z n) : y = z ∧ m = n := by
    cases y <;> cases z <;> simp [t] at e ⊢ <;> exact e
  refine ⟨fun d i => t (R (a d) i) (W (b d) i), ?_, ?_⟩
  · intro i j k hij hik hjk d e hi hj hk
    have ha := hR i j k hij hik hjk (a d) (a e) (inj hi).1 (inj hj).1 (inj hk).1
    have hb := hW i j k hij hik hjk (b d) (b e) (inj hi).2 (inj hj).2 (inj hk).2
    simp only [a,b,Prod.mk.injEq] at ha hb
    exact Prod.ext ha.1 (Prod.ext (Prod.ext ha.2.1 hb.1)
      (Prod.ext (Prod.ext ha.2.2.1 hb.2.1) (Prod.ext ha.2.2.2 hb.2.2)))
  · intro d i hi
    obtain ⟨x,hx⟩ := ord (a d) i hi
    exact ⟨(x,W (b d) i),by dsimp only; rw [hx]; rfl⟩

theorem ordinary (F X : Type) [Fintype F] [Fintype X]
    (hF : has_index_one_oa 3 5 (Fintype.card F))
    (hX : 0 < Fintype.card X)
    (W : X × X × X → Fin 5 → X) (hW : separates W) :
    has_index_one_oa 3 5 (Fintype.card (F × X)) := by
  obtain ⟨V,hV⟩ := rows F hF
  have le := hF.1
  apply to_array (fun (d : (F × F × F) × (X × X × X)) i => (V d.1 i,W d.2 i))
  · intro i j k hij hik hjk d e hi hj hk
    exact Prod.ext (hV i j k hij hik hjk _ _
      (congrArg Prod.fst hi) (congrArg Prod.fst hj) (congrArg Prod.fst hk))
      (hW i j k hij hik hjk _ _ (congrArg Prod.snd hi) (congrArg Prod.snd hj) (congrArg Prod.snd hk))
  · rw [Fintype.card_prod]
    exact le.trans (Nat.le_mul_of_pos_right _ hX)
  · rfl
  · simp only [Fintype.card_prod]
    ring

theorem scale {k : ℕ} (G : Type) [CommRing G] [Fintype G] (hg : 5 ≤ Fintype.card G)
    (u : Fin 5 → G) (hu : ∀ i j, i ≠ j → IsUnit (u i - u j))
    (small : has_index_one_oa 3 5 k)
    (large : has_index_one_oa 3 5 (3*k)) :
    has_index_one_oa 3 5 (3*k*(3*Fintype.card G+1)) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let F := GaloisField 3 2
  let H := Fin 3
  let X := Fin k
  let _ : Fintype F := Fintype.ofFinite F
  have cf : Fintype.card F = 9 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 2 (by decide)
  have ch : Fintype.card H = 3 := Fintype.card_fin _
  have cx : Fintype.card X = k := Fintype.card_fin _
  have chx : Fintype.card (H × X) = 3*k := by rw [Fintype.card_prod,ch,cx]
  obtain ⟨W,hW⟩ := rows X (by rwa [cx])
  obtain ⟨R,hR,oR⟩ := oa_three_five_ternary_hole_rows F H (by omega) (by omega)
  obtain ⟨S,hS,oS⟩ := star F H X R hR oR W hW
  have hF : has_index_one_oa 3 5 (Fintype.card F) := by
    rw [cf]
    exact OAadditive.array (by decide) (OAadditive.primePower 3 2 (by decide) (by decide))
  have hFX := ordinary F X hF (by rw [cx]; exact lt_of_lt_of_le (by decide : 0 < 2) small.1) W hW
  have h := compose G (F × X) (H × X) hg (by rw [chx]; exact large.1)
    (by rw [chx,Fintype.card_prod,cf,cx]; ring) u hu hFX (by rwa [chx]) S hS oS
  rw [chx,Fintype.card_prod,cf,cx] at h
  convert h using 1
  ring

end
end OAweave

theorem oa_three_five_ternary_scaling {k g : ℕ} (hg : 5 ≤ g) (cop : g.Coprime 6)
    (small : has_index_one_oa 3 5 k) (large : has_index_one_oa 3 5 (3*k)) :
    has_index_one_oa 3 5 (3*k*(3*g+1)) := by
  let _ : NeZero g := ⟨by omega⟩
  have h := OAweave.scale (ZMod g) (by rwa [ZMod.card])
    (fun i => i.val) (zmod_diff_isUnit_of_coprime_six g hg cop) small large
  rwa [ZMod.card] at h
