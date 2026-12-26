import AFTD.Prelude
import AFTD.Kb.Tcs.HasIndexOneOa
import AFTD.Kb.Tcs.OaThreeFiveTernaryHoleRows

/-!
# oa_three_five_ternary_inflation

Topic: combinatorics   Node: a0803c3f9456

Provenance: helper lemma. Helper for OP-4505. Single-hole version of the inflation in arXiv:2612.40199, Section 3, with the ternary incomplete design and the product over a field of order four.

For finite fields G, F and H, where G and H have size at least five, F is over the field of three elements and |F| = 3|H|, there exists an index-one orthogonal array of strength three, degree five and order |G||F| + |H|.
-/

set_option maxHeartbeats 800000

namespace OAternary
noncomputable section

theorem full (F H : Type) [Field H] [Fintype F] [Fintype H]
    (hf : Fintype.card F = 3 * Fintype.card H) (hh : 5 ≤ Fintype.card H) :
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
  obtain ⟨v⟩ : Nonempty (Fin 5 ↪ H) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hh)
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
  let R (d : D) (i : Fin 5) := pair (ev d.1.val (u i)) (poly d.2 (v i))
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
      (poly_inj (v.injective.ne hij) (v.injective.ne hik) (v.injective.ne hjk)
        (inj hi).2 (inj hj).2 (inj hk).2)
  · intro i j k hij hik hjk d
    have vanish (l : Fin 5) (h : ¬ ∃ x, R d l = Sum.inl x) :
        ev d.1.val (u l) = ev 0 (u l) := by
      have hz : ev 0 (u l) = 0 := by cases u l <;> simp [ev, poly]
      rw [hz]
      by_contra hn
      exact h ⟨enc (⟨_, hn⟩, poly d.2 (v l)), dif_neg hn⟩
    by_contra he
    obtain ⟨hi, hj, hk⟩ := (show (¬ ∃ x, R d i = Sum.inl x) ∧
        (¬ ∃ x, R d j = Sum.inl x) ∧ (¬ ∃ x, R d k = Sum.inl x) from
      by simpa only [not_or] using he)
    exact d.1.property (uniq d.1.val 0 (u i) (u j) (u k)
      (u.injective.ne hij) (u.injective.ne hik) (u.injective.ne hjk)
      (vanish i hi) (vanish j hj) (vanish k hk))

end
end OAternary

namespace OAternary
noncomputable section

variable {G F H A D Y : Type}

def label (g : G) : F ⊕ H → (G × F) ⊕ H
  | .inl x => .inl (g,x)
  | .inr y => .inr y

def attach (u : A → Fin 5 → G) (r : D → Fin 5 → F ⊕ H) (z : A × D) (i : Fin 5) :=
  label (u z.1 i) (r z.2 i)

def tag_match (s : Fin 5 → F ⊕ H) (a b : Fin 5 → G) (i : Fin 5) : Prop :=
  (∃ x, s i = Sum.inl x) → a i = b i

lemma project {s r : Fin 5 → F ⊕ H} {a b : Fin 5 → G} {i : Fin 5}
    (he : label (a i) (s i) = label (b i) (r i)) : s i = r i ∧ tag_match s a b i := by
  unfold tag_match
  cases h : s i <;> cases h' : r i <;> simp [h,h',label] at he ⊢
  · exact ⟨he.2, he.1⟩
  · exact he

def permits (s : Fin 5 → F ⊕ H) (a b : Fin 5 → G) (i j k : Fin 5) : Prop :=
  tag_match s a b i ∧ tag_match s a b j ∧ tag_match s a b k

lemma attach_sep (u : A → Fin 5 → G) (r : D → Fin 5 → F ⊕ H)
    (hr : separates r)
    (recover : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ a b d,
      permits (r d) (u a) (u b) i j k → a = b) :
    separates (attach u r) := by
  intro i j k hij hik hjk d e hi hj hk
  obtain ⟨hi',mi⟩ := project (s := r d.2) (r := r e.2) (a := u d.1) (b := u e.1) (i := i) hi
  obtain ⟨hj',mj⟩ := project (s := r d.2) (r := r e.2) (a := u d.1) (b := u e.1) (i := j) hj
  obtain ⟨hk',mk⟩ := project (s := r d.2) (r := r e.2) (a := u d.1) (b := u e.1) (i := k) hk
  exact Prod.ext (recover i j k hij hik hjk d.1 e.1 d.2 ⟨mi,mj,mk⟩)
    (hr i j k hij hik hjk _ _ hi' hj' hk')

lemma union_sep {X : Type} {r : A → Fin 5 → X} {s : Y → Fin 5 → X}
    (hr : separates r) (hs : separates s)
    (cross : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ d e,
        r d i = s e i → r d j = s e j → r d k = s e k → False) :
    separates (Sum.elim r s) := by
  rintro i j k hij hik hjk (d|d) (e|e) hi hj hk
  · exact congrArg Sum.inl (hr i j k hij hik hjk d e hi hj hk)
  · exact (cross i j k hij hik hjk d e hi hj hk).elim
  · exact (cross i j k hij hik hjk e d hi.symm hj.symm hk.symm).elim
  · exact congrArg Sum.inr (hs i j k hij hik hjk d e hi hj hk)

lemma project_tag {s : F ⊕ H} {a b : G} {x : F}
    (he : label a (Sum.inl x) = label b s) : a = b := by
  cases s with
  | inl y => exact congrArg Prod.fst (Sum.inl.inj he)
  | inr y => contradiction

lemma attach_cross {B E : Type} (u : A → Fin 5 → G) (r : D → Fin 5 → F ⊕ H)
    (v : B → Fin 5 → G) (s : E → Fin 5 → F ⊕ H)
    {i j k : Fin 5} (d : A × D) (e : B × E)
    (hi : attach u r d i = attach v s e i)
    (hj : attach u r d j = attach v s e j)
    (hk : attach u r d k = attach v s e k) :
    permits (r d.2) (u d.1) (v e.1) i j k := by
  have get (l : Fin 5) (h : attach u r d l = attach v s e l) :
      tag_match (r d.2) (u d.1) (v e.1) l := by
    rintro ⟨x,hx⟩
    unfold attach at h
    rw [hx] at h
    exact project_tag h
  exact ⟨get i hi,get j hj,get k hk⟩

lemma no_holes {r : Fin 5 → F ⊕ H} {i : Fin 5} {a : G} {y : H}
    (he : label a (r i) = Sum.inr y) : ¬ ∃ x, r i = Sum.inl x := by
  rintro ⟨x,hx⟩
  rw [hx] at he
  contradiction

lemma align {s : Option (Fin 5)} {r : Fin 5 → F ⊕ H}
    (ordinary : ∀ i, s ≠ some i → ∃ x, r i = Sum.inl x)
    [Field G] (u : Fin 5 ↪ G)
    {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {d e : G × G × G} (hc : d.2.2 = e.2.2)
    (h : permits r (fun l => poly d (u l)) (fun l => poly e (u l)) i j k) :
    d = e := by
  obtain ⟨hi,hj,hk⟩ := h
  by_cases hs : s = some i
  · exact poly_pair (u.injective.ne hjk) (hj (ordinary j (by simp [hs,hij])))
      (hk (ordinary k (by simp [hs,hik]))) hc
  by_cases ht : s = some j
  · exact poly_pair (u.injective.ne hik) (hi (ordinary i hs)) (hk (ordinary k (by simp [ht,hjk]))) hc
  exact poly_pair (u.injective.ne hij) (hi (ordinary i hs)) (hj (ordinary j ht)) hc

end
end OAternary

open OAternary in
theorem oa_three_five_ternary_inflation (G F H : Type)
    [Field G] [Field F] [Algebra (ZMod 3) F] [Field H]
    [Fintype G] [Fintype F] [Fintype H]
    (hg : 5 ≤ Fintype.card G) (hh : 5 ≤ Fintype.card H)
    (hf : Fintype.card F = 3 * Fintype.card H) :
    has_index_one_oa 3 5 (Fintype.card G * Fintype.card F + Fintype.card H) := by
  classical
  obtain ⟨u⟩ : Nonempty (Fin 5 ↪ G) := Function.Embedding.nonempty_of_card_le (by simpa)
  obtain ⟨v⟩ : Nonempty (Fin 5 ↪ F) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin]; omega)
  obtain ⟨w⟩ : Nonempty (Fin 5 ↪ H) := Function.Embedding.nonempty_of_card_le (by simpa)
  obtain ⟨S,hS,ord⟩ := oa_three_five_ternary_hole_rows F H (by omega) hf
  obtain ⟨D,inst,T,ct,ht,cover⟩ := full F H hf hh
  let P := G × G × {x : G // ¬x = 0}
  let L := G × {x : G // ¬x = 0}
  let q (a : P) := (a.1, a.2.1, a.2.2.val)
  let l (a : L) := (a.1, a.2.val, (0 : G))
  let c (a : G) := (a, (0 : G), (0 : G))
  let Q (a : P) (i : Fin 5) := poly (q a) (u i)
  let M (a : L) (i : Fin 5) := poly (l a) (u i)
  let C (a : G) (i : Fin 5) := poly (c a) (u i)
  let R (d : F × F × F) (i : Fin 5) : F ⊕ H := Sum.inl (poly d (v i))
  let U (d : H × H × H) (i : Fin 5) : (G × F) ⊕ H := Sum.inr (poly d (w i))
  have quad {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (d : F × F × F) (a b : G × G × G)
      (h : permits (R d) (fun i => poly a (u i)) (fun i => poly b (u i)) i j k) :
      a = b :=
    poly_inj (u.injective.ne hij) (u.injective.ne hik) (u.injective.ne hjk)
      (h.1 ⟨_,rfl⟩) (h.2.1 ⟨_,rfl⟩) (h.2.2 ⟨_,rfl⟩)
  have first : separates (attach Q R) := by
    apply attach_sep
    · intro i j k hij hik hjk d e hi hj hk
      exact poly_inj (v.injective.ne hij) (v.injective.ne hik) (v.injective.ne hjk)
        (Sum.inl.inj hi) (Sum.inl.inj hj) (Sum.inl.inj hk)
    intro i j k hij hik hjk a b d h
    have heq := quad hij hik hjk d (q a) (q b) h
    exact Prod.ext (congrArg (fun x : G × G × G => x.1) heq) (Prod.ext (congrArg (fun x : G × G × G => x.2.1) heq)
      (Subtype.ext (congrArg (fun x : G × G × G => x.2.2) heq)))
  have second : separates (attach M S) := by
    apply attach_sep M S hS
    intro i j k hij hik hjk a b d h
    have heq := align (ord d) u hij hik hjk (d := l a) (e := l b) rfl h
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
    exact poly_inj (w.injective.ne hij) (w.injective.ne hik) (w.injective.ne hjk)
      (Sum.inr.inj hi) (Sum.inr.inj hj) (Sum.inr.inj hk)
  have last : separates (Sum.elim (attach C T) U) := by
    apply union_sep third fourth
    intro i j k hij hik hjk d e hi hj hk
    rcases cover i j k hij hik hjk d.2 with h | h | h
    · exact no_holes (r := T d.2) (i := i) (a := C d.1 i) (y := poly e (w i)) hi h
    · exact no_holes (r := T d.2) (i := j) (a := C d.1 j) (y := poly e (w j)) hj h
    · exact no_holes (r := T d.2) (i := k) (a := C d.1 k) (y := poly e (w k)) hk h
  have tailSep : separates (Sum.elim (attach M S) (Sum.elim (attach C T) U)) := by
    apply union_sep second last
    rintro i j k hij hik hjk d (e|e) hi hj hk
    · have heq := align (ord d.2) u hij hik hjk (d := l d.1) (e := c e.1) rfl
        (attach_cross M S C T d e hi hj hk)
      exact d.1.2.property (congrArg (fun x : G × G × G => x.2.1) heq)
    · have hn (o : Fin 5) (ho : attach M S d o = U e o) : d.2.1 = some o := by
        by_contra h
        exact no_holes (r := S d.2) (i := o) (a := M d.1 o) (y := poly e (w o)) ho (ord d.2 o h)
      exact hij (Option.some.inj ((hn i hi).symm.trans (hn j hj)))
  have total : separates (Sum.elim (attach Q R)
      (Sum.elim (attach M S) (Sum.elim (attach C T) U))) := by
    apply union_sep first tailSep
    rintro i j k hij hik hjk d (e|e|e) hi hj hk
    · have heq := quad hij hik hjk d.2 (q d.1) (l e.1) (attach_cross Q R M S d e hi hj hk)
      exact d.1.2.2.property (congrArg (fun x : G × G × G => x.2.2) heq)
    · have heq := quad hij hik hjk d.2 (q d.1) (c e.1) (attach_cross Q R C T d e hi hj hk)
      exact d.1.2.2.property (congrArg (fun x : G × G × G => x.2.2) heq)
    · exact no_holes (r := R d.2) (i := i) (a := Q d.1 i) (y := poly e (w i)) hi ⟨_,rfl⟩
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
