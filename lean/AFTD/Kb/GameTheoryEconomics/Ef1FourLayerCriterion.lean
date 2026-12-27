import AFTD.Prelude

/-!
# ef1_four_layer_criterion

Topic: fair_division   Node: 05390dcbb4f1

Provenance: helper lemma. For ef1_four_equal_layer_secretive. OP-4560, Section 6 of https://hexagonmath.org/2612.03439v2. For the secretive guarantee with monotone goods see https://cdn.aaai.org/ojs/3995/3995-13-7054-1-10-20190704.pdf, pp. 6–7. The balanced construction uses the two-color matching bound discussed at https://web.math.princeton.edu/~nalon/PDFS/Publications/The%20chromatic%20number%20of%20Kneser%20hypergraphs.pdf#page=2.

For m = 4k + t with t ≤ 3 and m ≥ t(k+1)+(t−1) using natural subtraction, let each of three observers classify bundles by one bit. Suppose that among disjoint sets of sizes k or k+1 every failed EF1 comparison is from a low (k+1)-set to a high (k+1)-set for the observer. Then the items can be partitioned into four slots so after any one slot is reserved, the three observers can be assigned distinct other slots, each acceptable against all four by the one-deletion rule.
-/

namespace EfBalanced
open Finset

lemma matching_reserve {m r : ℕ} (U : Finset (Fin m)) (hc : r ≤ U.card)
    (c : Finset (Fin m) → Bool) :
    ∃ R ⊆ U, R.card ≤ r + 1 ∧
      ∀ B ⊆ U, B.card = r → ∃ D ⊆ R, D.card = r ∧ c D = c B := by
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq hc
  let H := U.powerset.filter (fun S => S.card = r ∧ c S ≠ c A)
  have mem (S : Finset (Fin m)) :
      S ∈ H ↔ S ⊆ U ∧ S.card = r ∧ c S ≠ c A := by simp [H]
  by_cases h : H.Nonempty
  · obtain ⟨S,hs,hmin⟩ := H.exists_min_image (fun S => (S \ A).card) h
    obtain ⟨hS,hsize,hcol⟩ := (mem S).mp hs
    have hne : S ≠ A := fun e => hcol (congrArg c e)
    obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp (show ¬ A ⊆ S from
      fun hsub => hne (eq_of_subset_of_card_le hsub (by omega)).symm)
    obtain ⟨y,hy,hy'⟩ := Finset.not_subset.mp (show ¬ S ⊆ A from
      fun hsub => hne (eq_of_subset_of_card_le hsub (by omega)))
    let D := insert x (S.erase y)
    have hD : D ⊆ insert x S := insert_subset_insert x (erase_subset _ _)
    have hcard : D.card = r := by
      rw [show D = insert x (S.erase y) from rfl,
        card_insert_of_notMem (fun h => hx' (mem_of_mem_erase h)),card_erase_add_one hy,hsize]
    have hR : insert x S ⊆ U := insert_subset (hA hx) hS
    have he : c D = c A := by
      by_contra hd
      have hlt : D \ A ⊂ S \ A := by
        have hsub : D \ A ⊆ (S \ A).erase y := by
          intro z hz
          obtain ⟨hz,hza⟩ := mem_sdiff.mp hz
          have hzy : z ∈ S.erase y :=
            (mem_insert.mp hz).resolve_left (fun e => hza (e.symm ▸ hx))
          exact mem_erase.mpr ⟨(mem_erase.mp hzy).1,mem_sdiff.mpr ⟨mem_of_mem_erase hzy,hza⟩⟩
        exact Finset.ssubset_of_subset_of_ssubset hsub (erase_ssubset (mem_sdiff.mpr ⟨hy,hy'⟩))
      exact (card_lt_card hlt).not_ge (hmin D ((mem D).mpr ⟨hD.trans hR,hcard,hd⟩))
    refine ⟨insert x S,hR,by rw [card_insert_of_notMem hx',hsize],fun B _ _ => ?_⟩
    by_cases hb : c S = c B
    · exact ⟨S,subset_insert _ _,hsize,hb⟩
    have same : c A = c B := by
      revert hcol hb
      cases c A <;> cases c B <;> cases c S <;> simp
    exact ⟨D,hD,hcard,he.trans same⟩
  refine ⟨A,hA,by omega,fun B hB hb => ⟨A,Subset.refl _,ha,?_⟩⟩
  by_contra hne
  exact h ⟨B,(mem B).mpr ⟨hB,hb,Ne.symm hne⟩⟩

theorem uniform_matching {m r t : ℕ} (U : Finset (Fin m)) (hr : 0 < r)
    (hc : t*r + (t-1) ≤ U.card) (c : Finset (Fin m) → Bool) :
    ∃ (b : Bool) (B : Fin t → Finset (Fin m)),
      (∀ i, B i ⊆ U ∧ (B i).card = r ∧ c (B i) = b) ∧
      ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
  induction t generalizing U with
  | zero => exact ⟨false,Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ t ih =>
    rw [Nat.succ_mul] at hc
    have hsize : r ≤ U.card := by omega
    by_cases ht : t = 0
    · subst t
      obtain ⟨A,hA,ha⟩ := exists_subset_card_eq hsize
      exact ⟨c A,fun _ => A,fun _ => ⟨hA,ha,rfl⟩,fun i j h => (h (by omega)).elim⟩
    obtain ⟨R,hR,hsmall,hcover⟩ := matching_reserve U hsize c
    have hrest : t*r + (t-1) ≤ (U \ R).card := by
      have he := card_sdiff_add_card_eq_card hR
      omega
    obtain ⟨b,B,hB,hdis⟩ := ih (U \ R) hrest
    let j : Fin t := ⟨0,Nat.pos_of_ne_zero ht⟩
    obtain ⟨D,hD,hd,he⟩ := hcover _ ((hB j).1.trans sdiff_subset) (hB j).2.1
    have sep (i) : Disjoint (B i) D := disjoint_left.mpr fun _ h h' =>
      (mem_sdiff.mp ((hB i).1 h)).2 (hD h')
    refine ⟨b,Fin.cons D B,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨hD.trans hR,hd,he.trans (hB j).2.2⟩
      | succ k => exact ⟨(hB k).1.trans sdiff_subset,(hB k).2⟩
    · intro i k h
      cases i using Fin.cases <;> cases k using Fin.cases
      · exact (h rfl).elim
      · exact (sep _).symm
      · exact sep _
      · exact hdis _ _ (fun he => h (congrArg Fin.succ he))

end EfBalanced

namespace EfBalanced
open Finset

lemma board_fill {m k : ℕ} (Q : Finset (Fin 4)) (R : Finset (Fin m))
    (he : R.card = Q.card * k) :
    ∃ C : ↥Q → Finset (Fin m),
      (∀ i, C i ⊆ R ∧ (C i).card = k) ∧
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧ ∀ g ∈ R, ∃ i, g ∈ C i := by
  let e : (↥Q × Fin k) ≃ ↥R := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Fintype.card_coe,he])
  let f (i : ↥Q) (j : Fin k) := (e (i,j)).val
  refine ⟨fun i => univ.image (f i),?_,?_,?_⟩
  · intro i
    constructor
    · intro g hg
      obtain ⟨j,_,rfl⟩ := mem_image.mp hg
      exact (e (i,j)).property
    · have hi : Function.Injective (f i) := by
        intro a b hab
        exact congrArg Prod.snd (e.injective (Subtype.ext hab))
      rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  · intro i j hij
    apply disjoint_left.mpr
    intro g hg hh
    obtain ⟨a,_,ha⟩ := mem_image.mp hg
    obtain ⟨b,_,hb⟩ := mem_image.mp hh
    exact hij (congrArg Prod.fst (e.injective (Subtype.ext (ha.trans hb.symm))))
  · intro g hg
    obtain ⟨⟨i,j⟩,h⟩ := e.surjective ⟨g,hg⟩
    exact ⟨i,mem_image.mpr ⟨j,mem_univ _,congrArg Subtype.val h⟩⟩

theorem board {m k t : ℕ} (hm : m = 4*k+t) (ht : t ≤ 3)
    (hc : t*(k+1)+(t-1) ≤ m) (c : Finset (Fin m) → Bool) :
    ∃ (B : Fin 4 → Finset (Fin m)) (P : Finset (Fin 4)) (b : Bool),
      (∀ g : Fin m, ∃! p, g ∈ B p) ∧ P.card = t ∧
      (∀ p ∈ P, (B p).card = k+1 ∧ c (B p) = b) ∧ ∀ p, p ∉ P → (B p).card = k := by
  obtain ⟨b,A,hA,hsep⟩ := uniform_matching (t := t) (r := k+1)
    (univ : Finset (Fin m)) (Nat.succ_pos k) (by simpa using hc) c
  obtain ⟨P,_,hP⟩ := exists_subset_card_eq
    (show t ≤ (univ : Finset (Fin 4)).card by rw [card_univ,Fintype.card_fin]; omega)
  let e : ↥P ≃ Fin t := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hP])
  let V := univ.biUnion A
  have hV : V.card = t * (k+1) := by
    unfold V
    rw [card_biUnion (fun i _ j _ ne => hsep i j ne),
      sum_const_nat (fun i _ => (hA i).2.1),card_univ,Fintype.card_fin]
  have hrest : Vᶜ.card = Pᶜ.card * k := by
    rw [card_compl,card_compl,Fintype.card_fin,Fintype.card_fin,hP,hV,Nat.sub_mul,Nat.mul_succ]
    omega
  obtain ⟨C,hC,hdis,hcov⟩ := board_fill Pᶜ Vᶜ hrest
  let B (p : Fin 4) := if hp : p ∈ P then A (e ⟨p,hp⟩) else C ⟨p,mem_compl.mpr hp⟩
  have big {p : Fin 4} (hp : p ∈ P) : B p = A (e ⟨p,hp⟩) := dif_pos hp
  have small {p : Fin 4} (hp : p ∉ P) : B p = C ⟨p,mem_compl.mpr hp⟩ := dif_neg hp
  have cross (i : Fin t) (j : ↥(Pᶜ)) : Disjoint (A i) (C j) := by
    exact disjoint_left.mpr fun g ha hc =>
      mem_compl.mp ((hC j).1 hc) (mem_biUnion.mpr ⟨i,mem_univ _,ha⟩)
  have sep (p q : Fin 4) (hne : p ≠ q) : Disjoint (B p) (B q) := by
    by_cases hp : p ∈ P
    · rw [big hp]
      by_cases hq : q ∈ P
      · rw [big hq]
        exact hsep _ _ (fun h => hne (congrArg Subtype.val (e.injective h)))
      rw [small hq]
      exact cross _ _
    rw [small hp]
    by_cases hq : q ∈ P
    · rw [big hq]
      exact (cross _ _).symm
    rw [small hq]
    exact hdis _ _ (fun h => hne (congrArg Subtype.val h))
  refine ⟨B,P,b,?_,hP,?_,?_⟩
  · intro g
    have ex : ∃ p, g ∈ B p := by
      by_cases hg : g ∈ V
      · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hg
        obtain ⟨p,hp⟩ := e.surjective i
        refine ⟨p.val,?_⟩
        rw [big p.property]
        change g ∈ A (e p)
        rw [hp]
        exact hi
      obtain ⟨p,hp⟩ := hcov g (mem_compl.mpr hg)
      refine ⟨p.val,?_⟩
      rw [small (mem_compl.mp p.property)]
      exact hp
    obtain ⟨p,hp⟩ := ex
    refine ⟨p,hp,fun q hq => ?_⟩
    by_contra hne
    exact disjoint_left.mp (sep q p hne) hq hp
  · intro p hp
    rw [big hp]
    exact (hA _).2
  · intro p hp
    rw [small hp]
    exact (hC _).2

end EfBalanced

namespace EfBalanced
open Finset

def Usable (w : Fin 3 → Fin 4 → Bool) (i : Fin 3) (p : Fin 4) : Prop :=
  w i p = true ∨ (∀ q, w i q = false)

theorem matching_core (w : Fin 3 → Fin 4 → Bool) (P : Finset (Fin 4))
    (hp : P.card ≤ 3) (ho : ∀ i p, p ∉ P → w i p = false)
    (hu : ((∀ p ∈ P, 1 ≤ (Finset.univ.filter fun i => w i p = true).card) ∧
      (∃ p : Fin 4, ∀ q ∈ P, q ≠ p → 2 ≤ (Finset.univ.filter fun i => w i q = true).card)) ∨
      (∀ p ∈ P, (Finset.univ.filter fun i => w i p = true).card ≤ 1))
    (s : Fin 4) :
    ∃ a : Fin 3 → Fin 4, Function.Injective a ∧ (∀ i, a i ≠ s) ∧
      ∀ i, a i ∈ P → Usable w i (a i) := by
  classical
  let B := univ.erase s
  let N (i : Fin 3) := B.filter fun p => p ∈ P → Usable w i p
  let V (p : Fin 4) := univ.filter fun i => w i p = true
  have hB : B.card = 3 := by simp [B]
  have hall : ∀ A : Finset (Fin 3), A.card ≤ (A.biUnion N).card := by
    intro A
    by_contra! hbad
    have hsub : A.biUnion N ⊆ B := by
      intro p h
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      exact (mem_filter.mp hi).1
    let X := B \ A.biUnion N
    have hcount : X.card + (A.biUnion N).card = 3 :=
      (card_sdiff_add_card_eq_card hsub).trans hB
    have hsize : A.card ≤ 3 := by simpa using card_le_univ A
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < X.card by omega)
    have blocked (i) (hi : i ∈ A) (p) (hx : p ∈ X) : ¬(p ∈ P → Usable w i p) :=
      fun h => (mem_sdiff.mp hx).2
        (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩⟩)
    have hXP : X ⊆ P := by
      intro p hx
      by_contra hn
      exact blocked a ha p hx (fun h => (hn h).elim)
    have hsplit := card_sdiff_add_card_eq_card hXP
    have support (i) (hi : i ∈ A) : ∃ q ∈ P \ X, i ∈ V q := by
      have hn : ¬∀ q, w i q = false :=
        fun h => blocked i hi b hb (fun _ => Or.inr h)
      obtain ⟨q,hq⟩ := not_forall.mp hn
      have ht := Bool.eq_true_of_not_eq_false hq
      have hqP : q ∈ P := by
        by_contra he
        exact hq (ho i q he)
      have hqX : q ∉ X := fun hx => blocked i hi q hx (fun _ => Or.inl ht)
      exact ⟨q,mem_sdiff.mpr ⟨hqP,hqX⟩,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
    rcases hu with ⟨hposall,t,high⟩ | low
    · have bound (p) (hx : p ∈ X) : A.card + (V p).card ≤ 3 := by
        have hd : Disjoint A (V p) := by
          refine disjoint_left.mpr fun i hi hv => ?_
          exact blocked i hi p hx (fun _ => Or.inl (mem_filter.mp hv).2)
        rw [← card_union_of_disjoint hd]
        simpa using card_le_univ (A ∪ V p)
      by_cases he : X ⊆ {t}
      · have hx : X.card ≤ 1 := by simpa using card_le_card he
        have hc := bound b hb
        have hv : 1 ≤ (V b).card := hposall b (hXP hb)
        omega
      · obtain ⟨p,hx,hne⟩ := Finset.not_subset.mp he
        have hc := bound p hx
        have hv : 2 ≤ (V p).card := high p (hXP hx) (fun e => hne (mem_singleton.mpr e))
        obtain ⟨q,hq,_⟩ := support a ha
        have hpos := card_pos.mpr (show (P \ X).Nonempty from ⟨q,hq⟩)
        omega
    · have hs : A ⊆ (P \ X).biUnion V :=
        fun i hi => mem_biUnion.mpr (support i hi)
      have hc := card_biUnion_le_card_mul (P \ X) V 1
        (fun p h => low p (mem_sdiff.mp h).1)
      rw [mul_one] at hc
      have hcap := (card_le_card hs).trans hc
      omega
  obtain ⟨a,hinj,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact ⟨a,hinj,fun i => (mem_erase.mp (mem_filter.mp (hm i)).1).1,
    fun i => (mem_filter.mp (hm i)).2⟩

theorem matching (w : Fin 3 → Fin 4 → Bool) (P : Finset (Fin 4))
    (hp : P.card ≤ 3) (ho : ∀ i p, p ∉ P → w i p = false)
    (hu : (∀ p ∈ P, 2 ≤ (Finset.univ.filter fun i => w i p = true).card) ∨
      (∀ p ∈ P, (Finset.univ.filter fun i => w i p = true).card ≤ 1))
    (s : Fin 4) :
    ∃ a : Fin 3 → Fin 4, Function.Injective a ∧ (∀ i, a i ≠ s) ∧
      ∀ i, a i ∈ P → Usable w i (a i) := by
  refine matching_core w P hp ho ?_ s
  rcases hu with high | low
  · exact Or.inl ⟨fun p h => le_trans (by decide : 1 ≤ 2) (high p h),
      0,fun q h _ => high q h⟩
  exact Or.inr low

theorem matching_two (w : Fin 3 → Fin 4 → Bool) (P : Finset (Fin 4))
    (hp : P.card = 3) (ho : ∀ i p, p ∉ P → w i p = false)
    (hs : ∀ p ∈ P, 1 ≤ (Finset.univ.filter fun i => w i p = true).card)
    (hx : ∃ p ∈ P, ∀ q ∈ P, q ≠ p → 2 ≤ (Finset.univ.filter fun i => w i q = true).card)
    (s : Fin 4) :
    ∃ a : Fin 3 → Fin 4, Function.Injective a ∧ (∀ i, a i ≠ s) ∧
      ∀ i, a i ∈ P → Usable w i (a i) := by
  obtain ⟨p,_,h⟩ := hx
  exact matching_core w P hp.le ho (Or.inl ⟨hs,p,h⟩) s

end EfBalanced

namespace EfBalanced
open Finset
variable {m k t : ℕ}
abbrev Values (m : ℕ) := Fin 3 → Finset (Fin m) → ℝ
abbrev Vote (m : ℕ) := Fin 3 → Finset (Fin m) → Bool
abbrev Slots (m : ℕ) := Fin 4 → Finset (Fin m)

def Accept (u : Finset (Fin m) → ℝ) (A B : Finset (Fin m)) : Prop :=
  u B ≤ u A ∨ ∃ g ∈ A ∪ B, u (B.erase g) ≤ u (A.erase g)

def Ready (v : Values m) (B : Slots m) : Prop :=
  ∀ s : Fin 4, ∃ a : Fin 3 → Fin 4, Function.Injective a ∧ (∀ i, a i ≠ s) ∧
    ∀ i p, Accept (v i) (B (a i)) (B p)

def Split (B : Slots m) := ∀ g : Fin m, ∃! p, g ∈ B p
def Supported (v : Values m) := ∃ B : Slots m, Split B ∧ Ready v B
def Layer (k : ℕ) (A : Finset (Fin m)) := A.card = k ∨ A.card = k+1

def Test (k : ℕ) (v : Values m) (f : Vote m) : Prop :=
  ∀ i A D, Disjoint A D → Layer k A → Layer k D → ¬ Accept (v i) A D →
    A.card = k+1 ∧ D.card = k+1 ∧ f i A = false ∧ f i D = true

def fans (f : Vote m) (A : Finset (Fin m)) := univ.filter fun i => f i A = true
def color (f : Vote m) (A : Finset (Fin m)) := decide (2 ≤ (fans f A).card)

lemma red {f : Vote m} {A : Finset (Fin m)} (h : color f A = true) :
    2 ≤ (fans f A).card := of_decide_eq_true h

lemma blue {f : Vote m} {A : Finset (Fin m)} (h : color f A = false) :
    (fans f A).card ≤ 1 := by
  simp only [color,decide_eq_false_iff_not] at h
  omega

lemma disj {B : Slots m} (hs : Split B) {p q : Fin 4} (h : p ≠ q) : Disjoint (B p) (B q) :=
  disjoint_left.mpr fun g ha hb => h ((hs g).unique ha hb)

lemma ready {v : Values m} {f : Vote m} (ht : Test k v f)
    (B : Slots m) (hs : Split B) (P : Finset (Fin 4)) (hp : P.card ≤ 3)
    (he : ∀ p ∈ P, (B p).card = k+1) (hl : ∀ p, p ∉ P → (B p).card = k)
    (hu : ((∀ p ∈ P, 1 ≤ (fans f (B p)).card) ∧
        (∃ p : Fin 4, ∀ q ∈ P, q ≠ p → 2 ≤ (fans f (B q)).card)) ∨
        (∀ p ∈ P, (fans f (B p)).card ≤ 1)) : Ready v B := by
  let w (i : Fin 3) (p : Fin 4) := if p ∈ P then f i (B p) else false
  have hw : ∀ i p, p ∉ P → w i p = false := fun _ _ h => if_neg h
  have hf (p : Fin 4) (h : p ∈ P) : (univ.filter fun i => w i p = true) = fans f (B p) := by
    simp [w,h,fans]
  have hL (p : Fin 4) : Layer k (B p) := by
    by_cases h : p ∈ P
    · exact Or.inr (he p h)
    exact Or.inl (hl p h)
  have hP (p : Fin 4) (h : (B p).card = k+1) : p ∈ P := by
    by_contra hn
    have := hl p hn
    omega
  intro s
  obtain ⟨a,hi,ha,hu'⟩ := matching_core w P hp hw (by
    rcases hu with ⟨hs',p,hu⟩|low
    · left
      refine ⟨fun q hq => ?_,p,fun q hq hn => ?_⟩
      · rw [hf q hq]; exact hs' q hq
      · rw [hf q hq]; exact hu q hq hn
    right
    intro p h
    rw [hf p h]; exact low p h) s
  refine ⟨a,hi,ha,fun i p => ?_⟩
  by_contra hn
  have hne : a i ≠ p := by
    intro h
    apply hn
    rw [h]
    exact Or.inl le_rfl
  obtain ⟨h1,h2,h3,h4⟩ := ht i _ _ (disj hs hne) (hL _) (hL _) hn
  have hm := hP _ h1
  have hm' := hP _ h2
  rcases hu' i hm with h|h
  · simp [w,hm,h3] at h
  specialize h p
  simp [w,hm',h4] at h

theorem regular {v : Values m} {f : Vote m} (htest : Test k v f)
    (hm : m = 4*k+t) (ht : t ≤ 3) (hc : t*(k+1)+(t-1) ≤ m) : Supported v := by
  obtain ⟨B,P,b,hs,hP,hf,hl⟩ := board hm ht hc (color f)
  refine ⟨B,hs,ready htest B hs P (hP.le.trans ht) (fun p h => (hf p h).1) hl ?_⟩
  cases b
  · exact Or.inr fun p h => blue (hf p h).2
  have hh (p) (h : p ∈ P) := red (hf p h).2
  exact Or.inl ⟨fun p h => le_trans (by decide : 1 ≤ 2) (hh p h),0,fun p h _ => hh p h⟩

def Flat (k : ℕ) (v : Values m) (u : Fin 3 → ℝ) :=
  ∀ i (A : Finset (Fin m)), A.card = k → v i A = u i

noncomputable def above (v : Values m) (u : Fin 3 → ℝ) : Vote m :=
  fun i A => decide (u i ≤ v i A)

lemma drop_left {A B D : Finset (Fin m)} (v : Finset (Fin m) → ℝ)
    (h : Disjoint A B) (hd : D ⊆ A) (hc : A.card = D.card + 1) (hle : v B ≤ v D) :
    Accept v A B := by
  have hs : (A \ D).card = 1 := by rw [card_sdiff_of_subset hd,hc]; omega
  obtain ⟨x,hx⟩ := card_eq_one.mp hs
  have hm : x ∈ A \ D := by rw [hx]; simp
  have ha := (mem_sdiff.mp hm).1
  have hb := disjoint_left.mp h ha
  have he : A.erase x = D := by
    ext y
    have hy : y ∈ A \ D ↔ y = x := by rw [hx,mem_singleton]
    rw [mem_sdiff] at hy
    rw [mem_erase]
    exact ⟨fun h' => by tauto,fun hy' => ⟨fun e => (hy.mpr e).2 hy',hd hy'⟩⟩
  refine Or.inr ⟨x,mem_union_left _ ha,?_⟩
  rw [he,erase_eq_of_notMem hb]
  exact hle

lemma drop_right {A B D : Finset (Fin m)} (v : Finset (Fin m) → ℝ)
    (h : Disjoint A B) (hd : D ⊆ B) (hc : B.card = D.card + 1) (hle : v D ≤ v A) :
    Accept v A B := by
  have hn := drop_left (fun S => -v S) h.symm hd hc (neg_le_neg hle)
  rcases hn with h' | ⟨g,hg,h'⟩
  · exact Or.inl (neg_le_neg_iff.mp h')
  exact Or.inr ⟨g,by rw [union_comm]; exact hg,neg_le_neg_iff.mp h'⟩

lemma flat_test {v : Values m} {u : Fin 3 → ℝ} (h : Flat k v u) :
    Test k v (above v u) := by
  intro i A D hd ha hb bad
  have left : u i < v i D := by
    by_contra! hn
    apply bad
    rcases ha with ha|ha
    · exact Or.inl (hn.trans_eq (h i A ha).symm)
    obtain ⟨C,hc,hk⟩ := exists_subset_card_eq (show k ≤ A.card by omega)
    exact drop_left _ hd hc (by omega) (hn.trans_eq (h i C hk).symm)
  have right : v i A < u i := by
    by_contra! hn
    apply bad
    rcases hb with hb|hb
    · exact Or.inl ((h i D hb).trans_le hn)
    obtain ⟨C,hc,hk⟩ := exists_subset_card_eq (show k ≤ D.card by omega)
    exact drop_right _ hd hc (by omega) ((h i C hk).trans_le hn)
  exact ⟨ha.resolve_left fun he => (ne_of_lt right) (h i A he),
    hb.resolve_left fun he => (ne_of_gt left) (h i D he),
    decide_eq_false (not_le.mpr right),decide_eq_true left.le⟩
end EfBalanced

open EfBalanced in
theorem ef1_four_layer_criterion {m k t : ℕ} (v : Values m) (f : Vote m)
    (htest : Test k v f) (hm : m = 4*k+t) (ht : t ≤ 3)
    (hc : t*(k+1)+(t-1) ≤ m) : Supported v := by
  exact regular htest hm ht hc
