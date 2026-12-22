import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetOppositionOfFractionalScores
import AFTD.Kb.GameTheoryEconomics.CondorcetFiniteLabelDistances
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# condorcet_four_opposition_of_local_rule

Topic: social_choice   Node: ce5917187f9b

Provenance: helper lemma. OP-4157, IN-2563 local scoring approach, 2026-12-22. A fresh reduction using a uniform truncation radius and a high-girth common predecessor graph. Related lower bounds https://hexagonmath.org/pdf/2611.00898v1 and upper bound https://arxiv.org/abs/2506.22133 .

A radius-r rule on a four-branch tree of independent uniform marks, with equal marks for identified vertices, gives a finite election with opposition at least a/b against every committee of up to four, provided its score beats all four child scores on at least (a+1)/b of mark assignments for every acyclic identification consistent on children through depth r+1. Here 0 < a ≤ b.
-/

open Finset
set_option maxHeartbeats 7000000
set_option maxRecDepth 3000

theorem condorcet_four_opposition_of_local_rule
    (a b r N : ℕ) (ha : 0 < a) (hab : a ≤ b) (hN : 0 < N)
    (f : (List (Fin 4) → Fin N) → ℕ)
    (locality : ∀ u v, (∀ p : List (Fin 4), p.length ≤ r → u p = v p) → f u = f v)
    (test : ∀ (X : Type) [Fintype X] [DecidableEq X] (c : List (Fin 4) → X),
      (∀ p q : List (Fin 4), p.length ≤ r → q.length ≤ r → c p = c q →
        ∀ i, c (p ++ [i]) = c (q ++ [i])) →
      (∀ W : Finset X, W.Nonempty → (∀ x ∈ W, ∃ p : List (Fin 4), p.length ≤ r+1 ∧ c p = x) →
        ∃ x ∈ W, ∀ p : List (Fin 4), p.length ≤ r → c p ∈ W → ∀ i, c (p ++ [i]) ≠ x) →
      (a+1) * Fintype.card (X → Fin N) ≤ b *
        (Finset.univ.filter (fun u : X → Fin N =>
          ∀ i : Fin 4, f (fun p => u (c (i::p))) < f (fun p => u (c p)))).card) :
    ∃ (n m : ℕ) (P : Fin n → Equiv.Perm (Fin m)), 0 < n ∧
      ∀ S : Finset (Fin m), S.card ≤ 4 → ∃ x, x ∉ S ∧
        a * n ≤ b * (Finset.univ.filter fun v => ∀ y ∈ S, P v x < P v y).card := by
  classical
  have words : ∀ d : ℕ, ∃ W : Finset (List (Fin 4)), ∀ p : (List (Fin 4)), p ∈ W ↔ p.length ≤ d := by
    intro d
    induction d with
    | zero => exact ⟨{[]},fun p => by simp⟩
    | succ d ih =>
      obtain ⟨W,hw⟩ := ih
      refine ⟨insert [] (univ.biUnion (fun i : Fin 4 => W.image (List.cons i))),?_⟩
      rintro (_|⟨i,p⟩)
      · simp
      simp [hw]
  obtain ⟨W,hW⟩ := words (r+1)
  have Wpos : 0 < W.card := card_pos.mpr ⟨[],(hW _).mpr (by simp)⟩
  obtain ⟨A,finA,neA,dist,zero,prev,far⟩ :=
    condorcet_finite_label_distances 4 W.card 2 Wpos (by decide)
  letI : Fintype A := finA
  letI : Nonempty A := neA
  choose op edge using prev
  have short (t : Fin 4 → A) (i : Fin 4) : dist (op t) (t i) ≤ 1 := by
    have h := (edge t i).2 (t i)
    simpa [zero] using h
  let dflt : A := Classical.choice neA
  let D := (a+1)*(W.card*W.card) + 1
  let H := D + r + 1
  obtain ⟨U,hU⟩ := words H
  let X := ↥U → A
  let root : U := ⟨[],(hU []).mpr (by simp)⟩
  let ext (x : X) (p : (List (Fin 4))) : A := if hp : p ∈ U then x ⟨p,hp⟩ else dflt
  have ext_eq (x : X) (p : U) : ext x p.val = x p := by simp [ext,p.property]
  let Valid (x : X) := ∀ p : (List (Fin 4)), p.length < H → ∀ i : Fin 4,
    dist (ext x p) (ext x (p ++ [i])) ≤ 1 ∧ ext x p ≠ ext x (p ++ [i])
  let C := {x : X // Valid x}
  letI : Fintype C := Fintype.ofFinite _
  have step (t : Fin 4 → A) (i : Fin 4) : op t ≠ t i := by
    intro he
    have h := (edge t i).1
    rw [he,zero] at h
    omega
  letI : Nonempty C := by
    let g : ℕ → A := Nat.rec dflt (fun _ y => op (fun _ => y))
    let x : X := fun p => g (H - p.val.length)
    have val (p : (List (Fin 4))) (hp : p.length ≤ H) : ext x p = g (H-p.length) := by
      exact ext_eq x ⟨p,(hU p).mpr hp⟩
    refine ⟨⟨x,?_⟩⟩
    intro p hp i
    rw [val p hp.le,val (p ++ [i]) (by simp; omega),List.length_append,List.length_singleton,
      show H - p.length = H - (p.length+1) + 1 by omega]
    exact ⟨short (fun _ => g (H-(p.length+1))) i,step (fun _ => g (H-(p.length+1))) i⟩
  let tag (x : C) (d : Fin D) (p : (List (Fin 4))) : X :=
    fun w => if w.val.length ≤ d.val then ext x.val (p ++ w.val) else dflt
  have first (x : C) (d : Fin D) (p : (List (Fin 4))) : tag x d p root = ext x.val p := by
    simp [tag,root]
  let V := Fin D × (X → Fin N)
  letI : Nonempty V := ⟨⟨⟨0,by unfold D; omega⟩,fun _ => ⟨0,hN⟩⟩⟩
  let s (x : C) (v : V) := f (fun p => v.2 (tag x v.1 p))
  apply condorcet_opposition_of_fractional_scores ha hab s
  intro S hs hsize
  let t (i : Fin 4) := S.toList.getD i.val hs.choose
  have cover (y) (hy : y ∈ S) : ∃ i, t i = y := by
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hy)
    have hi' : i < 4 := by rw [length_toList] at hi; omega
    exact ⟨⟨i,hi'⟩,(List.getD_eq_getElem _ _ hi).trans he⟩
  let heads (i) := ext (t i).val []
  let raw : (List (Fin 4)) → A
    | [] => op heads
    | i :: p => ext (t i).val p
  let tree : X := fun p => raw p.val
  have raw_eq (p : (List (Fin 4))) (hp : p.length ≤ H) : ext tree p = raw p :=
    ext_eq tree ⟨p,(hU p).mpr hp⟩
  have valid : Valid tree := by
    intro p hp i
    rw [raw_eq p hp.le,raw_eq (p ++ [i]) (by simp; omega)]
    cases p with
    | nil => exact ⟨short heads i,step heads i⟩
    | cons j p => exact (t j).property p (by simp at hp; omega) i
  let x : C := ⟨tree,valid⟩
  have agree (d : Fin D) (i : Fin 4) (p : (List (Fin 4))) (hp : p.length ≤ r) :
      tag x d (i::p) = tag (t i) d p := by
    funext w
    unfold tag
    split
    · exact raw_eq ((i::p) ++ w.val) (by simp; unfold H; omega)
    · rfl
  have dag (d : Fin D) (Y : Finset X) (hy : Y.Nonempty)
      (hsub : ∀ y ∈ Y, ∃ p : (List (Fin 4)), p.length ≤ r+1 ∧ tag x d p = y) :
      ∃ y ∈ Y, ∀ p : (List (Fin 4)), p.length ≤ r → tag x d p ∈ Y → ∀ i, tag x d (p ++ [i]) ≠ y := by
    let B := Y.image (fun y => y root)
    have small : B.card ≤ W.card := by
      refine le_trans card_image_le (le_trans (card_le_card ?_) (card_image_le (s:=W) (f:=tag x d)))
      intro y h
      obtain ⟨p,hp,rfl⟩ := hsub y h
      exact mem_image_of_mem _ ((hW p).mpr hp)
    obtain ⟨b,hb,sep⟩ := far B (hy.image _) small
    obtain ⟨y,hy',eq⟩ := mem_image.mp hb
    refine ⟨y,hy',?_⟩
    intro p hp hpy i he
    have e : ext x.val (p ++ [i]) = b := by rw [← first x d,he]; exact eq
    obtain ⟨close,ne⟩ := x.property p (by unfold H; omega) i
    rw [e] at close ne
    have hit : ext x.val p ∈ B := by rw [← first x d]; exact mem_image_of_mem _ hpy
    have := sep _ hit ne
    omega
  let bad (d : Fin D) (u : (List (Fin 4)) × (List (Fin 4))) :=
    u.1.length ≤ r ∧ u.2.length ≤ r ∧ tag x d u.1 = tag x d u.2 ∧
      ∃ i : Fin 4, tag x d (u.1 ++ [i]) ≠ tag x d (u.2 ++ [i])
  have unique (u : (List (Fin 4)) × (List (Fin 4))) (d e : Fin D) (hd : bad d u) (he : bad e u) : d = e := by
    have aux (d e : Fin D) (hd : bad d u) (he : bad e u) (lt : d < e) : False := by
      obtain ⟨_,_,_,i,ne⟩ := hd
      apply ne
      funext w
      by_cases hw : w.val.length ≤ d.val
      · have len : (i::w.val).length ≤ e.val := by simp; omega
        let z : U := ⟨i::w.val,(hU _).mpr (by unfold H; omega)⟩
        have h := congrFun he.2.2.1 z
        have lw : w.val.length < e.val := by omega
        simpa [tag,hw,z,lw,List.append_assoc] using h
      · simp [tag,hw]
    exact le_antisymm (le_of_not_gt (aux e d he hd)) (le_of_not_gt (aux d e hd he))
  let B := (W ×ˢ W).biUnion (fun u => univ.filter (fun d : Fin D => bad d u))
  have cost : B.card ≤ W.card * W.card := by
    calc
      B.card ≤ ∑ u ∈ W ×ˢ W, (univ.filter (fun d : Fin D => bad d u)).card := card_biUnion_le
      _ ≤ ∑ _u ∈ W ×ˢ W, 1 := by
        apply sum_le_sum
        intro u _
        exact card_le_one.mpr fun d hd e he => unique u d e (mem_filter.mp hd).2 (mem_filter.mp he).2
      _ = _ := by simp
  let good := univ \ B
  have count : a * D ≤ (a+1) * good.card := by
    have h : good.card + B.card = D := by
      simpa [good] using card_sdiff_add_card_eq_card (subset_univ B)
    have j := Nat.mul_le_mul_left (a+1) cost
    have j' : (a+1)*B.card ≤ D := by unfold D; omega
    nlinarith
  let win (v : V) := ∀ y ∈ S, s y v < s x v
  letI : DecidablePred win := fun _ => Finset.decidableDforallFinset
  let ok (d : Fin D) (u : X → Fin N) := win (d,u)
  have each (d : Fin D) (hd : d ∈ good) :
      (a+1)*Fintype.card (X → Fin N) ≤ b * (univ.filter (ok d)).card := by
    have stable (p q : (List (Fin 4))) (hp : p.length ≤ r) (hq : q.length ≤ r)
        (eq : tag x d p = tag x d q) (i : Fin 4) : tag x d (p ++ [i]) = tag x d (q ++ [i]) := by
      by_contra ne
      apply (mem_sdiff.mp hd).2
      exact mem_biUnion.mpr ⟨(p,q),mem_product.mpr ⟨(hW p).mpr (by omega),(hW q).mpr (by omega)⟩,
        mem_filter.mpr ⟨mem_univ _,hp,hq,eq,i,ne⟩⟩
    refine (test X (tag x d) stable (dag d)).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro u hu
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro y hy
    obtain ⟨i,rfl⟩ := cover y hy
    have hi := (mem_filter.mp hu).2 i
    rw [locality _ (fun p => u (tag (t i) d p)) (fun p hp => congrArg u (agree d i p hp))] at hi
    exact hi
  refine ⟨x,?_⟩
  change a * Fintype.card (Fin D × (X → Fin N)) ≤ b * (univ.filter win).card
  have sz : (univ.filter win).card = ∑ d : Fin D, (univ.filter (ok d)).card := by
    simp only [Finset.card_filter,ok]
    exact Fintype.sum_prod_type (fun i : Fin D × (X → Fin N) => if win i then (1 : ℕ) else 0)
  rw [sz,Fintype.card_prod,Fintype.card_fin,← Nat.mul_assoc]
  calc
    a * D * Fintype.card (X → Fin N) ≤ (a+1) * good.card * Fintype.card (X → Fin N) :=
      Nat.mul_le_mul_right _ count
    _ = ∑ _d ∈ good, (a+1) * Fintype.card (X → Fin N) := by simp; ring
    _ ≤ ∑ d ∈ good, b * (univ.filter (ok d)).card := sum_le_sum each
    _ ≤ ∑ d : Fin D, b * (univ.filter (ok d)).card :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
    _ = _ := by rw [mul_sum]
