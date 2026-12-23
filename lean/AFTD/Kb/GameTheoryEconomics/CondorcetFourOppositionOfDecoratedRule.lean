import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetFourOppositionOfLocalRule
import AFTD.Kb.GameTheoryEconomics.CondorcetOppositionOfFractionalScores
import AFTD.Kb.GameTheoryEconomics.CondorcetFiniteLabelDistances
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# condorcet_four_opposition_of_decorated_rule

Topic: social_choice   Node: 44820fb5af72

Provenance: helper lemma. OP-4157, IN-2610. A conditional route to a counterexample to condorcet_dimension_le_four. The transfer in https://hexagonmath.org/pdf/2611.00898v1 gives a lower bound via pairs. Here a finite election is obtained from adaptive rules on acyclic diagrams. See state/campaigns/condorcet_four_tools/forced_ranks.md.

Let a, b, r, l and N be natural numbers with 0 < a ≤ b and 0 < N. Use a finite set of colors with a base color. A picker assigns a color from the four tagged and colored child trees, and a readout assigns a natural score from a tagged and colored tree with a mark in Fin N per tag. Both depend on tree labels only through depth r. Test on every finite tag set with consistent child tags through depth l+r+1, acyclic on these edges and with colors constant on equal tags. Require each node through depth l to use the base color or the chosen color, and the root to use the chosen color. If on every such test the root beats all four children strictly on a fraction at least (a+1)/b of mark assignments, there is a finite election with positive voter count where every set of at most four has an outsider ranked above all of it by at least a/b of voters.
-/

open Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 3000
namespace RankDecor
abbrev Path := List (Fin 4)
abbrev Pick (K : Type) := ∀ (X : Type) [Fintype X] [DecidableEq X],
  (Fin 4 → Path → X) → (Fin 4 → Path → K) → K
abbrev Read (K : Type) (N : ℕ) := ∀ (X : Type) [Fintype X] [DecidableEq X],
  (Path → X) → (Path → K) → (X → Fin N) → ℕ
def selection {K X : Type} [Fintype X] [DecidableEq X] (pick : Pick K)
    (c : Path → X) (k : Path → K) (p : Path) :=
  pick X (fun i q => c (p ++ i::q)) (fun i q => k (p ++ i::q))
def certified {K X : Type} [Fintype X] [DecidableEq X] (base : K) (pick : Pick K)
    (c : Path → X) (k : Path → K) (l : ℕ) : Prop :=
  ∀ p : Path, p.length ≤ l → k p = base ∨ k p = selection pick c k p
end RankDecor
open RankDecor

theorem condorcet_four_opposition_of_decorated_rule
    (a b r l N : ℕ) (ha : 0 < a) (hab : a ≤ b) (hN : 0 < N)
    {K : Type} [Fintype K] (base : K) (pick : RankDecor.Pick K) (readout : RankDecor.Read K N)
    (chooseLocal : ∀ (X : Type) [Fintype X] [DecidableEq X] (c c' : Fin 4 → RankDecor.Path → X) (k k' : Fin 4 → RankDecor.Path → K),
      (∀ i, ∀ p : RankDecor.Path, p.length ≤ r → c i p = c' i p) →
      (∀ i, ∀ p : RankDecor.Path, p.length ≤ r → k i p = k' i p) →
      pick X c k = pick X c' k')
    (scoreLocal : ∀ (X : Type) [Fintype X] [DecidableEq X] (c c' : RankDecor.Path → X) (k k' : RankDecor.Path → K) (u : X → Fin N),
      (∀ p : RankDecor.Path, p.length ≤ r → c p = c' p) →
      (∀ p : RankDecor.Path, p.length ≤ r → k p = k' p) →
      readout X c k u = readout X c' k' u)
    (test : ∀ (X : Type) [Fintype X] [DecidableEq X] (c : RankDecor.Path → X)
      (k : RankDecor.Path → K),
      (∀ p q : RankDecor.Path, p.length ≤ l+r+1 → q.length ≤ l+r+1 → c p = c q →
        ∀ i, c (p ++ [i]) = c (q ++ [i])) →
      (∀ W : Finset X, W.Nonempty →
        (∀ x ∈ W, ∃ p : RankDecor.Path, p.length ≤ l+r+2 ∧ c p = x) →
        ∃ x ∈ W, ∀ p : RankDecor.Path, p.length ≤ l+r+1 → c p ∈ W → ∀ i, c (p ++ [i]) ≠ x) →
      (∀ p q : RankDecor.Path, c p = c q → k p = k q) →
      RankDecor.certified base pick c k l →
      k [] = RankDecor.selection pick c k [] →
      (a+1) * Fintype.card (X → Fin N) ≤ b *
        (Finset.univ.filter (fun u : X → Fin N => ∀ i : Fin 4,
          readout X (fun p => c (i::p)) (fun p => k (i::p)) u < readout X c k u)).card) :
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
  let R := l+r+1
  obtain ⟨W,hW⟩ := words (R+1)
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
  let H := D + R + 1
  obtain ⟨U,hU⟩ := words H
  let X := ↥U → A × (Fin D → K)
  let root : U := ⟨[],(hU []).mpr (by simp)⟩
  let pad : A × (Fin D → K) := (dflt,fun _ => base)
  let ext (x : X) (p : RankDecor.Path) := if hp : p.length ≤ H then x ⟨p,(hU _).mpr hp⟩ else pad
  have ext_eq (x : X) (p : U) : ext x p.val = x p := by
    simp [ext,(hU _).mp p.property]
  let tag (x : X) (d : Fin D) (p : RankDecor.Path) : X :=
    fun w => if w.val.length ≤ d.val then ext x (p ++ w.val) else pad
  let col (x : X) (d : Fin D) (p : RankDecor.Path) := (ext x p).2 d
  have first (x : X) (d : Fin D) (p : RankDecor.Path) : tag x d p root = ext x p := by
    simp [tag,root]
  let Valid (x : X) :=
    (∀ p : RankDecor.Path, p.length < H → ∀ i : Fin 4,
        dist (ext x p).1 (ext x (p ++ [i])).1 ≤ 1 ∧ (ext x p).1 ≠ (ext x (p ++ [i])).1) ∧
    ∀ d : Fin D, certified base pick (tag x d) (col x d) l
  let C := {x : X // Valid x}
  letI : Fintype C := Fintype.ofFinite _
  have step (t : Fin 4 → A) (i : Fin 4) : op t ≠ t i := by
    intro he
    have h := (edge t i).1
    rw [he,zero] at h
    omega
  letI : Nonempty C := by
    let g : ℕ → A := Nat.rec dflt (fun _ y => op (fun _ => y))
    let x : X := fun p => (g (H-p.val.length),fun _ => base)
    have val (p : RankDecor.Path) (hp : p.length ≤ H) : ext x p = (g (H-p.length),fun _ => base) :=
      ext_eq x ⟨p,(hU _).mpr hp⟩
    refine ⟨x,?_,?_⟩
    · intro p hp i
      rw [val p hp.le,val (p ++ [i]) (by simp; omega),List.length_append,List.length_singleton,
        show H - p.length = H-(p.length+1)+1 by omega]
      exact ⟨short (fun _ => g (H-(p.length+1))) i,step (fun _ => g (H-(p.length+1))) i⟩
    intro d p hp
    left
    unfold col
    rw [val p (by unfold H R; omega)]
  let V := Fin D × (X → Fin N)
  letI : Nonempty V := ⟨⟨⟨0,by unfold D; omega⟩,fun _ => ⟨0,hN⟩⟩⟩
  let s (x : C) (v : V) := readout X (tag x.val v.1) (col x.val v.1) v.2
  apply condorcet_opposition_of_fractional_scores ha hab s
  intro S hs hsize
  let t (i : Fin 4) := S.toList.getD i.val hs.choose
  have cover (y) (hy : y ∈ S) : ∃ i, t i = y := by
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hy)
    have hi' : i < 4 := by rw [length_toList] at hi; omega
    exact ⟨⟨i,hi'⟩,(List.getD_eq_getElem _ _ hi).trans he⟩
  let heads (i) := (ext (t i).val []).1
  let row (d : Fin D) :=
    pick X (fun i => tag (t i).val d) (fun i => col (t i).val d)
  let raw : RankDecor.Path → A × (Fin D → K)
    | [] => (op heads,row)
    | i :: p => ext (t i).val p
  let tree : X := fun p => raw p.val
  have raw_eq (p : RankDecor.Path) (hp : p.length ≤ H) : ext tree p = raw p :=
    ext_eq tree ⟨p,(hU _).mpr hp⟩
  have agree (d : Fin D) (i : Fin 4) (p : RankDecor.Path) (hp : p.length ≤ R) :
      tag tree d (i::p) = tag (t i).val d p := by
    funext w
    unfold tag
    split
    · exact raw_eq ((i::p) ++ w.val) (by simp; unfold H; omega)
    · rfl
  have inheritCol (d : Fin D) (i : Fin 4) (p : RankDecor.Path) (hp : p.length ≤ R) :
      col tree d (i::p) = col (t i).val d p := by
    unfold col
    rw [raw_eq _ (by simp; unfold H; omega)]
  have newroot (d : Fin D) : col tree d [] = selection pick (tag tree d) (col tree d) [] := by
    change (ext tree []).2 d = _
    rw [raw_eq [] (Nat.zero_le _)]
    change row d = _
    symm
    apply chooseLocal
    · intro i p hp
      exact agree d i p (by unfold R; omega)
    intro i p hp
    exact inheritCol d i p (by unfold R; omega)
  have valid : Valid tree := by
    constructor
    · intro p hp i
      rw [raw_eq p hp.le,raw_eq (p ++ [i]) (by simp; omega)]
      cases p with
      | nil => exact ⟨short heads i,step heads i⟩
      | cons j p => exact (t j).property.1 p (by simp at hp; omega) i
    intro d p hp
    cases p with
    | nil => exact Or.inr (newroot d)
    | cons j p =>
      simp only [List.length_cons] at hp
      rw [inheritCol d j p (by unfold R; omega)]
      rcases (t j).property.2 d p (by omega) with b|b
      · exact Or.inl b
      right
      rw [b]
      symm
      apply chooseLocal
      · intro i q hq
        exact agree d j (p ++ i::q) (by simp; unfold R; omega)
      intro i q hq
      exact inheritCol d j (p ++ i::q) (by simp; unfold R; omega)
  let x : C := ⟨tree,valid⟩
  have dag (d : Fin D) (Y : Finset X) (hy : Y.Nonempty)
      (hsub : ∀ y ∈ Y, ∃ p : (List (Fin 4)), p.length ≤ R+1 ∧ tag x.val d p = y) :
      ∃ y ∈ Y, ∀ p : (List (Fin 4)), p.length ≤ R → tag x.val d p ∈ Y → ∀ i, tag x.val d (p ++ [i]) ≠ y := by
    let B := Y.image (fun y => (y root).1)
    have small : B.card ≤ W.card := by
      refine le_trans card_image_le (le_trans (card_le_card ?_) (card_image_le (s:=W) (f:=tag x.val d)))
      intro y h
      obtain ⟨p,hp,rfl⟩ := hsub y h
      exact mem_image_of_mem _ ((hW p).mpr hp)
    obtain ⟨b,hb,sep⟩ := far B (hy.image _) small
    obtain ⟨y,hy',eq⟩ := mem_image.mp hb
    refine ⟨y,hy',?_⟩
    intro p hp hpy i he
    have e : (ext x.val (p ++ [i])).1 = b := by rw [← first x.val d,he]; exact eq
    obtain ⟨close,ne⟩ := x.property.1 p (by unfold H; omega) i
    rw [e] at close ne
    have hit : (ext x.val p).1 ∈ B := by rw [← first x.val d]; exact mem_image_of_mem _ hpy
    have := sep _ hit ne
    omega
  let bad (d : Fin D) (u : (List (Fin 4)) × (List (Fin 4))) :=
    u.1.length ≤ R ∧ u.2.length ≤ R ∧ tag x.val d u.1 = tag x.val d u.2 ∧
      ∃ i : Fin 4, tag x.val d (u.1 ++ [i]) ≠ tag x.val d (u.2 ++ [i])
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
    have stable (p q : (List (Fin 4))) (hp : p.length ≤ R) (hq : q.length ≤ R)
        (eq : tag x.val d p = tag x.val d q) (i : Fin 4) : tag x.val d (p ++ [i]) = tag x.val d (q ++ [i]) := by
      by_contra ne
      apply (mem_sdiff.mp hd).2
      exact mem_biUnion.mpr ⟨(p,q),mem_product.mpr ⟨(hW p).mpr (by omega),(hW q).mpr (by omega)⟩,
        mem_filter.mpr ⟨mem_univ _,hp,hq,eq,i,ne⟩⟩
    have labels (p q : RankDecor.Path) (e : tag x.val d p = tag x.val d q) :
        col x.val d p = col x.val d q := by
      have m : ext x.val p = ext x.val q := by rw [←first x.val d p,e,first]
      exact congrArg (fun z : A × (Fin D → K) => z.2 d) m
    refine (test X (tag x.val d) (col x.val d) stable (dag d) labels (valid.2 d)
      (newroot d)).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro u hu
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro y hy
    obtain ⟨i,rfl⟩ := cover y hy
    have hi := (mem_filter.mp hu).2 i
    have eq : readout X (fun p => tag x.val d (i::p)) (fun p => col x.val d (i::p)) u =
        readout X (tag (t i).val d) (col (t i).val d) u := by
      apply scoreLocal
      · intro p hp
        exact agree d i p (by unfold R; omega)
      intro p hp
      exact inheritCol d i p (by unfold R; omega)
    rw [eq] at hi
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
