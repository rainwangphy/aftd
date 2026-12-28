import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BundleOfPermuteAgents
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# balanced_ef_one_one_binary

Topic: fair_division   Node: 40e790c1975f

Provenance: original. Related work: OP-3985, IN-3145. Balanced Fair Division, arXiv:2612.29275 Theorems 2–3 and §7. Compare arXiv:2608.29497 Theorem 7 and Corollary 2 for two agents under feasibility constraints. Reuses the maximum-deficiency arguments in epmms_extremal_hall_obstruction.

For every positive number n of agents and every natural number m of items, let each agent i have an arbitrary real valuation on item subsets taking values in a set of at most two real numbers, which may depend on i. Then there exists a complete allocation with bundle sizes differing by at most one, and two fixed deletion sets X_i, Y_i inside each agent i's bundle, each of size at most one, such that for every ordered pair i,j the value to i of its own bundle minus X_i is at least the value to i of j's bundle minus Y_j. The two deletions of a bundle can differ. Neither depends on the other member of the comparison.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
open Finset E3130
namespace BDel

variable {n m : ℕ}

/-- Every value obtainable by one deletion. -/
def near (X Y : Finset (Fin m)) : Prop := Y ⊆ X ∧ (X \ Y).card ≤ 1

lemma self_near (X : Finset (Fin m)) : near X X := by simp [near]

lemma boundary (A B : Finset (Fin m)) (p : Finset (Fin m) → Prop)
    (sz : A.card ≤ B.card + 1) (zs : B.card ≤ A.card + 1)
    (hi : ∀ C, near A C → p C) (lo : ∀ C, near B C → ¬p C) :
    ∃ X ⊆ A ∪ B, X.card = A.card ∧ (∃ C, near X C ∧ p C) ∧ (∃ C, near X C ∧ ¬p C) := by
  classical
  let W := ((A ∪ B).powersetCard A.card).filter fun X => ∃ C, near X C ∧ ¬p C
  have someW : W.Nonempty := by
    by_cases h : A.card ≤ B.card
    · obtain ⟨X,hX,eq⟩ := exists_subset_card_eq h
      have s := card_sdiff_add_card_eq_card hX
      exact ⟨X,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hX.trans subset_union_right, eq⟩,
        X,self_near X,lo X ⟨hX, by omega⟩⟩⟩
    obtain ⟨a,ha,hb⟩ := exists_mem_notMem_of_card_lt_card (lt_of_not_ge h)
    have e : (insert a B).card = A.card := by rw [card_insert_of_notMem hb]; omega
    have sub : B ⊆ insert a B := subset_insert _ _
    have s := card_sdiff_add_card_eq_card sub
    exact ⟨insert a B,mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset (mem_union_left _ ha) subset_union_right,e⟩,
      B,⟨sub, by omega⟩,lo B (self_near B)⟩⟩
  obtain ⟨X,hx,mn⟩ := exists_min_image W (fun X => (X \ A).card) someW
  obtain ⟨h,low⟩ := mem_filter.mp hx
  obtain ⟨sub,szX⟩ := mem_powersetCard.mp h
  refine ⟨X,sub,szX,?_,low⟩
  have ne : X ≠ A := by
    obtain ⟨C,hC,z⟩ := low
    rintro rfl
    exact z (hi C hC)
  have na : ¬ X ⊆ A := fun h => ne (eq_of_subset_of_card_le h szX.ge)
  have nx : ¬ A ⊆ X := fun h => ne (eq_of_subset_of_card_le h szX.le).symm
  obtain ⟨x,xX,xA⟩ := not_subset.mp na
  obtain ⟨a,aA,aX⟩ := not_subset.mp nx
  let C := X.erase x
  have cX : C ⊆ X := erase_subset _ _
  have csz : C.card = X.card - 1 := card_erase_of_mem xX
  have nc : near X C := by
    have := card_sdiff_add_card_eq_card cX
    exact ⟨cX,by omega⟩
  refine ⟨C,nc,?_⟩
  by_contra hh
  have ac : a ∉ C := fun h => aX (cX h)
  have ep : 0 < X.card := card_pos.mpr ⟨x,xX⟩
  have e : (insert a C).card = A.card := by rw [card_insert_of_notMem ac]; omega
  have low' : insert a C ∈ W := by
    have k : C ⊆ insert a C := subset_insert _ _
    have := card_sdiff_add_card_eq_card k
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset (mem_union_left _ aA) (cX.trans sub),e⟩, C, ⟨k,by omega⟩, hh⟩
  apply (not_lt_of_ge (mn _ low'))
  apply card_lt_card
  constructor
  · intro b hb
    obtain ⟨hb,ba⟩ := mem_sdiff.mp hb
    rcases mem_insert.mp hb with rfl|bc
    · exact False.elim (ba aA)
    exact mem_sdiff.mpr ⟨cX bc,ba⟩
  · intro bad
    have k := (mem_sdiff.mp (bad (mem_sdiff.mpr ⟨xX,xA⟩))).1
    rcases mem_insert.mp k with e|e
    · exact aX (e ▸ xX)
    exact (notMem_erase _ _) e

lemma bmem {σ : Fin m → Fin n} {a : Fin n} {x : Fin m} :
    x ∈ bundle_of σ a ↔ σ x = a := by simp [bundle_of]

def balanced (σ : Fin m → Fin n) := ∀ a b, (bundle_of σ a).card ≤ (bundle_of σ b).card + 1

lemma rearrange (σ : Fin m → Fin n) {a b : Fin n} (ab : a ≠ b)
    (X : Finset (Fin m)) (sub : X ⊆ bundle_of σ a ∪ bundle_of σ b)
    (sz : X.card = (bundle_of σ a).card) :
    ∃ τ : Fin m → Fin n, bundle_of τ a = X ∧
      (∀ i, i ≠ a → i ≠ b → bundle_of τ i = bundle_of σ i) ∧
      ∀ i, (bundle_of τ i).card = (bundle_of σ i).card := by
  let τ (x) := if σ x = a ∨ σ x = b then (if x ∈ X then a else b) else σ x
  have mem (x) : x ∈ X → σ x = a ∨ σ x = b := fun h =>
    (mem_union.mp (sub h)).imp bmem.mp bmem.mp
  have t : bundle_of τ a = X := by
    ext x
    rw [bmem]
    unfold τ
    have := mem x
    split_ifs <;> grind
  have z : bundle_of τ b = (bundle_of σ a ∪ bundle_of σ b) \ X := by
    ext x
    simp only [mem_sdiff,mem_union,bmem,τ]
    split_ifs <;> grind
  have off (i) (ia : i ≠ a) (ib : i ≠ b) : bundle_of τ i = bundle_of σ i := by
    ext x
    simp only [bmem,τ]
    split_ifs <;> grind
  refine ⟨τ,t,off,fun i => ?_⟩
  by_cases ia : i = a
  · rw [ia,t,sz]
  by_cases ib : i = b
  · have dis : Disjoint (bundle_of σ a) (bundle_of σ b) := by
      exact disjoint_left.mpr fun x h g => ab ((bmem.mp h).symm.trans (bmem.mp g))
    rw [ib,z,card_sdiff_of_subset sub,card_union_of_disjoint dis,sz]
    omega
  rw [off _ ia ib]

variable (d : Fin n → Finset (Fin n)) (D : Finset (Fin n))
def Peak : Prop := ∀ S, gap d S ≤ gap d D

lemma free_slot (pk : Peak d D) (g : 0 < gap d D) :
    ∃ f, ∀ S, gap d S = gap d D → f ∉ nb d S := by
  classical
  let C := univ.filter (fun S => gap d S = gap d D)
  obtain ⟨P,hP,mx⟩ := exists_max_image C card
    ⟨D,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have pe := (mem_filter.mp hP).2
  have less : (nb d P).card < (univ : Finset (Fin n)).card := by
    have := card_le_univ P
    simp only [card_univ,Fintype.card_fin] at *
    unfold gap at pe g
    omega
  obtain ⟨f,_,hf⟩ := exists_mem_notMem_of_card_lt_card less
  refine ⟨f,fun S hs h => hf ?_⟩
  have u : gap d (P ∪ S) = gap d D := by
    have := supergap d P S
    have v := pk (P ∩ S)
    have w := pk (P ∪ S)
    omega
  have sub : P ∪ S ⊆ P := by
    have e := eq_of_subset_of_card_le (show P ⊆ P ∪ S from subset_union_left)
      (mx (P ∪ S) (mem_filter.mpr ⟨mem_univ _,u⟩))
    exact e.ge
  exact E3130.mono d (subset_union_right.trans sub) h

lemma localize (pk : Peak d D) {a f : Fin n} (ha : a ∈ nb d D)
    (hf : ∀ S, gap d S = gap d D → f ∉ nb d S)
    (e : Fin n → Finset (Fin n)) (off : ∀ i j, j ≠ a → j ≠ f → (j ∈ e i ↔ j ∈ d i))
    (S : Finset (Fin n)) : gap e S ≤ gap e (S ∩ D) := by
  have cap : (S ∪ D).card + (nb d D).card ≤
      D.card + ((nb d (S ∪ D)).erase f).card := by
    have z := pk (S ∪ D)
    by_cases h : f ∈ nb d (S ∪ D)
    · have hne : gap d (S ∪ D) ≠ gap d D := fun q => hf _ q h
      rw [card_erase_of_mem h]
      unfold gap at z hne
      omega
    rw [erase_eq_of_notMem h]
    unfold gap at z
    omega
  have incl : (nb d (S ∪ D)).erase f ⊆ nb d D ∪ (nb e S \ nb e (S ∩ D)) := by
    intro j hj
    obtain ⟨jf,jm⟩ := mem_erase.mp hj
    by_cases jd : j ∈ nb d D
    · exact mem_union_left _ jd
    have ja : j ≠ a := fun q => jd (q.symm ▸ ha)
    rw [nb_union] at jm
    obtain ⟨i,hi,ij⟩ := mem_biUnion.mp ((mem_union.mp jm).resolve_right jd)
    refine mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr
      ⟨i,hi,(off i j ja jf).mpr ij⟩,fun h => jd ?_⟩)
    obtain ⟨k,hk,hkj⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨k,(mem_inter.mp hk).2,(off k j ja jf).mp hkj⟩
  have u := (card_le_card incl).trans (card_union_le _ _)
  have v := card_sdiff_add_card_eq_card (E3130.mono e (show S ∩ D ⊆ S from inter_subset_left))
  have w := card_union_add_card_inter S D
  unfold gap
  omega

lemma outside (pk : Peak d D) {S : Finset (Fin n)} (ds : Disjoint S D) :
    S.card ≤ (nb d S).card := by
  have z := pk (S ∪ D)
  unfold gap at z
  rw [card_union_of_disjoint ds,nb_union] at z
  have := card_union_le (nb d S) (nb d D)
  omega

def Hit (p : Fin n → Finset (Fin m) → Prop) (D : Finset (Fin n))
    (X : Finset (Fin m)) := ∃ i ∈ D, p i X

noncomputable def edges (p : Fin n → Finset (Fin m) → Prop)
    (σ : Fin m → Fin n) (i : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter fun a => ∃ C, near (bundle_of σ a) C ∧ p i C

noncomputable def hot (p : Fin n → Finset (Fin m) → Prop)
    (σ : Fin m → Fin n) (D : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact univ.filter fun a => ∀ C, near (bundle_of σ a) C → Hit p D C

variable (p : Fin n → Finset (Fin m) → Prop)

lemma mem_edges {σ : Fin m → Fin n} {i a} :
    a ∈ edges p σ i ↔ ∃ C, near (bundle_of σ a) C ∧ p i C := by
  classical
  simp [edges]

lemma mem_hot {σ : Fin m → Fin n} {D : Finset (Fin n)} {a} :
    a ∈ hot p σ D ↔ ∀ C, near (bundle_of σ a) C → Hit p D C := by
  classical
  simp [hot]

lemma accept {σ : Fin m → Fin n} {D : Finset (Fin n)} {a} :
    a ∈ nb (edges p σ) D ↔ ∃ C, near (bundle_of σ a) C ∧ Hit p D C := by
  constructor
  · intro h
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp h
    obtain ⟨C,hC,ci⟩ := (mem_edges p).mp h
    exact ⟨C,hC,i,hi,ci⟩
  rintro ⟨C,hC,i,hi,ci⟩
  exact mem_biUnion.mpr ⟨i,hi,(mem_edges p).mpr ⟨C,hC,ci⟩⟩

lemma hot_nb {σ : Fin m → Fin n} {D : Finset (Fin n)} {a} (h : a ∈ hot p σ D) :
    a ∈ nb (edges p σ) D :=
  (accept p).mpr ⟨_,self_near _,(mem_hot p).mp h _ (self_near _)⟩


structure Best (σ : Fin m → Fin n) (D : Finset (Fin n)) : Prop where
  bal : balanced σ
  pk : Peak (edges p σ) D
  first : ∀ τ T, balanced τ → Peak (edges p τ) T → gap (edges p σ) D ≤ gap (edges p τ) T
  second : ∀ τ T, balanced τ → Peak (edges p τ) T →
    gap (edges p σ) D = gap (edges p τ) T → D.card ≤ T.card
  third : ∀ τ, balanced τ → Peak (edges p τ) D →
    gap (edges p σ) D = gap (edges p τ) D → (hot p σ D).card ≤ (hot p τ D).card

lemma best_exists {σ₀ : Fin m → Fin n} (h : balanced σ₀) :
    ∃ σ D, Best p σ D := by
  classical
  let M := (Fin m → Fin n) × Finset (Fin n)
  let W : Finset M := univ.filter fun u => balanced u.1 ∧ Peak (edges p u.1) u.2
  let G (u : M) := gap (edges p u.1) u.2
  have ne : W.Nonempty := by
    obtain ⟨D,hd⟩ := has_peak (edges p σ₀) univ
    exact ⟨(σ₀,D),mem_filter.mpr ⟨mem_univ _,h,fun S => hd.2 S (subset_univ _)⟩⟩
  obtain ⟨x,hx,mx⟩ := exists_min_image W G ne
  let V := W.filter fun u => G u = G x
  obtain ⟨y,hy,my⟩ := exists_min_image V (fun u => u.2.card) ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  let U := V.filter fun u => u.2.card = y.2.card
  obtain ⟨z,hz,mz⟩ := exists_min_image U (fun u => (hot p u.1 u.2).card)
    ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩
  obtain ⟨zv,zc⟩ := mem_filter.mp hz
  obtain ⟨zw,zg⟩ := mem_filter.mp zv
  obtain ⟨zb,zp⟩ := (mem_filter.mp zw).2
  have mem {τ T} (b : balanced τ) (k : Peak (edges p τ) T) : (τ,T) ∈ W :=
    mem_filter.mpr ⟨mem_univ _,b,k⟩
  refine ⟨z.1,z.2,zb,zp,?_,?_,?_⟩
  · intro τ T b k
    exact zg.le.trans (mx (τ,T) (mem b k))
  · intro τ T b k e
    exact zc.le.trans (my (τ,T) (mem_filter.mpr ⟨mem b k,e.symm.trans zg⟩))
  · intro τ b k e
    exact mz (τ,z.2) (mem_filter.mpr ⟨mem_filter.mpr ⟨mem b k,e.symm.trans zg⟩,zc⟩)

lemma stable {σ τ : Fin m → Fin n} {D : Finset (Fin n)}
    (best : Best p σ D) (bal : balanced τ)
    {a f : Fin n} (ha : a ∈ nb (edges p σ) D)
    (hf : ∀ S, gap (edges p σ) S = gap (edges p σ) D → f ∉ nb (edges p σ) S)
    (na : a ∈ nb (edges p τ) D)
    (off : ∀ j, j ≠ a → j ≠ f → bundle_of τ j = bundle_of σ j) :
    f ∉ nb (edges p τ) D ∧ (hot p σ D).card ≤ (hot p τ D).card := by
  classical
  let d := edges p σ
  let e := edges p τ
  have keep (i j) (ja : j ≠ a) (jf : j ≠ f) : j ∈ e i ↔ j ∈ d i := by
    unfold e d
    rw [mem_edges,mem_edges,off j ja jf]
  have sub (T : Finset (Fin n)) (td : T ⊆ D) : (nb d T).erase a ⊆ nb e T := by
    intro j hj
    obtain ⟨ja,hj⟩ := mem_erase.mp hj
    obtain ⟨i,hi,ij⟩ := mem_biUnion.mp hj
    by_cases jf : j = f
    · exact False.elim (hf D rfl (mem_biUnion.mpr ⟨i,td hi,jf ▸ ij⟩))
    exact mem_biUnion.mpr ⟨i,hi,(keep i j ja jf).mpr ij⟩
  have allD : nb d D ⊆ nb e D := by
    intro j hj
    by_cases ja : j = a
    · exact ja.symm ▸ na
    exact sub D (Subset.refl _) (mem_erase.mpr ⟨ja,hj⟩)
  have limit (T : Finset (Fin n)) (hT : T ⊆ D) : gap e T ≤ gap d D := by
    by_cases eq : T = D
    · subst T
      have := card_le_card allD
      unfold gap
      omega
    have strict : gap d T < gap d D := by
      apply lt_of_le_of_ne (best.pk T)
      intro same
      have pk : Peak d T := fun U => (best.pk U).trans same.ge
      exact (not_le_of_gt (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hT,eq⟩)))
        (best.second σ T best.bal pk same.symm)
    have cap : (nb d T).card ≤ (nb e T).card + 1 := by
      have t := card_le_card (sub T hT)
      by_cases h : a ∈ nb d T
      · rw [card_erase_of_mem h] at t
        omega
      rw [erase_eq_of_notMem h] at t
      omega
    unfold gap at strict ⊢
    omega
  obtain ⟨S,hs⟩ := has_peak e univ
  have peakS : Peak e S := fun T => hs.2 T (subset_univ _)
  have gl : gap d D ≤ gap e S := best.first τ S bal peakS
  have loc := localize d D best.pk ha hf e keep S
  have pk : Peak e (S ∩ D) := fun T => (peakS T).trans loc
  have eq : gap d D = gap e (S ∩ D) :=
    le_antisymm (gl.trans loc) (limit _ inter_subset_right)
  have eqD : S ∩ D = D := eq_of_subset_of_card_le inter_subset_right
    (best.second τ _ bal pk eq)
  rw [eqD] at eq pk
  refine ⟨?_,best.third τ bal pk eq⟩
  have cn : (nb d D).card = (nb e D).card := by
    unfold gap at eq
    omega
  have nbEq := eq_of_subset_of_card_le allD cn.ge
  exact fun h => hf D rfl (nbEq.symm ▸ h)

lemma clear {σ : Fin m → Fin n} {D : Finset (Fin n)}
    (best : Best p σ D) (gp : 0 < gap (edges p σ) D) : hot p σ D = ∅ := by
  classical
  by_contra h
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr h
  obtain ⟨f,hf⟩ := free_slot _ _ best.pk gp
  have af : a ≠ f := fun e => hf _ rfl (e ▸ hot_nb p ha)
  obtain ⟨X,hx,sz,yes,no⟩ := boundary (bundle_of σ a) (bundle_of σ f) (Hit p D)
    (best.bal a f) (best.bal f a) ((mem_hot p).mp ha)
    (fun C hC hc => hf _ rfl ((accept p).mpr ⟨C,hC,hc⟩))
  obtain ⟨τ,tx,off,card⟩ := rearrange σ af X hx sz
  have bal : balanced τ := by
    intro i j
    rw [card i,card j]
    exact best.bal i j
  have na : a ∈ nb (edges p τ) D := by rw [accept,tx]; exact yes
  obtain ⟨nf,le⟩ := stable p best bal (hot_nb p ha) hf na off
  apply not_lt_of_ge le
  apply card_lt_card
  have nh : a ∉ hot p τ D := by
    obtain ⟨C,hC,hc⟩ := no
    intro t
    rw [mem_hot,tx] at t
    exact hc (t _ hC)
  constructor
  · intro j hj
    have ja : j ≠ a := fun e => nh (e ▸ hj)
    have jf : j ≠ f := fun e => nf (e ▸ hot_nb p hj)
    rw [mem_hot] at hj ⊢
    rw [off _ ja jf] at hj
    exact hj
  · exact fun sub => nh (sub ha)


lemma start (hn : 0 < n) (m : ℕ) : ∃ σ : Fin m → Fin n, balanced σ := by
  classical
  have aux (S : Finset (Fin m)) : ∃ σ : Fin m → Fin n, ∀ i j,
      (S.filter fun x => σ x = i).card ≤ (S.filter fun x => σ x = j).card + 1 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0,hn⟩, by simp⟩
    | @insert a S ha ih =>
      obtain ⟨σ,hσ⟩ := ih
      let N (i) := (S.filter fun x => σ x = i).card
      obtain ⟨b,_,hb⟩ := exists_min_image univ N ⟨⟨0,hn⟩,mem_univ _⟩
      let τ := Function.update σ a b
      have cnt (i) : ((insert a S).filter fun x => τ x = i).card =
          N i + if b = i then 1 else 0 := by
        have f : (S.filter fun x => τ x = i) = (S.filter fun x => σ x = i) := by
          refine filter_congr fun x hx => ?_
          rw [show τ x = σ x from Function.update_of_ne (show x ≠ a from fun h => ha (h ▸ hx)) b σ]
        rw [filter_insert,f,show τ a = b from Function.update_self _ _ _]
        split
        · exact card_insert_of_notMem (fun h => ha (mem_filter.mp h).1)
        simp [N]
      refine ⟨τ,fun i j => ?_⟩
      rw [cnt,cnt]
      have old : N i ≤ N j + 1 := hσ i j
      have mn : N b ≤ N j := hb j (mem_univ _)
      split_ifs with h a1 a2
      · subst i; omega
      · subst i; omega
      · omega
      · omega
  exact aux univ

lemma separator (hn : 0 < n) :
    ∃ (σ : Fin m → Fin n) (A B : Fin n → Finset (Fin m)), balanced σ ∧
       (∀ i, near (bundle_of σ i) (A i)) ∧ (∀ j, near (bundle_of σ j) (B j)) ∧
       ∀ i j, p i (B j) → p i (A i) := by
  classical
  obtain ⟨σ₀,h⟩ := start hn m
  obtain ⟨σ,D,best⟩ := best_exists p h
  obtain ⟨T,pk,empty⟩ : ∃ T, Peak (edges p σ) T ∧ hot p σ T = ∅ := by
    by_cases gp : 0 < gap (edges p σ) D
    · exact ⟨D,best.pk,clear p best gp⟩
    refine ⟨∅,fun S => (best.pk S).trans ?_,?_⟩
    · simpa [gap,nb] using le_of_not_gt gp
    refine eq_empty_of_forall_notMem fun a ha => ?_
    obtain ⟨i,hi,_⟩ := (mem_hot p).mp ha _ (self_near _)
    exact notMem_empty i hi
  let d := edges p σ
  let t (i) := if i ∈ T then (univ : Finset (Fin n)) else d i
  have hall (S : Finset (Fin n)) : S.card ≤ (S.biUnion t).card := by
    by_cases dis : Disjoint S T
    · apply (outside _ _ pk dis).trans
      apply card_le_card
      intro j hj
      obtain ⟨i,hi,ij⟩ := mem_biUnion.mp hj
      exact mem_biUnion.mpr ⟨i,hi,by simpa [t,disjoint_left.mp dis hi,d] using ij⟩
    obtain ⟨i,hi,ti⟩ := not_disjoint_iff.mp dis
    have sub : univ ⊆ S.biUnion t := by
      intro j hj
      exact mem_biUnion.mpr ⟨i,hi,by simp [t,ti]⟩
    exact card_le_card ((subset_univ S).trans sub)
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hall
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  let τ (x) := e.symm (σ x)
  have eq (i) : bundle_of τ i = bundle_of σ (f i) := bundle_of_permute_agents σ e i
  have own (i) : ∃ C, near (bundle_of τ i) C ∧ (i ∉ T → p i C) := by
    rw [eq]
    by_cases h : i ∈ T
    · exact ⟨_,self_near _,fun hn => (hn h).elim⟩
    have fe : f i ∈ edges p σ i := by simpa [t,h,d] using hf i
    obtain ⟨C,hC,ci⟩ := (mem_edges p).mp fe
    exact ⟨C,hC,fun _ => ci⟩
  have opp (j) : ∃ C, near (bundle_of τ j) C ∧ ¬ Hit p T C := by
    rw [eq]
    by_contra! bad
    have h : f j ∈ hot p σ T := (mem_hot p).mpr bad
    rw [empty] at h
    exact notMem_empty _ h
  choose A hA hi using own
  choose B hB hj using opp
  refine ⟨τ,A,B,?_,hA,hB,fun i j h => hi i (fun ti => hj j ⟨i,ti,h⟩)⟩
  intro i j
  rw [eq,eq]
  exact best.bal _ _

end BDel
open BDel

theorem balanced_ef_one_one_binary (n m : ℕ) (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, ∃ l h : ℝ, l ≤ h ∧ ∀ S, v i S = l ∨ v i S = h) :
    ∃ (σ : Fin m → Fin n) (X Y : Fin n → Finset (Fin m)),
      (∀ i j : Fin n, (bundle_of σ i).card ≤ (bundle_of σ j).card + 1) ∧
      (∀ i, X i ⊆ bundle_of σ i ∧ (X i).card ≤ 1) ∧
      (∀ j, Y j ⊆ bundle_of σ j ∧ (Y j).card ≤ 1) ∧
      ∀ i j, v i (bundle_of σ j \ Y j) ≤ v i (bundle_of σ i \ X i) := by
  classical
  choose l h le val using hv
  obtain ⟨σ,A,B,bal,own,opp,imp⟩ := separator (fun i S => v i S = h i) hn
  refine ⟨σ,fun i => bundle_of σ i \ A i,fun j => bundle_of σ j \ B j,bal,
    fun i => ⟨sdiff_subset,(own i).2⟩,fun j => ⟨sdiff_subset,(opp j).2⟩,?_⟩
  intro i j
  change v i (bundle_of σ j \ (bundle_of σ j \ B j)) ≤ v i (bundle_of σ i \ (bundle_of σ i \ A i))
  rw [Finset.sdiff_sdiff_eq_self (opp j).1,Finset.sdiff_sdiff_eq_self (own i).1]
  rcases val i (B j) with e|e
  · rw [e]
    rcases val i (A i) with t|t
    · exact t.ge
    exact (le i).trans t.ge
  exact le_of_eq (e.trans (imp i j e).symm)
