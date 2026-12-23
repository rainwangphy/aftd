import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsFiveOrThreePairs
import AFTD.Kb.GameTheoryEconomics.MmsFiveStars
import AFTD.Kb.GameTheoryEconomics.MmsPackFamily
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsPerm
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualFull
import AFTD.Kb.GameTheoryEconomics.MmsProtectedCut
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsAppend
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsMono
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsSplit
import AFTD.Kb.GameTheoryEconomics.MmsFiveSixClassPacking
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_five_or_eight

Topic: fair_division   Node: 062a3cde99ce

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

For five agents with five disjoint classes each carrying monotone self-dual rules, call a win a winning subset within a single class. Either five wins of distinct agents or eight wins allowing repetitions of agents can be packed pairwise disjointly.
-/

namespace EightCertificate
open HalfCertificate
variable {m d r s u t : ℕ} {W : Agents m} {C : Grid m d} {U V M N : Finset (Fin m)} {L K : List Slot}

def missed {m : ℕ} (W : Agents m) : Prop :=
  (¬ mms_pack_slots W ∅ Finset.univ goal) ∧
  (∀ L : List Slot, L.length = 8 → ¬ mms_pack_slots W ∅ Finset.univ L) ∧
  ∀ i, ¬ mms_pack_slots W ∅ Finset.univ (List.replicate 6 (i,false))

def blocked (d r : ℕ) (L : List Slot) : Prop :=
  ∀ {m : ℕ} {W : Agents m} {C : Grid m d}, mms_cut_blocks W C →
    missed W → ∀ {U}, reserve C r U → ¬ mms_pack_slots W U Finset.univ L

theorem permuteMissed (bad : missed W) (f : Fin 5 → Fin 5) (hf : Function.Injective f)
    : missed (W ∘ f) := by
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have ep : (change f goal).Perm goal := Equiv.Perm.ofFn_comp_perm e (fun x => (x,false))
  refine ⟨fun hh => bad.1 (mms_pack_slots_perm ep ((packChange f).mp hh)),?_,?_⟩
  · intro L hL p
    exact bad.2.1 (change f L) (by simpa only [change,List.length_map] using hL) ((packChange f).mp p)
  · intro i p
    exact bad.2.2 (f i) ((packChange f).mp p)

theorem useRule (p : blocked d r L) (f : Fin 5 → Fin 5)
    (ns os : List ℕ) (h1 : check (change f L) K ns = true)
    (_h2 : check goal (change f goal) os = true)
    (hf : ∀ a b, f a = f b → a = b) (hr : r = 0 ∨ f 4 = 4 ∧ r ≤ t) : blocked d t K := by
  intro m W C h bad U hu hk
  have h' : mms_cut_blocks (W ∘ f) (C ∘ f) := fun i => h (f i)
  apply p h' (permuteMissed bad f (fun {a b} => hf a b)) (U := U)
    _ ((packChange f).mpr (checked h1 hk))
  rcases hr with he | ⟨he,hle⟩
  · subst r; exact zeroReserve
  · simpa only [reserve,Function.comp_apply,he] using smaller hu hle

theorem fork (L K : List Slot) (i : Fin 5) (k p l j : ℕ) (b c : Bool)
    (hL : b = true ∨ c = true → ∀ a ∈ L, a.2 = true)
    (hK : 0 < p → ∀ a ∈ K, a.2 = true)
    (hs : s ≤ t) (hr : r ≤ t) (hu : (if c then r else 0) + u ≤ t)
    (hl : k + l ≤ d + 1) (hj : p + j ≤ d + 1)
    (f : blocked d r (L ++ (List.replicate p (i,true) ++ List.replicate (k-p) (i,false))))
    (g : blocked d s (K ++ List.replicate l (i,b)))
    (a : blocked d u (K ++ List.replicate j (i,c))) : blocked d t (L ++ K) := by
  intro m W C h bad U res pack
  obtain ⟨X,Y,_,_,hxy,hx,hy,dx,dy⟩ := mms_pack_slots_split pack
  have ex : ∃ A B : Finset (Fin m), A ⊆ U ∧ B ⊆ U ∧ (c = true → Disjoint A B) ∧
      reserve C r A ∧ reserve C u B := by
    cases c with
    | false => exact ⟨U,U,Finset.Subset.refl _,Finset.Subset.refl _,by simp,
        smaller res hr, smaller res (by simpa using hu)⟩
    | true =>
      obtain ⟨A,B,ha,hb,hab,ra,rb⟩ := divide h res (show r+u ≤ t by simpa using hu)
      exact ⟨A,B,ha,hb,fun _ => hab,ra,rb⟩
  obtain ⟨A,B,ha,hb,hab,ra,rb⟩ := ex
  rcases mms_protected_cut h i X A k p l j hl hj with h1 | h2 | ⟨hp,h3⟩
  · exact f h bad ra (assemble (mms_pack_slots_mono hx (Finset.Subset.refl _) ha)
      h1 Finset.disjoint_sdiff)
  · exact g h bad (smaller res hs) (assemble hy
      (h2 U b (fun e => dx (hL (Or.inl e)))) hxy.symm)
  · have hd : Disjoint Y (X ∪ A) :=
      Finset.disjoint_union_right.mpr ⟨hxy.symm, Disjoint.mono_right ha (dy (hK hp))⟩
    exact a h bad rb (assemble (mms_pack_slots_mono hy (Finset.Subset.refl _) hb)
      (h3 B c (fun e => Finset.disjoint_union_left.mpr
        ⟨Disjoint.mono_right hb (dx (hL (Or.inr e))),hab e⟩)) hd)


theorem start (d : ℕ) : blocked d 0 goal := by
  intro m W C h bad U _ hg
  exact bad.1 (mms_pack_slots_mono hg (Finset.Subset.refl _) (Finset.empty_subset _))

theorem overlay (L K D : List Slot)
    (hp : ∀ a ∈ L, a.2 = true)
    (p : blocked d 0 ((L ++ K) ++ [(4,false)]))
    (q : blocked d 0 ((L ++ D) ++ [(4,false)])) : blocked d 1 (L ++ (K ++ D)) := by
  intro m W C h bad U res pack
  obtain ⟨J,hJ,hj⟩ := res
  obtain ⟨j,hmem⟩ := Finset.card_pos.mp (show 0 < J.card from hJ)
  obtain ⟨X,Y,_,_,hxy,hx,hy,dx,_⟩ := mms_pack_slots_split pack
  have xd := Disjoint.mono_right (hj j hmem) (dx hp)
  obtain ⟨P,Q,hP,hQ,hpq,hk,hd,_,_⟩ := mms_pack_slots_split hy
  rcases (h 4).2 j P with hl | hr
  · have hz : mms_pack_slots W U (C 4 j ∩ P) [(4,false)] :=
      ⟨_,Finset.Subset.refl _,hl,by simp,trivial⟩
    exact q h bad zeroReserve (assemble (mms_pack_slots_append hx hd (Disjoint.mono_right hQ hxy)) hz
      (Finset.disjoint_union_left.mpr ⟨Disjoint.mono_right Finset.inter_subset_left xd,
        Disjoint.mono_right Finset.inter_subset_right hpq.symm⟩))
  · have hz : mms_pack_slots W U (C 4 j \ P) [(4,false)] :=
      ⟨_,Finset.Subset.refl _,hr,by simp,trivial⟩
    exact p h bad zeroReserve (assemble (mms_pack_slots_append hx hk (Disjoint.mono_right hP hxy)) hz
      (Finset.disjoint_union_left.mpr ⟨Disjoint.mono_right Finset.sdiff_subset xd,Finset.disjoint_sdiff⟩))

theorem capStart (L : List Slot) (hle : L.length = 8) : blocked 5 0 L := by
  intro m W C h bad U res hg
  exact bad.2.1 L hle (mms_pack_slots_mono hg (Finset.Subset.refl _) (Finset.empty_subset _))

theorem useClass (L : List Slot) (hp : ∀ a ∈ L, a.2 = true)
    (p : blocked d 0 (L ++ [(4,false)])) : blocked d 1 L := by
  have pp : blocked d 0 ((L ++ []) ++ [(4,false)]) := by
    intro m W C h bad U hr
    rw [List.append_nil]
    exact p h bad hr
  intro m W C h bad U hr
  have he := overlay (d := d) L [] [] hp pp pp h bad hr
  simp only [List.append_nil] at he
  exact he

theorem cross (L K : List Slot) (i : Fin 5)
    (hL : ∀ a ∈ L, a.2 = true) (hK : ∀ a ∈ K, a.2 = true)
    (p : blocked 5 1 (L ++ ((i,true) :: List.replicate 4 (i,false))))
    (q : blocked 5 1 (L ++ List.replicate 3 (i,true)))
    (a : blocked 5 1 (K ++ ((i,true) :: List.replicate 2 (i,false))))
    (b : blocked 5 0 (K ++ List.replicate 5 (i,false))) :
    blocked 5 1 (L ++ K) := by
  intro m W C h bad U res pack
  obtain ⟨X,Y,_,_,hxy,hx,hy,dx,dy⟩ := mms_pack_slots_split pack
  have hd : Disjoint Y (X ∪ U) := Finset.disjoint_union_right.mpr ⟨hxy.symm,dy hK⟩
  let Z := Finset.univ \ (X ∪ U)
  have hxz : Disjoint X Z := Disjoint.mono_left Finset.subset_union_left Finset.disjoint_sdiff
  have hzu : Disjoint Z U := Disjoint.mono_right Finset.subset_union_right Finset.disjoint_sdiff.symm
  have hz : Finset.univ \ Z = X ∪ U := by
    ext x
    simp [Z]
  rcases mms_protected_cut h i X U 5 1 1 5 (by decide) (by decide) with p1 | p2 | ⟨_,p3⟩
  · exact p h bad res (assemble hx p1 Finset.disjoint_sdiff)
  · rcases mms_protected_cut h i Z U 3 1 3 5 (by decide) (by decide) with q1 | q2 | ⟨_,q3⟩
    · rw [hz] at q1
      exact a h bad res (assemble hy q1 hd)
    · exact q h bad res (assemble hx (q2 U true (fun _ => hzu)) hxz)
    · exact bad.2.2 i (assemble (p2 ∅ false (by simp)) (q3 ∅ false (by simp))
        (Finset.disjoint_union_right.mpr ⟨hxz,dx hL⟩))
  · exact b h bad zeroReserve (assemble hy (p3 U false (by simp)) hd)


private theorem proof0 : blocked 5 0 [(0,false),(1,false),(2,false),(3,false),(4,false)] :=
  start 5

private theorem proof1 : blocked 5 1 [(1,true),(2,true),(3,true),(0,false),(0,false)] :=
  overlay [(1,true),(2,true),(3,true)] [(0,false)] [(0,false)] (by decide)
    (useRule proof0 ![0, 1, 2, 3, 4] [3, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof0 ![0, 1, 2, 3, 4] [3, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide) (by decide))

private theorem proof2 : blocked 5 0 [(0,false),(0,false),(0,false),(0,false),(0,false),(1,false),(1,false),(1,false)] :=
  capStart [(0,false),(0,false),(0,false),(0,false),(0,false),(1,false),(1,false),(1,false)] (by decide)

private theorem proof3 : blocked 5 0 [(0,false),(0,false),(0,false),(0,false),(0,false),(1,false),(1,false),(1,false)] :=
  (useRule proof2 ![0, 1, 2, 3, 4] [0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide) (by decide))

private theorem proof4 : blocked 5 1 [(0,true),(1,false),(1,false),(2,true),(0,true),(0,true),(0,true)] :=
  fork (r := 1) (s := 0) (u := 0) [(0,true),(1,false),(1,false),(2,true)] [(0,true),(0,true),(0,true)] 3 1 1 5 5 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof1 ![1, 0, 2, 3, 4] [0, 2, 2, 0, 0] [1, 0, 0, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof3 ![3, 0, 1, 2, 4] [3, 3, 3, 3, 3, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof3 ![3, 0, 1, 2, 4] [3, 3, 3, 3, 3, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))

private theorem proof5 : blocked 5 1 [(0,false),(0,false),(1,true),(0,true),(1,true),(2,true)] :=
  fork (r := 1) (s := 1) (u := 1) [(0,false),(0,false),(1,true)] [(0,true),(1,true),(2,true)] 3 4 4 2 2 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof4 ![3, 0, 1, 2, 4] [3, 0, 0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))

private theorem proof6 : blocked 5 1 [(0,true),(1,true),(2,true),(3,true)] :=
  useClass [(0,true),(1,true),(2,true),(3,true)] (by decide)
    (useRule proof0 ![0, 1, 2, 3, 4] [0, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide) (by decide))

private theorem proof7 : blocked 5 1 [(0,true),(1,true),(2,true),(0,true),(0,true),(0,true)] :=
  fork (r := 1) (s := 0) (u := 0) [(0,true),(1,true),(2,true)] [(0,true),(0,true),(0,true)] 3 1 1 5 5 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof6 ![0, 1, 2, 3, 4] [0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof3 ![3, 0, 1, 2, 4] [3, 3, 3, 3, 3, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof3 ![3, 0, 1, 2, 4] [3, 3, 3, 3, 3, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))

private theorem proof8 : blocked 5 1 [(0,true),(1,true),(0,true),(1,true),(2,true)] :=
  fork (r := 1) (s := 1) (u := 1) [(0,true),(1,true)] [(0,true),(1,true),(2,true)] 3 4 4 2 2 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof7 ![3, 0, 1, 2, 4] [2, 0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))

private theorem proof9 : blocked 5 0 [(0,false),(0,false),(0,false),(0,false),(1,false),(1,false),(1,false),(2,false)] :=
  capStart [(0,false),(0,false),(0,false),(0,false),(1,false),(1,false),(1,false),(2,false)] (by decide)

private theorem proof10 : blocked 5 0 [(0,false),(0,false),(0,false),(0,false),(1,false),(1,false),(1,false),(2,false)] :=
  (useRule proof9 ![0, 1, 2, 3, 4] [0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide) (by decide))

private theorem proof11 : blocked 5 1 [(0,true),(1,true),(2,true),(0,false),(0,false),(0,false),(1,false)] :=
  fork (r := 1) (s := 0) (u := 0) [(0,true),(1,true),(2,true)] [(0,false),(0,false),(0,false),(1,false)] 3 2 0 4 4 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof10 ![3, 0, 1, 2, 4] [4, 4, 4, 4, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof10 ![3, 0, 1, 2, 4] [4, 4, 4, 4, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))

private theorem proof12 : blocked 5 0 [(0,false),(0,false),(0,false),(0,false),(0,false),(1,false),(1,false),(2,false)] :=
  capStart [(0,false),(0,false),(0,false),(0,false),(0,false),(1,false),(1,false),(2,false)] (by decide)

private theorem proof13 : blocked 5 0 [(0,false),(0,false),(0,false),(0,false),(0,false),(1,false),(1,false),(2,false)] :=
  (useRule proof12 ![0, 1, 2, 3, 4] [0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide) (by decide))

private theorem proof14 : blocked 5 1 [(0,true),(0,true),(1,true),(0,true),(0,true),(1,true)] :=
  fork (r := 1) (s := 1) (u := 0) [(0,true),(0,true),(1,true)] [(0,true),(0,true),(1,true)] 2 4 1 2 5 true false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof11 ![2, 0, 1, 3, 4] [3, 0, 1, 1, 1, 1, 0] [1, 1, 0, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof8 ![0, 2, 1, 3, 4] [0, 2, 0, 1, 0] [0, 1, 0, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof13 ![2, 0, 1, 3, 4] [3, 3, 3, 3, 3, 0, 0, 0] [1, 1, 0, 0, 0] rfl rfl (by decide) (by decide))

private theorem proof15 : blocked 5 1 [(0,true),(0,true),(0,true),(1,true),(2,true)] :=
  fork (r := 1) (s := 1) (u := 1) [(0,true),(0,true)] [(0,true),(1,true),(2,true)] 3 4 4 2 2 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof14 ![3, 0, 1, 2, 4] [2, 2, 0, 1, 1, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))

private theorem proof16 : blocked 5 0 [(0,false),(0,false),(0,false),(0,false),(1,false),(1,false),(1,false),(1,false)] :=
  capStart [(0,false),(0,false),(0,false),(0,false),(1,false),(1,false),(1,false),(1,false)] (by decide)

private theorem proof17 : blocked 5 0 [(0,false),(0,false),(0,false),(0,false),(1,false),(1,false),(1,false),(1,false)] :=
  (useRule proof16 ![0, 1, 2, 3, 4] [0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide) (by decide))

private theorem proof18 : blocked 5 1 [(0,false),(0,false),(0,false),(0,false),(0,true),(1,true),(2,true)] :=
  fork (r := 0) (s := 1) (u := 1) [(0,false),(0,false),(0,false),(0,false)] [(0,true),(1,true),(2,true)] 3 4 0 2 2 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof17 ![0, 3, 1, 2, 4] [0, 0, 0, 0, 0, 0, 0, 0] [0, 1, 1, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))

private theorem proof19 : blocked 5 1 [(0,true),(1,true),(0,true),(0,true),(1,true)] :=
  cross [(0,true),(1,true)] [(0,true),(0,true),(1,true)] 2 (by decide) (by decide)
    (useRule proof18 ![2, 0, 1, 3, 4] [3, 3, 3, 3, 2, 0, 0] [1, 1, 0, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof15 ![2, 0, 1, 3, 4] [2, 2, 2, 0, 0] [1, 1, 0, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof5 ![2, 0, 1, 3, 4] [4, 4, 0, 2, 0, 0] [1, 1, 0, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof13 ![2, 0, 1, 3, 4] [3, 3, 3, 3, 3, 0, 0, 0] [1, 1, 0, 0, 0] rfl rfl (by decide) (by decide))

private theorem proof20 : blocked 5 2 [(0,true),(0,true),(0,true),(0,true)] :=
  fork (r := 1) (s := 1) (u := 1) [(0,true),(0,true)] [(0,true),(0,true)] 1 3 3 3 3 true true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof19 ![1, 0, 2, 3, 4] [2, 0, 1, 1, 0] [1, 0, 0, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof19 ![1, 0, 2, 3, 4] [2, 0, 1, 1, 0] [1, 0, 0, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof19 ![1, 0, 2, 3, 4] [2, 0, 1, 1, 0] [1, 0, 0, 0, 0] rfl rfl (by decide) (by decide))



variable {C : Grid m 5}

theorem fourBlocked (h : mms_cut_blocks W C) (bad : missed W) {i j : Fin 5} (hne : i ≠ j)
    {x y : Fin 5} (hxy : x ≠ y) :
    ¬ mms_pack_slots W (C j x ∪ C j y) Finset.univ (List.replicate 4 (i,true)) := by
  let e := Equiv.swap (0 : Fin 5) i
  let f := e.trans (Equiv.swap (e 4) j)
  have e0 : e 0 = i := by simp [e]
  have e4 : i ≠ e 4 := e0 ▸ e.injective.ne (by decide : (0 : Fin 5) ≠ 4)
  have f0 : f 0 = i := by
    change Equiv.swap (e 4) j (e 0) = i
    rw [e0,Equiv.swap_apply_of_ne_of_ne e4 hne]
  have f4 : f 4 = j := by simp [f]
  have res : reserve (C ∘ f) 2 (C j x ∪ C j y) := by
    refine ⟨{x,y},by simp [hxy],?_⟩
    intro k hk
    simp only [Function.comp_apply,f4]
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  intro pack
  apply proof20 (W := W ∘ f) (C := C ∘ f) (fun z => h (f z))
    (permuteMissed bad f f.injective) res
  apply (packChange f).mpr
  simpa only [change,List.map_cons,List.map_nil,f0] using
    (show mms_pack_slots W (C j x ∪ C j y) Finset.univ
      [(i,true),(i,true),(i,true),(i,true)] from pack)

theorem twoInside (h : mms_cut_blocks W C) (bad : missed W) {i j : Fin 5} (hne : i ≠ j)
    {x y : Fin 5} (hxy : x ≠ y) :
    ∃ S T : Finset (Fin m), S ⊆ C j x ∪ C j y ∧ T ⊆ C j x ∪ C j y ∧
      W i S ∧ W i T ∧ Disjoint S T := by
  let U := C j x ∪ C j y
  let M := Finset.univ \ U
  rcases mms_protected_cut h i M ∅ 2 0 4 0 (by decide) (by decide) with p | p | ⟨hn,_⟩
  · have he : Finset.univ \ M = U := by ext z; simp [M]
    rw [he] at p
    obtain ⟨S,hs,hw,_,T,ht,hv,_⟩ := p
    exact ⟨S,T,hs,ht.trans Finset.sdiff_subset,hw,hv,Finset.disjoint_left.mpr
      fun _ hu he => (Finset.mem_sdiff.mp (ht he)).2 hu⟩
  · exact (fourBlocked h bad hne hxy (mms_pack_slots_mono
      (p U true (fun _ => Finset.disjoint_sdiff.symm))
      (Finset.subset_univ _) (Finset.Subset.refl _))).elim
  · omega


end EightCertificate

namespace EightCertificate
open HalfCertificate
variable {m : ℕ} {W : Agents m} {C : Grid m 5}

theorem centers (h : mms_cut_blocks W C) (hs : PivotCertificate.simple W C) (bad : missed W)
    {i j : Fin 5} (hne : i ≠ j) :
    ∃ f : Fin 5 → Fin 5, Function.Injective f ∧
      ∀ k y, f k ≠ y → ∃ T, T ⊆ C i k ∧ T ⊆ C j (f k) ∪ C j y ∧ W i T := by
  classical
  let S := fun k x => Finset.univ.filter (fun y => x ≠ y ∧
    ∃ T, T ⊆ C i k ∧ T ⊆ C j x ∪ C j y ∧ W i T)
  have hn (k x) : x ∉ S k x := by simp [S]
  have sym (k x y) (hy : y ∈ S k x) : x ∈ S k y := by
    obtain ⟨_,ne,T,ht,ht',hw⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne.symm,T,ht,by rw [Finset.union_comm]; exact ht',hw⟩
  have hit (k x y u v) (hy : y ∈ S k x) (hv : v ∈ S k u) :
      x = u ∨ x = v ∨ y = u ∨ y = v := by
    obtain ⟨_,_,A,ha,hA,wa⟩ := Finset.mem_filter.mp hy
    obtain ⟨_,_,B,hb,hB,wb⟩ := Finset.mem_filter.mp hv
    by_contra! no
    exact hs.2 i k A B ha hb wa wb (Disjoint.mono hA hB
      (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨(h j).1 no.1,(h j).1 no.2.1⟩,
         Finset.disjoint_union_right.mpr ⟨(h j).1 no.2.2.1,(h j).1 no.2.2.2⟩⟩))
  have two (x y) (he : x ≠ y) : ∃ k l, k ≠ l ∧ y ∈ S k x ∧ y ∈ S l x := by
    obtain ⟨A,B,hA,hB,wa,wb,hd⟩ := twoInside h bad hne he
    obtain ⟨k,hk⟩ := hs.1 i A wa
    obtain ⟨l,hl⟩ := hs.1 i B wb
    refine ⟨k,l,fun eq => hs.2 i l A B (eq ▸ hk) hl wa wb hd,?_,?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,A,hk,hA,wa⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,B,hl,hB,wb⟩
  obtain ⟨f,hf,hw⟩ := mms_five_stars S hn sym hit two
  exact ⟨f,hf,fun k y ne => (Finset.mem_filter.mp (hw k y ne)).2.2⟩

theorem supports (h : mms_cut_blocks W C) (hs : PivotCertificate.simple W C) (bad : missed W)
    {i j : Fin 5} (hne : i ≠ j) (P : Finset (Fin 5)) (hp : P.card = 3) :
    ∃ k ∈ P, ∃ A ⊆ C i k, W j A := by
  classical
  by_contra no
  obtain ⟨f,hf,hw⟩ := centers h hs bad hne
  have hsmall : (Finset.univ \ P).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ P),hp]
    simp
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp
    (show 1 < (Finset.univ \ P).card by omega)
  have aux (z : Fin 5) : ∃ e, e ∉ P ∧ z ≠ e := by
    by_cases he : z = a
    · exact ⟨b,(Finset.mem_sdiff.mp hb).2,he ▸ hab⟩
    · exact ⟨a,(Finset.mem_sdiff.mp ha).2,he⟩
  choose g hg hn using aux
  choose F hF hsF wF using fun z => hw z (f (g z)) (hf.ne (hn z))
  let G := fun x => C j (f x) \ C i x
  have wG (x) (hx : x ∈ P) : W j (G x) := by
    rcases (h j).2 (f x) (C i x) with w | w
    · exact (no ⟨x,hx,_,Finset.inter_subset_right,w⟩).elim
    · exact w
  let M := Finset.univ.biUnion F
  have mp : mms_pack_slots W ∅ M (List.replicate 5 (i,false)) := by
    refine mms_pack_family.mpr ⟨F,fun x => ⟨?_,wF x⟩,?_⟩
    · exact fun _ ht => Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,ht⟩
    · exact fun x y e => Disjoint.mono (hF x) (hF y) ((h i).1 e)
  have off (x) (hx : x ∈ P) : G x ⊆ Finset.univ \ M := by
    intro t ht
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    intro hm
    obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨hj,hi⟩ := Finset.mem_sdiff.mp ht
    rcases Finset.mem_union.mp (hsF z hz) with h1 | h2
    · by_cases e : x = z
      · subst z
        exact hi (hF x hz)
      exact Finset.disjoint_left.mp ((h j).1 (hf.ne e)) hj h1
    · exact Finset.disjoint_left.mp ((h j).1 (hf.ne (show x ≠ g z from
        fun e => hg z (e ▸ hx)))) hj h2
  have gp : mms_pack_slots W ∅ (Finset.univ \ M) (List.replicate 3 (j,false)) := by
    let e := P.orderEmbOfFin hp
    have he (x) : e x ∈ P := P.orderEmbOfFin_mem hp x
    refine mms_pack_family.mpr ⟨fun x => G (e x),fun x => ⟨off _ (he x), wG _ (he x)⟩,?_⟩
    exact fun x y ne => Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset
      ((h j).1 (hf.ne (e.injective.ne ne)))
  exact bad.2.1 _ (by simp : (List.replicate 5 (i,false) ++ List.replicate 3 (j,false)).length = 8)
    (assemble mp gp Finset.disjoint_sdiff)

theorem impossible (h : mms_cut_blocks W C) (hs : PivotCertificate.simple W C) (bad : missed W) :
    False := by
  classical
  let B := C 4
  have get (j : Fin 5) (hj : (4 : Fin 5) ≠ j) (P : Finset (Fin 5)) (hp : 3 ≤ P.card) :
      ∃ k ∈ P, ∃ A ⊆ B k, W j A := by
    obtain ⟨Q,hQ,ht⟩ := Finset.exists_subset_card_eq hp
    obtain ⟨k,hk,p⟩ := supports h hs bad hj Q ht
    exact ⟨k,hQ hk,p⟩
  obtain ⟨a,_,X,hX,wX⟩ := get 0 (by decide) Finset.univ (by simp)
  obtain ⟨b,hb,Y,hY,wY⟩ := get 1 (by decide) (Finset.univ.erase a) (by simp)
  have ba := (Finset.mem_erase.mp hb).1
  let Q := (Finset.univ.erase a).erase b
  have hQ : Q.card = 3 := by
    dsimp [Q]
    rw [Finset.card_erase_of_mem hb]
    simp
  obtain ⟨c,hc,Z,hZ,wZ⟩ := get 2 (by decide) Q hQ.ge
  have cb := (Finset.mem_erase.mp hc).1
  have ca := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
  have hrem : (Q.erase c).card = 2 := by rw [Finset.card_erase_of_mem hc,hQ]
  obtain ⟨d,hd,e,he,de⟩ := Finset.one_lt_card.mp
    (show 1 < (Q.erase c).card by omega)
  obtain ⟨A,D,hA,hD,wA,wD,ad⟩ := twoInside h bad (by decide : (3 : Fin 5) ≠ 4) de
  have tail : mms_pack_slots W ∅ (B d ∪ B e) [(3,false),(4,false)] := by
    rcases (h 4).2 d A with hw | hw
    · refine ⟨D,hD,wD,by simp, B d ∩ A,?_,hw,by simp,trivial⟩
      intro x hx
      obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h1,Finset.disjoint_left.mp ad h2⟩
    · exact ⟨A,hA,wA,by simp, B d \ A,
        Finset.sdiff_subset_sdiff Finset.subset_union_left (Finset.Subset.refl _),hw,by simp,trivial⟩
  let U := B a ∪ B b ∪ B c
  have off (t) (ht : t ∈ Q.erase c) : Disjoint U (B t) := by
    obtain ⟨tc,ht⟩ := Finset.mem_erase.mp ht
    obtain ⟨tb,ht⟩ := Finset.mem_erase.mp ht
    have ta := (Finset.mem_erase.mp ht).1
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨(h 4).1 ta.symm,(h 4).1 tb.symm⟩,(h 4).1 tc.symm⟩
  have dis : Disjoint U (B d ∪ B e) := Finset.disjoint_union_right.mpr ⟨off d hd,off e he⟩
  have head : mms_pack_slots W ∅ U [(0,false),(1,false),(2,false)] := by
    have xy := mms_pack_slots_append (PivotCertificate.oneSlot wX) (PivotCertificate.oneSlot wY)
      (Disjoint.mono hX hY ((h 4).1 ba.symm))
    have xyz := mms_pack_slots_append xy (PivotCertificate.oneSlot wZ)
      (Disjoint.mono (Finset.union_subset_union hX hY) hZ
        (Finset.disjoint_union_left.mpr ⟨(h 4).1 ca.symm,(h 4).1 cb.symm⟩))
    exact mms_pack_slots_mono xyz (Finset.union_subset_union
      (Finset.union_subset_union hX hY) hZ) (Finset.Subset.refl _)
  exact bad.1 (assemble head tail dis)

end EightCertificate

theorem mms_five_or_eight {m : ℕ}
    {C : Fin 5 → Fin 5 → Finset (Fin m)} {R : Fin 5 → Fin 5 → Finset (Fin m) → Prop}
    (hc : ∀ i, Pairwise (fun j k => Disjoint (C i j) (C i k)))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j)) :
    let W := fun i S => ∃ j, S ⊆ C i j ∧ R i j S
    mms_pack_slots W ∅ Finset.univ [(0,false),(1,false),(2,false),(3,false),(4,false)] ∨
    ∃ T : Fin 8 → Fin 5, mms_pack_slots W ∅ Finset.univ (List.ofFn fun z => (T z,false)) := by
  classical
  intro W
  have h : mms_cut_blocks W C := by
    refine fun i => ⟨hc i,fun j S => ?_⟩
    by_cases he : R i j (C i j \ S)
    · exact Or.inr ⟨j,Finset.sdiff_subset,he⟩
    · exact Or.inl ⟨j,Finset.inter_subset_left,
        (mms_self_dual_local (hr i j) S).mpr (((hr i j).2 S).mpr he)⟩
  have support (i S) (hw : W i S) : ∃ j, S ⊆ C i j := by
    obtain ⟨j,hj,_⟩ := hw
    exact ⟨j,hj⟩
  have own (i j S) (hS : S ⊆ C i j) (hw : W i S) : R i j S := by
    obtain ⟨k,hk,he⟩ := hw
    by_cases hne : j = k
    · exact hne ▸ he
    have hd : Disjoint S S := Disjoint.mono hS hk (hc i hne)
    have hz : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun _ hx => Finset.disjoint_left.mp hd hx hx)
    subst S
    exact ((mms_self_dual_full (hr i k)).1 he).elim
  have hs : PivotCertificate.simple W C := by
    refine ⟨support,?_⟩
    intro i j S T hS hT hw hv hd
    apply ((hr i j).2 S).mp (own i j S hS hw)
    exact (hr i j).1 T _ (fun _ hx => Finset.mem_sdiff.mpr
      ⟨hT hx,Finset.disjoint_left.mp hd.symm hx⟩) (own i j T hT hv)
  by_contra no
  apply EightCertificate.impossible h hs
  refine ⟨fun p => no (Or.inl p),?_,?_⟩
  · intro L hl p
    have forget (K : List (Fin 5 × Bool)) (M) (pk : mms_pack_slots W ∅ M K) :
        ∃ T : Fin K.length → Fin 5, mms_pack_slots W ∅ M (List.ofFn fun z => (T z,false)) := by
      induction K generalizing M with
      | nil => exact ⟨Fin.elim0,trivial⟩
      | cons a K ih =>
        obtain ⟨S,hS,wS,_,hl'⟩ := pk
        obtain ⟨T,hT⟩ := ih _ hl'
        refine ⟨Fin.cons a.1 T,?_⟩
        rw [List.ofFn_succ]
        simpa only [Fin.cons_zero,Fin.cons_succ,mms_pack_slots] using
          (show mms_pack_slots W ∅ M ((a.1,false) :: List.ofFn fun z => (T z,false)) from
            ⟨S,hS,wS,by simp,hT⟩)
    apply no
    right
    have he := forget L Finset.univ p
    rwa [hl] at he
  intro i pack
  obtain ⟨F,hF,hd⟩ := mms_pack_family.mp pack
  choose f hf using fun j => support i (F j) (hF j).2
  have inj : Function.Injective f := by
    intro j k e
    by_contra he
    exact hs.2 i (f k) (F j) (F k) (e ▸ hf j) (hf k) (hF j).2 (hF k).2 (hd he)
  have := Fintype.card_le_of_injective f inj
  simp at this
