import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsFiveSixClassPacking
import AFTD.Kb.GameTheoryEconomics.MmsPackFamily
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsPerm
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualFull
import AFTD.Kb.GameTheoryEconomics.MmsProtectedCut
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsAppend
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsMono
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsSplit
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots

/-!
# mms_five_or_three_pairs

Topic: fair_division   Node: 28c58d667e42

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

Suppose each of five agents has five pairwise disjoint classes of goods and a monotone self-dual rule for each class. A win is a winning subset of a single class of its agent. There are disjoint wins for the five agents, or there are six mutually disjoint wins giving two to each of three distinct agents.
-/

namespace PivotCertificate
open HalfCertificate
variable {m d r s u t : ℕ} {W : Agents m} {C : Grid m d} {U V M N : Finset (Fin m)} {L K : List Slot}

def double (i j k : Fin 5) : List Slot :=
  [(i,false),(i,false),(j,false),(j,false),(k,false),(k,false)]

def missed {m : ℕ} (W : Agents m) : Prop :=
  (¬ mms_pack_slots W ∅ Finset.univ goal) ∧
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k → ¬ mms_pack_slots W ∅ Finset.univ (double i j k)) ∧
  ∀ i, ¬ mms_pack_slots W ∅ Finset.univ (List.replicate 6 (i,false))

def blocked (d r : ℕ) (L : List Slot) : Prop :=
  ∀ {m : ℕ} {W : Agents m} {C : Grid m d}, mms_cut_blocks W C →
    missed W → ∀ {U}, reserve C r U → ¬ mms_pack_slots W U Finset.univ L

theorem permuteMissed (bad : missed W) (f : Fin 5 → Fin 5) (hf : Function.Injective f)
    : missed (W ∘ f) := by
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have ep : (change f goal).Perm goal := Equiv.Perm.ofFn_comp_perm e (fun x => (x,false))
  refine ⟨fun hh => bad.1 (mms_pack_slots_perm ep ((packChange f).mp hh)),?_,?_⟩
  · intro i j k hij hik hjk p
    exact bad.2.1 (f i) (f j) (f k) (hf.ne hij) (hf.ne hik) (hf.ne hjk) ((packChange f).mp p)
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

theorem doubleStart (d : ℕ) : blocked d 0 (double 0 1 2) := by
  intro m W C h bad U res hg
  exact bad.2.1 0 1 2 (by decide) (by decide) (by decide)
    (mms_pack_slots_mono hg (Finset.Subset.refl _) (Finset.empty_subset _))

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

private theorem proof2 : blocked 5 0 [(0,false),(0,false),(1,false),(1,false),(2,false),(2,false)] :=
  doubleStart 5

private theorem proof3 : blocked 5 0 [(0,false),(0,false),(1,false),(1,false),(2,false),(2,false)] :=
  (useRule proof2 ![0, 1, 2, 3, 4] [0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide) (by decide))

private theorem proof4 : blocked 5 0 [(0,false),(1,false),(2,false),(3,false),(0,false),(0,false),(1,false),(1,false)] :=
  fork (r := 0) (s := 0) (u := 0) [(0,false),(1,false),(2,false),(3,false)] [(0,false),(0,false),(1,false),(1,false)] 4 1 0 2 2 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof0 ![0, 1, 2, 3, 4] [0, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof2 ![0, 1, 4, 2, 3] [0, 0, 0, 0, 0, 0] [0, 0, 1, 1, 0] rfl rfl (by decide) (by decide))
    (useRule proof2 ![0, 1, 4, 2, 3] [0, 0, 0, 0, 0, 0] [0, 0, 1, 1, 0] rfl rfl (by decide) (by decide))

private theorem proof5 : blocked 5 0 [(0,false),(0,false),(1,false),(1,false),(0,false),(0,false),(0,false),(1,false),(2,false)] :=
  fork (r := 0) (s := 0) (u := 0) [(0,false),(0,false),(1,false),(1,false)] [(0,false),(0,false),(0,false),(1,false),(2,false)] 3 2 0 3 3 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof2 ![0, 1, 3, 2, 4] [0, 0, 0, 0, 0, 0] [0, 0, 1, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof4 ![0, 3, 1, 2, 4] [0, 4, 2, 2, 0, 0, 0, 0] [0, 1, 1, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof4 ![0, 3, 1, 2, 4] [0, 4, 2, 2, 0, 0, 0, 0] [0, 1, 1, 0, 0] rfl rfl (by decide) (by decide))

private theorem proof6 : blocked 5 0 [(0,false),(0,false),(0,false),(1,false),(0,false),(1,false),(2,false),(3,false)] :=
  fork (r := 0) (s := 0) (u := 0) [(0,false),(0,false),(0,false),(1,false)] [(0,false),(1,false),(2,false),(3,false)] 4 5 0 1 1 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof5 ![4, 0, 1, 2, 3] [4, 4, 0, 0, 2, 2, 2, 0, 0] [1, 1, 1, 1, 0] rfl rfl (by decide) (by decide))
    (useRule proof0 ![0, 1, 2, 3, 4] [0, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof0 ![0, 1, 2, 3, 4] [0, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide) (by decide))

private theorem proof7 : blocked 5 0 [(0,false),(0,false),(0,false),(0,false),(1,false),(1,false),(2,false),(3,false)] :=
  (useRule proof6 ![0, 1, 2, 3, 4] [0, 0, 0, 1, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide) (by decide))

private theorem proof8 : blocked 5 0 [(0,false),(0,false),(1,false),(1,false),(0,false),(0,false),(1,false),(2,false)] :=
  fork (r := 0) (s := 0) (u := 0) [(0,false),(0,false),(1,false),(1,false)] [(0,false),(0,false),(1,false),(2,false)] 3 2 0 4 4 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof3 ![0, 1, 3, 2, 4] [0, 0, 0, 0, 0, 0] [0, 0, 1, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof7 ![3, 0, 1, 2, 4] [4, 4, 4, 4, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof7 ![3, 0, 1, 2, 4] [4, 4, 4, 4, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))

private theorem proof9 : blocked 5 0 [(0,false),(0,false),(1,false),(1,false),(0,false),(0,false),(0,false),(1,false)] :=
  fork (r := 0) (s := 0) (u := 0) [(0,false),(0,false),(1,false),(1,false)] [(0,false),(0,false),(0,false),(1,false)] 2 2 0 4 4 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof3 ![0, 1, 2, 3, 4] [0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof8 ![2, 0, 1, 3, 4] [4, 4, 0, 0, 2, 2, 0, 0] [1, 1, 0, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof8 ![2, 0, 1, 3, 4] [4, 4, 0, 0, 2, 2, 0, 0] [1, 1, 0, 0, 0] rfl rfl (by decide) (by decide))

private theorem proof10 : blocked 5 1 [(0,true),(1,false),(1,false),(2,true),(0,true),(0,true),(0,true)] :=
  fork (r := 1) (s := 0) (u := 0) [(0,true),(1,false),(1,false),(2,true)] [(0,true),(0,true),(0,true)] 3 1 1 5 5 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof1 ![1, 0, 2, 3, 4] [0, 2, 2, 0, 0] [1, 0, 0, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof9 ![3, 0, 1, 2, 4] [3, 3, 0, 0, 1, 1, 1, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof9 ![3, 0, 1, 2, 4] [3, 3, 0, 0, 1, 1, 1, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))

private theorem proof11 : blocked 5 1 [(0,false),(0,false),(1,true),(0,true),(1,true),(2,true)] :=
  fork (r := 1) (s := 1) (u := 1) [(0,false),(0,false),(1,true)] [(0,true),(1,true),(2,true)] 3 4 4 2 2 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof10 ![3, 0, 1, 2, 4] [3, 0, 0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))

private theorem proof12 : blocked 5 0 [(0,false),(0,false),(1,false),(1,false),(0,false),(0,false),(1,false),(1,false)] :=
  fork (r := 0) (s := 0) (u := 0) [(0,false),(0,false),(1,false),(1,false)] [(0,false),(0,false),(1,false),(1,false)] 2 2 0 2 2 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof3 ![0, 1, 2, 3, 4] [0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof3 ![0, 1, 2, 3, 4] [0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof3 ![0, 1, 2, 3, 4] [0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide) (by decide))

private theorem proof13 : blocked 5 1 [(0,false),(0,false),(0,false),(0,false),(0,true),(1,true),(2,true)] :=
  fork (r := 0) (s := 1) (u := 1) [(0,false),(0,false),(0,false),(0,false)] [(0,true),(1,true),(2,true)] 3 4 0 2 2 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof12 ![0, 3, 1, 2, 4] [0, 0, 2, 2, 0, 0, 0, 0] [0, 1, 1, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))

private theorem proof14 : blocked 5 1 [(0,true),(1,true),(2,true),(3,true)] :=
  useClass [(0,true),(1,true),(2,true),(3,true)] (by decide)
    (useRule proof0 ![0, 1, 2, 3, 4] [0, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide) (by decide))

private theorem proof15 : blocked 5 1 [(0,true),(1,true),(0,true),(1,true),(2,true)] :=
  fork (r := 1) (s := 1) (u := 1) [(0,true),(1,true)] [(0,true),(1,true),(2,true)] 3 5 1 1 2 true false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof13 ![3, 0, 1, 2, 4] [3, 3, 3, 3, 2, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof14 ![0, 1, 2, 3, 4] [0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))

private theorem proof16 : blocked 5 1 [(0,true),(1,true),(2,true),(0,false),(0,false),(0,false),(1,false)] :=
  fork (r := 1) (s := 0) (u := 0) [(0,true),(1,true),(2,true)] [(0,false),(0,false),(0,false),(1,false)] 3 2 0 4 4 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof8 ![3, 0, 1, 2, 4] [4, 4, 0, 0, 2, 2, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof8 ![3, 0, 1, 2, 4] [4, 4, 0, 0, 2, 2, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))

private theorem proof17 : blocked 5 0 [(0,false),(0,false),(1,false),(1,false),(0,false),(0,false),(0,false),(2,false)] :=
  fork (r := 0) (s := 0) (u := 0) [(0,false),(0,false),(1,false),(1,false)] [(0,false),(0,false),(0,false),(2,false)] 3 2 0 4 4 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof3 ![0, 1, 3, 2, 4] [0, 0, 0, 0, 0, 0] [0, 0, 1, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof8 ![3, 0, 2, 1, 4] [4, 4, 0, 0, 2, 2, 0, 0] [1, 2, 1, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof8 ![3, 0, 2, 1, 4] [4, 4, 0, 0, 2, 2, 0, 0] [1, 2, 1, 0, 0] rfl rfl (by decide) (by decide))

private theorem proof18 : blocked 5 1 [(0,true),(0,true),(1,true),(0,true),(0,true),(1,true)] :=
  fork (r := 1) (s := 1) (u := 0) [(0,true),(0,true),(1,true)] [(0,true),(0,true),(1,true)] 2 4 1 2 5 true false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof16 ![2, 0, 1, 3, 4] [3, 0, 1, 1, 1, 1, 0] [1, 1, 0, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof15 ![0, 2, 1, 3, 4] [0, 2, 0, 1, 0] [0, 1, 0, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof17 ![2, 0, 1, 3, 4] [3, 3, 0, 0, 1, 1, 1, 0] [1, 1, 0, 0, 0] rfl rfl (by decide) (by decide))

private theorem proof19 : blocked 5 1 [(0,true),(0,true),(0,true),(1,true),(2,true)] :=
  fork (r := 1) (s := 1) (u := 1) [(0,true),(0,true)] [(0,true),(1,true),(2,true)] 3 4 4 2 2 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof18 ![3, 0, 1, 2, 4] [2, 2, 0, 1, 1, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide) (by decide))

private theorem proof20 : blocked 5 1 [(0,true),(1,true),(0,true),(0,true),(1,true)] :=
  cross [(0,true),(1,true)] [(0,true),(0,true),(1,true)] 2 (by decide) (by decide)
    (useRule proof13 ![2, 0, 1, 3, 4] [3, 3, 3, 3, 2, 0, 0] [1, 1, 0, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof19 ![2, 0, 1, 3, 4] [2, 2, 2, 0, 0] [1, 1, 0, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof11 ![2, 0, 1, 3, 4] [4, 4, 0, 2, 0, 0] [1, 1, 0, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof17 ![2, 0, 1, 3, 4] [3, 3, 0, 0, 1, 1, 1, 0] [1, 1, 0, 0, 0] rfl rfl (by decide) (by decide))

private theorem proof21 : blocked 5 2 [(0,true),(0,true),(0,true),(0,true)] :=
  fork (r := 1) (s := 1) (u := 1) [(0,true),(0,true)] [(0,true),(0,true)] 1 3 3 3 3 true true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof20 ![1, 0, 2, 3, 4] [2, 0, 1, 1, 0] [1, 0, 0, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof20 ![1, 0, 2, 3, 4] [2, 0, 1, 1, 0] [1, 0, 0, 0, 0] rfl rfl (by decide) (by decide))
    (useRule proof20 ![1, 0, 2, 3, 4] [2, 0, 1, 1, 0] [1, 0, 0, 0, 0] rfl rfl (by decide) (by decide))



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
  apply proof21 (W := W ∘ f) (C := C ∘ f) (fun z => h (f z))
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

def simple (W : Agents m) (C : Grid m 5) : Prop :=
  (∀ i S, W i S → ∃ k, S ⊆ C i k) ∧
  ∀ i k S T, S ⊆ C i k → T ⊆ C i k → W i S → W i T → ¬ Disjoint S T

theorem separate (h : mms_cut_blocks W C) (hs : simple W C) {i : Fin 5}
    {X Y Z : Finset (Fin m)} (wx : W i X) (wy : W i Y) (wz : W i Z)
    (hd : Disjoint Y Z) : Disjoint X Y ∨ Disjoint X Z := by
  obtain ⟨a,ha⟩ := hs.1 i X wx
  obtain ⟨b,hb⟩ := hs.1 i Y wy
  obtain ⟨c,hc⟩ := hs.1 i Z wz
  by_cases e : a = b
  · subst b
    exact Or.inr (Disjoint.mono ha hc ((h i).1 (fun e =>
      hs.2 i a Y Z hb (e ▸ hc) wy wz hd)))
  · exact Or.inl (Disjoint.mono ha hb ((h i).1 e))

theorem oneSlot {S : Finset (Fin m)} {i : Fin 5} (hw : W i S) :
    mms_pack_slots W ∅ S [(i,false)] :=
  ⟨S,Finset.Subset.refl _,hw,by simp,trivial⟩

theorem findThird {i j : Fin 5} : ∃ k : Fin 5, i ≠ k ∧ j ≠ k := by
  revert i j
  decide

theorem singleInside (h : mms_cut_blocks W C) (hs : simple W C) (bad : missed W)
    {i j x : Fin 5} (hne : i ≠ j) :
    ∃ k S, S ⊆ C i x ∧ S ⊆ C j k ∧ W i S := by
  classical
  by_contra no
  obtain ⟨l,hli,hlj⟩ := findThird (i := i) (j := j)
  let e := Equiv.swap (0 : Fin 5) x
  let R := fun k => C i (e k)
  have hR : Pairwise (fun a b => Disjoint (R a) (R b)) :=
    fun _ _ hne => (h i).1 (e.injective.ne hne)
  have er : R 0 = C i x := by simp [R,e]
  obtain ⟨D,E,hD,hE,wD,wE,dDE⟩ := twoInside h bad hli.symm
    (e.injective.ne (by decide : (1 : Fin 5) ≠ 2))
  obtain ⟨S,T,hS,hT,wS,wT,dST⟩ := twoInside h bad hne.symm
    (e.injective.ne (by decide : (3 : Fin 5) ≠ 4))
  have mid : ∃ Y V : Finset (Fin m), Y ⊆ R 3 ∪ R 4 ∧ V ⊆ R 4 ∧
      W j Y ∧ W i V ∧ Disjoint Y V := by
    rcases (h i).2 (e 4) S with hw | hw
    · exact ⟨T,R 4 ∩ S,hT,Finset.inter_subset_left,wT,hw,
        Disjoint.mono_right Finset.inter_subset_right dST.symm⟩
    · exact ⟨S,R 4 \ S,hS,Finset.sdiff_subset,wS,hw,Finset.disjoint_sdiff⟩
  obtain ⟨Y,V,hY,hV,wY,wV,dYV⟩ := mid
  obtain ⟨P,Q,hP,hQ,wP,wQ,dPQ⟩ := twoInside h bad hne.symm
    (e.injective.ne (by decide : (0 : Fin 5) ≠ 3))
  have left : ∃ X : Finset (Fin m), X ⊆ R 0 ∪ R 3 ∧ W j X ∧ Disjoint Y X := by
    rcases separate h hs wY wP wQ dPQ with hd | hd
    · exact ⟨P,hP,wP,hd⟩
    · exact ⟨Q,hQ,wQ,hd⟩
  obtain ⟨X,hX,wX,dYX⟩ := left
  obtain ⟨k,hk⟩ := hs.1 j X wX
  have wU : W i (R 0 \ X) := ((h i).2 (e 0) X).resolve_left
    (fun hw => no ⟨k,R 0 ∩ X,er ▸ Finset.inter_subset_left,
      Finset.inter_subset_right.trans hk,hw⟩)
  have join (a b c : Fin 5) (hab : a ≠ b) (hac : a ≠ c) : Disjoint (R a) (R b ∪ R c) :=
    Finset.disjoint_union_right.mpr ⟨hR hab,hR hac⟩
  let U := R 0 \ X
  have dUV : Disjoint U V := Disjoint.mono Finset.sdiff_subset hV (hR (by decide))
  have d0 : Disjoint (U ∪ V) (X ∪ Y) := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_sdiff.symm,Disjoint.mono Finset.sdiff_subset hY (join 0 3 4 (by decide) (by decide))⟩,
      Finset.disjoint_union_right.mpr ⟨Disjoint.mono hV hX (join 4 0 3 (by decide) (by decide)),dYV.symm⟩⟩
  have d1 : Disjoint (U ∪ V ∪ (X ∪ Y)) (D ∪ E) := by
    have dd : D ∪ E ⊆ R 1 ∪ R 2 := Finset.union_subset hD hE
    have d (a : Fin 5) (ha : a ≠ 1) (hb : a ≠ 2) : Disjoint (R a) (R 1 ∪ R 2) :=
      join a 1 2 ha hb
    exact Disjoint.mono_right dd (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨Disjoint.mono_left Finset.sdiff_subset (d 0 (by decide) (by decide)),
         Disjoint.mono_left hV (d 4 (by decide) (by decide))⟩,
       Finset.disjoint_union_left.mpr
        ⟨Disjoint.mono_left hX (Finset.disjoint_union_left.mpr
          ⟨d 0 (by decide) (by decide),d 3 (by decide) (by decide)⟩),
         Disjoint.mono_left hY (Finset.disjoint_union_left.mpr
          ⟨d 3 (by decide) (by decide),d 4 (by decide) (by decide)⟩)⟩⟩)
  have up := mms_pack_slots_append (oneSlot wU) (oneSlot wV) dUV
  have xp := mms_pack_slots_append (oneSlot wX) (oneSlot wY) dYX.symm
  have dp := mms_pack_slots_append (oneSlot wD) (oneSlot wE) dDE
  exact bad.2.1 i j l hne hli hlj (assemble (mms_pack_slots_append up xp d0) dp d1)

theorem everyRow (h : mms_cut_blocks W C) (hs : simple W C) (bad : missed W)
    {i j : Fin 5} (hne : i ≠ j) (x : Fin 5) : ∃ S ⊆ C j x, W i S := by
  classical
  by_contra no
  have two (y : Fin 5) (hy : x ≠ y) :
      mms_pack_slots W ∅ (C j y) [(i,false),(i,false)] := by
    obtain ⟨S,T,hS,hT,wS,wT,hd⟩ := twoInside h bad hne hy
    obtain ⟨a,ha⟩ := hs.1 i S wS
    obtain ⟨b,hb⟩ := hs.1 i T wT
    have hab : a ≠ b := fun e => hs.2 i b S T (e ▸ ha) hb wS wT hd
    have shrink (L : Finset (Fin m)) (z : Fin 5) (hw : W i L)
        (hL : L ⊆ C j x ∪ C j y) (hz : L ⊆ C i z) :
        ∃ S, S ⊆ C j y ∧ S ⊆ C i z ∧ W i S := by
      obtain ⟨k,X,hX,hk,hw'⟩ := singleInside (x := z) h hs bad hne
      have hx : x ≠ k := fun e => no ⟨X,e ▸ hk,hw'⟩
      by_cases he : y = k
      · exact ⟨X,he ▸ hk,hX,hw'⟩
      have d : Disjoint L X := Disjoint.mono hL hk
        (Finset.disjoint_union_left.mpr ⟨(h j).1 hx,(h j).1 he⟩)
      exact (hs.2 i z L X hz hX hw hw' d).elim
    obtain ⟨U,hu,ha',wu⟩ := shrink S a wS hS ha
    obtain ⟨V,hv,hb',wv⟩ := shrink T b wT hT hb
    exact mms_pack_slots_mono
      (mms_pack_slots_append (oneSlot wu) (oneSlot wv) (Disjoint.mono ha' hb' ((h i).1 hab)))
      (Finset.union_subset hu hv) (Finset.Subset.refl _)
  let e := Equiv.swap (0 : Fin 5) x
  have hne' (i : Fin 5) (hi : 0 ≠ i) : x ≠ e i := by
    simpa only [show e 0 = x by simp [e]] using e.injective.ne hi
  have a := two (e 1) (hne' _ (by decide))
  have b := two (e 2) (hne' _ (by decide))
  have c := two (e 3) (hne' _ (by decide))
  apply bad.2.2 i
  exact assemble (mms_pack_slots_append a b ((h j).1 (e.injective.ne (by decide)))) c
    (Finset.disjoint_union_left.mpr
      ⟨(h j).1 (e.injective.ne (by decide)),(h j).1 (e.injective.ne (by decide))⟩)

theorem impossible (h : mms_cut_blocks W C) (hs : simple W C) (bad : missed W) : False := by
  have all (i : Fin 5) : ∃ S ⊆ C 4 i, W i S := by
    by_cases he : i = 4
    · subst i
      rcases (h 4).2 4 ∅ with hw | hw
      · exact ⟨_,Finset.inter_subset_left,hw⟩
      · exact ⟨_,Finset.sdiff_subset,hw⟩
    · exact everyRow h hs bad he i
  choose S hS wS using all
  have hd : Pairwise (fun a b => Disjoint (S a) (S b)) :=
    fun _ _ he => Disjoint.mono (hS _) (hS _) ((h 4).1 he)
  have aux (L : List (Fin 5)) (M : Finset (Fin m))
      (hn : L.Nodup) (hm : ∀ i ∈ L, S i ⊆ M) :
      mms_pack_slots W ∅ M (L.map fun i => (i,false)) := by
    induction L generalizing M with
    | nil => trivial
    | cons a L ih =>
      obtain ⟨ha,hl⟩ := List.nodup_cons.mp hn
      refine ⟨S a,hm a (List.mem_cons_self ..),wS a,by simp,ih _ hl ?_⟩
      intro i hi x hx
      exact Finset.mem_sdiff.mpr ⟨hm i (List.mem_cons_of_mem _ hi) hx,
        Finset.disjoint_left.mp (hd (show i ≠ a from fun e => ha (e ▸ hi))) hx⟩
  exact bad.1 (aux [0,1,2,3,4] Finset.univ (by decide) (fun _ _ => Finset.subset_univ _))

end PivotCertificate

theorem mms_five_or_three_pairs {m : ℕ}
    {C : Fin 5 → Fin 5 → Finset (Fin m)} {R : Fin 5 → Fin 5 → Finset (Fin m) → Prop}
    (hc : ∀ i, Pairwise (fun j k => Disjoint (C i j) (C i k)))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j)) :
    let W := fun i S => ∃ j, S ⊆ C i j ∧ R i j S
    mms_pack_slots W ∅ Finset.univ [(0,false),(1,false),(2,false),(3,false),(4,false)] ∨
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ mms_pack_slots W ∅ Finset.univ
      [(i,false),(i,false),(j,false),(j,false),(k,false),(k,false)] := by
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
  apply PivotCertificate.impossible h hs
  refine ⟨fun p => no (Or.inl p),fun i j k hij hik hjk p =>
    no (Or.inr ⟨i,j,k,hij,hik,hjk,p⟩),?_⟩
  intro i pack
  obtain ⟨F,hF,hd⟩ := mms_pack_family.mp pack
  choose f hf using fun j => support i (F j) (hF j).2
  have inj : Function.Injective f := by
    intro j k e
    by_contra he
    exact hs.2 i (f k) (F j) (F k) (e ▸ hf j) (hf k) (hF j).2 (hF k).2 (hd he)
  have := Fintype.card_le_of_injective f inj
  simp at this
