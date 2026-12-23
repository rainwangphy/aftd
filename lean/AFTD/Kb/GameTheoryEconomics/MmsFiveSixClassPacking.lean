import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsSplit
import AFTD.Kb.GameTheoryEconomics.MmsProtectedCut
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsAppend
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsMono

/-!
# mms_five_six_class_packing

Topic: fair_division   Node: bbf5e535aeb0

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

For five types with six pairwise disjoint cut classes each, one winning set of each type can be chosen simultaneously, all five disjoint.
-/

namespace HalfCertificate
abbrev Slot := Fin 5 × Bool
abbrev Agents (m : ℕ) := Fin 5 → Finset (Fin m) → Prop
abbrev Grid (m d : ℕ) := Fin 5 → Fin d → Finset (Fin m)
def goal : List Slot := [(0,false),(1,false),(2,false),(3,false),(4,false)]
def reserve {m d : ℕ} (C : Grid m d) (r : ℕ) (U : Finset (Fin m)) : Prop :=
  ∃ J : Finset (Fin d), r ≤ J.card ∧ ∀ j ∈ J, C 4 j ⊆ U

def rulesOut (d r : ℕ) (L : List Slot) : Prop :=
  ∀ {m : ℕ} {W : Agents m} {C : Grid m d}, mms_cut_blocks W C →
    ¬ mms_pack_slots W ∅ Finset.univ goal →
    ∀ {U}, reserve C r U → ¬ mms_pack_slots W U Finset.univ L

variable {m d r s u t : ℕ} {W : Agents m} {C : Grid m d} {U V M N : Finset (Fin m)} {L K : List Slot}

theorem zeroReserve : reserve C 0 U := ⟨∅, Nat.zero_le _, by simp⟩

theorem smaller (h : reserve C t U) (hr : r ≤ t) : reserve C r U := by
  obtain ⟨J,hJ,hc⟩ := h
  exact ⟨J, hr.trans hJ,hc⟩

theorem divide (h : mms_cut_blocks W C) (hr : reserve C t U) (hs : r + s ≤ t) :
    ∃ A B : Finset (Fin m), A ⊆ U ∧ B ⊆ U ∧ Disjoint A B ∧ reserve C r A ∧ reserve C s B := by
  obtain ⟨J,hJ,hc⟩ := hr
  obtain ⟨I,hI,hi⟩ := Finset.exists_subset_card_eq (show r ≤ J.card by omega)
  have incl (D) (hd : D ⊆ J) : (D.biUnion (C 4)) ⊆ U := by
    intro x hx
    obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
    exact hc a (hd ha) hx
  have qual (D : Finset (Fin d)) (a) (ha : a ≤ D.card) : reserve C a (D.biUnion (C 4)) :=
    ⟨D, ha, fun i hi _ he => Finset.mem_biUnion.mpr ⟨i,hi,he⟩⟩
  refine ⟨_,_,incl I hI, incl (J \ I) Finset.sdiff_subset, ?_, qual I r hi.ge,
    qual (J \ I) s (by have := Finset.le_card_sdiff I J; omega)⟩
  rw [Finset.disjoint_biUnion_left]
  intro i h_i
  rw [Finset.disjoint_biUnion_right]
  intro j hj
  exact (h 4).1 (fun e => (Finset.mem_sdiff.mp hj).2 (e ▸ h_i))

theorem packSwap {a b : Slot}
    (h : mms_pack_slots W U M (a::b::L)) : mms_pack_slots W U M (b::a::L) := by
  rcases a with ⟨i,v⟩
  rcases b with ⟨j,w⟩
  obtain ⟨X,hx,hv,hd,Y,hy,hw,he,hl⟩ := h
  refine ⟨Y,hy.trans Finset.sdiff_subset,hw,he,X,?_,hv,hd,?_⟩
  · exact fun _ hh => Finset.mem_sdiff.mpr ⟨hx hh, fun h' => (Finset.mem_sdiff.mp (hy h')).2 hh⟩
  · exact mms_pack_slots_mono hl (by intro x; simp only [Finset.mem_sdiff]; tauto) (Finset.Subset.refl _)

def pull : ℕ → List Slot → Option (Slot × List Slot)
  | _, [] => none
  | 0, a::l => some (a,l)
  | n+1, a::l => (pull n l).map fun p => (p.1,a::p.2)

theorem pullSound {n : ℕ} {a : Slot} (he : pull n L = some (a,K))
    (h : mms_pack_slots W U M L) : mms_pack_slots W U M (a :: K) := by
  induction L generalizing n K M with
  | nil => simp [pull] at he
  | cons b L ih =>
    cases n with
    | zero =>
      simp only [pull, Option.some.injEq, Prod.mk.injEq] at he
      rcases he with ⟨rfl,rfl⟩
      exact h
    | succ n =>
      cases e : pull n L with
      | none => simp [pull,e] at he
      | some p =>
        rcases p with ⟨i,D⟩
        simp only [pull,e,Option.map_some,Option.some.injEq,Prod.mk.injEq] at he
        rcases he with ⟨rfl,rfl⟩
        apply packSwap
        rcases b with ⟨j,v⟩
        obtain ⟨S,hs,hw,hd,hk⟩ := h
        exact ⟨S,hs,hw,hd,ih e hk⟩

def check : List Slot → List Slot → List ℕ → Bool
  | [], _, _ => true
  | _::_, _, [] => false
  | (i,b)::ls, ks, n::ns =>
    match pull n ks with
    | none => false
    | some ((j,c),ts) => (i == j) && (!b || c) && check ls ts ns

theorem checked {ns : List ℕ} (he : check L K ns = true)
    (h : mms_pack_slots W U M K) : mms_pack_slots W U M L := by
  induction L generalizing ns K M with
  | nil => trivial
  | cons a l ih =>
    rcases a with ⟨i,b⟩
    cases ns with
    | nil => simp [check] at he
    | cons n ns =>
      cases hp : pull n K with
      | none => simp [check,hp] at he
      | some p =>
        rcases p with ⟨⟨j,c⟩,ts⟩
        simp only [check,hp,Bool.and_eq_true,beq_iff_eq] at he
        rcases he with ⟨⟨rfl,hbc⟩,ht⟩
        obtain ⟨S,hs,hw,hd,hk⟩ := pullSound hp h
        exact ⟨S,hs,hw,fun hh => hd (by simpa [hh] using hbc),ih ht hk⟩

def change (f : Fin 5 → Fin 5) (l : List Slot) := l.map fun a => (f a.1,a.2)
theorem packChange (f : Fin 5 → Fin 5) :
    mms_pack_slots (W ∘ f) U M L ↔ mms_pack_slots W U M (change f L) := by
  induction L generalizing M with
  | nil => rfl
  | cons a L ih =>
    rcases a with ⟨i,b⟩
    simp only [mms_pack_slots,change,List.map_cons,Function.comp_apply]
    simpa only [change] using (show (∃ S ⊆ M, W (f i) S ∧ (b = true → Disjoint S U) ∧
        mms_pack_slots (W ∘ f) U (M \ S) L) ↔
      (∃ S ⊆ M, W (f i) S ∧ (b = true → Disjoint S U) ∧
        mms_pack_slots W U (M \ S) (change f L)) by simp only [ih])

theorem useRule (p : rulesOut d r L) (f : Fin 5 → Fin 5)
    (ns os : List ℕ) (h1 : check (change f L) K ns = true)
    (h2 : check goal (change f goal) os = true)
    (hr : r = 0 ∨ f 4 = 4 ∧ r ≤ t) : rulesOut d t K := by
  intro m W C h bad U hu hk
  have h' : mms_cut_blocks (W ∘ f) (C ∘ f) := fun i => h (f i)
  apply p h' (fun hh => bad (checked h2 ((packChange f).mp hh))) (U := U)
    _ ((packChange f).mpr (checked h1 hk))
  rcases hr with he | ⟨he,hle⟩
  · subst r; exact zeroReserve
  · simpa only [reserve,Function.comp_apply,he] using smaller hu hle

theorem assemble (a : mms_pack_slots W U M L) (b : mms_pack_slots W U N K)
    (hd : Disjoint M N) : mms_pack_slots W U Finset.univ (L ++ K) :=
  mms_pack_slots_mono (mms_pack_slots_append a b hd) (Finset.subset_univ _) (Finset.Subset.refl _)

theorem fork (L K : List Slot) (i : Fin 5) (k p l j : ℕ) (b c : Bool)
    (hL : b = true ∨ c = true → ∀ a ∈ L, a.2 = true)
    (hK : 0 < p → ∀ a ∈ K, a.2 = true)
    (hs : s ≤ t) (hr : r ≤ t) (hu : (if c then r else 0) + u ≤ t)
    (hl : k + l ≤ d + 1) (hj : p + j ≤ d + 1)
    (f : rulesOut d r (L ++ (List.replicate p (i,true) ++ List.replicate (k-p) (i,false))))
    (g : rulesOut d s (K ++ List.replicate l (i,b)))
    (a : rulesOut d u (K ++ List.replicate j (i,c))) : rulesOut d t (L ++ K) := by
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

theorem start (d : ℕ) : rulesOut d 0 goal := by
  intro m W C h bad U _ hg
  exact bad (mms_pack_slots_mono hg (Finset.Subset.refl _) (Finset.empty_subset _))

theorem overlay (L K D : List Slot)
    (hp : ∀ a ∈ L, a.2 = true)
    (p : rulesOut d 0 ((L ++ K) ++ [(4,false)]))
    (q : rulesOut d 0 ((L ++ D) ++ [(4,false)])) : rulesOut d 1 (L ++ (K ++ D)) := by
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

theorem finish (p : rulesOut d d []) (h : mms_cut_blocks W C) :
    mms_pack_slots W ∅ Finset.univ goal := by
  by_contra bad
  have hs : reserve C d Finset.univ :=
    ⟨Finset.univ,by simp,fun _ _ => Finset.subset_univ _⟩
  exact p h bad hs trivial

private theorem proof0 : rulesOut 6 0 [(0,false),(1,false),(2,false),(3,false),(4,false)] :=
  start 6

private theorem proof1 : rulesOut 6 1 [(1,true),(2,true),(3,true),(0,false),(0,false)] :=
  overlay [(1,true),(2,true),(3,true)] [(0,false)] [(0,false)] (by decide)
    (useRule proof0 ![0, 1, 2, 3, 4] [3, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide))
    (useRule proof0 ![0, 1, 2, 3, 4] [3, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide))

private theorem proof2 : rulesOut 6 1 [(2,true),(3,true),(0,false),(1,false),(0,false),(1,false)] :=
  overlay [(2,true),(3,true)] [(0,false),(1,false)] [(0,false),(1,false)] (by decide)
    (useRule proof0 ![0, 1, 2, 3, 4] [2, 2, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide))
    (useRule proof0 ![0, 1, 2, 3, 4] [2, 2, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide))

private theorem proof3 : rulesOut 6 1 [(3,true),(0,false),(1,false),(2,false),(0,false),(1,false),(2,false)] :=
  overlay [(3,true)] [(0,false),(1,false),(2,false)] [(0,false),(1,false),(2,false)] (by decide)
    (useRule proof0 ![0, 1, 2, 3, 4] [1, 1, 1, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide))
    (useRule proof0 ![0, 1, 2, 3, 4] [1, 1, 1, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide))

private theorem proof4 : rulesOut 6 0 [(0,false),(1,false),(2,false),(3,false),(0,false),(1,false),(2,false),(3,false)] :=
  fork (r := 0) (s := 0) (u := 0) [(0,false),(1,false),(2,false),(3,false)] [(0,false),(1,false),(2,false),(3,false)] 4 1 0 1 1 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof0 ![0, 1, 2, 3, 4] [0, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide))
    (useRule proof0 ![0, 1, 2, 3, 4] [0, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide))
    (useRule proof0 ![0, 1, 2, 3, 4] [0, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide))

private theorem proof5 : rulesOut 6 0 [(0,false),(0,false),(1,false),(1,false),(2,false),(2,false),(0,false),(0,false),(1,false),(1,false),(2,false),(2,false)] :=
  fork (r := 0) (s := 0) (u := 0) [(0,false),(0,false),(1,false),(1,false),(2,false),(2,false)] [(0,false),(0,false),(1,false),(1,false),(2,false),(2,false)] 3 2 0 2 2 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof4 ![0, 1, 2, 3, 4] [0, 1, 2, 3, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide))
    (useRule proof4 ![0, 1, 2, 3, 4] [0, 1, 2, 3, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide))
    (useRule proof4 ![0, 1, 2, 3, 4] [0, 1, 2, 3, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide))

private theorem proof6 : rulesOut 6 0 [(0,false),(1,false),(2,false),(3,false),(0,false),(0,false),(0,false),(0,false),(1,false),(1,false),(1,false),(1,false)] :=
  fork (r := 0) (s := 0) (u := 0) [(0,false),(1,false),(2,false),(3,false)] [(0,false),(0,false),(0,false),(0,false),(1,false),(1,false),(1,false),(1,false)] 4 1 0 4 4 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof0 ![0, 1, 2, 3, 4] [0, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide))
    (useRule proof5 ![0, 1, 4, 2, 3] [0, 0, 2, 2, 4, 4, 0, 0, 0, 0, 0, 0] [0, 0, 1, 1, 0] rfl rfl (by decide))
    (useRule proof5 ![0, 1, 4, 2, 3] [0, 0, 2, 2, 4, 4, 0, 0, 0, 0, 0, 0] [0, 0, 1, 1, 0] rfl rfl (by decide))

private theorem proof7 : rulesOut 6 0 [(0,false),(0,false),(0,false),(0,false),(0,false),(1,false),(2,false),(0,false),(1,false),(2,false),(3,false)] :=
  fork (r := 0) (s := 0) (u := 0) [(0,false),(0,false),(0,false),(0,false),(0,false),(1,false),(2,false)] [(0,false),(1,false),(2,false),(3,false)] 4 5 0 1 1 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof6 ![0, 4, 1, 2, 3] [0, 6, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0] [0, 1, 1, 1, 0] rfl rfl (by decide))
    (useRule proof0 ![0, 1, 2, 3, 4] [0, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide))
    (useRule proof0 ![0, 1, 2, 3, 4] [0, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide))

private theorem proof8 : rulesOut 6 0 [(0,false),(1,false),(2,false),(3,false),(0,false),(0,false),(1,false),(1,false),(2,false)] :=
  fork (r := 0) (s := 0) (u := 0) [(0,false),(1,false),(2,false),(3,false)] [(0,false),(0,false),(1,false),(1,false),(2,false)] 4 1 0 6 6 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof0 ![0, 1, 2, 3, 4] [0, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide))
    (useRule proof7 ![4, 0, 1, 2, 3] [5, 5, 5, 5, 5, 0, 1, 3, 0, 0, 0] [1, 1, 1, 1, 0] rfl rfl (by decide))
    (useRule proof7 ![4, 0, 1, 2, 3] [5, 5, 5, 5, 5, 0, 1, 3, 0, 0, 0] [1, 1, 1, 1, 0] rfl rfl (by decide))

private theorem proof9 : rulesOut 6 0 [(0,false),(0,false),(0,false),(1,false),(1,false),(2,false),(0,false),(0,false),(0,false),(1,false),(1,false),(2,false)] :=
  fork (r := 0) (s := 0) (u := 0) [(0,false),(0,false),(0,false),(1,false),(1,false),(2,false)] [(0,false),(0,false),(0,false),(1,false),(1,false),(2,false)] 3 3 0 3 3 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof8 ![0, 3, 1, 2, 4] [0, 5, 2, 3, 0, 0, 1, 1, 0] [0, 1, 1, 0, 0] rfl rfl (by decide))
    (useRule proof8 ![0, 3, 1, 2, 4] [0, 5, 2, 3, 0, 0, 1, 1, 0] [0, 1, 1, 0, 0] rfl rfl (by decide))
    (useRule proof8 ![0, 3, 1, 2, 4] [0, 5, 2, 3, 0, 0, 1, 1, 0] [0, 1, 1, 0, 0] rfl rfl (by decide))

private theorem proof10 : rulesOut 6 0 [(0,false),(1,false),(2,false),(3,false),(0,false),(0,false),(0,false),(0,false),(1,false),(1,false)] :=
  fork (r := 0) (s := 0) (u := 0) [(0,false),(1,false),(2,false),(3,false)] [(0,false),(0,false),(0,false),(0,false),(1,false),(1,false)] 4 1 0 6 6 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof0 ![0, 1, 2, 3, 4] [0, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide))
    (useRule proof9 ![4, 0, 1, 2, 3] [6, 6, 6, 0, 0, 2, 3, 3, 3, 0, 0, 0] [1, 1, 1, 1, 0] rfl rfl (by decide))
    (useRule proof9 ![4, 0, 1, 2, 3] [6, 6, 6, 0, 0, 2, 3, 3, 3, 0, 0, 0] [1, 1, 1, 1, 0] rfl rfl (by decide))

private theorem proof11 : rulesOut 6 0 [(0,false),(0,false),(0,false),(0,false),(0,false),(1,false),(1,false),(1,false),(2,false),(3,false)] :=
  (useRule proof10 ![0, 1, 2, 3, 4] [0, 4, 6, 6, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide))

private theorem proof12 : rulesOut 6 1 [(0,false),(0,false),(1,false),(1,false),(2,true),(0,false),(0,false),(0,false),(1,false),(2,false)] :=
  fork (r := 1) (s := 0) (u := 0) [(0,false),(0,false),(1,false),(1,false),(2,true)] [(0,false),(0,false),(0,false),(1,false),(2,false)] 3 2 0 5 5 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof3 ![0, 1, 3, 2, 4] [4, 0, 1, 2, 0, 0, 0] [0, 0, 1, 0, 0] rfl rfl (by decide))
    (useRule proof11 ![3, 0, 1, 2, 4] [5, 5, 5, 5, 5, 0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))
    (useRule proof11 ![3, 0, 1, 2, 4] [5, 5, 5, 5, 5, 0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))

private theorem proof13 : rulesOut 6 1 [(0,false),(0,false),(1,true),(2,true),(0,false),(0,false),(0,false),(1,true),(1,false)] :=
  fork (r := 1) (s := 1) (u := 1) [(0,false),(0,false),(1,true),(2,true)] [(0,false),(0,false),(0,false),(1,true),(1,false)] 3 2 0 5 5 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof2 ![0, 3, 1, 2, 4] [2, 2, 0, 1, 0, 0] [0, 1, 1, 0, 0] rfl rfl (by decide))
    (useRule proof12 ![3, 0, 1, 2, 4] [5, 5, 0, 0, 1, 2, 2, 2, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))
    (useRule proof12 ![3, 0, 1, 2, 4] [5, 5, 0, 0, 1, 2, 2, 2, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))

private theorem proof14 : rulesOut 6 1 [(0,false),(0,false),(1,true),(2,true),(0,false),(0,false),(1,true),(2,true)] :=
  fork (r := 1) (s := 1) (u := 1) [(0,false),(0,false),(1,true),(2,true)] [(0,false),(0,false),(1,true),(2,true)] 3 2 0 2 2 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof2 ![0, 3, 1, 2, 4] [2, 2, 0, 1, 0, 0] [0, 1, 1, 0, 0] rfl rfl (by decide))
    (useRule proof2 ![0, 3, 1, 2, 4] [2, 2, 0, 1, 0, 0] [0, 1, 1, 0, 0] rfl rfl (by decide))
    (useRule proof2 ![0, 3, 1, 2, 4] [2, 2, 0, 1, 0, 0] [0, 1, 1, 0, 0] rfl rfl (by decide))

private theorem proof15 : rulesOut 6 1 [(0,true),(0,true),(1,false),(1,false),(1,false),(1,false),(0,true),(0,true),(0,true),(1,true)] :=
  fork (r := 1) (s := 1) (u := 1) [(0,true),(0,true),(1,false),(1,false),(1,false),(1,false)] [(0,true),(0,true),(0,true),(1,true)] 2 2 2 5 5 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof14 ![1, 0, 2, 3, 4] [2, 2, 0, 3, 1, 1, 0, 0] [1, 0, 0, 0, 0] rfl rfl (by decide))
    (useRule proof13 ![2, 0, 1, 3, 4] [4, 4, 0, 2, 2, 2, 2, 0, 0] [1, 1, 0, 0, 0] rfl rfl (by decide))
    (useRule proof13 ![2, 0, 1, 3, 4] [4, 4, 0, 2, 2, 2, 2, 0, 0] [1, 1, 0, 0, 0] rfl rfl (by decide))

private theorem proof16 : rulesOut 6 1 [(0,true),(0,false),(0,false),(0,false),(0,false),(0,true),(1,true),(2,true)] :=
  fork (r := 1) (s := 1) (u := 1) [(0,true),(0,false),(0,false),(0,false),(0,false)] [(0,true),(1,true),(2,true)] 3 5 5 2 2 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof15 ![3, 0, 1, 2, 4] [5, 5, 1, 1, 1, 1, 1, 1, 1, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))

private theorem proof17 : rulesOut 6 1 [(0,true),(1,true),(2,true),(0,true),(1,true),(2,true)] :=
  fork (r := 1) (s := 1) (u := 1) [(0,true),(1,true),(2,true)] [(0,true),(1,true),(2,true)] 3 2 0 2 2 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))

private theorem proof18 : rulesOut 6 1 [(0,true),(0,true),(1,true),(1,true),(0,true),(0,true),(1,true),(1,true)] :=
  fork (r := 1) (s := 1) (u := 1) [(0,true),(0,true),(1,true),(1,true)] [(0,true),(0,true),(1,true),(1,true)] 2 2 2 4 4 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof17 ![0, 1, 2, 3, 4] [0, 1, 2, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide))
    (useRule proof14 ![2, 0, 1, 3, 4] [4, 4, 0, 1, 2, 2, 0, 0] [1, 1, 0, 0, 0] rfl rfl (by decide))
    (useRule proof14 ![2, 0, 1, 3, 4] [4, 4, 0, 1, 2, 2, 0, 0] [1, 1, 0, 0, 0] rfl rfl (by decide))

private theorem proof19 : rulesOut 6 1 [(0,true),(0,true),(0,true),(0,true),(0,true),(1,true),(2,true)] :=
  fork (r := 1) (s := 1) (u := 1) [(0,true),(0,true),(0,true),(0,true)] [(0,true),(1,true),(2,true)] 3 4 4 2 2 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof18 ![0, 3, 1, 2, 4] [0, 0, 2, 2, 0, 0, 0, 0] [0, 1, 1, 0, 0] rfl rfl (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))

private theorem proof20 : rulesOut 6 1 [(0,true),(1,true),(0,true),(1,true),(2,true)] :=
  fork (r := 1) (s := 1) (u := 1) [(0,true),(1,true)] [(0,true),(1,true),(2,true)] 3 5 5 2 2 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof19 ![3, 0, 1, 2, 4] [2, 2, 2, 2, 2, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))

private theorem proof21 : rulesOut 6 1 [(0,true),(0,true),(1,true),(0,true),(0,true),(0,true),(1,true)] :=
  fork (r := 1) (s := 1) (u := 1) [(0,true),(0,true),(1,true)] [(0,true),(0,true),(0,true),(1,true)] 2 2 2 5 5 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof20 ![0, 2, 1, 3, 4] [0, 2, 0, 1, 0] [0, 1, 0, 0, 0] rfl rfl (by decide))
    (useRule proof13 ![2, 0, 1, 3, 4] [4, 4, 0, 2, 2, 2, 2, 0, 0] [1, 1, 0, 0, 0] rfl rfl (by decide))
    (useRule proof13 ![2, 0, 1, 3, 4] [4, 4, 0, 2, 2, 2, 2, 0, 0] [1, 1, 0, 0, 0] rfl rfl (by decide))

private theorem proof22 : rulesOut 6 1 [(0,true),(0,true),(0,true),(1,true),(2,true)] :=
  fork (r := 1) (s := 1) (u := 1) [(0,true),(0,true)] [(0,true),(1,true),(2,true)] 3 5 5 2 2 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof21 ![3, 0, 1, 2, 4] [2, 2, 0, 1, 1, 1, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))

private theorem proof23 : rulesOut 6 1 [(0,true),(1,true),(0,true),(0,true),(0,true),(1,true)] :=
  fork (r := 1) (s := 1) (u := 1) [(0,true),(1,true)] [(0,true),(0,true),(0,true),(1,true)] 2 6 2 1 5 true false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof16 ![2, 0, 1, 3, 4] [2, 3, 3, 3, 3, 2, 0, 0] [1, 1, 0, 0, 0] rfl rfl (by decide))
    (useRule proof22 ![0, 1, 2, 3, 4] [0, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide))
    (useRule proof13 ![2, 0, 1, 3, 4] [4, 4, 0, 2, 2, 2, 2, 0, 0] [1, 1, 0, 0, 0] rfl rfl (by decide))

private theorem proof24 : rulesOut 6 1 [(0,true),(1,true),(2,false),(2,false),(0,true),(0,true),(1,true),(1,true)] :=
  fork (r := 1) (s := 1) (u := 1) [(0,true),(1,true),(2,false),(2,false)] [(0,true),(0,true),(1,true),(1,true)] 3 1 1 4 4 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof1 ![2, 0, 1, 3, 4] [0, 0, 2, 0, 0] [1, 1, 0, 0, 0] rfl rfl (by decide))
    (useRule proof14 ![3, 0, 1, 2, 4] [4, 4, 0, 1, 2, 2, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))
    (useRule proof14 ![3, 0, 1, 2, 4] [4, 4, 0, 1, 2, 2, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))

private theorem proof25 : rulesOut 6 1 [(0,true),(0,true),(0,true),(1,false),(1,false),(0,true),(0,true),(1,true),(1,true)] :=
  fork (r := 1) (s := 1) (u := 1) [(0,true),(0,true),(0,true),(1,false),(1,false)] [(0,true),(0,true),(1,true),(1,true)] 2 3 3 4 4 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof24 ![0, 2, 1, 3, 4] [0, 4, 2, 2, 0, 0, 0, 0] [0, 1, 0, 0, 0] rfl rfl (by decide))
    (useRule proof14 ![2, 0, 1, 3, 4] [4, 4, 0, 1, 2, 2, 0, 0] [1, 1, 0, 0, 0] rfl rfl (by decide))
    (useRule proof14 ![2, 0, 1, 3, 4] [4, 4, 0, 1, 2, 2, 0, 0] [1, 1, 0, 0, 0] rfl rfl (by decide))

private theorem proof26 : rulesOut 6 1 [(0,true),(0,true),(0,false),(0,false),(0,true),(1,true),(2,true)] :=
  fork (r := 1) (s := 1) (u := 1) [(0,true),(0,true),(0,false),(0,false)] [(0,true),(1,true),(2,true)] 3 5 5 2 2 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof25 ![3, 0, 1, 2, 4] [4, 4, 4, 2, 2, 2, 2, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))

private theorem proof27 : rulesOut 6 1 [(0,true),(1,true),(0,true),(0,true),(1,true),(1,true)] :=
  fork (r := 1) (s := 1) (u := 1) [(0,true),(1,true)] [(0,true),(0,true),(1,true),(1,true)] 2 5 3 2 4 true false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof26 ![2, 0, 1, 3, 4] [2, 2, 3, 3, 2, 0, 0] [1, 1, 0, 0, 0] rfl rfl (by decide))
    (useRule proof20 ![0, 1, 2, 3, 4] [0, 1, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide))
    (useRule proof14 ![2, 0, 1, 3, 4] [4, 4, 0, 1, 2, 2, 0, 0] [1, 1, 0, 0, 0] rfl rfl (by decide))

private theorem proof28 : rulesOut 6 2 [(0,true),(0,true),(0,true),(0,true),(0,true)] :=
  fork (r := 1) (s := 1) (u := 1) [(0,true),(0,true)] [(0,true),(0,true),(0,true)] 1 4 4 3 3 true true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof23 ![1, 0, 2, 3, 4] [2, 0, 1, 1, 1, 0] [1, 0, 0, 0, 0] rfl rfl (by decide))
    (useRule proof27 ![0, 1, 2, 3, 4] [0, 2, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide))
    (useRule proof27 ![0, 1, 2, 3, 4] [0, 2, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide))

private theorem proof29 : rulesOut 6 1 [(0,false),(0,false),(1,true),(2,true),(0,false),(0,false),(1,false),(1,false),(2,true)] :=
  fork (r := 1) (s := 1) (u := 1) [(0,false),(0,false),(1,true),(2,true)] [(0,false),(0,false),(1,false),(1,false),(2,true)] 3 2 0 2 2 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof2 ![0, 3, 1, 2, 4] [2, 2, 0, 1, 0, 0] [0, 1, 1, 0, 0] rfl rfl (by decide))
    (useRule proof3 ![0, 1, 3, 2, 4] [4, 0, 1, 2, 0, 0, 0] [0, 0, 1, 0, 0] rfl rfl (by decide))
    (useRule proof3 ![0, 1, 3, 2, 4] [4, 0, 1, 2, 0, 0, 0] [0, 0, 1, 0, 0] rfl rfl (by decide))

private theorem proof30 : rulesOut 6 1 [(0,false),(0,false),(1,false),(1,false),(2,true),(0,true),(0,false),(0,false),(1,true),(1,true)] :=
  fork (r := 1) (s := 1) (u := 1) [(0,false),(0,false),(1,false),(1,false),(2,true)] [(0,true),(0,false),(0,false),(1,true),(1,true)] 3 2 0 4 4 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof3 ![0, 1, 3, 2, 4] [4, 0, 1, 2, 0, 0, 0] [0, 0, 1, 0, 0] rfl rfl (by decide))
    (useRule proof29 ![3, 0, 1, 2, 4] [5, 5, 0, 2, 3, 3, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))
    (useRule proof29 ![3, 0, 1, 2, 4] [5, 5, 0, 2, 3, 3, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))

private theorem proof31 : rulesOut 6 1 [(0,true),(0,true),(0,false),(0,false),(1,true),(0,true),(1,true),(2,true)] :=
  fork (r := 1) (s := 1) (u := 1) [(0,true),(0,true),(0,false),(0,false),(1,true)] [(0,true),(1,true),(2,true)] 3 5 1 2 2 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof30 ![3, 0, 1, 2, 4] [6, 6, 2, 2, 2, 2, 2, 2, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))

private theorem proof32 : rulesOut 6 1 [(0,true),(0,true),(1,true),(0,true),(0,true),(1,true),(1,true)] :=
  fork (r := 1) (s := 1) (u := 1) [(0,true),(0,true),(1,true)] [(0,true),(0,true),(1,true),(1,true)] 2 5 3 2 4 true false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof31 ![2, 0, 1, 3, 4] [3, 3, 4, 4, 0, 2, 0, 0] [1, 1, 0, 0, 0] rfl rfl (by decide))
    (useRule proof17 ![0, 1, 2, 3, 4] [0, 1, 2, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide))
    (useRule proof14 ![2, 0, 1, 3, 4] [4, 4, 0, 1, 2, 2, 0, 0] [1, 1, 0, 0, 0] rfl rfl (by decide))

private theorem proof33 : rulesOut 6 2 [(0,true),(0,true),(1,true),(0,true),(0,true),(0,true)] :=
  fork (r := 1) (s := 1) (u := 1) [(0,true),(0,true),(1,true)] [(0,true),(0,true),(0,true)] 2 2 2 4 4 true true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof20 ![0, 2, 1, 3, 4] [0, 2, 0, 1, 0] [0, 1, 0, 0, 0] rfl rfl (by decide))
    (useRule proof32 ![2, 0, 1, 3, 4] [3, 3, 0, 2, 2, 0, 0] [1, 1, 0, 0, 0] rfl rfl (by decide))
    (useRule proof32 ![2, 0, 1, 3, 4] [3, 3, 0, 2, 2, 0, 0] [1, 1, 0, 0, 0] rfl rfl (by decide))

private theorem proof34 : rulesOut 6 2 [(0,true),(0,true),(1,true),(2,true)] :=
  fork (r := 2) (s := 1) (u := 1) [(0,true)] [(0,true),(1,true),(2,true)] 3 5 5 2 2 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof33 ![3, 0, 1, 2, 4] [1, 1, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))

private theorem proof35 : rulesOut 6 1 [(0,true),(0,true),(1,true),(1,true),(0,true),(1,true),(2,true)] :=
  fork (r := 1) (s := 1) (u := 1) [(0,true),(0,true),(1,true),(1,true)] [(0,true),(1,true),(2,true)] 3 2 2 2 2 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof17 ![0, 1, 3, 2, 4] [0, 1, 2, 0, 0, 0] [0, 0, 1, 0, 0] rfl rfl (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))

private theorem proof36 : rulesOut 6 1 [(0,true),(0,true),(0,true),(1,true),(0,true),(0,true),(1,true),(1,true)] :=
  fork (r := 1) (s := 1) (u := 1) [(0,true),(0,true),(0,true),(1,true)] [(0,true),(0,true),(1,true),(1,true)] 2 3 3 4 4 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof35 ![0, 2, 1, 3, 4] [0, 0, 2, 2, 0, 1, 0] [0, 1, 0, 0, 0] rfl rfl (by decide))
    (useRule proof14 ![2, 0, 1, 3, 4] [4, 4, 0, 1, 2, 2, 0, 0] [1, 1, 0, 0, 0] rfl rfl (by decide))
    (useRule proof14 ![2, 0, 1, 3, 4] [4, 4, 0, 1, 2, 2, 0, 0] [1, 1, 0, 0, 0] rfl rfl (by decide))

private theorem proof37 : rulesOut 6 1 [(0,true),(0,true),(0,true),(0,true),(1,true),(2,true)] :=
  fork (r := 1) (s := 1) (u := 1) [(0,true),(0,true),(0,true)] [(0,true),(1,true),(2,true)] 3 5 5 2 2 false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof36 ![3, 0, 1, 2, 4] [3, 3, 3, 0, 2, 2, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))
    (useRule proof1 ![3, 0, 1, 2, 4] [0, 0, 0, 0, 0] [1, 1, 1, 0, 0] rfl rfl (by decide))

private theorem proof38 : rulesOut 6 2 [(0,true),(1,true),(0,true),(1,true)] :=
  fork (r := 1) (s := 2) (u := 1) [(0,true),(1,true)] [(0,true),(1,true)] 2 5 3 2 4 true true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof26 ![2, 0, 1, 3, 4] [2, 2, 3, 3, 2, 0, 0] [1, 1, 0, 0, 0] rfl rfl (by decide))
    (useRule proof34 ![2, 0, 1, 3, 4] [2, 2, 0, 0] [1, 1, 0, 0, 0] rfl rfl (by decide))
    (useRule proof37 ![2, 0, 1, 3, 4] [2, 2, 2, 2, 0, 0] [1, 1, 0, 0, 0] rfl rfl (by decide))

private theorem proof39 : rulesOut 6 4 [(0,true),(0,true)] :=
  fork (r := 2) (s := 2) (u := 2) [] [(0,true),(0,true)] 1 5 5 2 2 true true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof28 ![1, 0, 2, 3, 4] [0, 0, 0, 0, 0] [1, 0, 0, 0, 0] rfl rfl (by decide))
    (useRule proof38 ![0, 1, 2, 3, 4] [0, 1, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide))
    (useRule proof38 ![0, 1, 2, 3, 4] [0, 1, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide))

private theorem proof40 : rulesOut 6 6 [] :=
  fork (r := 2) (s := 4) (u := 4) [] [] 0 5 5 2 2 true true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (useRule proof28 ![0, 1, 2, 3, 4] [0, 0, 0, 0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide))
    (useRule proof39 ![0, 1, 2, 3, 4] [0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide))
    (useRule proof39 ![0, 1, 2, 3, 4] [0, 0] [0, 0, 0, 0, 0] rfl rfl (by decide))

end HalfCertificate

theorem mms_five_six_class_packing {m : ℕ} {W : Fin 5 → Finset (Fin m) → Prop}
    {C : Fin 5 → Fin 6 → Finset (Fin m)} (h : mms_cut_blocks W C) :
    mms_pack_slots W ∅ Finset.univ [(0,false),(1,false),(2,false),(3,false),(4,false)] := HalfCertificate.finish HalfCertificate.proof40 h
