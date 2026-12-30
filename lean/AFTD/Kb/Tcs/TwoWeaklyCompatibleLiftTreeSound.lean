import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.TwoWeaklyCompatibleEightSeed
import AFTD.Kb.Tcs.TwoWeaklyCompatibleEightExactMaximum
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound

/-!
# two_weakly_compatible_lift_tree_sound

Topic: combinatorics   Node: c93f92835a53

Provenance: helper lemma. OP-3554. Uses the six-label exclusion of arXiv:2612.01710 §2, the projection method in Appendix A, and the AFTD technique note 2026-12-13-op-2807-3. Experiments 92317, 92324, 92337, 92357, 92378. The certificate checker is proved sound by induction. Every permutation and every prune is checked by the kernel. The classification supplies the projection used in the nine-label upper bound.

Soundness of the binary search certificate for two-weakly compatible splits. The indicated paired slots must have at least one lift each. Successful checks imply that the list of winners contains the actual live set.
-/

namespace SplitLiftTest
open Finset

variable {n : ℕ}
abbrev SideSet (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (SideSet n)

/-- The low mask records selected sides. The high mask records all remaining possibilities.
In a lift, the first two blocks of length m consist of alternative sides of a projected split. -/
def slots (width word : ℕ) := (range width).filter (fun j => word.testBit j = true)
def live (tab : ℕ → SideSet n) (width : ℕ) (F : Family n) :=
  (range width).filter (fun i => tab i ∈ F)
def Lower (tab : ℕ → SideSet n) (width : ℕ) (F : Family n) (word : ℕ) :=
  ∀ i, i < width → word.testBit i = true → tab i ∈ F
def Upper (tab : ℕ → SideSet n) (width : ℕ) (F : Family n) (word : ℕ) :=
  ∀ i, i < width → tab i ∈ F → word.testBit i = true
def mate (m i : ℕ) := (i + m) % (2*m)
def Need (tab : ℕ → SideSet n) (width m : ℕ) (F : Family n) :=
  ∀ i, i < 2*m → mate m i < width ∧ (tab i ∈ F ∨ tab (mate m i) ∈ F)
def forced (width m lo hi i : ℕ) : Bool :=
  decide (i < width ∧ (lo.testBit i = true ∨ (i < 2*m ∧ hi.testBit (mate m i) = false)))
def pack : List ℕ → ℕ
  | [] => 0
  | i :: l => 2^i ||| pack l

lemma pack_spec (l : List ℕ) (j : ℕ) : (pack l).testBit j = true ↔ j ∈ l := by
  induction l with
  | nil => simp [pack]
  | cons i l ih =>
    by_cases e : i = j
    · subst i
      simp [pack,Nat.testBit_or]
    simp [pack,Nat.testBit_or,Nat.testBit_two_pow_of_ne e,ih,Ne.symm e]

variable {tab : ℕ → SideSet n} {width m lo hi target : ℕ} {F : Family n} {wins : List ℕ}

lemma infer_forced (need : Need tab width m F) (low : Lower tab width F lo)
    (up : Upper tab width F hi) {i : ℕ} (h : forced width m lo hi i = true) :
    i < width ∧ tab i ∈ F := by
  unfold forced at h
  obtain ⟨e,t|⟨z,v⟩⟩ := of_decide_eq_true h
  · exact ⟨e,low i e t⟩
  obtain ⟨b,q⟩ := need i z
  exact ⟨e,q.resolve_right (fun a => by have := up _ b a; simp [v] at this)⟩

lemma raise (low : Lower tab width F lo) (i : ℕ) (m : tab i ∈ F) :
    Lower tab width F (lo ||| 2^i) := by
  intro j g h
  by_cases e : i = j
  · exact e ▸ m
  apply low j g
  simpa only [Nat.testBit_or,Nat.testBit_two_pow_of_ne e,Bool.or_false] using h

lemma drop_one (up : Upper tab width F hi) (i : ℕ) (m : tab i ∉ F) :
    Upper tab width F (hi ^^^ 2^i) := by
  intro j g h
  have e : i ≠ j := fun q => m (q.symm ▸ h)
  simp only [Nat.testBit_xor,Nat.testBit_two_pow_of_ne e,up j g h] <;> rfl

lemma shrink (up : Upper tab width F hi) (l : List ℕ) (absent : ∀ j ∈ l, tab j ∉ F) :
    Upper tab width F (hi ^^^ (hi &&& pack l)) := by
  intro j g h
  have no : (pack l).testBit j = false := by
    simpa using (show (pack l).testBit j ≠ true from fun e => absent j ((pack_spec l j).mp e) h)
  simp only [Nat.testBit_xor,Nat.testBit_and,no,up j g h] <;> rfl

def privateSide (T : Finset (Fin n)) (p q a b c d : (Fin n)) : Bool :=
  if p ∈ T then decide (q ∈ T ∧ a ∈ T ∧ b ∉ T ∧ c ∉ T ∧ d ∉ T)
  else decide (q ∉ T ∧ a ∉ T ∧ b ∈ T ∧ c ∈ T ∧ d ∈ T)

lemma privateSide_spec {F : (Family n)} {T : Finset (Fin n)} {p q a b c d : (Fin n)}
    (m : T ∈ F) (h : privateSide T p q a b c d = true) :
    ∃ A : Finset (Fin n), OP2807.Bridge.Side F A ∧ p ∈ A ∧ q ∈ A ∧
      a ∈ A ∧ b ∉ A ∧ c ∉ A ∧ d ∉ A := by
  unfold privateSide at h
  split at h
  · rename_i hp
    exact ⟨T,Or.inl m,hp,of_decide_eq_true h⟩
  · rename_i hp
    obtain ⟨hq,ha,hb,hc,hd⟩ := of_decide_eq_true h
    have s : OP2807.Bridge.Side F T := Or.inl m
    exact ⟨Tᶜ,s.flip,mem_compl.mpr hp,mem_compl.mpr hq,mem_compl.mpr ha,
      fun u => mem_compl.mp u hb,fun u => mem_compl.mp u hc,fun u => mem_compl.mp u hd⟩


/-- Three known sides force the absence of every side isolating the fourth private label. -/
def test (tab : ℕ → SideSet n) (width m lo hi : ℕ) (p q a b c d : Fin n)
    (i j k mask : ℕ) (l : List ℕ) : Bool :=
  decide (p ≠ q ∧ forced width m lo hi i = true ∧ forced width m lo hi j = true ∧
    forced width m lo hi k = true ∧ mask = pack l ∧
    privateSide (tab i) p q a b c d = true ∧ privateSide (tab j) p q b a c d = true ∧
    privateSide (tab k) p q c a b d = true ∧
    l.all (fun w => privateSide (tab w) p q d a b c) = true)

lemma prune (ok : split_sides_two_weakly_compatible F) (need : Need tab width m F)
    (low : Lower tab width F lo) (up : Upper tab width F hi)
    {p q a b c d : Fin n} {i j k mask : ℕ} {l : List ℕ}
    (h : test tab width m lo hi p q a b c d i j k mask l = true) :
    Upper tab width F (hi ^^^ (hi &&& mask)) := by
  unfold test at h
  obtain ⟨pq,fi,fj,fk,rfl,ha,hb,hc,hd⟩ := of_decide_eq_true h
  apply shrink up
  intro w hw z
  obtain ⟨A,sA,pa,qa,aa,ba,ca,da⟩ := privateSide_spec (infer_forced need low up fi).2 ha
  obtain ⟨B,sB,pb,qb,bb,ab,cb,db⟩ := privateSide_spec (infer_forced need low up fj).2 hb
  obtain ⟨C,sC,pc,qc,cc,ac,bc,dc⟩ := privateSide_spec (infer_forced need low up fk).2 hc
  obtain ⟨D,sD,pd,qd,dd,ad,bd,cd⟩ := privateSide_spec z (List.all_eq_true.mp hd w hw)
  exact OP2807.Bridge.four ok pq sA sB sC sD pa pb pc pd qa qb qc qd
    aa ab ac ad ba bb bc bd ca cb cc cd da db dc dd

inductive Tree (n : ℕ) where
  | leaf
  | win
  | missing (i : ℕ)
  | fork (i : ℕ) (yes no : Tree n)
  | prune (p q a b c d : Fin n) (i j k mask : ℕ) (l : List ℕ) (next : Tree n)

def check (tab : ℕ → SideSet n) (width m target : ℕ) (wins : List ℕ) :
    Tree n → ℕ → ℕ → Bool
  | .leaf, _, u => decide ((slots width u).card < target)
  | .win, _, u => decide (u ∈ wins ∧ (slots width u).card ≤ target)
  | .missing i, w, u => forced width m w u i && !u.testBit i
  | .fork i y z, w, u =>
    check tab width m target wins y (w ||| 2^i) u &&
    check tab width m target wins z w (u ^^^ 2^i)
  | .prune p q a b c d i j k mask l t, w, u =>
    test tab width m w u p q a b c d i j k mask l &&
    check tab width m target wins t w (u ^^^ (u &&& mask))

theorem sound (ok : split_sides_two_weakly_compatible F) (need : Need tab width m F)
    (size : target ≤ (live tab width F).card)
    (t : Tree n) (h : check tab width m target wins t lo hi = true)
    (low : Lower tab width F lo) (up : Upper tab width F hi) :
    ∃ win ∈ wins, live tab width F = slots width win := by
  have sub {u : ℕ} (e : Upper tab width F u) : live tab width F ⊆ slots width u := by
    intro i hi
    obtain ⟨b,v⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨b,e _ (mem_range.mp b) v⟩
  induction t generalizing lo hi with
  | leaf =>
    rw [check] at h
    exact ((of_decide_eq_true h).not_ge (size.trans (card_le_card (sub up)))).elim
  | win =>
    rw [check] at h
    obtain ⟨a,b⟩ := of_decide_eq_true h
    exact ⟨hi,a,eq_of_subset_of_card_le (sub up) (b.trans size)⟩
  | missing i =>
    rw [check,Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨b,v⟩ := infer_forced need low up h.1
    have c := up _ b v
    rw [h.2] at c
    contradiction
  | fork i y z ihy ihz =>
    rw [check,Bool.and_eq_true] at h
    by_cases e : tab i ∈ F
    · exact ihy h.1 (raise low i e) up
    exact ihz h.2 low (drop_one up i e)
  | prune p q a b c d i j k mask l t ih =>
    rw [check,Bool.and_eq_true] at h
    exact ih h.2 low (prune ok need low up h.1)
end SplitLiftTest

namespace SplitTransport
open Finset SplitLiftTest
variable {n : ℕ} {F : Family n} {f : Fin n → Fin n}

def inv (f : Fin n → Fin n) (A : SideSet n) := univ.filter fun i => f i ∈ A
def pull (F : Family n) (f : Fin n → Fin n) := F.image (inv f)
lemma mem_inv (f : Fin n → Fin n) (A : SideSet n) (j : Fin n) :
    j ∈ inv f A ↔ f j ∈ A := by simp [inv]

lemma inv_img (h : Function.Injective f) (B : SideSet n) : inv f (B.image f) = B := by
  ext i
  simp [mem_inv,mem_image,h.eq_iff]

lemma img_inv (h : Function.Injective f) (B : SideSet n) : (inv f B).image f = B := by
  ext j
  obtain ⟨i,rfl⟩ := Finite.surjective_of_injective h j
  simp [mem_image,h.eq_iff,mem_inv]

lemma mem_pull (h : Function.Injective f) (B : SideSet n) :
    B ∈ pull F f ↔ B.image f ∈ F := by
  constructor
  · intro b
    obtain ⟨A,m,rfl⟩ := mem_image.mp b
    rwa [img_inv h]
  exact fun b => mem_image.mpr ⟨B.image f,b,inv_img h B⟩

lemma size (F : Family n) (h : Function.Injective f) : (pull F f).card = F.card :=
  card_image_of_injective _ (Function.LeftInverse.injective (g := fun A => A.image f)
    (fun A => img_inv h A))

lemma symm (hs : ∀ A, A ∈ F ↔ Aᶜ ∈ F) (f : Fin n → Fin n) :
    ∀ A, A ∈ pull F f ↔ Aᶜ ∈ pull F f := by
  have t (A : SideSet n) (u : A ∈ pull F f) : Aᶜ ∈ pull F f := by
    obtain ⟨B,b,rfl⟩ := mem_image.mp u
    refine mem_image.mpr ⟨Bᶜ,(hs _).mp b,?_⟩
    ext i
    simp only [mem_inv,mem_compl]
  intro A
  exact ⟨t A,fun q => by simpa only [compl_compl] using t Aᶜ q⟩

lemma compat (ok : split_sides_two_weakly_compatible F) (h : Function.Injective f) :
    split_sides_two_weakly_compatible (pull F f) := by
  let g : Fin n ↪ Fin n := ⟨f,h⟩
  rintro ⟨p,q,A,pq,pa,qa,c,w⟩
  apply ok
  refine ⟨g p,g q,A.map g,g.injective.ne pq,by simpa using pa,
    by simpa using qa,by simpa using c,?_⟩
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
  obtain ⟨D,hD,e,t⟩ := w i hi
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hD
  refine ⟨B,hB,by simp only [mem_inv] at e; exact e,?_⟩
  intro b hb
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
  rw [g.injective.eq_iff]
  have v := t j hj
  simp only [mem_inv] at v
  exact v

def small (n : ℕ) := (univ : SideSet n).powerset.filter fun A => A.card ≤ 2
def sides (T : Family n) := T ∪ T.image (fun A => Aᶜ)
lemma mem_sides {A : SideSet n} {T : Family n} :
    A ∈ sides T ↔ A ∈ T ∨ Aᶜ ∈ T := by
  rw [sides,mem_union,mem_image]
  constructor
  · rintro (b|⟨B,b,rfl⟩)
    · exact Or.inl b
    · exact Or.inr (by rwa [compl_compl])
  exact Or.imp_right (fun m => ⟨_,m,compl_compl _⟩)

lemma sides_count (T : Family n) : (sides T).card ≤ 2*T.card := by
  unfold sides
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

lemma lower {width : ℕ} (hs : ∀ A, A ∈ F ↔ Aᶜ ∈ F) (x : Fin n) (tab : ℕ → SideSet n)
    (cov : ∀ A ∈ F, x ∉ A → 3 ≤ A.card → A.card + 3 ≤ n →
      A ∈ (range width).image tab) :
    F.card ≤ 2 * ((small n).card + (live tab width F).card) := by
  let E := small n ∪ (live tab width F).image tab
  have part (A : SideSet n) (m : A ∈ F) (u : x ∉ A) : A ∈ E ∨ Aᶜ ∈ E := by
    by_cases a : A.card ≤ 2
    · exact Or.inl (mem_union_left _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),a⟩))
    by_cases b : Aᶜ.card ≤ 2
    · exact Or.inr (mem_union_left _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),b⟩))
    have z := card_compl_add_card A
    rw [Fintype.card_fin] at z
    obtain ⟨i,k,rfl⟩ := mem_image.mp (cov A m u (by omega) (by omega))
    exact Or.inl (mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨k,m⟩,rfl⟩))
  have sub : F ⊆ sides E := by
    intro A ha
    rw [mem_sides]
    by_cases h : x ∈ A
    · have := part Aᶜ ((hs _).mp ha) (by simp [h])
      simpa only [compl_compl,or_comm] using this
    exact part A ha h
  exact (card_le_card sub).trans ((sides_count E).trans (Nat.mul_le_mul_left _
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))))

end SplitTransport

theorem two_weakly_compatible_lift_tree_sound {n : ℕ} {tab : ℕ → Finset (Fin n)}
    {width m lo hi target : ℕ} {F : Finset (Finset (Fin n))} {wins : List ℕ}
    (ok : split_sides_two_weakly_compatible F) (need : SplitLiftTest.Need tab width m F)
    (size : target ≤ (SplitLiftTest.live tab width F).card)
    (t : SplitLiftTest.Tree n) (h : SplitLiftTest.check tab width m target wins t lo hi = true)
    (low : SplitLiftTest.Lower tab width F lo) (up : SplitLiftTest.Upper tab width F hi) :
    ∃ win ∈ wins, SplitLiftTest.live tab width F = SplitLiftTest.slots width win := by
  exact SplitLiftTest.sound ok need size t h low up
