import AFTD.Prelude

/-!
# antipodal_cube_crossing_parity

Topic: fair_division   Node: 0f7d1aa2969e

Provenance: helper lemma. OP-4563, IN-2947. Combinatorial obstruction for assigning two variable bundles alongside fixed bundles.

Consider a Boolean sign on subsets of a ground set of m elements that reverses on taking complements. Suppose each ordered pair (X,Y) consisting of a true set and a false set with at most two elements in X outside Y receives a bit, reversed under (X,Y) ↦ (Yᶜ,Xᶜ). It is impossible for every rectangle of two true and two false sets with all four pairs of this kind to have even bit sum.
-/

set_option maxHeartbeats 2500000
namespace SplitCube
open Finset
local infixl:60 " ⊕ₓ " => Bool.xor
variable {m : ℕ}
abbrev Point (m : ℕ) := Finset (Fin m)
def InFace (a u x : Point m) := ∀ i, i ∉ u → (i ∈ x ↔ i ∈ a)
lemma InFace.inter {a u x : Point m} (h : InFace a u x) (s : Point m) :
    InFace (a ∩ s) u (x ∩ s) := by
  intro i hi
  simp only [mem_inter,h i hi]
lemma InFace.lift {a u x : Point m} (h : InFace a u x) (s : Point m) (k : Fin m) :
    InFace (a ∩ s) (insert k u) (x ∩ insert k s) := by
  intro i hi
  have ne : i ≠ k := fun e => hi (mem_insert.mpr (.inl e))
  have no : i ∉ u := fun b => hi (mem_insert_of_mem b)
  simp [h i no,ne]
lemma InFace.stay {a u x : Point m} (h : InFace a u x) (k : Fin m) :
    InFace a (insert k u) x := fun i hi => h i (fun b => hi (mem_insert_of_mem b))
lemma InFace.flip {a u x : Point m} (h : InFace a u x) : InFace aᶜ u xᶜ := by
  intro i hi
  simp only [mem_compl,h i hi]
lemma width {u : Point m} {d} (hu : u.card ≤ d) (k) : (insert k u).card ≤ d+1 :=
  (card_insert_le k u).trans (Nat.add_le_add_right hu 1)
lemma prism2 : ∀ a b i d e f g h j : Bool,
    (d ⊕ₓ (e ⊕ₓ f ⊕ₓ (a ⊕ₓ b ⊕ₓ i)) ⊕ₓ g ⊕ₓ h ⊕ₓ j) =
    ((a ⊕ₓ d ⊕ₓ e) ⊕ₓ (b ⊕ₓ h ⊕ₓ f) ⊕ₓ (i ⊕ₓ j ⊕ₓ g)) := by decide

lemma exact2 (c : Point m → Point m → Point m → Bool)
    (base : c ∅ ∅ ∅ = false)
    (closed : ∀ a u : Point m, u.card ≤ 3 → ∀ x y z w,
      InFace a u x → InFace a u y → InFace a u z → InFace a u w →
      c x y z = (c x y w ⊕ₓ c x z w ⊕ₓ c y z w)) :
    ∃ b : Point m → Point m → Bool, ∀ a u : Point m, u.card ≤ 2 → ∀ x y z,
      InFace a u x → InFace a u y → InFace a u z →
      c x y z = (b x y ⊕ₓ b x z ⊕ₓ b y z) := by
  suffices aux : ∀ s : Point m, ∃ b : Point m → Point m → Bool,
      ∀ a u : Point m, u.card ≤ 2 → ∀ x y z : Point m,
      InFace a u x → InFace a u y → InFace a u z →
      c (x ∩ s) (y ∩ s) (z ∩ s) = (b x y ⊕ₓ b x z ⊕ₓ b y z) by
    simpa using aux univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ => false, by intros; simp [base]⟩
  | @insert k s _ ih =>
    obtain ⟨b,db⟩ := ih
    let p := fun x : Point m => x ∩ insert k s
    let q := fun x : Point m => x ∩ s
    refine ⟨fun x y => b x y ⊕ₓ c (p x) (p y) (q y) ⊕ₓ c (p x) (q x) (q y),?_⟩
    intro a u hu x y z hx hy hz
    have dc := closed (a ∩ s) (insert k u) (width hu k)
    have c₁ := dc _ _ _ _ (hx.lift s k) (hy.lift s k) (hz.lift s k) ((hz.inter s).stay k)
    have c₂ := dc _ _ _ _ (hx.lift s k) (hy.lift s k) ((hy.inter s).stay k) ((hz.inter s).stay k)
    have c₃ := dc _ _ _ _ (hx.lift s k) ((hx.inter s).stay k) ((hy.inter s).stay k) ((hz.inter s).stay k)
    have alg : ∀ a b c d : Bool, a = (b ⊕ₓ c ⊕ₓ d) → b = (a ⊕ₓ c ⊕ₓ d) := by decide
    have alg' : ∀ a b c d : Bool, a = (b ⊕ₓ c ⊕ₓ d) → c = (a ⊕ₓ b ⊕ₓ d) := by decide
    rw [c₁,alg _ _ _ _ c₂,alg' _ _ _ _ c₃,db a u hu x y z hx hy hz]
    exact prism2 _ _ _ _ _ _ _ _ _

lemma exact1 (b : Point m → Point m → Bool) (base : b ∅ ∅ = false)
    (closed : ∀ a u : Point m, u.card ≤ 2 → ∀ x y z,
      InFace a u x → InFace a u y → InFace a u z → b x y = (b x z ⊕ₓ b y z)) :
    ∃ f : Point m → Bool, ∀ a u : Point m, u.card ≤ 1 → ∀ x y,
      InFace a u x → InFace a u y → b x y = (f x ⊕ₓ f y) := by
  suffices aux : ∀ s : Point m, ∃ f : Point m → Bool, ∀ a u : Point m, u.card ≤ 1 →
      ∀ x y : Point m, InFace a u x → InFace a u y →
      b (x ∩ s) (y ∩ s) = (f x ⊕ₓ f y) by
    simpa using aux univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => false,by intros; simp [base]⟩
  | @insert k s _ ih =>
    obtain ⟨f,df⟩ := ih
    refine ⟨fun x => f x ⊕ₓ b (x ∩ insert k s) (x ∩ s),?_⟩
    intro a u hu x y hx hy
    have db := closed (a ∩ s) (insert k u) (width hu k)
    have c₁ := db _ _ _ (hx.lift s k) (hy.lift s k) ((hy.inter s).stay k)
    have c₂ := db _ _ _ (hx.lift s k) ((hx.inter s).stay k) ((hy.inter s).stay k)
    have alg : ∀ a b c : Bool, a = (b ⊕ₓ c) → b = (a ⊕ₓ c) := by decide
    rw [c₁,alg _ _ _ c₂,df a u hu x y hx hy]
    exact (show ∀ a b c d : Bool, (a ⊕ₓ (b ⊕ₓ c) ⊕ₓ d) =
      ((b ⊕ₓ a) ⊕ₓ (c ⊕ₓ d)) by decide) _ _ _ _

lemma exact0 (f : Point m → Bool)
    (closed : ∀ a u : Point m, u.card ≤ 1 → ∀ x y,
      InFace a u x → InFace a u y → f x = f y) (x : Point m) : f x = f ∅ := by
  induction x using Finset.induction_on with
  | empty => rfl
  | @insert k x _ ih =>
    apply Eq.trans _ ih
    apply closed x {k} (by simp)
    · intro i hi; simp at hi; simp [hi]
    exact fun _ _ => Iff.rfl

lemma basic (s : Point m → Bool) (hs : ∀ x, s xᶜ = !s x)
    (b : Point m → Point m → Bool) (self : ∀ x, b x x = false)
    (odd : ∀ a u : Point m, u.card ≤ 2 → ∀ x y, InFace a u x → InFace a u y →
      b xᶜ yᶜ = (b x y ⊕ₓ s x ⊕ₓ s y))
    (c : Point m → Point m → Point m → Bool)
    (defc : ∀ x y z, c x y z = if (s x ⊕ₓ s y ⊕ₓ s z) then false else
      (b x y ⊕ₓ b x z ⊕ₓ b y z))
    (closed : ∀ a u : Point m, u.card ≤ 3 → ∀ x y z w,
      InFace a u x → InFace a u y → InFace a u z → InFace a u w →
      c x y z = (c x y w ⊕ₓ c x z w ⊕ₓ c y z w)) : False := by
  obtain ⟨p,dp⟩ := exact2 c (by simp [defc,self]) closed
  let e := fun x y => b x y ⊕ₓ p x y ⊕ₓ p xᶜ yᶜ
  have de : ∀ a u : Point m, u.card ≤ 2 → ∀ x y z, InFace a u x → InFace a u y →
      InFace a u z → e x y = (e x z ⊕ₓ e y z) := by
    intro a u hu x y z hx hy hz
    have d := dp a u hu x y z hx hy hz
    have f := dp aᶜ u hu xᶜ yᶜ zᶜ hx.flip hy.flip hz.flip
    have aux : ∀ a b c x y z : Bool,
        ((if (x ⊕ₓ y ⊕ₓ z) then false else (a ⊕ₓ b ⊕ₓ c)) ⊕ₓ
          (if ((!x) ⊕ₓ (!y) ⊕ₓ (!z)) then false else
            ((a ⊕ₓ x ⊕ₓ y) ⊕ₓ (b ⊕ₓ x ⊕ₓ z) ⊕ₓ (c ⊕ₓ y ⊕ₓ z)))) =
        (a ⊕ₓ b ⊕ₓ c) := by decide
    have eq : (c x y z ⊕ₓ c xᶜ yᶜ zᶜ) = (b x y ⊕ₓ b x z ⊕ₓ b y z) := by
      rw [defc,defc,hs,hs,hs,odd a u hu _ _ hx hy,odd a u hu _ _ hx hz,
        odd a u hu _ _ hy hz]
      exact aux _ _ _ _ _ _
    rw [d,f] at eq
    exact (show ∀ a b c d e f g h i : Bool,
      ((d ⊕ₓ e ⊕ₓ f) ⊕ₓ (g ⊕ₓ h ⊕ₓ i)) = (a ⊕ₓ b ⊕ₓ c) →
        (a ⊕ₓ d ⊕ₓ g) = ((b ⊕ₓ e ⊕ₓ h) ⊕ₓ (c ⊕ₓ f ⊕ₓ i)) by decide)
      _ _ _ _ _ _ _ _ _ eq
  have b0 : e ∅ ∅ = false := by
    have t := de ∅ ∅ (by simp) ∅ ∅ ∅ (fun _ _ => Iff.rfl)
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    simpa only [Bool.xor_self] using t
  obtain ⟨q,dq⟩ := exact1 e b0 de
  let f := fun x => q x ⊕ₓ q xᶜ ⊕ₓ s x
  have df : ∀ a u : Point m, u.card ≤ 1 → ∀ x y,
      InFace a u x → InFace a u y → f x = f y := by
    intro a u hu x y hx hy
    have d := dq a u hu _ _ hx hy
    have d' := dq aᶜ u hu _ _ hx.flip hy.flip
    unfold e at d d'
    rw [compl_compl,compl_compl,odd a u (by omega) _ _ hx hy] at d'
    exact (show ∀ a b c d g h i j k : Bool, (a ⊕ₓ b ⊕ₓ c) = (d ⊕ₓ g) →
      (a ⊕ₓ j ⊕ₓ k ⊕ₓ c ⊕ₓ b) = (h ⊕ₓ i) → (d ⊕ₓ h ⊕ₓ j) = (g ⊕ₓ i ⊕ₓ k) by decide)
        _ _ _ _ _ _ _ _ _ d d'
  have bad := exact0 f df (∅ : Point m)ᶜ
  unfold f at bad
  rw [hs,compl_compl] at bad
  exact (show ∀ a b c : Bool, (b ⊕ₓ a ⊕ₓ (!c)) ≠ (a ⊕ₓ b ⊕ₓ c) by decide) _ _ _ bad

lemma face_sub {a u x y : Point m} (hx : InFace a u x) (hy : InFace a u y) : x \ y ⊆ u := by
  intro i hi
  obtain ⟨h,k⟩ := mem_sdiff.mp hi
  by_contra no
  exact k ((hy i no).mpr ((hx i no).mp h))

def Rect (g : Point m → Point m → Bool) (x y z w : Point m) :=
  ((g x z ⊕ₓ g x w) ⊕ₓ (g y z ⊕ₓ g y w)) = false

lemma obstruction (s : Point m → Bool) (hs : ∀ x, s xᶜ = !s x)
    (g : Point m → Point m → Bool)
    (odd : ∀ x y, s x = true → s y = false → (x \ y).card ≤ 2 → g yᶜ xᶜ = !g x y)
    (rect : ∀ a u : Point m, u.card ≤ 3 → ∀ x y z w, InFace a u x → InFace a u y →
      InFace a u z → InFace a u w → s x = true → s y = true → s z = false →
      s w = false → Rect g x y z w) : False := by
  let b := fun x y => if s x = s y then false else if s x then g x y else g y x
  let c := fun x y z => if (s x ⊕ₓ s y ⊕ₓ s z) then false else
    (b x y ⊕ₓ b x z ⊕ₓ b y z)
  refine basic s hs b (by simp [b]) ?_ c (fun _ _ _ => rfl) ?_
  · intro a u hu x y hx hy
    cases ex : s x <;> cases ey : s y
    · simp [b,hs,ex,ey]
    · have o := odd y x ey ex ((card_le_card (face_sub hy hx)).trans hu)
      simp [b,hs,ex,ey,o]
    · have o := odd x y ex ey ((card_le_card (face_sub hx hy)).trans hu)
      simp [b,hs,ex,ey,o]
    · simp [b,hs,ex,ey]
  intro a u hu x y z w hx hy hz hw
  cases ex : s x <;> cases ey : s y <;> cases ez : s z <;> cases ew : s w
  · simp [c,b,ex,ey,ez,ew]
  · simp [c,b,ex,ey,ez,ew]
  · simp [c,b,ex,ey,ez,ew]
  · have rr := rect a u hu _ _ _ _ hz hw hx hy ez ew ex ey
    unfold Rect at rr
    revert rr
    simp [c,b,ex,ey,ez,ew] <;> (
      generalize g z x = A, g z y = B, g w x = C, g w y = D
      revert A B C D
      decide)
  · simp [c,b,ex,ey,ez,ew]
  · have rr := rect a u hu _ _ _ _ hy hw hx hz ey ew ex ez
    unfold Rect at rr
    revert rr
    simp [c,b,ex,ey,ez,ew] <;> (
      generalize g y x = A, g y z = B, g w x = C, g w z = D
      revert A B C D
      decide)
  · have rr := rect a u hu _ _ _ _ hy hz hx hw ey ez ex ew
    unfold Rect at rr
    revert rr
    simp [c,b,ex,ey,ez,ew] <;> (
      generalize g y x = A, g y w = B, g z x = C, g z w = D
      revert A B C D
      decide)
  · simp [c,b,ex,ey,ez,ew] <;> (
      generalize g y x = A, g z x = B, g w x = C
      revert A B C
      decide)
  · simp [c,b,ex,ey,ez,ew]
  · have rr := rect a u hu _ _ _ _ hx hw hy hz ex ew ey ez
    unfold Rect at rr
    revert rr
    simp [c,b,ex,ey,ez,ew] <;> (
      generalize g x y = A, g x z = B, g w y = C, g w z = D
      revert A B C D
      decide)
  · have rr := rect a u hu _ _ _ _ hx hz hy hw ex ez ey ew
    unfold Rect at rr
    revert rr
    simp [c,b,ex,ey,ez,ew] <;> (
      generalize g x y = A, g x w = B, g z y = C, g z w = D
      revert A B C D
      decide)
  · simp [c,b,ex,ey,ez,ew] <;> (
      generalize g x y = A, g z y = B, g w y = C
      revert A B C
      decide)
  · have rr := rect a u hu _ _ _ _ hx hy hz hw ex ey ez ew
    unfold Rect at rr
    revert rr
    simp [c,b,ex,ey,ez,ew] <;> (
      generalize g x z = A, g x w = B, g y z = C, g y w = D
      revert A B C D
      decide)
  · simp [c,b,ex,ey,ez,ew] <;> (
      generalize g x z = A, g y z = B, g w z = C
      revert A B C
      decide)
  · simp [c,b,ex,ey,ez,ew] <;> (
      generalize g x w = A, g y w = B, g z w = C
      revert A B C
      decide)
  · simp [c,b,ex,ey,ez,ew]

lemma missing {a u x y : Point m} (hu : u.card ≤ 3) (hx : InFace a u x)
    (hy : InFace a u y) (h : ¬ (x \ y).card ≤ 2) :
    ∀ z, InFace a u z → y ⊆ z ∧ z ⊆ x := by
  have eq : x \ y = u := eq_of_subset_of_card_le (face_sub hx hy) (by omega)
  intro z hz
  constructor
  · intro i hi
    by_contra no
    have it := face_sub hy hz (mem_sdiff.mpr ⟨hi,no⟩)
    rw [← eq] at it
    exact (mem_sdiff.mp it).2 hi
  intro i hi
  by_contra no
  have it := face_sub hz hx (mem_sdiff.mpr ⟨hi,no⟩)
  rw [← eq] at it
  exact no (mem_sdiff.mp it).1

lemma inner {a u x y : Point m} (hx : InFace a u x) (hy : InFace a u y)
    {z} (lo : y ⊆ z) (hi : z ⊆ x) : InFace a u z := by
  intro i h
  exact ⟨fun hz => (hx i h).mp (hi hz),fun ha => lo ((hy i h).mpr ha)⟩

lemma extend (s : Point m → Bool) (g : Point m → Point m → Bool)
    (rect : ∀ x y z w, s x = true → s y = true → s z = false → s w = false →
      (x \ z).card ≤ 2 → (x \ w).card ≤ 2 → (y \ z).card ≤ 2 → (y \ w).card ≤ 2 →
      Rect g x y z w) :
    ∃ f : Point m → Point m → Bool, (∀ x y, (x \ y).card ≤ 2 → f x y = g x y) ∧
    ∀ a u : Point m, u.card ≤ 3 → ∀ x y z w, InFace a u x → InFace a u y →
      InFace a u z → InFace a u w → s x = true → s y = true → s z = false →
      s w = false → Rect f x y z w := by
  classical
  let choices (x z Y W : Point m) := z ⊆ Y ∧ Y ⊆ x ∧ z ⊆ W ∧ W ⊆ x ∧
    s Y = true ∧ s W = false ∧ Y ≠ x ∧ W ≠ z
  have pick (x z) : ∃ Y W, (∃ y w, choices x z y w) → choices x z Y W := by
    by_cases h : ∃ y w, choices x z y w
    · obtain ⟨y,w,p⟩ := h; exact ⟨y,w,fun _ => p⟩
    exact ⟨x,z,fun p => (h p).elim⟩
  choose Y W best using pick
  let f (x z : Point m) := if (x \ z).card ≤ 2 then g x z else
    g x (W x z) ⊕ₓ g (Y x z) z ⊕ₓ g (Y x z) (W x z)
  have kept (x z : Point m) (h : (x \ z).card ≤ 2) : f x z = g x z := if_pos h
  refine ⟨f,kept,?_⟩
  intro a u hu
  have fix (x y z w) (hx : InFace a u x) (hy : InFace a u y)
      (hz : InFace a u z) (hw : InFace a u w)
      (sx : s x = true) (sy : s y = true) (sz : s z = false) (sw : s w = false)
      (bad : ¬ (x \ z).card ≤ 2) : Rect f x y z w := by
    by_cases ne : y = x
    · simp [Rect,ne]
    by_cases nw : w = z
    · simp [Rect,nw]
    have bet := missing hu hx hz bad
    obtain ⟨l,r⟩ := bet y hy
    obtain ⟨l',r'⟩ := bet w hw
    obtain ⟨p,q,t,v,hY,hW,yy,ww⟩ := best x z ⟨y,w,l,r,l',r',sy,sw,ne,nw⟩
    have fy := inner hx hz p q
    have fw := inner hx hz t v
    have small (i j) (hi : InFace a u i) (hj : InFace a u j)
        (h : i ≠ x ∨ j ≠ z) : (i \ j).card ≤ 2 := by
      by_contra big
      have other := missing hu hi hj big
      rcases h with h|h
      · exact h (Subset.antisymm (bet i hi).2 (other _ hx).2)
      exact h (Subset.antisymm (other _ hz).1 (bet j hj).1)
    have a₁ := small _ _ hx hw (Or.inr nw)
    have a₂ := small _ _ hy hz (Or.inl ne)
    have a₃ := small _ _ hy hw (Or.inl ne)
    have b₁ := small _ _ fy hz (Or.inl yy)
    have b₂ := small _ _ fy hw (Or.inl yy)
    have b₃ := small _ _ hx fw (Or.inr ww)
    have b₄ := small _ _ fy fw (Or.inl yy)
    have r₁ := rect x _ w _ sx hY sw hW a₁ b₃ b₂ b₄
    have r₂ := rect y _ z w sy hY sz sw a₂ a₃ b₁ b₂
    unfold Rect at r₁ r₂ ⊢
    rw [kept _ _ a₁,kept _ _ a₂,kept _ _ a₃,show f x z = _ from if_neg bad]
    exact (show ∀ a b c d e f g : Bool, ((a ⊕ₓ b) ⊕ₓ (c ⊕ₓ d)) = false →
      ((e ⊕ₓ f) ⊕ₓ (g ⊕ₓ c)) = false →
      (((b ⊕ₓ g ⊕ₓ d) ⊕ₓ a) ⊕ₓ (e ⊕ₓ f)) = false by decide)
      _ _ _ _ _ _ _ r₁ r₂
  intro x y z w hx hy hz hw sx sy sz sw
  by_cases a₁ : (x \ z).card ≤ 2
  · by_cases a₂ : (x \ w).card ≤ 2
    · by_cases a₃ : (y \ z).card ≤ 2
      · by_cases a₄ : (y \ w).card ≤ 2
        · unfold Rect
          rw [kept _ _ a₁,kept _ _ a₂,kept _ _ a₃,kept _ _ a₄]
          exact rect x y z w sx sy sz sw a₁ a₂ a₃ a₄
        have r := fix y x w z hy hx hw hz sy sx sw sz a₄
        unfold Rect at r ⊢
        simpa only [Bool.xor_comm] using r
      have r := fix y x z w hy hx hz hw sy sx sz sw a₃
      simpa only [Rect,Bool.xor_comm] using r
    have r := fix x y w z hx hy hw hz sx sy sw sz a₂
    simpa only [Rect,Bool.xor_comm] using r
  exact fix x y z w hx hy hz hw sx sy sz sw a₁


end SplitCube

open SplitCube Finset

theorem antipodal_cube_crossing_parity {m : ℕ} (s : Finset (Fin m) → Bool) (hs : ∀ x, s xᶜ = !s x)
    (g : Finset (Fin m) → Finset (Fin m) → Bool)
    (odd : ∀ x y, s x = true → s y = false → (x \ y).card ≤ 2 → g yᶜ xᶜ = !g x y)
    (rect : ∀ x y z w, s x = true → s y = true → s z = false → s w = false →
      (x \ z).card ≤ 2 → (x \ w).card ≤ 2 → (y \ z).card ≤ 2 → (y \ w).card ≤ 2 →
      Bool.xor (Bool.xor (g x z) (g x w)) (Bool.xor (g y z) (g y w)) = false) : False := by
  obtain ⟨f,e,r⟩ := extend s g rect
  refine obstruction s hs f ?_ r
  intro x y sx sy h
  have eq : yᶜ \ xᶜ = x \ y := by ext i; simp [and_comm]
  rw [e _ _ (by rw [eq]; exact h),e _ _ h,odd x y sx sy h]
