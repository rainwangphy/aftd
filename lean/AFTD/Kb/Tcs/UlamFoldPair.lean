import AFTD.Prelude
import AFTD.Kb.Tcs.UlamUnfoldCylinder
import AFTD.Kb.Tcs.UlamCompleteOrderMeet
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_fold_pair

Topic: combinatorics   Node: 8581e4bca493

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/folding-4048.md

Let 2 ≤ t ≤ n, F satisfy UBound.Anti F (n−t), and H assign each member a support in W of size at most s whose full cylinder belongs to F. Take distinct labels x,y with x in W and no assigned support containing both. Suppose any two supports containing x and y respectively have union of size at most s+2. Then an anticode G with the same diameter bound and at least as many rows has a full cylinder through every member with support in W minus y of size at most s. Each member of F belongs to G either directly or after swapping x and y.
-/

set_option maxHeartbeats 1150000
open UBound Finset
open UFold
namespace UFold
variable {n t : ℕ} {F : Fam n} {H : Word n → Pool n} {x y : Fin n}

-- The left and right branches carry the original and renamed orders.
def Side (F : Fam n) (H : Word n → Pool n) (y : Fin n) (a : Word n) : Prop :=
  ∃ p ∈ F, y ∉ H p ∧ Same a p (H p)

def Weak (F : Fam n) (H : Word n → Pool n) (x y : Fin n) (a : Word n) : Prop :=
  ∃ p ∈ F, y ∉ H p ∧ Same a p ((H p).erase x)

def Fold (F : Fam n) (H : Word n → Pool n) (x y : Fin n) (a : Word n) : Prop :=
  Side F H y a ∨ Side F H x (flipRow x y a) ∨ (Weak F H x y a ∧ Weak F H y x a)

lemma Side.weaken {a : Word n} (h : Side F H y a) : Weak F H x y a := by
  obtain ⟨p,hp,hy,e⟩ := h
  exact ⟨p,hp,hy,e.mono (erase_subset _ _)⟩

lemma Weak.swap {a : Word n} (h : Weak F H x y (flipRow x y a)) : Weak F H x y a := by
  obtain ⟨p,hp,hy,e⟩ := h
  exact ⟨p,hp,hy,(swap_off a (notMem_erase x _) (fun he => hy (mem_of_mem_erase he))).symm.trans e⟩

lemma long {a b : Word n} {U : Pool n} (ab : Same a b U) : U.card ≤ ulam_lcs n a b := by
  unfold ulam_lcs
  exact Finset.le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_univ _,ab⟩)

def Meet (F : Fam n) (H : Word n → Pool n) (t : ℕ) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, ∃ U ⊆ H a ∩ H b, t ≤ U.card ∧ Same a b U

lemma mixed (meet : Meet F H t) {a b : Word n}
    (ha : Weak F H x y a) (hb : Weak F H y x b) :
    ∃ U : Pool n, t ≤ U.card ∧ Same a b U := by
  obtain ⟨p,hp,yp,e⟩ := ha
  obtain ⟨q,hq,xq,f⟩ := hb
  obtain ⟨U,us,tu,pq⟩ := meet p hp q hq
  have l : U ⊆ (H p).erase x := by
    intro i hi
    obtain ⟨ip,iq⟩ := mem_inter.mp (us hi)
    exact mem_erase.mpr ⟨ne_of_mem_of_not_mem iq xq,ip⟩
  have r : U ⊆ (H q).erase y := by
    intro i hi
    obtain ⟨ip,iq⟩ := mem_inter.mp (us hi)
    exact mem_erase.mpr ⟨ne_of_mem_of_not_mem ip yp,iq⟩
  exact ⟨U,tu,(e.mono l).trans (pq.trans (f.mono r).symm)⟩

lemma common (meet : Meet F H t) {a b : Word n}
    (ha : Side F H y a) (hb : Side F H y b) :
    ∃ U : Pool n, t ≤ U.card ∧ Same a b U := by
  obtain ⟨p,hp,_,e⟩ := ha
  obtain ⟨q,hq,_,f⟩ := hb
  obtain ⟨U,us,tu,pq⟩ := meet p hp q hq
  exact ⟨U,tu,(e.mono (us.trans inter_subset_left)).trans
    (pq.trans (f.mono (us.trans inter_subset_right)).symm)⟩

lemma Side.back {a : Word n} (h : Side F H x (flipRow x y a)) : Weak F H y x a := by
  obtain ⟨p,hp,hx,e⟩ := h
  have eq := swap_off (x:=x) (y:=y) (S:=(H p).erase y) a
    (fun he => hx (mem_of_mem_erase he)) (notMem_erase _ _)
  exact ⟨p,hp,hx,eq.symm.trans (e.mono (erase_subset _ _))⟩

lemma compatible (meet : Meet F H t) {a b : Word n}
    (ha : Fold F H x y a) (hb : Fold F H x y b) :
    ∃ U : Pool n, t ≤ U.card ∧ Same a b U := by
  rcases ha with l|r|⟨u,v⟩ <;> rcases hb with L|R|⟨U,V⟩
  · exact common meet l L
  · exact mixed meet l.weaken R.back
  · exact mixed meet l.weaken V
  · exact mixed meet r.back L.weaken
  · obtain ⟨A,at',ab⟩ := common meet r R
    exact ⟨A.image (Equiv.swap x y),by simpa only [card_image_of_injective _ (Equiv.swap x y).injective] using at',
      by simpa only [flipRow_twice] using preserve (x:=x) (y:=y) ab⟩
  · exact mixed meet r.back U
  · exact mixed meet v L.weaken
  · exact mixed meet u R.back
  · exact mixed meet u V


lemma size_fold (x y : Fin n) (split : ∀ a ∈ F, x ∉ H a ∨ y ∉ H a)
    (G : Fam n) (incl : ∀ a, Fold F H x y a → a ∈ G) :
    F.card ≤ G.card ∧ ∀ a ∈ F, a ∈ G ∨ flipRow x y a ∈ G := by
  classical
  have choice (a) (af : a ∈ F) : a ∈ G ∨ flipRow x y a ∈ G := by
    rcases split a af with h|h
    · exact Or.inr (incl _ (Or.inr (Or.inl ⟨a,af,h,by rw [flipRow_twice]; exact Same.refl _ _⟩)))
    exact Or.inl (incl _ (Or.inl ⟨a,af,h,Same.refl _ _⟩))
  have pair (a) (af : a ∈ F) (bf : flipRow x y a ∈ F) : a ∈ G := by
    rcases split a af with h|h
    · rcases split _ bf with k|k
      · exact incl _ (Or.inr (Or.inl ⟨_,bf,k,Same.refl _ _⟩))
      have e := swap_off (x:=x) (y:=y) (S:=(H (flipRow x y a)).erase x) a (notMem_erase _ _)
        (fun he => k (mem_of_mem_erase he))
      exact incl _ (Or.inr (Or.inr ⟨⟨_,bf,k,e.symm⟩,⟨a,af,h,Same.refl _ _⟩⟩))
    exact incl _ (Or.inl ⟨a,af,h,Same.refl _ _⟩)
  refine ⟨?_,choice⟩
  let f (a : Word n) := if a ∈ G then a else flipRow x y a
  refine card_le_card_of_injOn f ?_ ?_
  · intro a ha
    exact (choice a ha).elim (fun h => by simpa [f,h] using h)
      (fun h => by by_cases u : a ∈ G <;> simp [f,u,h])
  intro a ha b hb e
  unfold f at e
  split_ifs at e with ag bg bg
  · exact e
  · exact (bg (pair b hb (e ▸ ha))).elim
  · exact (ag (pair a ha (e.symm ▸ hb))).elim
  exact mul_left_cancel e

lemma support {s : ℕ} {W : Pool n} (xw : x ∈ W) (xy : x ≠ y)
    (size : ∀ a ∈ F, H a ⊆ W ∧ (H a).card ≤ s)
    (room : ∀ a ∈ F, ∀ b ∈ F, x ∈ H a → y ∉ H a → y ∈ H b → x ∉ H b →
      (H a ∪ H b).card ≤ s+2)
    {a : Word n} (ha : Fold F H x y a) :
    ∃ S ⊆ W.erase y, S.card ≤ s ∧ ∀ b, Same b a S → Fold F H x y b := by
  have left (p) (pf : p ∈ F) (ny : y ∉ H p) (e : Same a p (H p)) :
      ∃ S ⊆ W.erase y, S.card ≤ s ∧ ∀ b, Same b a S → Fold F H x y b :=
    ⟨H p,fun _ hi => mem_erase.mpr ⟨ne_of_mem_of_not_mem hi ny,(size p pf).1 hi⟩,
      (size p pf).2,fun _ h => Or.inl ⟨_,pf,ny,h.trans e⟩⟩
  have right (p) (pf : p ∈ F) (nx : x ∉ H p) (e : Same (flipRow x y a) p (H p)) :
      ∃ S ⊆ W.erase y, S.card ≤ s ∧ ∀ b, Same b a S → Fold F H x y b := by
    refine ⟨(H p).image (Equiv.swap x y),?_,card_image_le.trans (size p pf).2,?_⟩
    · intro i hi
      have q := (swap_mem _ _).mp hi
      by_cases iy : i = y
      · simp [iy,nx] at q
      by_cases ix : i = x
      · exact mem_erase.mpr ⟨iy,ix.symm ▸ xw⟩
      rw [Equiv.swap_apply_of_ne_of_ne ix iy] at q
      exact mem_erase.mpr ⟨iy,(size p pf).1 q⟩
    intro b ba
    have e' : Same (flipRow x y b) (flipRow x y a) (H p) := by
      have hh := preserve (x:=x) (y:=y) ba
      exact hh.mono fun i hi => (swap_mem _ _).mpr (mem_image_of_mem _ hi)
    exact Or.inr (Or.inl ⟨_,pf,nx,e'.trans e⟩)
  rcases ha with ⟨p,pf,ny,e⟩|⟨p,pf,nx,e⟩|⟨⟨p,pf,ny,e⟩,⟨q,qf,nx,f⟩⟩
  · exact left p pf ny e
  · exact right p pf nx e
  by_cases xp : x ∈ H p
  · by_cases yq : y ∈ H q
    · let V := H p ∪ H q
      have yv : y ∈ V := mem_union_right _ yq
      have xv : x ∈ V.erase y := mem_erase.mpr ⟨xy,mem_union_left _ xp⟩
      have vw : V ⊆ W := union_subset (size p pf).1 (size q qf).1
      refine ⟨(V.erase y).erase x,(erase_subset _ _).trans (erase_subset_erase y vw),?_,?_⟩
      · have hv : V.card ≤ s+2 := room p pf q qf xp ny yq nx
        rw [card_erase_of_mem xv,card_erase_of_mem yv]
        omega
      intro b ba
      refine Or.inr (Or.inr ⟨⟨p,pf,ny,(ba.mono ?_).trans e⟩,
        ⟨q,qf,nx,(ba.mono ?_).trans f⟩⟩)
      · intro i hi
        obtain ⟨ix,ip⟩ := mem_erase.mp hi
        exact mem_erase.mpr ⟨ix,mem_erase.mpr ⟨ne_of_mem_of_not_mem ip ny,mem_union_left _ ip⟩⟩
      intro i hi
      obtain ⟨iy,iq⟩ := mem_erase.mp hi
      exact mem_erase.mpr ⟨ne_of_mem_of_not_mem iq nx,mem_erase.mpr ⟨iy,mem_union_right _ iq⟩⟩
    rw [erase_eq_of_notMem yq] at f
    exact right q qf nx ((swap_off a nx yq).trans f)
  rw [erase_eq_of_notMem xp] at e
  exact left p pf ny e

end UFold

theorem ulam_fold_pair {n t s : ℕ} (ht : 2 ≤ t) (tn : t ≤ n)
    (W : Pool n) (x y : Fin n) (xw : x ∈ W) (xy : x ≠ y)
    (F : Fam n) (ha : Anti F (n-t)) (H : Word n → Pool n)
    (size : ∀ a ∈ F, H a ⊆ W ∧ (H a).card ≤ s)
    (full : ∀ a ∈ F, cylinder a (univ \ H a) ⊆ F)
    (split : ∀ a ∈ F, x ∉ H a ∨ y ∉ H a)
    (room : ∀ a ∈ F, ∀ b ∈ F, x ∈ H a → y ∉ H a → y ∈ H b → x ∉ H b →
      (H a ∪ H b).card ≤ s+2) :
    ∃ G : Fam n, Anti G (n-t) ∧ F.card ≤ G.card ∧
      (∀ a ∈ F, a ∈ G ∨ Equiv.swap x y * a ∈ G) ∧
      ∀ a ∈ G, ∃ S ⊆ W.erase y, S.card ≤ s ∧ cylinder a (univ \ S) ⊆ G := by
  classical
  let G := (univ : Fam n).filter (Fold F H x y)
  have mem (a) : a ∈ G ↔ Fold F H x y a := by simp [G]
  obtain ⟨big,cov⟩ := size_fold x y split G (fun a => (mem a).mpr)
  have meet : Meet F H t := fun a af b bf =>
    ulam_complete_order_meet ht tn F ha _ _ a b (full a af) (full b bf)
  refine ⟨G,?_,big,cov,?_⟩
  · intro a ag b bg
    obtain ⟨U,tu,e⟩ := compatible meet ((mem a).mp ag) ((mem b).mp bg)
    rw [Nat.sub_sub_self tn]
    exact tu.trans (UFold.long e)
  intro a ag
  obtain ⟨S,ss,sc,sub⟩ := support xw xy size room ((mem a).mp ag)
  refine ⟨S,ss,sc,fun b hb => (mem b).mpr (sub b ?_)⟩
  have h := mem_cylinder.mp hb
  rwa [show univ \ (univ \ S) = S by ext; simp] at h
