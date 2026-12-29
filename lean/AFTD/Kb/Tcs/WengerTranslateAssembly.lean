import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteTranslateTwoLeaves
import AFTD.Kb.Tcs.WengerRowEmbedding
import AFTD.Kb.Tcs.WengerTwoTerminalTranslates
import AFTD.Kb.Tcs.CslibOmegaSequenceStepMk

/-!
# wenger_translate_assembly

Topic: graphs   Node: 3492ff416f42

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1. Construction using translated moment curves and the matching in (7).

In the row model over a field of prime order p at least three, a spanning family of moment translates with the tree count suffices for a simple closed sequence of length 2k for every p² < k ≤ p^(n+1), in dimension n at least one.
-/

namespace WGCyc

def Good {V : Type*} (R : V → V → Prop) (S : Set V) (f : ℕ → V) (n : ℕ) : Prop :=
  f n = f 0 ∧ Set.InjOn f (Set.Iio n) ∧ ∀ i < n, f i ∈ S ∧ R (f i) (f (i+1))

def Hit {V : Type*} (f : ℕ → V) (n : ℕ) (x y : V) : Prop :=
  ∃ i < n, f i = x ∧ f (i+1) = y

theorem insert {V : Type*} {R : V → V → Prop} {S T : Set V} {f g : ℕ → V}
    {n m : ℕ} {x y : V} (hf : Good R S f n) (hh : Hit f n x y)
    (hd : Disjoint S T) (hg : Set.InjOn g (Set.Iio m))
    (hs : ∀ i < m, g i ∈ T ∧ R (g i) (g (i+1))) (hx : R x (g 0)) (hy : g m = y) :
    ∃ h, Good R (S ∪ T) h (n+m) ∧
      (∀ a b, a ≠ x → Hit f n a b → Hit h (n+m) a b) ∧
      (∀ a b, Hit g m a b → Hit h (n+m) a b) := by
  obtain ⟨i, hi, hix, hiy⟩ := hh
  let e := fun j : ℕ => if j ≤ i then j else j + m
  let d := fun j : ℕ => i + 1 + j
  let h := fun j : ℕ =>
    if j ≤ i then f j else if j ≤ i + m then g (j - (i + 1)) else f (j - m)
  have he (j : ℕ) : h (e j) = f j := by
    by_cases hj : j ≤ i
    · simp [h, e, hj]
    · simp [h, e, hj, show ¬ j + m ≤ i by omega, show ¬ j + m ≤ i + m by omega]
  have hdm (j : ℕ) (hj : j ≤ m) : h (d j) = g j := by
    rcases lt_or_eq_of_le hj with hj' | hj'
    · simp [h, d, show ¬ i + 1 + j ≤ i by omega, show i + 1 + j ≤ i + m by omega]
    · subst j
      have hdend : d m = e (i + 1) := by simp [d, e]
      rw [hdend, he, hiy, hy]
  have enext (j : ℕ) (hj : j ≠ i) : e j + 1 = e (j + 1) := by
    by_cases hji : j ≤ i
    · simp [e, hji, show j + 1 ≤ i by omega]
    · simp only [e, if_neg hji, if_neg (show ¬ j + 1 ≤ i by omega)]
      omega
  have dnext (j : ℕ) : d j + 1 = d (j + 1) := by simp [d, Nat.add_assoc]
  have cover (j : ℕ) (hj : j < n + m) :
      (∃ k < n, j = e k) ∨ (∃ k < m, j = d k) := by
    by_cases hji : j ≤ i
    · exact Or.inl ⟨j, by omega, by simp [e, hji]⟩
    by_cases hjm : j ≤ i + m
    · exact Or.inr ⟨j - (i + 1), by omega, by dsimp [d]; omega⟩
    · refine Or.inl ⟨j - m, by omega, ?_⟩
      simp only [e, if_neg (show ¬ j - m ≤ i by omega)]
      omega
  have sep (j k : ℕ) (hj : j < n) (hk : k < m) : h (e j) ≠ h (d k) := by
    rw [he, hdm k hk.le]
    intro heq
    exact Set.disjoint_left.mp hd (hf.2.2 j hj).1 (heq.symm ▸ (hs k hk).1)
  refine ⟨h, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · have hent : e n = n + m := by simp [e, show ¬ n ≤ i by omega]
    have hez : e 0 = 0 := by simp [e]
    exact (congrArg h hent.symm).trans ((he n).trans
      (hf.1.trans ((he 0).symm.trans (congrArg h hez))))
  · intro j hj k hk
    change j < n + m at hj
    change k < n + m at hk
    rcases cover j hj with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;>
      rcases cover k hk with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ <;> intro heq
    · rw [he, he] at heq
      exact congrArg e (hf.2.1 (Set.mem_Iio.mpr ha) (Set.mem_Iio.mpr hb) heq)
    · exact (sep a b ha hb heq).elim
    · exact (sep b a hb ha heq.symm).elim
    · rw [hdm a ha.le, hdm b hb.le] at heq
      exact congrArg d (hg (Set.mem_Iio.mpr ha) (Set.mem_Iio.mpr hb) heq)
  · intro j hj
    rcases cover j hj with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · rw [he]
      refine ⟨Or.inl (hf.2.2 a ha).1, ?_⟩
      by_cases hai : a = i
      · subst a
        have hei : e i + 1 = d 0 := by simp [e, d]
        rw [hei, hdm 0 (Nat.zero_le m), hix]
        exact hx
      · rw [enext a hai, he]
        exact (hf.2.2 a ha).2
    · rw [dnext, hdm a ha.le, hdm (a + 1) ha]
      exact ⟨Or.inr (hs a ha).1, (hs a ha).2⟩
  · rintro a b hax ⟨j, hj, hja, hjb⟩
    have hji : j ≠ i := by
      intro heq
      subst j
      exact hax (hja.symm.trans hix)
    refine ⟨e j, ?_, (he j).trans hja, ?_⟩
    · dsimp [e]
      split <;> omega
    · rw [enext j hji, he, hjb]
  · rintro a b ⟨j, hj, hja, hjb⟩
    refine ⟨d j, ?_, (hdm j hj.le).trans hja, ?_⟩
    · dsimp [d]
      omega
    · rw [dnext j, hdm (j + 1) hj, hjb]

end WGCyc

namespace WGMap

open WGEmbed WGCyc
variable {F : Type*} [Field F] {n p : ℕ}
abbrev Row (n : ℕ) (F : Type*) := Fin n → F
abbrev V (n : ℕ) (F : Type*) := Row n F × F × Bool
def R (x y : V n F) : Prop := Adj n F x y ∨ Adj n F y x

def slot (y : Row n F) (a : F) (i : ℕ) : V n F :=
  (y,a+↑(i/2),decide (i%2 = 1))

theorem even (y : Row n F) (a : F) (i : ℕ) : slot y a (2*i) = (y,a+↑i,false) := by
  simp [slot]
theorem odd (y : Row n F) (a : F) (i : ℕ) : slot y a (2*i+1) = (y,a+↑i,true) := by
  simp [slot,show (2*i+1)/2=i by omega]

theorem next (y : Row n F) (a : F) (i : ℕ) : R (slot y a i) (slot y a (i+1)) := by
  rcases Nat.even_or_odd i with ⟨k,h⟩ | ⟨k,h⟩
  · rw [show i = 2*k by omega,even,odd]
    exact .inr ⟨rfl,rfl,.inl ⟨rfl,.inl rfl⟩⟩
  · rw [show i = 2*k+1 by omega,odd,show 2*k+1+1 = 2*(k+1) by omega,even]
    exact .inl ⟨rfl,rfl,.inl ⟨rfl,.inr (by simp [add_assoc])⟩⟩

theorem jump (b : Row n F) (a : F) :
    R (b-moment a,a,true) (b-moment (a+1),a+1+1,false) :=
  .inl ⟨rfl,rfl,.inr (.inl ⟨by simp, by simp [add_assoc,one_add_one_eq_two]⟩)⟩

theorem inj {n : ℕ} (hn : 1 ≤ n) : Function.Injective (moment (n:=n) (F:=F)) := by
  intro r s h
  simpa [moment] using congrFun h ⟨0,hn⟩

def place (b : Row n F) (a : F) (z : ℕ × ℕ) : V n F :=
  let r := a + 1 + z.1
  slot (b - moment r) r z.2

variable [CharP F p]
include p

theorem injSlot (y : Row n F) (a : F) :
    Set.InjOn (slot y a) (Set.Iio (2*p)) := by
  intro i hi j hj he
  change i < 2*p at hi
  change j < 2*p at hj
  simp only [slot,Prod.mk.injEq,true_and,add_right_inj,decide_eq_decide] at he
  have := CharP.natCast_injOn_Iio F p (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) he.1
  omega

theorem wrap (y : Row n F) (a : F) : slot y a (2*p) = slot y a 0 := by
  rw [even]
  simp [slot]

theorem place_inj (hn : 1 ≤ n) (b : Row n F) (a : F) {z w : ℕ × ℕ}
    (hz : z.1 < p ∧ z.2 < 2*p) (hw : w.1 < p ∧ w.2 < 2*p)
    (he : place b a z = place b a w) : z = w := by
  rcases z with ⟨i,j⟩
  rcases w with ⟨k,l⟩
  have h := congrArg Prod.fst he
  change b - moment (a+1+(i:F)) = b - moment (a+1+(k:F)) at h
  have eqm : moment (n:=n) (a+1+(i:F)) = moment (a+1+(k:F)) := by simpa using h
  have e := inj hn eqm
  have ik : i = k := CharP.natCast_injOn_Iio F p hz.1 hw.1 (add_left_cancel e)
  subst k
  have jl : j = l := injSlot (p:=p) _ _ hz.2 hw.2 he
  rw [jl]

theorem edge (hp : 3 ≤ p) (b : Row n F) (a : F) {z w : ℕ × ℕ}
    (h : WGStrip.Step p z w) : R (place b a z) (place b a w) := by
  rcases z with ⟨i,j⟩
  rcases w with ⟨k,l⟩
  simp only [WGStrip.Step] at h
  simp only [place]
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · rcases h with rfl | rfl | ⟨hj,rfl⟩ | ⟨hl,rfl⟩
    · exact next _ _ _
    · exact Or.symm (next _ _ _)
    · rw [← wrap (p:=p) _ _ ,← hj]
      exact next _ _ _
    · rw [← wrap (p:=p) _ _ ,← hl]
      exact Or.symm (next _ _ _)
  · rw [Nat.cast_add,Nat.cast_one,← add_assoc]
    let t := a+1+(i:F)
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simpa [slot,t] using jump b t
    · rw [show 2*p-2 = 2*(p-1) by omega,even,Nat.cast_sub (by omega),CharP.cast_eq_zero F p,Nat.cast_one]
      have e : slot (b-moment t) t 3 = (b-moment t,t+1,true) := by simp [slot]
      rw [e,show t+1+(0-1)=t by ring]
      refine .inl ⟨rfl,rfl,.inr (.inr ⟨?_,?_⟩)⟩ <;> simp [t]

variable [Fintype F]
theorem find (hf : Fintype.card F = p) (a r : F) : ∃ j < p, a+(j:F) = r := by
  let f (j : Fin p) : F := a+(j.val:F)
  have hi : Function.Injective f := by
    intro i j h
    exact Fin.ext (CharP.natCast_injOn_Iio F p i.isLt j.isLt (add_left_cancel h))
  obtain ⟨j,hj⟩ := (Fintype.bijective_iff_injective_and_card f).2 ⟨hi,by simp [hf]⟩ |>.surjective r
  exact ⟨j.val,j.isLt,hj⟩

end WGMap

namespace WGStrip
open WGCyc

def keep (p j : ℕ) : ℕ := if j+1=p then 0 else 2*j+2

theorem straight {p : ℕ} (hp : 3 ≤ p) (m : ℕ) :
    ∃ f : ℕ → ℕ × ℕ, f 0 = (0,2) ∧ f (2*p*m) = (m,2) ∧
    (∀ i < 2*p*m, (f i).1 < m ∧ (f i).2 < 2*p ∧ Step p (f i) (f (i+1))) ∧
    Set.InjOn f (Set.Iio (2*p*m)) ∧
    ∀ i < m, ∀ j < p, 0 < j → Hit f (2*p*m) (i,2*j+1) (i,keep p j) := by
  have hp' : 0 < 2*p := by omega
  let s (i : ℕ) := if i+2 < 2*p then i+2 else i+2-2*p
  let f (t : ℕ) := (t/(2*p),s (t%(2*p)))
  have atpos (i r : ℕ) (hr : r < 2*p) : f (2*p*i+r) = (i,s r) := by
    simp [f,Nat.mul_add_div hp',Nat.div_eq_of_lt hr,Nat.mod_eq_of_lt hr]
  have endpos (i : ℕ) : f (2*p*i) = (i,2) := by
    simpa [s,show 0+2 < 2*p by omega] using atpos i 0 hp'
  refine ⟨f,by simpa using endpos 0,endpos m,?_,?_,?_⟩
  · intro t ht
    let i := t/(2*p)
    let r := t%(2*p)
    have hi : i < m := (Nat.div_lt_iff_lt_mul hp').2 (by rwa [Nat.mul_comm])
    have hr : r < 2*p := Nat.mod_lt _ hp'
    have eq : t = 2*p*i+r := (Nat.div_add_mod t (2*p)).symm
    rw [eq,atpos _ _ hr]
    refine ⟨hi,by simp only [s]; split <;> omega,?_⟩
    by_cases he : r+1 < 2*p
    · rw [Nat.add_assoc,atpos _ _ he]
      simp [Step,s]
      split_ifs <;> omega
    · rw [show 2*p*i+r+1 = 2*p*(i+1) by rw [Nat.mul_succ]; omega, endpos]
      exact .inr ⟨rfl,.inl ⟨by simp only [s]; split <;> omega,rfl⟩⟩
  · intro i _ j _ h
    have hi := Nat.mod_lt i hp'
    have hj := Nat.mod_lt j hp'
    simp only [f,Prod.mk.injEq] at h
    have he : i%(2*p) = j%(2*p) := by
      have hh := h.2
      simp only [s] at hh
      split_ifs at hh <;> omega
    exact (Nat.div_add_mod i (2*p)).symm.trans (by rw [h.1,he,Nat.div_add_mod])
  · intro i hi j hj hj'
    refine ⟨2*p*i+(2*j-1),?_,?_,?_⟩
    · have h := Nat.mul_le_mul_left (2*p) hi
      rw [Nat.mul_succ] at h
      omega
    · rw [atpos _ _ (by omega)]
      simp [s]
      split <;> omega
    · rw [Nat.add_assoc,atpos _ _ (by omega)]
      simp [s,keep]
      split_ifs <;> omega
end WGStrip

namespace WGMap
open WGEmbed WGCyc
variable {F : Type*} [Field F] {n p : ℕ} [Fintype F] [DecidableEq F] [CharP F p]
noncomputable def pack (b : Row n F) : Finset (Row n F) :=
  Finset.univ.image fun t : F => b - moment t
theorem mem (b : Row n F) (a : F) : b - moment a ∈ pack b :=
  Finset.mem_image_of_mem _ (Finset.mem_univ a)
theorem mkcard (hn : 1 ≤ n) (b : Row n F) : (pack b).card = Fintype.card F := by
  rw [pack, Finset.card_image_of_injective, Finset.card_univ]
  intro x y h
  apply inj hn
  simpa using h

def onRows (S : Finset (Row n F)) : Set (V n F) := {x | x.1 ∈ S}
def Ports (S T : Finset (Row n F)) (f : ℕ → V n F) (l : ℕ) : Prop :=
  ∀ y ∈ S, ∀ a : F, ¬ pack (y+moment a) ⊆ T → Hit f l (y,a,true) (y,a+1,false)

omit [CharP F p] in
theorem free {S : Finset (Row n F)} {b x : Row n F} (hn : 1 ≤ n) (hp : 3 ≤ p)
    (hf : Fintype.card F = p) (he : pack b ∩ S = {x}) :
    x ∈ S ∧ ∃ a : F, x = b - moment a ∧ ¬ pack (x + moment a) ⊆ S := by
  have hx := Finset.mem_inter.mp (show x ∈ pack b ∩ S by simp [he])
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hx.1
  refine ⟨hx.2,a,ha.symm,?_⟩
  rw [← ha,sub_add_cancel]
  intro h
  rw [Finset.inter_eq_left.mpr h] at he
  have e := mkcard hn b
  rw [he,Finset.card_singleton,hf] at e
  omega

include p
omit [Fintype F] [DecidableEq F] in
theorem nonzero (hp : 3 ≤ p) (a : F) {i : ℕ} (hi : i < p-1) :
    a+1+(i:F) ≠ a := by
  intro e
  have : ((i+1 : ℕ) : F) = 0 := by push_cast; linear_combination e
  have := Nat.le_of_dvd (show 0 < i+1 by omega) ((CharP.cast_eq_zero_iff F p _).mp this)
  omega

theorem attach {S U : Finset (Row n F)} {b : Row n F} {a : F}
    (hn : 1 ≤ n) (hp : 3 ≤ p)
    (he : pack b ∩ S = {b-moment a})
    {f : ℕ → V n F} {l m : ℕ} (hf : Good R (onRows S) f l)
    (hport : Ports U S f l)
    (hh : Hit f l (b-moment a,a,true) (b-moment a,a+1,false))
    {g : ℕ → ℕ × ℕ} (g0 : g 0 = (0,2)) (gm : g m = (p-1,2))
    (gs : ∀ i < m, (g i).1 < p-1 ∧ (g i).2 < 2*p ∧ WGStrip.Step p (g i) (g (i+1)))
    (gi : Set.InjOn g (Set.Iio m)) :
    ∃ h, Good R (onRows (S ∪ pack b)) h (l+m) ∧ Ports U (S ∪ pack b) h (l+m) ∧
      ∀ x y, Hit (place b a ∘ g) m x y → Hit h (l+m) x y := by
  let T := pack b \ S
  have hd : Disjoint (onRows S) (onRows T) := by
    exact Set.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx
  have hg : Set.InjOn (place b a ∘ g) (Set.Iio m) := by
    intro i hi j hj h
    exact gi hi hj (place_inj hn b a ⟨lt_trans (gs i hi).1 (by omega),(gs i hi).2.1⟩
      ⟨lt_trans (gs j hj).1 (by omega),(gs j hj).2.1⟩ h)
  have hs (i : ℕ) (hi : i < m) :
      (place b a ∘ g) i ∈ onRows T ∧ R ((place b a ∘ g) i) ((place b a ∘ g) (i+1)) := by
    refine ⟨?_,edge hp b a (gs i hi).2.2⟩
    let r : F := a+1+(g i).1
    change b-moment r ∈ T
    refine Finset.mem_sdiff.mpr ⟨mem b r,fun h => ?_⟩
    have ee : b-moment r ∈ pack b ∩ S := Finset.mem_inter.mpr ⟨mem b r,h⟩
    rw [he,Finset.mem_singleton] at ee
    apply nonzero hp a (gs i hi).1
    exact inj hn (by simpa using ee)
  have hx : R (b-moment a,a,true) ((place b a ∘ g) 0) := by
    simpa [Function.comp_apply,g0,place,slot] using jump b a
  have hy : (place b a ∘ g) m = (b-moment a,a+1,false) := by
    simp [gm,place,slot,Nat.cast_sub (show 1 ≤ p by omega)]
  obtain ⟨h,good,old,new⟩ := WGCyc.insert hf hh hd hg hs hx hy
  have hh' : onRows S ∪ onRows T = onRows (S ∪ pack b) := by
    ext z
    simp [onRows,T]
    tauto
  rw [hh'] at good
  refine ⟨h,good,?_,new⟩
  intro y hy r hr
  apply old
  · intro eq
    simp only [Prod.mk.injEq] at eq
    apply hr
    rw [eq.1,eq.2.1,sub_add_cancel]
    exact Finset.subset_union_right
  · exact hport y hy r (fun h => hr (h.trans Finset.subset_union_left))

theorem full_port {b : Row n F} {a : F} {S : Finset (Row n F)}
    (hp : 3 ≤ p) (hf : Fintype.card F = p)
    (he : pack b ∩ S = {b-moment a})
    {g : ℕ → ℕ × ℕ} {m l : ℕ}
    (gk : ∀ i < p-1, ∀ j < p, 0 < j → Hit g m (i,2*j+1) (i,WGStrip.keep p j))
    {h : ℕ → V n F} (old : Ports S (S ∪ pack b) h l)
    (new : ∀ x y, Hit (place b a ∘ g) m x y → Hit h l x y) :
    Ports (S ∪ pack b) (S ∪ pack b) h l := by
  intro y hy r hr
  by_cases hy' : y ∈ S
  · exact old y hy' r hr
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp hy).resolve_left hy')
  obtain ⟨i,hi,e⟩ := find hf (a+1) t
  have hi' : i < p-1 := by
    by_contra! bad
    rw [show i=p-1 by omega,Nat.cast_sub (by omega),CharP.cast_eq_zero F p,Nat.cast_one] at e
    have ta : t=a := by linear_combination -e
    apply hy'
    rw [ta]
    exact (Finset.mem_inter.mp (show b - moment a ∈ pack b ∩ S by simp [he])).2
  obtain ⟨j,hj,ej⟩ := find hf t r
  have jp : 0 < j := by
    by_contra! hj0
    rw [show j=0 by omega,Nat.cast_zero,add_zero] at ej
    apply hr
    rw [← ej,sub_add_cancel]
    exact Finset.subset_union_right
  apply new
  obtain ⟨k,hk,xk,yk⟩ := gk i hi' j hj jp
  refine ⟨k,hk,?_,?_⟩
  · simp only [Function.comp_apply,xk,place,e,odd,ej]
  · rw [Function.comp_apply,yk]
    simp only [place,e]
    have hd : slot (b-moment t) t (WGStrip.keep p j) = slot (b-moment t) t (2*(j+1)) := by
      unfold WGStrip.keep
      split
      · rename_i hjp
        rw [hjp,wrap]
      · rw [show 2*j+2=2*(j+1) by omega]
    rw [hd,even,Nat.cast_add,Nat.cast_one,← add_assoc,ej]

end WGMap

namespace WGMap
open WGEmbed WGCyc
variable {F : Type*} [Field F] {n p : ℕ} [Fintype F] [DecidableEq F] [CharP F p]

theorem base_cycle (hf : Fintype.card F = p) (y : Row n F) :
    Good R (onRows {y}) (slot y 0) (2*p) ∧ Ports {y} {y} (slot y 0) (2*p) := by
  refine ⟨⟨wrap _ _,injSlot _ _,fun i _ => ⟨Finset.mem_singleton_self _,next _ _ _⟩⟩,?_⟩
  intro x hx r _
  obtain rfl := Finset.mem_singleton.mp hx
  obtain ⟨i,hi,e⟩ := find hf 0 r
  refine ⟨2*i+1,by omega,?_,?_⟩
  · rw [odd,e]
  · rw [show 2*i+1+1=2*(i+1) by omega,even,Nat.cast_add,Nat.cast_one,← add_assoc,e]

theorem tree_cycle (hn : 1 ≤ n) (hp : 3 ≤ p) (hf : Fintype.card F = p)
    {S : Finset (Row n F)} {m : ℕ} (g : WGTree.Grow pack m S) :
    ∃ f, Good R (onRows S) f (2*p*(1+m*(p-1))) ∧ Ports S S f (2*p*(1+m*(p-1))) := by
  induction g with
  | root y =>
    simp only [zero_mul,add_zero,mul_one]
    exact ⟨_,base_cycle hf y⟩
  | @extend m S g b x he ih =>
    obtain ⟨f,hf',avail⟩ := ih
    obtain ⟨hx,a,rfl,hnsub⟩ := free hn hp hf he
    obtain ⟨w,h0,hm,hs,hi,hk⟩ := WGStrip.straight hp (p-1)
    obtain ⟨h,good,old,new⟩ := attach hn hp he hf' avail
      (avail _ hx a hnsub) h0 hm hs hi
    rw [show 2*p*(1+(m+1)*(p-1)) = 2*p*(1+m*(p-1))+2*p*(p-1) by ring]
    exact ⟨h,good,full_port hp hf he hk old new⟩

theorem leaf_cycle (hn : 1 ≤ n) (hp : 3 ≤ p) (hf : Fintype.card F = p)
    {S U : Finset (Row n F)} {b x : Row n F}
    (he : pack b ∩ S = {x}) (hx : x ∈ U) {f : ℕ → V n F} {l : ℕ}
    (hg : Good R (onRows S) f l) (hport : Ports U S f l)
    {m : ℕ} (hrun : WGStrip.Run p (p-1) 2 2 m) :
    ∃ h, Good R (onRows (S ∪ pack b)) h (l+m) ∧ Ports U (S ∪ pack b) h (l+m) := by
  obtain ⟨_,a,rfl,hnsub⟩ := free hn hp hf he
  obtain ⟨w,h0,hm,hs,hi⟩ := hrun
  obtain ⟨h,good,old,_⟩ := attach hn hp he hg hport (hport _ hx a hnsub) h0 hm hs hi
  exact ⟨h,good,old⟩
end WGMap

open WGEmbed WGMap WGCyc

theorem wenger_translate_assembly {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p : ℕ) [CharP F p] (hp : p.Prime) (hf : Fintype.card F = p)
    (n k : ℕ) (hn : 1 ≤ n) (hp3 : 3 ≤ p)
    (hk : p^2 < k) (hkp : k ≤ p^(n+1))
    (B : Finset (Row n F)) (bc : B.card*(p-1)+1 = p^n)
    (conn : ∀ P : Row n F → Prop, (∀ b ∈ B, ∀ x ∈ pack b, ∀ y ∈ pack b, P x → P y) →
      ∀ x y, P x → P y) :
    ∃ w : ℕ → V n F, Good R Set.univ w (2*k) := by
  let L (m : ℕ) := (1+m*(p-1))*p
  have hb : k ≤ L B.card := by
    unfold L
    rw [add_comm,bc,← pow_succ]
    exact hkp
  have hex : ∃ t, k ≤ L t := ⟨B.card,hb⟩
  obtain ⟨m,hm,he,hd⟩ : ∃ m, m+2 ≤ B.card ∧ k ≤ L (m+2) ∧ L (m+1) < k := by
    let t := Nat.find hex
    have ht : k ≤ L t := Nat.find_spec hex
    have ht' : t ≤ B.card := Nat.find_min' hex hb
    have ht2 : 2 ≤ t := by
      by_contra! h
      interval_cases t
      · simp [L] at ht
        have := Nat.le_mul_of_pos_left p (show 0 < p by omega)
        rw [sq] at hk
        omega
      · simp only [L,one_mul] at ht
        rw [show 1+(p-1)=p by omega] at ht
        rw [sq] at hk
        omega
    refine ⟨t-2,by omega,by rwa [show t-2+2=t by omega],?_⟩
    exact lt_of_not_ge (Nat.find_min hex (show t-2+1 < t by omega))
  have hec (b : Row n F) : (pack b).card = p := (mkcard hn b).trans hf
  have hbc : B.card*(p-1)+1 = Fintype.card (Row n F) := by
    simpa [Row,Fintype.card_fun,hf] using bc
  obtain ⟨S,b,c,x,y,g,hb,hc,hy⟩ :=
    finite_translate_two_leaves pack B p (by omega) hec hbc conn m hm
  let d := L (m+2)-k
  have hd' : d < p*(p-1) := by
    have eq : L (m+2)=L (m+1)+p*(p-1) := by unfold L; ring
    unfold d
    omega
  obtain ⟨l,r,hl,hr,eq⟩ := wenger_two_terminal_translates hp3 (hp.odd_of_ne_two (by omega)) d hd'
  obtain ⟨f,good,ports⟩ := tree_cycle hn hp3 hf g
  have hx : x ∈ S := (Finset.mem_inter.mp (show x ∈ pack b ∩ S by simp [hb])).2
  obtain ⟨f',good',ports'⟩ := leaf_cycle hn hp3 hf hb hx good ports hl
  obtain ⟨w,hw,_⟩ := leaf_cycle hn hp3 hf hc hy good' ports' hr
  have len : 2*p*(1+m*(p-1))+l+r = 2*k := by
    have h0 : 2*L (m+2) = 2*p*(1+m*(p-1))+2*(2*p*(p-1)) := by unfold L; ring
    unfold d at eq
    omega
  rw [len] at hw
  exact ⟨w,hw.1,hw.2.1,fun i hi => ⟨Set.mem_univ _,(hw.2.2 i hi).2⟩⟩
