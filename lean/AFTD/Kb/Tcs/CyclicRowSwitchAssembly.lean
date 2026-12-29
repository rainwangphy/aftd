import AFTD.Prelude
import AFTD.Kb.Tcs.WengerTranslateAssembly
import AFTD.Kb.Tcs.FiniteMarkedTwoLeaves
import AFTD.Kb.Tcs.WengerTwoTerminalTranslates
import AFTD.Kb.Tcs.FiniteTranslateTwoLeaves
import AFTD.Kb.Tcs.V

/-!
# cyclic_row_switch_assembly

Topic: graphs   Node: 7a9c477a36f4

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1 and the regular action in Section 3. Auxiliary to the short row construction over nonprime fields.

Suppose cyclic rows of p pairs admit p-way switches on a tree with disjoint cut positions and two kinds of links in a covering subfamily. For odd prime p, each half-length above (2p−1)p up to the total number of pairs is realized in the symmetric relation on the two copies of the positions.
-/

namespace WGSlot
open WGCyc
open scoped Fin.NatCast

abbrev Pos (r p : ℕ) := Fin r × Fin p
abbrev V (r p : ℕ) := Pos r p × Bool

variable {p r : ℕ} [Fact p.Prime]
    {I : Type*} {b : I → Fin p → Pos r p} {M : I → Prop} {R : V r p → V r p → Prop}

def move (a : Pos r p) (k : Fin p) : Pos r p := (a.1,a.2+k)
def slot (a : Pos r p) (k : ℕ) : V r p := (move a ((k/2 : ℕ) : Fin p),decide (k%2=1))
def head (a : Pos r p) : V r p := (move a 1,false)
def tail (a : Pos r p) : V r p := (a,true)

def rowSet (b : I → Fin p → Pos r p) (a : I) :=
  Finset.univ.image (fun j => (b a j).1)

def region (p : ℕ) (S : Finset (Fin r)) : Set (V r p) := {x | x.1.1 ∈ S}

def port (b : I → Fin p → Pos r p) (U S : Finset (Fin r)) (f : ℕ → V r p) (l : ℕ) :=
  ∀ a i, (b a i).1 ∈ U → ¬rowSet b a ⊆ S → Hit f l (tail (b a i)) (head (b a i))

structure Data (b : I → Fin p → Pos r p) (M : I → Prop) (R : V r p → V r p → Prop) : Prop where
  hp : 3 ≤ p
  symm : ∀ {x y}, R x y → R y x
  matched : ∀ x, R (x,false) (x,true)
  one : ∀ x, R (tail x) (head x)
  cross : ∀ a i, R (tail (b a i)) (head (b a (i+1)))
  chord : ∀ a, M a → ∀ i, R (tail (move (b a i) 1)) (move (b a (i+1)) (-1),false)
  rowinj : ∀ a, Function.Injective (fun i => (b a i).1)
  unique : ∀ a c i j, b a i=b c j → a=c

lemma even (x : Pos r p) (i : ℕ) : slot x (2*i) = (move x (i : Fin p),false) := by
  simp [slot]
lemma odd (x : Pos r p) (i : ℕ) : slot x (2*i+1) = tail (move x (i : Fin p)) := by
  simp [slot,tail,show (2*i+1)/2=i by omega]
lemma wrap (x : Pos r p) : slot x (2*p)=slot x 0 := by simp [slot]
lemma one (x : Pos r p) : slot x 1=tail x := by simp [slot,tail,move]
lemma two (x : Pos r p) : slot x 2=head x := by simp [slot,head]
lemma succ (d : Data b M R) (x : Pos r p) (i : ℕ) : R (slot x i) (slot x (i+1)) := by
  rcases Nat.even_or_odd i with ⟨k,h⟩|⟨k,h⟩
  · rw [show i=2*k by omega,even,odd]
    exact d.matched _
  · rw [show i=2*k+1 by omega,odd,show 2*k+1+1=2*(k+1) by omega,even]
    simpa [head,move,add_assoc] using d.one (move x (k:Fin p))

lemma same {x : Pos r p} {i j : ℕ} (hi : i < 2*p) (hj : j < 2*p)
    (h : slot x i=slot x j) : i=j := by
  have ht := congrArg Prod.snd h
  have he := congrArg (fun z => z.1.2) h
  simp only [slot,move,add_right_inj] at he
  have eq := congrArg Fin.val he
  rw [Fin.val_cast_of_lt (by omega : i/2<p),Fin.val_cast_of_lt (by omega : j/2<p)] at eq
  simp only [slot,decide_eq_decide] at ht
  omega

def idx (w : Fin p) (i : ℕ) := w+1+(i : Fin p)
def place (b : I → Fin p → Pos r p) (a : I) (w : Fin p) (z : ℕ × ℕ) :=
  slot (b a (idx w z.1)) z.2

lemma idx_last (w : Fin p) : idx w (p-1)=w := by
  have ep : 1 ≤ p := (Fact.out : p.Prime).pos
  rw [idx,add_assoc,add_comm (1:Fin p),← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel ep,Fin.natCast_self,add_zero]

lemma idx_uniq (w : Fin p) {i j : ℕ} (hi : i < p) (hj : j < p)
    (h : idx w i=idx w j) : i=j := by
  have he := congrArg Fin.val (add_left_cancel h)
  rwa [Fin.val_cast_of_lt hi,Fin.val_cast_of_lt hj] at he

lemma idx_shift (w : Fin p) (i : ℕ) : idx w (i+1)=idx w i+1 := by
  simp [idx,add_assoc]

lemma place_inj (d : Data b M R) (a : I) (w : Fin p) {x y : ℕ × ℕ}
    (hx : x.1 < p ∧ x.2 < 2*p) (hy : y.1 < p ∧ y.2 < 2*p)
    (h : place b a w x=place b a w y) : x=y := by
  have e := d.rowinj a (show (b a (idx w x.1)).1=(b a (idx w y.1)).1 from
    congrArg (fun z => z.1.1) h)
  refine Prod.ext (idx_uniq w hx.1 hy.1 e) (same hx.2 hy.2 (x := b a (idx w y.1)) ?_)
  rwa [place,place,e] at h

lemma edge (d : Data b M R) (a : I) (w : Fin p) {x y : ℕ × ℕ} (h : WGStrip.Step p x y)
    (allowed : x.2=3 → x.1+1=y.1 → M a) : R (place b a w x) (place b a w y) := by
  rcases x with ⟨i,j⟩
  rcases y with ⟨k,l⟩
  simp only [WGStrip.Step] at h
  simp only [place]
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · rcases h with rfl | rfl | ⟨hj,rfl⟩ | ⟨hl,rfl⟩
    · exact succ d _ _
    · exact d.symm (succ d _ _)
    · rw [← wrap,← hj]
      exact succ d _ _
    · rw [← wrap,← hl]
      exact d.symm (succ d _ _)
  · rw [idx_shift]
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [one,two]
      exact d.cross _ _
    · have hp := d.hp
      have neg : ((p-1:ℕ) : Fin p) = -1 := by
        apply eq_neg_of_add_eq_zero_left
        rw [← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ p),Fin.natCast_self]
      rw [show 2*p-2=2*(p-1) by omega,even,neg,show 3=2*1+1 by decide,odd,Nat.cast_one]
      exact d.chord a (allowed rfl rfl) _
end WGSlot

namespace WGSlot
open WGCyc
open scoped Fin.NatCast
variable {p r : ℕ} [Fact p.Prime]
    {I : Type*} {b : I → Fin p → Pos r p} {M : I → Prop} {R : V r p → V r p → Prop}

lemma find (a t : Fin p) : ∃ i < p, a+(i : Fin p)=t :=
  ⟨(t-a).val,(t-a).isLt,by rw [Fin.cast_val_eq_self,add_sub_cancel]⟩

lemma row_card (d : Data b M R) (a : I) : (rowSet b a).card=p := by
  rw [rowSet,Finset.card_image_of_injective _ (d.rowinj a),Finset.card_univ,Fintype.card_fin]

omit [Fact p.Prime] in
lemma mem (b : I → Fin p → Pos r p) (a : I) (i : Fin p) :
    (b a i).1 ∈ rowSet b a := Finset.mem_image_of_mem _ (Finset.mem_univ i)

lemma attach (d : Data b M R) {S U : Finset (Fin r)} {a : I} {w : Fin p}
    (he : rowSet b a ∩ S={(b a w).1}) (hu : (b a w).1 ∈ U)
    {f : ℕ → V r p} {l m : ℕ} (hf : Good R (region p S) f l) (hport : port b U S f l)
    {g : ℕ → ℕ × ℕ} (g0 : g 0 = (0,2)) (gm : g m = (p-1,2))
    (gs : ∀ i < m, (g i).1 < p-1 ∧ (g i).2 < 2*p ∧ WGStrip.Step p (g i) (g (i+1)))
    (gi : Set.InjOn g (Set.Iio m))
    (ok : ∀ i < m, (g i).2=3 → (g i).1+1=(g (i+1)).1 → M a) :
    ∃ h, Good R (region p (S ∪ rowSet b a)) h (l+m) ∧ port b U (S ∪ rowSet b a) h (l+m) ∧
      ∀ x y, Hit (place b a w ∘ g) m x y → Hit h (l+m) x y := by
  have hp := d.hp
  have hh := hport a w hu (by
    intro sub
    rw [Finset.inter_eq_left.mpr sub] at he
    have h := row_card d a
    rw [he,Finset.card_singleton] at h
    omega)
  let T := rowSet b a \ S
  have hd : Disjoint (region p S) (region p T) := by
    exact Set.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx
  have hg : Set.InjOn (place b a w ∘ g) (Set.Iio m) := by
    intro i hi j hj h
    exact gi hi hj (place_inj d a w ⟨lt_trans (gs i hi).1 (by omega),(gs i hi).2.1⟩
      ⟨lt_trans (gs j hj).1 (by omega),(gs j hj).2.1⟩ h)
  have hs (i : ℕ) (hi : i < m) :
      (place b a w ∘ g) i ∈ region p T ∧ R ((place b a w ∘ g) i) ((place b a w ∘ g) (i+1)) := by
    refine ⟨?_,edge d a w (gs i hi).2.2 (ok i hi)⟩
    change (b a (idx w (g i).1)).1 ∈ T
    refine Finset.mem_sdiff.mpr ⟨mem _ _ _,fun h => ?_⟩
    have e := Finset.mem_inter.mpr ⟨mem b a (idx w (g i).1),h⟩
    rw [he,Finset.mem_singleton] at e
    have hh := d.rowinj a e
    have hl := (gs i hi).1
    exact (ne_of_lt hl) (idx_uniq w (by omega) (by omega) (hh.trans (idx_last w).symm))
  have hx : R (tail (b a w)) ((place b a w ∘ g) 0) := by
    simpa [Function.comp_apply,g0,place,two,idx] using d.cross a w
  have hy : (place b a w ∘ g) m = head (b a w) := by
    simp [gm,place,idx_last,two]
  obtain ⟨h,good,old,new⟩ := WGCyc.insert hf hh hd hg hs hx hy
  have hh' : region p S ∪ region p T = region p (S ∪ rowSet b a) := by
    ext z
    simp [region,T]
    tauto
  rw [hh'] at good
  refine ⟨h,good,?_,new⟩
  intro c j hy hr
  apply old
  · intro eq
    have e := d.unique c a j w (congrArg Prod.fst eq)
    apply hr
    rw [e]
    exact Finset.subset_union_right
  · exact hport c j hy (fun h => hr (h.trans Finset.subset_union_left))

lemma full_port (d : Data b M R) {S : Finset (Fin r)} {a : I} {w : Fin p}
    (he : rowSet b a ∩ S={(b a w).1})
    {g : ℕ → ℕ × ℕ} {m l : ℕ}
    (gk : ∀ i < p-1, ∀ j < p, 0 < j → Hit g m (i,2*j+1) (i,WGStrip.keep p j))
    {h : ℕ → V r p} (old : port b S (S ∪ rowSet b a) h l)
    (new : ∀ x y, Hit (place b a w ∘ g) m x y → Hit h l x y) :
    port b (S ∪ rowSet b a) (S ∪ rowSet b a) h l := by
  intro c u hy hr
  by_cases hs : (b c u).1 ∈ S
  · exact old c u hs hr
  obtain ⟨t,_,ht⟩ := Finset.mem_image.mp ((Finset.mem_union.mp hy).resolve_left hs)
  obtain ⟨i,hi,e⟩ := find (w+1) t
  change idx w i=t at e
  have hi' : i < p-1 := by
    by_contra! bad
    rw [show i=p-1 by omega,idx_last] at e
    apply hs
    rw [← ht,← e]
    exact (Finset.mem_inter.mp (show (b a w).1 ∈ rowSet b a ∩ S by simp [he])).2
  obtain ⟨j,hj,ej⟩ := find (b a t).2 (b c u).2
  have eq : move (b a t) (j:Fin p)=b c u := Prod.ext ht ej
  have jp : 0 < j := by
    by_contra! hj0
    have eq' : b a t=b c u := by simpa [show j=0 by omega,move] using eq
    apply hr
    rw [← d.unique _ _ _ _ eq']
    exact Finset.subset_union_right
  apply new
  obtain ⟨k,hk,xk,yk⟩ := gk i hi' j hj jp
  refine ⟨k,hk,?_,?_⟩
  · simp only [Function.comp_apply,xk,place,e,odd,eq]
  · simp only [Function.comp_apply,yk,place,e]
    have hd : slot (b a t) (WGStrip.keep p j) = slot (b a t) (2*(j+1)) := by
      unfold WGStrip.keep
      split
      · rename_i hjp
        rw [hjp,wrap]
      · rw [show 2*j+2=2*(j+1) by omega]
    rw [hd,even,Nat.cast_succ,← eq]
    simp [head,move,add_assoc]

end WGSlot

namespace WGSlot
open WGCyc
open scoped Fin.NatCast
variable {p r : ℕ} [Fact p.Prime]
    {I : Type*} {b : I → Fin p → Pos r p} {M : I → Prop} {R : V r p → V r p → Prop}

lemma tree_cycle (d : Data b M R) {m : ℕ} {S : Finset (Fin r)}
    (g : WGTree.Grow (rowSet b) m S) :
    ∃ f, Good R (region p S) f (2*p*(1+m*(p-1))) ∧ port b S S f (2*p*(1+m*(p-1))) := by
  have hp := d.hp
  induction g with
  | root x =>
    simp only [zero_mul,add_zero,mul_one]
    refine ⟨slot (x,0),⟨wrap _,fun i hi j hj e => same hi hj e,
      fun i _ => ⟨Finset.mem_singleton_self _,succ d _ _⟩⟩,?_⟩
    intro a i hx _
    have sm := Finset.mem_singleton.mp hx
    have e : move (x,0) ((b a i).2.val:Fin p)=b a i :=
      Prod.ext sm.symm (by simp [move])
    refine ⟨2*(b a i).2.val+1,by omega,?_,?_⟩
    · rw [odd,e]
    · rw [show 2*(b a i).2.val+1+1=2*((b a i).2.val+1) by omega,even,Nat.cast_succ]
      have step (z : Fin p) : move (x,0) (z+1) = move (move (x,0) z) 1 := by simp [move]
      rw [step,e]
      rfl
  | @extend m S g a x he ih =>
    obtain ⟨f,hf,avail⟩ := ih
    have hx := Finset.mem_inter.mp (show x ∈ rowSet b a ∩ S by simp [he])
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hx.1
    obtain ⟨u,h0,hm,hs,hi,hk⟩ := WGStrip.straight hp (p-1)
    have ok : ∀ i < 2*p*(p-1), (u i).2=3 → (u i).1+1=(u (i+1)).1 → M a := by
      intro i lt h3 cr
      obtain ⟨j,hj,e1,e2⟩ := hk _ (hs i lt).1 1 (by omega) (by decide)
      have ej : j=i := hi hj lt (e1.trans (Prod.ext rfl h3.symm))
      subst j
      rw [e2] at cr
      simp at cr
    obtain ⟨h,good,old,new⟩ := attach d he hx.2 hf avail h0 hm hs hi ok
    rw [show 2*p*(1+(m+1)*(p-1))=2*p*(1+m*(p-1))+2*p*(p-1) by ring]
    exact ⟨h,good,full_port d he hk old new⟩

lemma leaf (d : Data b M R) {a : I} (ma : M a) {x : Fin r} {S U : Finset (Fin r)}
    (he : rowSet b a ∩ S={x}) (hx : x ∈ U)
    {f : ℕ → V r p} {l : ℕ} (hf : Good R (region p S) f l) (avail : port b U S f l)
    {m : ℕ} (hrun : WGStrip.Run p (p-1) 2 2 m) :
    ∃ h, Good R (region p (S ∪ rowSet b a)) h (l+m) ∧ port b U (S ∪ rowSet b a) h (l+m) := by
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp
    (Finset.mem_inter.mp (show x ∈ rowSet b a ∩ S by simp [he])).1
  obtain ⟨u,h0,hm,hs,hi⟩ := hrun
  obtain ⟨h,good,old,_⟩ := attach d he hx hf avail h0 hm hs hi (fun _ _ _ _ => ma)
  exact ⟨h,good,old⟩

end WGSlot

open WGSlot WGCyc in
theorem cyclic_row_switch_assembly {p r : ℕ} [Fact p.Prime]
    {I : Type*} [Fintype I] (b : I → Fin p → WGSlot.Pos r p) (M : I → Prop)
    (R : WGSlot.V r p → WGSlot.V r p → Prop) (d : WGSlot.Data b M R)
    (hc : Fintype.card I*(p-1)+1=r)
    (tr : ∀ P : Fin r → Prop, (∀ a i j, P (b a i).1 → P (b a j).1) →
      ∀ x y, P x → P y)
    (all : ∀ x : Fin r, ∃ a, M a ∧ ∃ i, (b a i).1=x)
    (k : ℕ) (hk : (1+2*(p-1))*p < k) (hkp : k ≤ r*p) :
    ∃ f, Good R Set.univ f (2*k) := by
  classical
  have hp := d.hp
  have : Nonempty (Fin r) := ⟨⟨0,by omega⟩⟩
  let L (m : ℕ) := (1+m*(p-1))*p
  have hb : k ≤ L (Fintype.card I) := by
    unfold L
    rw [add_comm,hc]
    exact hkp
  have hex : ∃ t, k ≤ L t := ⟨_,hb⟩
  obtain ⟨m,hm,he,hd⟩ : ∃ m, m+3 ≤ Fintype.card I ∧ k ≤ L (m+3) ∧ L (m+2) < k := by
    let t := Nat.find hex
    have ht : k ≤ L t := Nat.find_spec hex
    have ht' : t ≤ Fintype.card I := Nat.find_min' hex hb
    have ht2 : 3 ≤ t := by
      by_contra! h
      exact hk.not_ge (ht.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left
        (Nat.mul_le_mul_right (p-1) (by omega : t ≤ 2)) _)))
    refine ⟨t-3,by omega,by rwa [show t-3+3=t by omega],?_⟩
    exact lt_of_not_ge (Nat.find_min hex (show t-3+2 < t by omega))
  have conn : ∀ P : Fin r → Prop, (∀ a, ∀ x ∈ WGSlot.rowSet b a, ∀ y ∈ WGSlot.rowSet b a, P x → P y) →
      ∀ x y, P x → P y := fun P h => tr P (fun a i j => h a _ (WGSlot.mem _ _ i) _ (WGSlot.mem _ _ j))
  have mark (x : Fin r) : ∃ a, M a ∧ x ∈ WGSlot.rowSet b a := by
    obtain ⟨a,ma,i,rfl⟩ := all x
    exact ⟨a,ma,WGSlot.mem _ _ _⟩
  obtain ⟨S,a,c,x,y,g,ha,hd',hy,ma,mc⟩ :=
    finite_marked_two_leaves _ p hp (WGSlot.row_card d) (by rwa [Fintype.card_fin]) conn M mark m hm
  let diff := L (m+3)-k
  have low : diff < p*(p-1) := by
    have eq : L (m+3)=L (m+2)+p*(p-1) := by unfold L; ring
    unfold diff
    omega
  obtain ⟨l,u,hl,hu,eq⟩ := wenger_two_terminal_translates hp
    ((Fact.out : p.Prime).odd_of_ne_two (by omega)) diff low
  obtain ⟨f,good,ports⟩ := WGSlot.tree_cycle d g
  have hx : x ∈ S := (Finset.mem_inter.mp (show x ∈ WGSlot.rowSet b a ∩ S by simp [ha])).2
  obtain ⟨f',good',ports'⟩ := WGSlot.leaf d ma ha hx good ports hl
  obtain ⟨w,hw,_⟩ := WGSlot.leaf d mc hd' hy good' ports' hu
  have len : 2*p*(1+(m+1)*(p-1))+l+u=2*k := by
    have h0 : 2*L (m+3)=2*p*(1+(m+1)*(p-1))+2*(2*p*(p-1)) := by unfold L; ring
    unfold diff at eq
    omega
  rw [len] at hw
  exact ⟨w,hw.1,hw.2.1,fun i hi => ⟨Set.mem_univ _,(hw.2.2 i hi).2⟩⟩
