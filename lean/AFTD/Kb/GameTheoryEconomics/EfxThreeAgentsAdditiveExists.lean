import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.EfxIntegerIndependentPerturbation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationEraseOfMem
import AFTD.Kb.GameTheoryEconomics.EfxExistsOfStrictlyPositiveProfiles

/-!
# efx_three_agents_additive_exists

Topic: fair_division   Node: 9db37eb49a54

Provenance: helper lemma. step towards efx_four_agents_additive_exists

For three agents with nonnegative additive valuations, an EFX allocation of indivisible goods always exists.
-/

set_option maxHeartbeats 800000
namespace EfxTwin
open Finset
variable {m : ℕ}
abbrev V := @additive_valuation m
abbrev Bag (m : ℕ) := Finset (Fin m)
variable {A B C D P Q S : Bag m} {f h k : Fin m → ℝ}

def Split (S P Q : Bag m) := Disjoint P Q ∧ P ∪ Q = S
def Tri (A B C : Bag m) := Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = univ
def Pass (f : Fin m → ℝ) (A B : Bag m) := ∀ x ∈ B, V f (B.erase x) ≤ V f A
def Seat (f : Fin m → ℝ) (A B C : Bag m) := Pass f A B ∧ Pass f A C

lemma sm (p : ∀ x, 0 < f x) : StrictMono (V f) := by
  intro A B h
  obtain ⟨x,hx,hxA⟩ := exists_of_ssubset h
  have sub : A ⊆ B.erase x := subset_erase.mpr ⟨h.1,hxA⟩
  have e : V f A ≤ V f (B.erase x) := sum_le_sum_of_subset_of_nonneg sub (fun y _ _ => (p y).le)
  exact lt_of_le_of_lt e (by unfold V; rw [additive_valuation_erase_of_mem _ _ _ hx]; exact sub_lt_self _ (p x))

lemma Split.rev (d : Split S P Q) : Split S Q P :=
  ⟨d.1.symm, (union_comm _ _).trans d.2⟩

lemma Split.sum (d : Split S P Q) (f : Fin m → ℝ) : V f P + V f Q = V f S := by
  rw [← d.2]
  exact (sum_union d.1).symm

lemma Split.move (d : Split S P Q) {x} (hx : x ∈ Q) :
    Split S (insert x P) (Q.erase x) := by
  unfold Split at *
  simp only [disjoint_left, Finset.ext_iff, mem_union, mem_insert, mem_erase] at *
  grind

lemma Tri.ab (t : Tri A B C) : Tri B A C := by
  exact ⟨t.1.symm,t.2.2.1,t.2.1, by rw [union_comm B A,t.2.2.2]⟩
lemma Tri.bc (t : Tri A B C) : Tri A C B := by
  exact ⟨t.2.1,t.1,t.2.2.1.symm, by rw [union_assoc,union_comm C B,← union_assoc,t.2.2.2]⟩
lemma Tri.cut (t : Tri A B C) (d : Split (A ∪ C) P Q) : Tri P B Q := by
  unfold Tri at *
  unfold Split at *
  simp only [disjoint_left, Finset.ext_iff, mem_union,mem_univ] at *
  grind
lemma Tri.move (t : Tri A B C) {x} (hx : x ∈ C) : Tri (insert x A) B (C.erase x) :=
  t.cut (Split.move ⟨t.2.1,rfl⟩ hx)

lemma pass_le (p : ∀ x, 0 < f x) (e : V f B ≤ V f A) : Pass f A B :=
  fun _ _ => ((sm p).monotone (erase_subset _ _)).trans e

lemma pass_shrink (p : ∀ x, 0 < f x) (e : Pass f A B) (g : A ⊆ C) (l : D ⊆ B) :
    Pass f C D := fun x hx =>
  ((sm p).monotone (erase_subset_erase x l)).trans ((e x (l hx)).trans ((sm p).monotone g))

lemma balanced (p : ∀ x, 0 < f x) (d : Split S A B) {r : ℝ}
    (a : r < V f A) (b : r < V f B) :
    ∃ P Q, Split S P Q ∧ r < V f P ∧ r < V f Q ∧ Pass f P Q ∧ Pass f Q P := by
  classical
  let F := univ.filter fun z : Bag m × Bag m => Split S z.1 z.2
  obtain ⟨⟨P,Q⟩,hP,hm⟩ := F.exists_max_image (fun z => min (V f z.1) (V f z.2))
    ⟨(A,B),mem_filter.mpr ⟨mem_univ _,d⟩⟩
  have top (R T : Bag m) (h : Split S R T) : min (V f R) (V f T) ≤ min (V f P) (V f Q) :=
    hm (R,T) (mem_filter.mpr ⟨mem_univ _,h⟩)
  have dd : Split S P Q := (mem_filter.mp hP).2
  have cut {X Y : Bag m} (e : Split S X Y) (l : min (V f P) (V f Q) ≤ V f X) :
      Pass f X Y := by
    intro x hx
    by_contra! he
    have h : V f X < V f (insert x X) :=
      sm p (ssubset_insert (disjoint_left.mp e.1.symm hx))
    exact (lt_min h he).not_ge ((top _ _ (e.move hx)).trans l)
  have o := lt_min_iff.mp (lt_of_lt_of_le (lt_min a b) (top A B d))
  exact ⟨P,Q,dd,o.1,o.2,cut dd (min_le_left _ _),cut dd.rev (min_le_right _ _)⟩

lemma divide (ph : ∀ x, 0 < h x) (pk : ∀ x, 0 < k x)
    (dh : ∃ P Q, Split S P Q ∧ V h B < V h P ∧ V h B < V h Q)
    (dk : 2 * V k B < V k S) :
    ∃ P Q, Split S P Q ∧ Seat h P B Q ∧ Seat k Q B P := by
  obtain ⟨X,Y,d,a,b⟩ := dh
  obtain ⟨P,Q,e,c,l,u,v⟩ := balanced ph d a b
  have s := e.sum k
  rcases le_total (V k P) (V k Q) with g|g
  · exact ⟨P,Q,e,⟨pass_le ph c.le,u⟩,⟨pass_le pk (by linarith),pass_le pk g⟩⟩
  · exact ⟨Q,P,e.rev,⟨pass_le ph l.le,v⟩,⟨pass_le pk (by linarith),pass_le pk g⟩⟩

def OpenPair (h k : Fin m → ℝ) (A B C : Bag m) :=
  Tri A B C ∧ (Seat h C A B ∨ Seat k C A B)
def Bound (f h k : Fin m → ℝ) (r : ℝ) :=
  ∀ X Y Z : Bag m, OpenPair h k X Y Z → min (V f X) (V f Y) ≤ r

lemma Bound.three {r : ℝ} (top : Bound f h k r) (ph : ∀ x, 0 < h x)
    (t : Tri A B C) (a : r < V f A) (b : r < V f B) : V f C ≤ r := by
  by_contra! c
  have block {X Y Z : Bag m} (d : Tri X Y Z) (u : r < V f X) (v : r < V f Y)
      (x : V h X ≤ V h Z) (y : V h Y ≤ V h Z) : False :=
    (lt_min u v).not_ge (top X Y Z ⟨d, Or.inl ⟨pass_le ph x,pass_le ph y⟩⟩)
  rcases le_total (V h A) (V h B) with x|x
  · rcases le_total (V h B) (V h C) with y|y
    · exact block t a b (x.trans y) y
    · exact block t.bc a c x y
  · rcases le_total (V h A) (V h C) with y|y
    · exact block t a b y (x.trans y)
    · exact block t.ab.bc b c x y


lemma OpenPair.rev (d : OpenPair h k A B C) : OpenPair h k B A C :=
  ⟨d.1.ab, d.2.imp And.symm And.symm⟩

lemma extreme (g : Fin m) (pf : ∀ x, 0 < f x) (ph : ∀ x, 0 < h x)
    (inj : Function.Injective (V f)) (k : Fin m → ℝ) :
    ∃ A B C, OpenPair h k A B C ∧ V f A < V f B ∧ Bound f h k (V f A) := by
  classical
  let F := univ.filter fun z : Bag m × Bag m × Bag m =>
    OpenPair h k z.1 z.2.1 z.2.2 ∧ V f z.1 < V f z.2.1
  have ne : F.Nonempty := by
    refine ⟨(∅,{g},univ.erase g),mem_filter.mpr ⟨mem_univ _,⟨?_,Or.inl ?_⟩,?_⟩⟩
    · simp [Tri]
    · constructor
      · simp [Pass]
      · intro x hx
        obtain rfl := mem_singleton.mp hx
        rw [erase_singleton]
        exact (sm ph).monotone (empty_subset _)
    · exact sm pf (by simp)
  obtain ⟨⟨A,B,C⟩,hd,hm⟩ := F.exists_max_image (fun z => V f z.1) ne
  obtain ⟨d,e⟩ := (mem_filter.mp hd).2
  refine ⟨A,B,C,d,e,?_⟩
  intro X Y Z l
  rcases lt_trichotomy (V f X) (V f Y) with a|a|a
  · exact (min_le_left _ _).trans (hm (X,Y,Z) (mem_filter.mpr ⟨mem_univ _,l,a⟩))
  · have eq := inj a
    have em : X = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun x hx => disjoint_left.mp l.1.1 hx (eq ▸ hx)
    exact (min_le_left _ _).trans ((sm pf).monotone (by rw [em]; exact empty_subset _))
  · exact (min_le_right _ _).trans (hm (Y,X,Z) (mem_filter.mpr ⟨mem_univ _,l.rev,a⟩))

lemma trim (ph : ∀ x, 0 < h x) (pk : ∀ x, 0 < k x)
    (d : OpenPair h k A B C) (l : V f A < V f B) :
    ∃ X Y, OpenPair h k A X Y ∧ V f A < V f X ∧ Pass f A X := by
  classical
  let F := B.powerset.filter fun X => V f A < V f X
  obtain ⟨X,hX,hm⟩ := F.exists_min_image card
    ⟨B,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,l⟩⟩
  obtain ⟨su,hs⟩ := mem_filter.mp hX
  have sx := mem_powerset.mp su
  let Y := C ∪ (B \ X)
  have cy : C ⊆ Y := subset_union_left
  have t : Tri A X Y := by
    have e := d.1
    unfold Y
    simp only [Tri, disjoint_left, Finset.ext_iff,mem_union,mem_sdiff,mem_univ] at e ⊢
    have hsub : ∀ x ∈ X, x ∈ B := fun _ hx => sx hx
    grind
  have keep {v : Fin m → ℝ} (p : ∀ x, 0 < v x) (a : Seat v C A B) : Seat v Y A X :=
    ⟨pass_shrink p a.1 cy Subset.rfl,pass_shrink p a.2 cy sx⟩
  refine ⟨X,Y,⟨t,d.2.imp (keep ph) (keep pk)⟩,hs,?_⟩
  intro x hx
  by_contra! hh
  exact (card_erase_lt_of_mem hx).not_ge (hm (X.erase x)
    (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sx),hh⟩))


lemma split_force (pf : ∀ x, 0 < f x) (ph : ∀ x, 0 < h x)
    (t : Tri A B C) (b : V f A < V f B)
    (top : Bound f h k (V f A))
    (block : ¬ (Seat h A B C ∨ Seat h B A C)) :
    ∃ P Q, Split (A ∪ C) P Q ∧ V h B < V h P ∧ V h B < V h Q := by
  have bad : ¬ Pass h B C := by
    intro bc
    rcases le_total (V h A) (V h B) with e|e
    · exact block (Or.inr ⟨pass_le ph e,bc⟩)
    · exact block (Or.inl ⟨pass_le ph e,fun x hx => (bc x hx).trans e⟩)
  unfold Pass at bad
  push Not at bad
  obtain ⟨x,hx,hg⟩ := bad
  have inc : V f A < V f (insert x A) :=
    sm pf (ssubset_insert (disjoint_left.mp t.2.1.symm hx))
  refine ⟨insert x A,C.erase x,Split.move ⟨t.2.1,rfl⟩ hx,?_,hg⟩
  by_contra! e
  have ok : Seat h (C.erase x) (insert x A) B :=
    ⟨pass_le ph (e.trans hg.le), pass_le ph hg.le⟩
  exact (lt_min inc b).not_ge (top _ _ _ ⟨t.move hx,Or.inl ok⟩)

def Sol (f h k : Fin m → ℝ) :=
  ∃ X Y Z, Tri X Y Z ∧ Seat f X Y Z ∧ Seat h Y X Z ∧ Seat k Z X Y

lemma Sol.flip (s : Sol f h k) : Sol f k h := by
  obtain ⟨X,Y,Z,t,a,b,c⟩ := s
  exact ⟨X,Z,Y,t.bc,And.symm a,c,b⟩

lemma excludes (ph : ∀ x, 0 < h x)
    (t : Tri A B C) (fa : Seat f A B C) (fb : Seat f B A C)
    (s : ¬ Sol f h k) (d : Seat h C A B ∨ Seat k C A B) :
    ¬ (Seat k A B C ∨ Seat k B A C) := by
  have e (hc : Seat h C A B) : ¬ (Seat k A B C ∨ Seat k B A C) := by
    rintro (ka|kb)
    · exact s ⟨B,C,A,t.ab.bc,And.symm fb,And.symm hc,ka⟩
    · exact s ⟨A,C,B,t.bc,And.symm fa,hc,kb⟩
  rcases d with hc|kc
  · exact e hc
  apply e
  rcases le_total (V h A) (V h B) with l|l
  · rcases le_total (V h B) (V h C) with u|u
    · exact ⟨pass_le ph (l.trans u),pass_le ph u⟩
    · exact (s ⟨A,B,C,t,fa,⟨pass_le ph l,pass_le ph u⟩,kc⟩).elim
  · rcases le_total (V h A) (V h C) with u|u
    · exact ⟨pass_le ph u,pass_le ph (l.trans u)⟩
    · exact (s ⟨B,A,C,t.ab,fb,⟨pass_le ph l,pass_le ph u⟩,And.symm kc⟩).elim

lemma solve (g : Fin m) (pf : ∀ x, 0 < f x) (ph : ∀ x, 0 < h x)
    (pk : ∀ x, 0 < k x) (inj : Function.Injective (V f)) : Sol f h k := by
  obtain ⟨A,X,Y,w,l,top⟩ := extreme g pf ph inj k
  obtain ⟨B,C,⟨t,seat⟩,b,ab⟩ := trim ph pk w l
  have ac : Pass f A C := by
    intro x hx
    exact top.three ph (t.move hx)
      (sm pf (ssubset_insert (disjoint_left.mp t.2.1.symm hx))) b
  have fa : Seat f A B C := ⟨ab,ac⟩
  have fb : Seat f B A C := ⟨pass_le pf b.le,fun x hx => (ac x hx).trans b.le⟩
  by_contra no
  have kn := excludes ph t fa fb no seat
  have hn := excludes pk t fa fb (fun e => no e.flip) seat.symm
  have top' : Bound f k h (V f A) := fun _ _ _ d => top _ _ _ ⟨d.1,d.2.symm⟩
  obtain ⟨R,T,dd,u,v⟩ := split_force pf pk t b top' kn
  have twice : 2 * V k B < V k (A ∪ C) := by linarith [dd.sum k]
  obtain ⟨P,Q,d,hp,kq⟩ := divide ph pk (split_force pf ph t b top hn) twice
  have tc := t.cut d
  have loP : V f P ≤ V f A := by
    by_contra! e
    exact (lt_min e b).not_ge (top P B Q ⟨tc,Or.inr (And.symm kq)⟩)
  have loQ : V f Q ≤ V f A := by
    by_contra! e
    exact (lt_min e b).not_ge (top Q B P ⟨t.cut d.rev,Or.inl (And.symm hp)⟩)
  exact no ⟨B,P,Q,tc.ab,⟨pass_le pf (loP.trans b.le),pass_le pf (loQ.trans b.le)⟩,hp,kq⟩


lemma distinct (ind : ∀ z : Fin m → ℤ, (∑ x, (z x : ℝ) * f x) = 0 → z = 0) :
    Function.Injective (V f) := by
  intro A B e
  let d (S : Bag m) (x : Fin m) : ℤ := if x ∈ S then 1 else 0
  have ev (S : Bag m) : (∑ x, (d S x : ℝ) * f x) = V f S := by
    simp [V,d,additive_valuation,ite_mul]
  have p := ind (fun x => d A x - d B x) (by
    simp only [Int.cast_sub,sub_mul,sum_sub_distrib,ev,e,sub_self])
  ext x
  have hx := congrFun p x
  simp only [d,Pi.zero_apply] at hx
  split_ifs at hx <;> first | omega | tauto

lemma get (u : Fin 3 → Fin m → ℝ) (s : Sol (u 0) (u 1) (u 2)) :
    ∃ σ, is_efx_goods u σ := by
  obtain ⟨A,B,C,t,a,b,c⟩ := s
  let σ : Fin m → Fin 3 := fun x => if x ∈ A then 0 else if x ∈ B then 1 else 2
  have x0 : bundle_of σ 0 = A := by
    ext x
    by_cases ax : x ∈ A <;> by_cases bx : x ∈ B <;> simp [bundle_of,σ,ax,bx] <;> tauto
  have x1 : bundle_of σ 1 = B := by
    ext x
    have e : x ∈ A → x ∉ B := fun hx => disjoint_left.mp t.1 hx
    by_cases ax : x ∈ A <;> by_cases bx : x ∈ B <;> simp [bundle_of,σ,ax,bx] <;> tauto
  have x2 : bundle_of σ 2 = C := by
    ext x
    have e : x ∈ A → x ∉ C := fun hx => disjoint_left.mp t.2.1 hx
    have l : x ∈ B → x ∉ C := fun hx => disjoint_left.mp t.2.2.1 hx
    have z : x ∈ A ∪ B ∪ C := by rw [t.2.2.2]; exact mem_univ _
    simp only [mem_union] at z
    by_cases ax : x ∈ A <;> by_cases bx : x ∈ B <;> simp [bundle_of,σ,ax,bx] <;> tauto
  refine ⟨σ,?_⟩
  intro i j ij
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta,Fin.reduceFinMk,x0,x1,x2] <;>
    first | exact (ij rfl).elim | exact a.1 | exact a.2 | exact b.1 | exact b.2 | exact c.1 | exact c.2

end EfxTwin

/-- For three agents with nonnegative additive valuations, an EFX allocation of goods always exists (Chaudhury, Garg, Mehlhorn 2020). -/
theorem efx_three_agents_additive_exists (m : ℕ) (u : Fin 3 → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g) :
    ∃ σ : Fin m → Fin 3, is_efx_goods u σ := by
  refine efx_exists_of_strictly_positive_profiles m 3 ?_ u hu
  intro w hw
  by_cases ne : Nonempty (Fin m)
  · obtain ⟨v,hv,ind,_,back⟩ := efx_integer_independent_perturbation w hw 1 one_pos
    obtain ⟨σ,hσ⟩ := EfxTwin.get v (EfxTwin.solve ne.some
      (fun x => (hv 0 x).1) (fun x => (hv 1 x).1) (fun x => (hv 2 x).1)
      (EfxTwin.distinct (ind 0)))
    exact ⟨σ,back σ hσ⟩
  · exact ⟨fun _ => 0,fun _ _ _ x _ => (ne ⟨x⟩).elim⟩
