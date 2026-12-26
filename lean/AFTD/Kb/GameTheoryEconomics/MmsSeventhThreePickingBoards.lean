import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSingleDeletionOrientation
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# mms_seventh_three_picking_boards

Topic: fair_division   Node: 53b2d2fc2e6e

Provenance: helper lemma. OP-4106, IN-2833. Extension of the alternating-picks protocol in mms_single_deletion_orientation (arXiv:2506.21493) to a cover obstruction for the one-seventh bid method. Local bid responses for subadditive_one_seventh_mms. See state/campaigns/subadditive_one_seventh_mms/response.md and arXiv:2612.31277 §3.

Let W be monotone with all singletons losing. If four losing sets cannot cover D, then among any three boards whose pairwise unions all contain D, at least one allows a win playing second. The boards need not be contained in D.
-/

set_option maxHeartbeats 3800000
set_option maxRecDepth 3200
namespace MmsDenials
open Finset MmsPicking
variable {α : Type} [DecidableEq α] {W : Finset α → Prop} {A B C D : Finset α}

lemma enlarge (m : Monotone W) (s : A ⊆ B) (t : Bool) (h : play A W t) : play B W t := by
  induction B using Finset.strongInductionOn generalizing A W t with
  | _ B ih =>
    by_cases n : B.Nonempty
    · cases t with
      | true =>
        apply (first n).mpr
        by_cases a : A.Nonempty
        · obtain ⟨e,he,w⟩ := (first a).mp h
          exact ⟨e,s he,ih _ (erase_ssubset (s he))
            (fun _ _ u => m (insert_subset_insert _ u)) (erase_subset_erase _ s) _ w⟩
        obtain ⟨e,he⟩ := n
        have w := (finish a true).mp h
        refine ⟨e,he,ih _ (erase_ssubset he) (fun _ _ u => m (insert_subset_insert _ u))
          (empty_subset _) false ((finish (by simp) false).mpr ?_)⟩
        exact m (empty_subset _) w
      | false =>
        apply (second n).mpr
        intro e he
        by_cases a : e ∈ A
        · exact ih _ (erase_ssubset he) m (erase_subset_erase _ s) _ ((second ⟨e,a⟩).mp h e a)
        have z := erase_subset_erase e s
        rw [erase_eq_of_notMem a] at z
        exact ih _ (erase_ssubset he) m z _ (tempo _ _ m h).1
    have a : ¬ A.Nonempty := fun p => n (p.mono s)
    exact (finish n t).mpr ((finish a t).mp h)

lemma first_loss (m : Monotone W) (z : α) (h : ¬ play A W false) :
    ∃ a, ¬ play (A.erase a) W true := by
  by_cases n : A.Nonempty
  · rw [second n] at h
    push Not at h
    obtain ⟨a,_,p⟩ := h
    exact ⟨a,p⟩
  refine ⟨z,fun w => h ((finish n false).mpr ?_)⟩
  exact (finish n true).mp (enlarge m (erase_subset z _) true w)

def hard (W : Finset α → Prop) (D : Finset α) :=
  ∀ F G H I, ¬W F → ¬W G → ¬W H → ¬W I → ∃ x ∈ D, x ∉ F ∧ x ∉ G ∧ x ∉ H ∧ x ∉ I

lemma glue (m : Monotone W) (r : hard W D) (h : ¬ play A W true)
    (cov : ∀ x ∈ D, x ∈ A ∨ x ∈ B ∨ x ∈ C) : W B ∨ W C := by
  by_contra! t
  have b : ¬∀ S ⊆ A, W S ∨ W (A \ S) := fun q => h (start m q)
  push Not at b
  obtain ⟨S,_,s,p⟩ := b
  obtain ⟨x,hx,j,k,l,n⟩ := r _ _ _ _ s p t.1 t.2
  exact k (mem_sdiff.mpr ⟨(cov x hx).resolve_right (not_or.mpr ⟨l,n⟩),j⟩)

def dual (W : Finset α → Prop) (S T : Finset α) := ¬ W (S \ T)
lemma dm (m : Monotone W) (S : Finset α) : Monotone (dual W S) :=
  fun _ _ t a b => a (m (sdiff_subset_sdiff (Finset.Subset.refl _) t) b)

lemma dualplay (h : ¬ play A W true) : play A (dual W A) false :=
  (cross A (dual W A) W (fun _S _ => or_iff_not_imp_right.mpr fun p => p)).2.resolve_left h

lemma tri (m : Monotone W) (U V T : Finset α) (f : α) (h : ¬ play U W true)
    (j : ¬ play V W true) (k : ¬ play T W true) (no : ∀ x ∈ T, x ∉ U ∨ x ∉ V) :
    ∃ P Q R, ¬ W P ∧ ¬ W Q ∧ ¬ W R ∧
      (f ∈ U → f ∈ P) ∧ ∀ x, ((x ∈ U ∧ x ∈ V) ∨ (x ∈ U ∧ x ∈ T) ∨ (x ∈ V ∧ x ∈ T)) →
        x ∈ P ∨ x ∈ Q ∨ x ∈ R := by
  let Z : Fin 3 → Finset α := ![U.erase f,V,T]
  let G : Fin 3 → Finset α → Prop := ![dual W U,dual W V,dual W T]
  have gm : ∀ i, Monotone (G i) := by
    intro i; fin_cases i <;> exact dm m _
  have r : ready Z G := by
    have z : play (U.erase f) (dual W U) true := by
      by_cases a : f ∈ U
      · exact (second ⟨f,a⟩).mp (dualplay h) f a
      rw [erase_eq_of_notMem a]
      exact (tempo _ _ (dm m _) (dualplay h)).1
    intro i l
    fin_cases i
    · refine ⟨z,?_⟩
      intro i ne
      fin_cases i
      · exact (ne rfl).elim
      · exact dualplay j
      · exact dualplay k
    · exact (l (dualplay j)).elim
    exact (l (dualplay k)).elim
  have sp : sparse Z := by
    intro g a b c ha hb hc ab ac
    by_contra bc
    have all (u : Fin 3) : g ∈ Z u := by
      have : u=a ∨ u=b ∨ u=c := by omega
      rcases this with rfl|rfl|rfl <;> assumption
    exact (no g (all 2)).elim (fun t => t (mem_erase.mp (show g ∈ U.erase f from all 0)).2)
      (fun t => t (all 1))
  obtain ⟨X,hx,dx⟩ := allocate (U ∪ V ∪ T) Z G (by
    intro i
    fin_cases i
    · exact (erase_subset f U).trans (subset_union_left.trans subset_union_left)
    · exact subset_union_right.trans subset_union_left
    exact subset_union_right) gm sp r
  refine ⟨U \ X 0,V \ X 1,T \ X 2,(hx 0).2,(hx 1).2,(hx 2).2,?_,?_⟩
  · exact fun a => mem_sdiff.mpr ⟨a,fun b =>
      (mem_erase.mp (show f ∈ U.erase f from (hx 0).1 b)).1 rfl⟩
  intro x b
  have t (i j : Fin 3) (ne : i ≠ j) : x ∉ X i ∨ x ∉ X j :=
    not_and_or.mp (fun l => disjoint_left.mp (dx ne) l.1 l.2)
  have a := t 0 1 (by decide)
  have d := t 0 2 (by decide)
  have e := t 1 2 (by decide)
  simp only [mem_sdiff]
  tauto

def pair (D A B : Finset α) := ∀ x ∈ D, x ∈ A ∨ x ∈ B
omit [DecidableEq α] in
lemma flip (h : pair D A B) : pair D B A := fun x t => (h x t).symm

lemma equal_aux (m : Monotone W) (r : hard W D) (s : ∀ x, ¬ W {x})
    (p : pair D A B) (q : pair D B C) (t : pair D C A) (a f : α)
    (ha : ¬ play (A.erase a) W true) (hb : ¬ play (B.erase a) W true)
    (hc : ¬ play (C.erase f) W true) (hf : f ∈ D → f ∈ A) : False := by
  let T := C.erase f \ (A ∩ B)
  have n : ∀ x ∈ T, x ∉ A.erase a ∨ x ∉ B.erase a := by
    simp only [T,mem_sdiff,mem_inter,mem_erase]
    grind
  obtain ⟨P,Q,R,u,v,w,l,h⟩ := tri m _ _ _ f ha hb
    (show ¬ play T W true from fun win => hc (enlarge m sdiff_subset true win)) n
  obtain ⟨x,hx,nx,j,k,b⟩ := r _ _ _ _ (s a) u v w
  have xa : x ≠ a := fun z => nx (mem_singleton.mpr z)
  have xf : x ≠ f := by
    rintro rfl
    exact j (l (mem_erase.mpr ⟨xa,hf hx⟩))
  apply (h x ?_).elim j (fun g => g.elim k b)
  have := p x hx
  have i := q x hx
  have o := t x hx
  simp only [T,mem_sdiff,mem_erase,mem_inter]
  tauto

lemma equal (m : Monotone W) (r : hard W D) (s : ∀ x, ¬ W {x})
    (p : pair D A B) (q : pair D B C) (t : pair D C A) (a f : α)
    (ha : ¬ play (A.erase a) W true) (hb : ¬ play (B.erase a) W true)
    (hc : ¬ play (C.erase f) W true) : False := by
  by_cases h : f ∈ A
  · exact equal_aux m r s p q t a f ha hb hc (fun _ => h)
  exact equal_aux m r s (flip p) (flip t) (flip q) a f hb ha hc
    (fun v => (p f v).resolve_left h)

lemma edge (m : Monotone W) (r : hard W D) (p : pair D A B) {a b : α} (ne : a ≠ b)
    (ha : ¬ play (A.erase a) W true) (hb : ¬ play (B.erase b) W true) :
    (a ∈ D ∧ a ∉ B) ∨ (b ∈ D ∧ b ∉ A) := by
  by_contra! l
  apply hb
  apply start m
  intro S hs
  apply glue m r ha
  intro x hx
  have h := p x hx
  simp only [mem_sdiff,mem_erase]
  grind

lemma deny (m : Monotone W) (a : α) (ha : a ∈ A) (n : ¬ play A W true)
    (s : B ⊆ A.erase a) : ¬ play B (fun T => W (insert a T)) false := by
  intro h
  exact n ((first ⟨a,ha⟩).mpr ⟨a,ha,enlarge (fun _ _ u => m (insert_subset_insert _ u)) s _ h⟩)

lemma cycle (m : Monotone W) (r : hard W D)
    (p : pair D A B) (q : pair D B C) (t : pair D C A) (a b c : α)
    (ha : ¬ play (A.erase a) W true) (hb : ¬ play (B.erase b) W true)
    (hc : ¬ play (C.erase c) W true)
    (l : a ∈ D ∧ a ∉ B) (v : b ∈ D ∧ b ∉ C) (w : c ∈ D ∧ c ∉ A) : False := by
  have e := (p a l.1).resolve_right l.2
  have e' := (q a l.1).resolve_left l.2
  have f := (q b v.1).resolve_right v.2
  have f' := (t b v.1).resolve_left v.2
  have g := (t c w.1).resolve_right w.2
  have g' := (p c w.1).resolve_left w.2
  let U := (D \ B).erase a
  let V := (D \ C).erase b
  let F (x : α) := fun S => W (insert x S)
  have cu : ∀ S ⊆ U, F b S ∨ F a (U \ S) := by
    intro S _
    apply glue m r hb
    intro x hx
    simp only [U,mem_sdiff,mem_erase,mem_insert]
    grind
  have cv : ∀ S ⊆ V, F b S ∨ F c (V \ S) := by
    intro S _
    apply glue m r hc
    intro x hx
    simp only [V,mem_sdiff,mem_erase,mem_insert]
    grind
  have uu : play U (F b) true := by
    apply (cross _ _ _ cu).1.resolve_right
    apply deny m a (mem_erase.mpr ⟨by grind,e'⟩) hc
    intro x hx
    simp only [U,mem_erase,mem_sdiff] at hx ⊢
    have := q x hx.2.1
    grind
  have vv : play V (F b) true := by
    apply (cross _ _ _ cv).1.resolve_right
    apply deny m c (mem_erase.mpr ⟨by grind,g'⟩) hb
    intro x hx
    simp only [V,mem_erase,mem_sdiff] at hx ⊢
    have := q x hx.2.1
    grind
  have mm : Monotone (F b) := fun _ _ d => m (insert_subset_insert _ d)
  have bi : b ∈ A.erase a := mem_erase.mpr ⟨by grind,f'⟩
  apply ha
  apply (first ⟨b,bi⟩).mpr
  refine ⟨b,bi,?_⟩
  by_cases z : ((A.erase a).erase b).Nonempty
  · apply (second z).mpr
    intro x hx
    by_cases u : x ∈ B
    · apply enlarge mm _ _ uu
      intro y hy
      simp only [U,mem_erase,mem_sdiff] at hy ⊢
      have := p y hy.2.1
      grind
    apply enlarge mm _ _ vv
    intro y hy
    simp only [V,mem_erase,mem_sdiff] at hy ⊢
    have yq := q y hy.2.1
    have := t y hy.2.1
    grind
  have um : U ⊆ (A.erase a).erase b := by
    intro y hy
    simp only [U,mem_erase,mem_sdiff] at hy ⊢
    have := p y hy.2.1
    grind
  exact (finish z false).mpr ((finish z true).mp (enlarge mm um true uu))

end MmsDenials

open MmsDenials

theorem mms_seventh_three_picking_boards {α : Type} [DecidableEq α]
    (W : Finset α → Prop) (m : Monotone W) (s : ∀ x, ¬ W {x})
    (D A B C : Finset α)
    (r : ∀ F G H I, ¬ W F → ¬ W G → ¬ W H → ¬ W I →
      ∃ x ∈ D, x ∉ F ∧ x ∉ G ∧ x ∉ H ∧ x ∉ I)
    (p : ∀ x ∈ D, x ∈ A ∨ x ∈ B)
    (q : ∀ x ∈ D, x ∈ B ∨ x ∈ C)
    (t : ∀ x ∈ D, x ∈ C ∨ x ∈ A) :
    MmsPicking.play A W false ∨ MmsPicking.play B W false ∨ MmsPicking.play C W false := by
  classical
  by_contra! no
  have emp : ¬ W ∅ := by
    intro w
    apply no.1
    by_cases n : A.Nonempty
    · exact (MmsPicking.second n).mpr (fun _ _ => MmsPicking.start m
        (fun _ _ => .inl (m (Finset.empty_subset _) w)))
    exact (MmsPicking.finish n false).mpr w
  obtain ⟨z,_⟩ := r _ _ _ _ emp emp emp emp
  obtain ⟨a,ha⟩ := first_loss m z no.1
  obtain ⟨b,hb⟩ := first_loss m z no.2.1
  obtain ⟨c,hc⟩ := first_loss m z no.2.2
  by_cases ab : a=b
  · subst b; exact MmsDenials.equal m r s p q t a c ha hb hc
  by_cases bc : b=c
  · subst c; exact MmsDenials.equal m r s q t p b a hb hc ha
  by_cases ca : c=a
  · subst c; exact MmsDenials.equal m r s t p q a b hc ha hb
  have i := edge m r p ab ha hb
  have j := edge m r q bc hb hc
  have k := edge m r t ca hc ha
  rcases i with u|u
  · have l := k.resolve_right (fun h => (q a u.1).elim u.2 h.2)
    have v := j.resolve_right (fun h => (p c l.1).elim l.2 h.2)
    exact MmsDenials.cycle m r p q t a b c ha hb hc u v l
  have l := j.resolve_left (fun h => (t b u.1).elim h.2 u.2)
  have v := k.resolve_left (fun h => (p c l.1).elim h.2 l.2)
  exact MmsDenials.cycle m r (flip p) (flip t) (flip q) b a c hb ha hc u v l
