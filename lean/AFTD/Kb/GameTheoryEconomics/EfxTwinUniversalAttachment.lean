import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivatePairs
import AFTD.Kb.GameTheoryEconomics.EfxTwinSharedDeletions
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxSparePairReduction
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_twin_universal_attachment

Topic: fair_division   Node: d68234b4d9bf

Provenance: helper lemma. OP-7, IN-3999. Pareto selection for efx_twin_minimum_return after efx_twin_private_pairs. Apply the privacy bound to minimal objections before exchanging portions of the two seats.

Use the Returns assumptions of efx_twin_shared_deletions for three positive additive rows on exterior R with prices F and higher prices M. If two specified helpers can divide R in mutual EFX strictly above M, take disjoint seats for them in R in mutual EFX strictly above M minimizing their total number of goods and then maximizing the sum of their receipts. Some such pair has at least one spare and a single side to which every spare, individually, may be added without making the other holder strongly envious. The holder on this side values every good she holds at least as much as any spare.
-/

set_option maxHeartbeats 950000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {F M : I → ℝ} {R T X Y P Q : Bag m} {i j k : I} {g b : Fin m}

def BestShort (u : Rows m) (M : I → ℝ) (R X Y : Bag m) (i j : I) :=
  Shortest u M R X Y i j ∧ ∀ P Q, Shortest u M R P Q i j →
    EfxTwin.V (u i) P + EfxTwin.V (u j) Q ≤ EfxTwin.V (u i) X + EfxTwin.V (u j) Y

lemma BestShort.flip (s : BestShort u M R X Y i j) : BestShort u M R Y X j i :=
  ⟨s.1.flip,fun P Q z => by rw [add_comm,add_comm (EfxTwin.V (u j) Y)]; exact s.2 Q P z.flip⟩

lemma Shortest.substitute (s : Shortest u M R X Y i j) (w : Duo u M R P Q i j)
    (size : P.card + Q.card ≤ X.card + Y.card) : Shortest u M R P Q i j :=
  ⟨w,fun A B t => size.trans (s.2 A B t)⟩

lemma Shortest.rejected (s : Shortest u M R X Y i j) (h : Returns u F M R T)
    (d : Apart i j k) (sp : g ∈ R \ (X ∪ Y)) (bad : ¬Pass (u j) Y (insert g X)) :
    ∃ P ⊆ X, P.card < X.card ∧ EfxTwin.V (u j) Y < EfxTwin.V (u j) (insert g P) ∧
      EfxTwin.V (u i) (insert g P) ≤ M i := by
  classical
  let pool := (insert g X).powerset.filter fun Z => EfxTwin.V (u j) Y < EfxTwin.V (u j) Z
  unfold Pass at bad
  push Not at bad
  obtain ⟨a,am,win⟩ := bad
  have hit : (insert g X).erase a ∈ pool :=
    mem_filter.mpr ⟨mem_powerset.mpr (erase_subset _ _),win⟩
  obtain ⟨Z,mem,small⟩ := pool.exists_min_image card ⟨_,hit⟩
  obtain ⟨sub,big⟩ := mem_filter.mp mem
  have z := mem_powerset.mp sub
  have lt := (small _ hit).trans_lt (card_erase_lt_of_mem am)
  have sz := card_insert_le g X
  have gz : g ∈ Z := by
    by_contra no
    have zx : Z ⊆ X := fun b hb => (mem_insert.mp (z hb)).resolve_left (by rintro rfl;exact no hb)
    exact big.not_ge (((sm (h.pos j)).monotone zx).trans ((s.cross h d).le.trans
      ((h.cap j).trans s.1.jy.le)))
  have px : Z.erase g ⊆ X := fun b hb =>
    (mem_insert.mp (z (mem_erase.mp hb).2)).resolve_left (mem_erase.mp hb).1
  refine ⟨Z.erase g,px,by have := card_erase_lt_of_mem gz;omega,?_⟩
  rw [insert_erase gz]
  refine ⟨big,?_⟩
  by_contra! pay
  have jp : Pass (u j) Y Z := by
    intro l lz
    exact le_of_not_gt fun p => (card_erase_lt_of_mem lz).not_ge (small _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset l Z).trans z),p⟩))
  obtain ⟨gr,ng⟩ := mem_sdiff.mp sp
  have zy : Disjoint Z Y := (disjoint_insert_left.mpr
    ⟨fun gy => ng (mem_union_right _ gy),s.1.xy⟩).mono_left z
  have subR := union_subset (z.trans (insert_subset gr (subset_union_left.trans s.1.sub)))
    (subset_union_right.trans s.1.sub)
  have iy := s.flip.cross h ⟨d.1.symm,d.2.2,d.2.1⟩
  have ip := pass_le (h.pos i) ((iy.le.trans (h.cap i)).trans pay.le)
  have t : Shortest u M R Z Y i j := s.substitute ⟨zy,subR,pay,s.1.jy,ip,jp⟩ (by omega)
  exact (t.cross h d).not_ge (((h.cap j).trans s.1.jy.le).trans big.le)

lemma BestShort.noGain (s : BestShort u M R X Y i j) (h : Returns u F M R T)
    (pq : Disjoint P Q) (sub : P ∪ Q ⊆ R) (sz : P.card + Q.card ≤ X.card + Y.card)
    (ip : EfxTwin.V (u i) X < EfxTwin.V (u i) P) (jq : EfxTwin.V (u j) Y < EfxTwin.V (u j) Q)
    (iq : EfxTwin.V (u i) Q ≤ EfxTwin.V (u i) X) (jp : EfxTwin.V (u j) P ≤ EfxTwin.V (u j) Y) :
    False := by
  have w := s.1.substitute (P:=P) (Q:=Q) ⟨pq,sub,s.1.1.ix.trans ip,s.1.1.jy.trans jq,
    pass_le (h.pos i) (iq.trans ip.le),pass_le (h.pos j) (jp.trans jq.le)⟩ sz
  exact (add_lt_add ip jq).not_ge (s.2 _ _ w)

lemma crossGain (f : Row m) (xy : Disjoint X Y) (px : P ⊆ X) (qy : Q ⊆ Y)
    (gx : g ∉ X) (gy : g ∉ Y)
    (low : EfxTwin.V f (insert g P) < EfxTwin.V f X)
    (high : EfxTwin.V f X < EfxTwin.V f (insert g Q)) :
    EfxTwin.V f X < EfxTwin.V f (X \ P ∪ Q) ∧
      EfxTwin.V f (Y \ Q ∪ P) < EfxTwin.V f Y := by
  have a : Disjoint (X \ P) Q := xy.mono sdiff_subset qy
  have b : Disjoint (Y \ Q) P := xy.symm.mono sdiff_subset px
  unfold EfxTwin.V additive_valuation at *
  rw [sum_union a,sum_union b]
  rw [sum_insert (fun hg => gx (px hg))] at low
  rw [sum_insert (fun hg => gy (qy hg))] at high
  have ex := sum_sdiff px (f := f)
  have ey := sum_sdiff qy (f := f)
  constructor <;> linarith

lemma BestShort.accept (s : BestShort u M R X Y i j) (h : Returns u F M R T)
    (d : Apart i j k) :
    (∀ g ∈ R \ (X ∪ Y), Pass (u j) Y (insert g X)) ∨
    (∀ g ∈ R \ (X ∪ Y), Pass (u i) X (insert g Y)) := by
  by_contra! bad
  obtain ⟨⟨g,gs,gj⟩,b,bs,bi⟩ := bad
  obtain ⟨P,px,pc,jp,ip⟩ := s.1.rejected h d gs gj
  have bs' : b ∈ R \ (Y ∪ X) := by rwa [union_comm]
  have e : Apart j i k := ⟨d.1.symm,d.2.2,d.2.1⟩
  obtain ⟨Q,qy,qc,iq,jq⟩ := s.1.flip.rejected h e bs' bi
  obtain ⟨gr,ng⟩ := mem_sdiff.mp gs
  obtain ⟨br,nb⟩ := mem_sdiff.mp bs
  have gx : g ∉ X := fun t => ng (mem_union_left _ t)
  have gy : g ∉ Y := fun t => ng (mem_union_right _ t)
  have bx : b ∉ X := fun t => nb (mem_union_left _ t)
  have byy : b ∉ Y := fun t => nb (mem_union_right _ t)
  have xy := s.1.1.xy
  have sub := s.1.1.sub
  have ix := ip.trans_lt s.1.1.ix
  have jy := jq.trans_lt s.1.1.jy
  by_cases eq : b = g
  · subst b
    obtain ⟨gain,l⟩ := crossGain _ xy px qy gx gy ix iq
    obtain ⟨gain',l'⟩ := crossGain _ xy.symm qy px gy gx jy jp
    have dis : Disjoint (X \ P ∪ Q) (Y \ Q ∪ P) := by
      simp only [disjoint_left,mem_sdiff,mem_union] at xy ⊢
      have h1 := show ∀ x ∈ P, x ∈ X from fun x hx => px hx
      have h2 := show ∀ x ∈ Q, x ∈ Y from fun x hx => qy hx
      grind
    have un : X \ P ∪ Q ∪ (Y \ Q ∪ P) = X ∪ Y := by
      ext t
      simp only [mem_union,mem_sdiff]
      have a : t ∈ P → t ∈ X := fun z => px z
      have c : t ∈ Q → t ∈ Y := fun z => qy z
      tauto
    have sz := congrArg card un
    rw [card_union_of_disjoint dis,card_union_of_disjoint xy] at sz
    exact s.noGain h dis (un.subset.trans sub) sz.le gain gain'
      (l.le.trans ((s.1.flip.cross h e).le.trans ((h.cap i).trans s.1.1.ix.le)))
      (l'.le.trans ((s.1.cross h d).le.trans ((h.cap j).trans s.1.1.jy.le)))
  have pq : Disjoint (insert b Y) (insert g X) := by
    rw [disjoint_insert_left,disjoint_insert_right]
    exact ⟨fun t => (mem_insert.mp t).elim eq bx,gy,xy.symm⟩
  have qsub := insert_subset br (qy.trans (subset_union_right.trans sub))
  have psub := insert_subset gr (px.trans (subset_union_left.trans sub))
  exact s.noGain h (pq.mono (insert_subset_insert b qy) (insert_subset_insert g px))
    (union_subset qsub psub) (by have := card_insert_le b Q;have := card_insert_le g P;omega)
    iq jp ix.le jy.le

lemma BestShort.cheaper (s : BestShort u M R X Y i j) (h : Returns u F M R T)
    (sp : g ∈ R \ (X ∪ Y)) (accept : Pass (u j) Y (insert g X))
    (x) (hx : x ∈ X) : u i g ≤ u i x := by
  by_contra! lt
  obtain ⟨gr,out⟩ := mem_sdiff.mp sp
  have gx : g ∉ X := fun t => out (mem_union_left _ t)
  have gy : g ∉ Y := fun t => out (mem_union_right _ t)
  let Z := (insert g X).erase x
  have ne : g ≠ x := fun t => gx (t.symm ▸ hx)
  have inc : EfxTwin.V (u i) X < EfxTwin.V (u i) Z := by
    unfold Z
    rw [erase_insert_of_ne ne]
    unfold EfxTwin.V additive_valuation
    rw [sum_insert (fun e => gx (mem_erase.mp e).2), ← sum_erase_add X (u i) hx]
    linarith
  have sub := s.1.1.sub
  have w : Duo u M R Z Y i j :=
    ⟨(disjoint_insert_left.mpr ⟨gy,s.1.1.xy⟩).mono_left (erase_subset x _),
      union_subset ((erase_subset x _).trans (insert_subset gr (subset_union_left.trans sub)))
        (subset_union_right.trans sub),s.1.1.ix.trans inc,s.1.1.jy,
      fun z hz => (s.1.1.ip z hz).trans inc.le,pass_le (h.pos j) (accept x (mem_insert_of_mem hx))⟩
  have sz : Z.card ≤ X.card := by
    unfold Z
    have a := card_erase_lt_of_mem (show x ∈ insert g X from mem_insert_of_mem hx)
    rw [card_insert_of_notMem gx] at a
    omega
  exact (add_lt_add_left inc (EfxTwin.V (u j) Y)).not_ge
    (s.2 _ _ (s.1.substitute w (by omega)))

end EfxSpare
open EfxSpare EfxTwin EfxThreeFree Finset

theorem efx_twin_universal_attachment {m : ℕ} {u : Rows m} {F M : I → ℝ}
    {R T : Bag m} {i j k : I} (h : Returns u F M R T)
    (d : Apart i j k) (sup : ∃ P Q, Support u R M i j P Q) :
    ∃ X Y, BestShort u M R X Y i j ∧ (R \ (X ∪ Y)).Nonempty ∧
    ((∀ g ∈ R \ (X ∪ Y), Pass (u j) Y (insert g X) ∧ ∀ x ∈ X, u i g ≤ u i x) ∨
     (∀ g ∈ R \ (X ∪ Y), Pass (u i) X (insert g Y) ∧ ∀ y ∈ Y, u j g ≤ u j y)) := by
  classical
  obtain ⟨P,Q,s,-⟩ := h.pair d sup
  let pool := univ.filter fun z : Bag m × Bag m => Shortest u M R z.1 z.2 i j
  obtain ⟨⟨X,Y⟩,z,top⟩ := pool.exists_max_image
    (fun a => EfxTwin.V (u i) a.1 + EfxTwin.V (u j) a.2) ⟨(P,Q),mem_filter.mpr ⟨mem_univ _,s⟩⟩
  have w : BestShort u M R X Y i j := ⟨(mem_filter.mp z).2,fun U V t =>
    top (U,V) (mem_filter.mpr ⟨mem_univ _,t⟩)⟩
  refine ⟨X,Y,w,w.1.spare h d,?_⟩
  rcases w.accept h d with a|a
  · exact .inl (fun g sp => ⟨a g sp,w.cheaper h sp (a g sp)⟩)
  exact .inr (fun g sp => ⟨a g sp,w.flip.cheaper h (by rwa [union_comm]) (a g sp)⟩)
