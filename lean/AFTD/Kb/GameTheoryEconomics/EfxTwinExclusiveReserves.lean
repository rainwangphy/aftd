import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxSparePairReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinSplitReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinEnlargement
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxThreeHalfFloorReduction
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_twin_exclusive_reserves

Topic: fair_division   Node: ecd22d235d8a

Provenance: helper lemma. OP-7, IN-3918. Apply the two-price argument in efx_spare_pair_reduction. The distinction between active helpers and helpers also comparing deletion values matters for the first duplication at four types. Compare arXiv:2612.45371, Proposition D.3 and Lemma D.5. No completion theorem is assumed here.

Three helpers have positive additive rows. Two additional agents share a positive row w. In a partition of all goods into five sets, a triple is free if two distinct helpers can receive the other two sets and cover all one-good deletions from every other set. Take free A,B,T with A and B each worth more than T to w but all their one-good deletions worth at most T. No three free sets all beat T for w. Whenever two helpers are seated with A,B,T free, the missing helper values some deletion of an occupied bundle above each of A,B,T. A witness on a set of goods is a partial EFX allocation to all three helpers meeting specified utility floors, where one helper weakly prefers her own seat to a second seat and could meet her own floor and cover all deletions of the third seat with that second seat. Write R for the remaining goods. Then at least one of these statements holds. There is a witness on R and T at floors equal to the largest deletion value of A or B. There is a witness on R and A at floors equal to the larger of full T and the greatest deletion value of B. There is such a witness with A and B exchanged. Or both of the following restrictions hold. First, one helper values a deletion of A more than both B and T in full. A different helper values a deletion of B more than both A and T in full. The third values T above both A and B in full. Second, for each choice of a helper c there is a pair of disjoint seats in R leaving one or two goods unused there, one seat for c and one for a different helper b. Both strictly prefer their own seats to each of A,B,T. Helper c passes against all deletions of the other seat, b does not envy c, and the remaining helper values every deletion of either seat at most as much as her favorite among A,B,T.
-/

set_option maxHeartbeats 1100000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {F L G M : I → ℝ} {R T S X Y P Q A B : Bag m} {a b c : I}

lemma sees (hu : ∀ i, Pos (u i)) (d : Apart a b c) (e : EndPair u R L a b c)
    (rs : Disjoint R S) (low : L a ≤ EfxTwin.V (u a) S) (hi : EfxTwin.V (u b) S ≤ L b)
    (ga : G a ≤ EfxTwin.V (u a) S) (gb : G b ≤ EfxTwin.V (u b) S) (gc : G c ≤ L c)
    (cp : ∀ r ∈ S, EfxTwin.V (u c) (S.erase r) ≤ L c) :
    Witness u G (R ∪ S) := by
  obtain ⟨X,Y,xy,sub,_,_,cx,yy,xc,yb,ax,ay⟩ := e
  have xs := rs.mono_left ((show X ⊆ X ∪ Y from subset_union_left).trans sub)
  have ys := rs.mono_left ((show Y ⊆ X ∪ Y from subset_union_right).trans sub)
  have ya := pass_le (hu b) (hi.trans yy.le)
  have px : Pass (u a) S X := fun r hr => (ax r hr).trans low
  have py : Pass (u a) S Y := fun r hr => (ay r hr).trans low
  have ps : Pass (u c) X S := fun r hr => (cp r hr).trans cx.le
  rcases le_total (EfxTwin.V (u b) X) (EfxTwin.V (u b) S) with h|h
  · have total : Y ∪ S ∪ X ⊆ R ∪ S := by
      rw [union_right_comm, union_comm Y X]
      exact union_subset_union sub Subset.rfl
    exact ⟨b,a,c,Y,S,X,⟨d.1.symm,d.2.2,d.2.1⟩,ys,xy.symm,xs.symm,total,hi.trans yy.le,
      ⟨gb,pass_le (hu b) h⟩,⟨ga,px⟩,py,⟨gc.trans cx.le,ps⟩,xc⟩
  have total : Y ∪ X ∪ S ⊆ R ∪ S := by rw [union_comm Y X]; exact union_subset_union sub Subset.rfl
  exact ⟨b,c,a,Y,X,S,⟨d.2.2,d.1.symm,d.2.1.symm⟩,xy.symm,ys,xs,total,yb,
    ⟨gb.trans h,pass_le (hu b) h⟩,⟨gc.trans cx.le,ps⟩,xc,⟨ga,px⟩,py⟩

def Meets (u : Rows m) (F G M : I → ℝ) (T S : Bag m) (i : I) :=
  F i ≤ EfxTwin.V (u i) S ∧ EfxTwin.V (u i) T ≤ EfxTwin.V (u i) S ∧ G i ≤ EfxTwin.V (u i) S ∧ EfxTwin.V (u i) S ≤ M i

lemma transfer (hu : ∀ i, Pos (u i)) (d : Apart a b c) (dt : Disjoint R T) (rs : Disjoint R S)
    (fl : ∀ i, F i ≤ M i) (hi : ∀ i, EfxTwin.V (u i) T ≤ M i)
    (om : Omit u F R T) (start : ∃ P Q, Support u R M a b P Q)
    (stop : ∀ P Q L, (∀ i, F i ≤ L i) → (∀ i, EfxTwin.V (u i) T ≤ L i) →
      Support u R L a b P Q → M c < score (u c) P Q)
    (ok : Meets u F G M T S a) (ok' : Meets u F G M T S b)
    (gc : G c ≤ M c) (cp : ∀ r ∈ S, EfxTwin.V (u c) (S.erase r) ≤ M c) :
    Witness u F (R ∪ T) ∨ Witness u G (R ∪ S) := by
  let L : I → ℝ := fun i => if i = c then M c else EfxTwin.V (u i) S
  have aa : L a = EfxTwin.V (u a) S := if_neg d.2.1
  have bb : L b = EfxTwin.V (u b) S := if_neg d.2.2
  have cc : L c = M c := if_pos rfl
  have floor (i) : F i ≤ L i := by
    rcases EfxThird.all3 d.1 d.2.1 d.2.2 i with rfl|rfl|rfl
    · rw [aa]; exact ok.1
    · rw [bb]; exact ok'.1
    · rw [cc]; exact fl _
  have high (i) : EfxTwin.V (u i) T ≤ L i := by
    rcases EfxThird.all3 d.1 d.2.1 d.2.2 i with rfl|rfl|rfl
    · rw [aa]; exact ok.2.1
    · rw [bb]; exact ok'.2.1
    · rw [cc]; exact hi _
  obtain ⟨P,Q,s⟩ := start
  have st : Support u R L a b P Q :=
    ⟨s.1,aa.trans_lt (ok.2.2.2.trans_lt s.2.1),
      bb.trans_lt (ok'.2.2.2.trans_lt s.2.2.1),s.2.2.2⟩
  have gc' := gc.trans cc.ge
  have cp' := fun r h => (cp r h).trans cc.ge
  rcases efx_spare_pair_reduction u F L R T a b c d hu dt floor high om ⟨P,Q,st⟩
    (fun X Y k => cc.trans_lt (stop X Y L floor high k)) with w|e|e
  · exact .inl w
  · exact .inr (sees hu d e rs aa.le bb.ge ok.2.2.1 ok'.2.2.1 gc' cp')
  exact .inr (sees hu ⟨d.1.symm,d.2.2,d.2.1⟩ e rs bb.le aa.ge ok'.2.2.1 ok.2.2.1 gc' cp')
end EfxSpare
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {F L G M : I → ℝ} {R T S X Y P Q A B : Bag m} {a b c : I} {g : Fin m}

def Region (R A B T : Bag m) := Pack R ∅ A B T

lemma region (e : Pack P Q A B T) : Region (P ∪ Q) A B T := by
  simp only [Region,Pack,disjoint_left,mem_union,notMem_empty,Finset.ext_iff,mem_univ] at e ⊢
  grind
lemma Region.rot (e : Region R A B T) : Region R B T A := packRot e
lemma Region.sw (e : Region R A B T) : Region R B A T := packSwap e
lemma Region.last (e : Region R A B T) : Disjoint R T := e.2.2.2.1
lemma Region.cut (e : Region R A B T) (s : Split R P Q) : Pack P Q A B T := by
  have z := s.2
  subst R
  simp only [Region,Pack,Split,disjoint_left,mem_union,notMem_empty,Finset.ext_iff,mem_univ] at e s ⊢
  grind
lemma Region.eq (e : Region R A B T) (z : Pack P Q A B T) : P ∪ Q = R := by
  simp only [Region,Pack,disjoint_left,mem_union,notMem_empty,Finset.ext_iff,mem_univ] at e z ⊢
  grind
lemma Region.more (e : Region R A B T) (hg : g ∈ R) :
    Region (R.erase g) A B (insert g T) := by
  simp only [Region,Pack,disjoint_left,mem_union,notMem_empty,mem_insert,mem_erase,Finset.ext_iff,
    mem_univ] at e ⊢
  grind

noncomputable def peaks (u : Rows m) (A B T : Bag m) (i : I) := bar (u i) A B T
noncomputable def costs (u : Rows m) (A B : Bag m) (i : I) := score (u i) A B
noncomputable def fees (u : Rows m) (B T : Bag m) (i : I) := price (u i) T B

lemma payCosts {f : Row m} (_pf : Pos f) {x : ℝ} (mx : EfxTwin.V f ∅ ≤ x) :
    score f A B ≤ x ↔ (∀ z ∈ A, EfxTwin.V f (A.erase z) ≤ x) ∧
      (∀ z ∈ B, EfxTwin.V f (B.erase z) ≤ x) := by
  rw [score,max_le_iff]
  constructor
  · exact fun h => ⟨fun _ hz => (erasePrice hz).trans h.1,fun _ hz => (erasePrice hz).trans h.2⟩
  exact fun h => ⟨priceLe mx h.1,priceLe mx h.2⟩
lemma cost_peak (pf : Pos (u a)) : costs u A B a ≤ peaks u A B T a := by
  have lo : EfxTwin.V (u a) A ≤ peaks u A B T a := le_max_left _ _
  have hi : EfxTwin.V (u a) B ≤ peaks u A B T a := (le_max_left _ _).trans (le_max_right _ _)
  exact (payCosts pf (((sm pf).monotone (empty_subset _)).trans lo)).2
    ⟨fun _ _ => ((sm pf).monotone (erase_subset _ _)).trans lo,
      fun _ _ => ((sm pf).monotone (erase_subset _ _)).trans hi⟩

lemma seated (hu : ∀ i, Pos (u i)) (reg : Region R A B T) (ab : a ≠ b)
    (fl : ∀ i, costs u A B i ≤ L i) (hi : ∀ i, EfxTwin.V (u i) T ≤ L i)
    (s : Support u R L a b P Q) : Two u a b P Q A B T := by
  have test {i : I} {D E} (lt : L i < EfxTwin.V (u i) D) (h : Pass (u i) D E) :
      OK (u i) D E A B T := by
    have h1 := (payCosts (hu i) ((sm (hu i)).monotone (empty_subset _))).1 ((fl i).trans lt.le)
    exact ⟨h,h1.1,h1.2,pass_le (hu i) ((hi i).trans lt.le)⟩
  exact ⟨ab,reg.cut s.1,test s.2.1 s.2.2.2.1,test s.2.2.1 s.2.2.2.2⟩

lemma obstruct (bl : Block u A B T) (d : Apart a b c) (h : Two u a b P Q A B T) :
    peaks u A B T c < score (u c) P Q := by
  obtain ⟨D,hd,z,hz,gt⟩ := bl _ _ _ _ _ d h
  rcases mem_insert.mp hd with rfl|mem
  · exact gt.trans_le ((erasePrice hz).trans (le_max_left _ _))
  rw [mem_singleton.mp mem] at hz gt
  exact gt.trans_le ((erasePrice hz).trans (le_max_right _ _))

def Extend (u : Rows m) (F : I → ℝ) (R T : Bag m) :=
  ∃ (i j : I) (P Q : Bag m) (g : Fin m), i ≠ j ∧ g ∈ R ∧ Split (R.erase g) P Q ∧
    Take u F i P Q ∧ Take u F j Q P ∧ Pass (u i) P (insert g T) ∧ Pass (u j) Q (insert g T)

lemma omitOf (hu : ∀ i, Pos (u i)) (n : ¬Extend u F R T) : Omit u F R T := by
  intro a b X Y g ne xy sub gg x y p q
  obtain ⟨hr,k⟩ := mem_sdiff.mp gg
  have s : X ∪ Y ⊆ R.erase g := subset_erase.mpr ⟨sub,k⟩
  obtain ⟨P,Q,cut,l,r,z,w⟩ := absorb (hu a) (hu b) xy
    (show Disjoint (X ∪ Y) (R.erase g \ (X ∪ Y)) from disjoint_sdiff_self_right) x.2 y.2
  rw [union_sdiff_of_subset s] at cut
  exact n ⟨a,b,P,Q,g,ne,hr,cut,⟨x.1.trans l,z⟩,⟨y.1.trans r,w⟩,
    fun v hv => (p v hv).trans l,fun v hv => (q v hv).trans r⟩
end EfxSpare
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {w : Row m} {F L G M : I → ℝ} {R T S X Y P Q A B : Bag m} {a b c : I}
lemma blSw (bl : Block u A B T) : Block u B A T := by
  intro a b c P Q d seat
  rw [max_left_comm]
  exact bl _ _ _ _ _ d seat.sw
lemma stSupport (reg : Region R A B T) (strong : Strong u a b A B T) :
    ∃ P Q, Support u R (peaks u A B T) a b P Q := by
  obtain ⟨P,Q,q,l,r⟩ := strong
  exact ⟨P,Q,⟨q.2.1.1,reg.eq q.2.1⟩,l,r,q.2.2.1.1,q.2.2.2.1⟩

lemma noExtend (hu : ∀ i, Pos (u i)) (hw : Pos w) (reg : Region R A B T)
    (ca : Clean w T A) (cb : Clean w T B) (cap : Cap u w (EfxTwin.V w T)) :
    Omit u (costs u A B) R T := by
  apply omitOf hu
  rintro ⟨a,b,P,Q,g,ne,hg,cut,x,y,atp,btq⟩
  have first := (payCosts (hu a) ((sm (hu a)).monotone (empty_subset _))).mp x.1
  have second := (payCosts (hu b) ((sm (hu b)).monotone (empty_subset _))).mp y.1
  have free : Free u A B (insert g T) := ⟨a,b,P,Q,ne,(reg.more hg).cut cut,
    ⟨x.2,first.1,first.2,atp⟩,y.2,second.1,second.2,btq⟩
  exact cap A B _ free ca.1 cb.1 (sm hw (ssubset_insert (disjoint_left.mp reg.last hg)))

lemma reserve (hu : ∀ i, Pos (u i)) (reg : Region R A B T) (bl : Block u A B T)
    (free : Free u A B T) (om : Omit u (costs u A B) R T)
    (rs : Disjoint R S)
    (small : ∀ i, G i ≤ peaks u A B T i)
    (cover : ∀ i r, r ∈ S → EfxTwin.V (u i) (S.erase r) ≤ peaks u A B T i)
    (votes : Both (Meets u (costs u A B) G (peaks u A B T) T S)) :
    Witness u (costs u A B) (R ∪ T) ∨ Witness u G (R ∪ S) := by
  obtain ⟨a,b,ab,x,y⟩ := votes
  obtain ⟨c,ac,bc⟩ := EfxThird.three _ _ ab
  have d : Apart a b c := ⟨ab,ac,bc⟩
  have start := stSupport reg (prescribe hu bl free a b ab)
  exact transfer hu d reg.last rs (fun i => cost_peak (hu i))
    (fun _ => (le_max_right _ _).trans (le_max_right _ _)) om start
    (fun _ _ _ fl hi s => obstruct bl d (seated hu reg ab fl hi s)) x y (small c) (cover c)

lemma ordinaryWitness (hu : ∀ i, Pos (u i)) (reg : Region R A B T) (bl : Block u A B T)
    (free : Free u A B T) (om : Omit u (costs u A B) R T)
    (v : Both (fun i => Seat (u i) T A B)) :
    Witness u (costs u A B) (R ∪ T) := by
  have hi (i) : EfxTwin.V (u i) T ≤ peaks u A B T i := (le_max_right _ _).trans (le_max_right _ _)
  have vote (i) (h : Seat (u i) T A B) : Meets u (costs u A B) (costs u A B) (peaks u A B T) T T i := by
    have l := (payCosts (hu i) ((sm (hu i)).monotone (empty_subset T))).2 h
    exact ⟨l,le_rfl,l,hi i⟩
  obtain ⟨a,b,ab,x,y⟩ := v
  exact (reserve (G:=costs u A B) hu reg bl free om reg.last (fun i => cost_peak (hu i))
    (fun i z _ => ((sm (hu i)).monotone (erase_subset z _)).trans (hi i))
    ⟨a,b,ab,vote a x,vote b y⟩).elim id id

lemma feeBound (pf : Pos (u a)) : fees u B T a ≤ peaks u A B T a :=
  priceLe ((le_max_right _ _).trans (le_max_right _ _)) (fun z _ =>
    ((sm pf).monotone (erase_subset z _)).trans ((le_max_left _ _).trans (le_max_right _ _)))

lemma otherWitness (hu : ∀ i, Pos (u i)) (reg : Region R A B T) (bl : Block u A B T)
    (free : Free u A B T) (om : Omit u (costs u A B) R T)
    (v : Both (fun i => Active (u i) A B T)) :
    Witness u (costs u A B) (R ∪ T) ∨ Witness u (fees u B T) (R ∪ A) := by
  have vote (i) (h : Active (u i) A B T) : Meets u (costs u A B) (fees u B T) (peaks u A B T) T A i :=
    ⟨(payCosts (hu i) ((sm (hu i)).monotone (empty_subset A))).2 ⟨pass_le (hu i) le_rfl,h.2⟩,
      h.1,priceLe h.1 h.2,le_max_left _ _⟩
  obtain ⟨a,b,ab,x,y⟩ := v
  exact reserve hu reg bl free om reg.rot.last (fun i => feeBound (hu i))
    (fun i z _ => ((sm (hu i)).monotone (erase_subset z _)).trans (le_max_left _ _))
    ⟨a,b,ab,vote a x,vote b y⟩
end EfxSpare
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {w : Row m} {R T A B : Bag m} {a b c : I}

def Sole (f : Row m) (A B T : Bag m) :=
  ∃ z ∈ A, max (EfxTwin.V f B) (EfxTwin.V f T) < EfxTwin.V f (A.erase z)
def Private (u : Rows m) (A B T : Bag m) :=
  ∃ a b c, Apart a b c ∧ Sole (u a) A B T ∧ Sole (u b) B A T ∧
    max (EfxTwin.V (u c) A) (EfxTwin.V (u c) B) < EfxTwin.V (u c) T

lemma sole (_pf : Pos (u a)) (hi : ¬Pass (u a) T A) (no : ¬Active (u a) B A T) :
    Sole (u a) A B T := by
  unfold Pass at hi
  push Not at hi
  obtain ⟨x,hx,z⟩ := hi
  by_cases v : EfxTwin.V (u a) B < EfxTwin.V (u a) T
  · exact ⟨x,hx,max_lt (v.trans z) z⟩
  by_contra! k
  apply no
  exact ⟨le_of_not_gt v,fun g hg => le_of_not_gt fun gt =>
    k ⟨g,hg,max_lt gt ((le_of_not_gt v).trans_lt gt)⟩⟩

lemma unique (hu : ∀ i, Pos (u i))
    (x : ¬Both (fun i => Active (u i) A B T))
    (y : ¬Both (fun i => Active (u i) B A T))
    (z : ¬Both (fun i => Seat (u i) T A B)) : Private u A B T := by
  obtain ⟨a,b,c,d,l,r,h⟩ := splitCase hu
    (by rintro ⟨a,b,ne,ok,ok'⟩; exact x ⟨a,b,ne,ok.1,ok'.1⟩)
    (by rintro ⟨a,b,ne,ok,ok'⟩; exact y ⟨a,b,ne,ok.1,ok'.1⟩) z
  refine ⟨a,b,c,d,sole (hu a) l.1 (fun bad => y ⟨a,b,d.1,bad,r.2.1.1⟩),
    sole (hu b) r.1 (fun bad => x ⟨a,b,d.1,l.2.1.1,bad⟩),max_lt ?_ ?_⟩
  · by_contra! v
    exact x ⟨a,c,d.2.1,l.2.1.1,v,fun g hg => (h.1.2 g hg).trans v⟩
  by_contra! v
  exact y ⟨b,c,d.2.2,r.2.1.1,v,fun g hg => (h.1.1 g hg).trans v⟩

lemma privateNext (hu : ∀ i, Pos (u i)) (reg : Region R A B T) (bl : Block u A B T)
    (free : Free u A B T) (om : Omit u (costs u A B) R T)
    (w0 : ¬Witness u (costs u A B) (R ∪ T))
    (w1 : ¬Witness u (fees u B T) (R ∪ A))
    (w2 : ¬Witness u (fees u A T) (R ∪ B)) : Private u A B T := by
  have eq : costs u B A = costs u A B := funext fun i => score_swap (u i) A B
  refine unique hu (fun v => (otherWitness hu reg bl free om v).elim w0 w1) ?_
    (fun v => w0 (ordinaryWitness hu reg bl free om v))
  intro v
  obtain ⟨i,j,P,Q,e⟩ := free
  have om' : Omit u (costs u B A) R T := eq.symm ▸ om
  rcases otherWitness hu reg.sw (blSw bl) ⟨_,_,_,_,e.sw⟩ om' v with x|x
  · exact w0 (eq ▸ x)
  exact w2 x

def LastSeats (u : Rows m) (R A B T : Bag m) :=
  ∀ a b c, Apart a b c → EndPair u R (peaks u A B T) a b c ∨ EndPair u R (peaks u A B T) b a c

lemma lastSeats (hu : ∀ i, Pos (u i)) (reg : Region R A B T) (bl : Block u A B T)
    (free : Free u A B T) (om : Omit u (costs u A B) R T)
    (w0 : ¬Witness u (costs u A B) (R ∪ T)) : LastSeats u R A B T := by
  intro a b c d
  have fl : ∀ i, costs u A B i ≤ peaks u A B T i := fun i => cost_peak (hu i)
  have hi : ∀ i, EfxTwin.V (u i) T ≤ peaks u A B T i := fun _ => (le_max_right _ _).trans (le_max_right _ _)
  exact (efx_spare_pair_reduction _ _ _ _ _ _ _ _ d hu reg.last fl hi om
    (stSupport reg (prescribe hu bl free a b d.1))
    (fun _ _ h => obstruct bl d (seated hu reg d.1 fl hi h))).resolve_left w0
end EfxSpare

open EfxSpare EfxTwin EfxThreeFree Finset

theorem efx_twin_exclusive_reserves {m : ℕ} (u : Rows m) (w : Row m) (R A B T : Bag m)
    (hu : ∀ i, Pos (u i)) (hw : Pos w) (reg : Region R A B T) (bl : Block u A B T)
    (free : Free u A B T) (ca : Clean w T A) (cb : Clean w T B) (cap : Cap u w (EfxTwin.V w T)) :
    Witness u (costs u A B) (R ∪ T) ∨ Witness u (fees u B T) (R ∪ A) ∨
      Witness u (fees u A T) (R ∪ B) ∨
      (Private u A B T ∧ LastSeats u R A B T) := by
  have om := noExtend hu hw reg ca cb cap
  by_cases w0 : Witness u (costs u A B) (R ∪ T)
  · exact .inl w0
  by_cases w1 : Witness u (fees u B T) (R ∪ A)
  · exact .inr (.inl w1)
  by_cases w2 : Witness u (fees u A T) (R ∪ B)
  · exact .inr (.inr (.inl w2))
  exact .inr (.inr (.inr ⟨privateNext hu reg bl free om w0 w1 w2,lastSeats hu reg bl free om w0⟩))
