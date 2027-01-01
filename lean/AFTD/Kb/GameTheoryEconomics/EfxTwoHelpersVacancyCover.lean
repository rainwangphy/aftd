import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxIntegerIndependentPerturbation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_two_helpers_vacancy_cover

Topic: fair_division   Node: ca11099af312

Provenance: original. Related work: OP-7, IN-3824. Strengthens the free-pair proof in efx_three_agents_additive_exists and the designated-agent guarantee. For existence alone compare arXiv:2205.07638 Theorem 2. For the distinction between vacancies and jointly vacant pairs see arXiv:2612.45371, §3. Searches 99100 and 99108 suggested deletion coverage at every maximal vacancy.

Suppose h and k are strictly positive real additive item values on m goods for two helpers. Partitions here have three slots, possibly empty. A vacancy is an entire slot that can be left to a third agent in some partition where both helpers are seated on the other two and satisfy EFX against both other slots. A set is covered if it is contained in some vacancy. The following four conclusions hold jointly.
For every triple of slots A,B,C forming a partition where at least one of the two helpers accepts C against every deletion from A and B (OpenPair h k A B C), A is covered or B is covered.
For every inclusion-maximal vacancy A there exists a witnessing assignment to the helpers in which every one-item deletion from each of the other two slots is covered (Secure h k (covered h k) A).
There is a partition whose three slots are each vacancies, allowing different witnesses for the three slots.
For every monotone real-valued function f on bundles there are slots A,B,C partitioning the goods, with h on B and k on C passing all EFX tests against both other slots. For every vacancy W one has f(W) ≤ f(A). Every one-item deletion from B and every one-item deletion from C also has f-value at most f(A). Furthermore there exists a partition P,Q,R of all goods for which the maximum of f(P), f(Q), f(R) is at most f(A).
-/

set_option maxHeartbeats 750000
namespace EfxVacantCover
open EfxTwin Finset
variable {m : ℕ} {h k : Fin m → ℝ} {A B C : Bag m} {L : Bag m → Prop}

def vacant (h k : Fin m → ℝ) (A : Bag m) :=
  ∃ B C, Tri A B C ∧ Seat h B A C ∧ Seat k C A B
def Shield (L : Bag m → Prop) (A : Bag m) := ∀ x ∈ A, L (A.erase x)
def Secure (h k : Fin m → ℝ) (L : Bag m → Prop) (A : Bag m) :=
  ∃ B C, Tri A B C ∧ Seat h B A C ∧ Seat k C A B ∧ Shield L B ∧ Shield L C

lemma swapVacant (d : vacant h k A) : vacant k h A := by
  obtain ⟨B,C,t,p,q⟩ := d
  exact ⟨C,B,t.bc,q,p⟩

lemma bump (ph : ∀ x, 0 < h x) (t : Tri A B C)
    (no : ¬(Seat h A B C ∨ Seat h B A C))
    (stop : ∀ x ∈ C, ¬Seat h (C.erase x) (insert x A) B) :
    ∃ P Q, Split (A ∪ C) P Q ∧ V h B < V h P ∧ V h B < V h Q := by
  have miss : ¬ Pass h B C := by
    intro hit
    rcases le_total (V h A) (V h B) with e|e
    · exact no (.inr ⟨pass_le ph e,hit⟩)
    exact no (.inl ⟨pass_le ph e,fun x hx => (hit x hx).trans e⟩)
  unfold Pass at miss
  push Not at miss
  obtain ⟨x,hx,lt⟩ := miss
  refine ⟨insert x A,C.erase x,Split.move ⟨t.2.1,rfl⟩ hx,?_,lt⟩
  by_contra! le
  exact stop x hx ⟨pass_le ph (le.trans lt.le),pass_le ph lt.le⟩

lemma breakPair {P Q : Bag m} (ph : ∀ x, 0 < h x) (pk : ∀ x, 0 < k x)
    (s : OpenPair h k A P Q)
    (stop : ∀ x ∈ Q, ¬OpenPair h k (insert x A) P (Q.erase x))
    (bad : ¬vacant h k P) :
    (Seat h P A Q ∧ Seat k Q A P) ∨ (Seat k P A Q ∧ Seat h Q A P) := by
  by_contra nope
  have fail := not_or.mp nope
  have f1 : Seat h P A Q → ¬Seat k Q A P := fun a b => fail.1 ⟨a,b⟩
  have f2 : Seat k P A Q → ¬Seat h Q A P := fun a b => fail.2 ⟨a,b⟩
  have excludeSeat {u v : Fin m → ℝ} (pu : ∀ x, 0 < u x)
      (pe : Seat u Q A P ∨ Seat v Q A P)
      (ban : ¬vacant u v P) (f1 : Seat u P A Q → ¬Seat v Q A P)
      (f2 : Seat v P A Q → ¬Seat u Q A P) :
      ¬(Seat v A P Q ∨ Seat v P A Q) := by
    have z (uq : Seat u Q A P) : ¬(Seat v A P Q ∨ Seat v P A Q) := by
      rintro (w|w)
      · exact ban ⟨Q,A,s.1.ab.bc,And.symm uq,w⟩
      · exact f2 w uq
    rcases pe with uq|vq
    · exact z uq
    apply z
    rcases le_total (V u A) (V u P) with l|l
    · rcases le_total (V u P) (V u Q) with e|e
      · exact ⟨pass_le pu (l.trans e),pass_le pu e⟩
      exact (f1 ⟨pass_le pu l,pass_le pu e⟩ vq).elim
    rcases le_total (V u A) (V u Q) with e|e
    · exact ⟨pass_le pu e,pass_le pu (l.trans e)⟩
    exact (ban ⟨A,Q,s.1.ab,⟨pass_le pu l,pass_le pu e⟩,And.symm vq⟩).elim
  have nh := excludeSeat pk s.2.symm (fun f => bad (swapVacant f)) f2 f1
  have nk := excludeSeat ph s.2 bad f1 f2
  obtain ⟨X,Y,d,hx,hy⟩ := bump pk s.1 nk (fun x hx g => stop x hx ⟨s.1.move hx,.inr g⟩)
  have c : 2 * V k P < V k (A ∪ Q) := by linarith [d.sum k]
  obtain ⟨U,W,split,hp,kq⟩ := divide ph pk
    (bump ph s.1 nh (fun x hx g => stop x hx ⟨s.1.move hx,.inl g⟩)) c
  exact bad ⟨U,W,(s.1.cut split).ab,hp,kq⟩

lemma oneCovered (ph : ∀ x, 0 < h x) (pk : ∀ x, 0 < k x)
    (down : ∀ U W, U ⊆ W → L W → L U)
    (inV : ∀ W, vacant h k W → L W) (op : OpenPair h k A B C) : L A ∨ L B := by
  classical
  by_contra! no
  let E := univ.filter fun z : Bag m × Bag m =>
    OpenPair h k z.1 B z.2 ∧ ¬ L z.1
  obtain ⟨⟨P,Q⟩,g,small⟩ := E.exists_min_image (fun z => z.2.card)
    ⟨(A,C), mem_filter.mpr ⟨mem_univ _,op,no.1⟩⟩
  obtain ⟨s,np⟩ := (mem_filter.mp g).2
  have stop (x) (hx : x ∈ Q) : ¬OpenPair h k (insert x P) B (Q.erase x) := by
    intro y
    exact (card_erase_lt_of_mem hx).not_ge (small (insert x P,Q.erase x)
      (mem_filter.mpr ⟨mem_univ _,y,fun l => np (down _ _ (subset_insert _ _) l)⟩))
  apply np
  apply inV
  rcases breakPair ph pk s stop (fun b => no.2 (inV _ b)) with ⟨x,y⟩|⟨x,y⟩
  · exact ⟨B,Q,s.1,x,y⟩
  exact ⟨Q,B,s.1.bc,y,x⟩

lemma oneOfThree (ph : ∀ x, 0 < h x) (pk : ∀ x, 0 < k x)
    (down : ∀ U W, U ⊆ W → L W → L U)
    (inV : ∀ W, vacant h k W → L W) (t : Tri A B C)
    (na : ¬L A) (nb : ¬L B) : L C := by
  have why {P Q Z : Bag m} (s : Tri P Q Z)
      (p : V h P ≤ V h Z) (q : V h Q ≤ V h Z) : L P ∨ L Q :=
    oneCovered ph pk down inV (C := Z) ⟨s,.inl ⟨pass_le ph p,pass_le ph q⟩⟩
  rcases le_total (V h A) (V h B) with p|p
  · rcases le_total (V h B) (V h C) with q|q
    · exact ((why t (p.trans q) q).elim na nb).elim
    exact (why t.bc p q).resolve_left na
  rcases le_total (V h A) (V h C) with q|q
  · exact ((why t q (p.trans q)).elim na nb).elim
  exact (why t.ab.bc p q).resolve_left nb

lemma shrink (ph : ∀ x, 0 < h x) (pk : ∀ x, 0 < k x)
    (op : OpenPair h k A B C) {x} (hx : x ∈ B) :
    OpenPair h k A (B.erase x) (insert x C) := by
  have sc : C ⊆ insert x C := subset_insert _ _
  have c {f : Fin m → ℝ} (p : ∀ y, 0 < f y) (s : Seat f C A B) :
      Seat f (insert x C) A (B.erase x) :=
    ⟨pass_shrink p s.1 sc Subset.rfl,pass_shrink p s.2 sc (erase_subset _ _)⟩
  exact ⟨(op.1.bc.ab.move hx).ab.bc, op.2.imp (c ph) (c pk)⟩

lemma switch (ph : ∀ x, 0 < h x) (pk : ∀ x, 0 < k x)
    (down : ∀ U W, U ⊆ W → L W → L U)
    (inV : ∀ W, vacant h k W → L W) (top : ∀ x, x ∉ A → ¬L (insert x A))
    (op : OpenPair h k A B C) (nb : ¬L B) : Secure h k L A := by
  classical
  let E := univ.filter fun z : Bag m × Bag m =>
    OpenPair h k A z.1 z.2 ∧ ¬ L z.1
  obtain ⟨⟨P,Q⟩,g,small⟩ := E.exists_min_image (fun z => z.1.card)
    ⟨(B,C),mem_filter.mpr ⟨mem_univ _,op,nb⟩⟩
  obtain ⟨s,np⟩ := (mem_filter.mp g).2
  have cp : Shield L P := by
    intro x hx
    by_contra e
    exact (card_erase_lt_of_mem hx).not_ge (small (P.erase x,insert x Q)
      (mem_filter.mpr ⟨mem_univ _,shrink ph pk s hx,e⟩))
  have extra (x) (hx : x ∈ Q) : ¬L (insert x A) :=
    top x (disjoint_left.mp s.1.2.1.symm hx)
  have cq : Shield L Q := fun x hx =>
    oneOfThree ph pk down inV (s.1.move hx) (extra x hx) np
  have stop (x) (hx : x ∈ Q) (e : OpenPair h k (insert x A) P (Q.erase x)) : False :=
    (oneCovered ph pk down inV e).elim (extra x hx) np
  have bad : ¬vacant h k P := fun ok => np (inV P ok)
  have alt := breakPair ph pk s stop bad
  rcases alt with ⟨h1,h2⟩|⟨k1,k2⟩
  · exact ⟨P,Q,s.1,h1,h2,cp,cq⟩
  exact ⟨Q,P,s.1.bc,k2,k1,cq,cp⟩

def covered (h k : Fin m → ℝ) (U : Bag m) := ∃ W, U ⊆ W ∧ vacant h k W

lemma down {U W : Bag m} (s : U ⊆ W) (g : covered h k W) : covered h k U := by
  obtain ⟨T,t,p⟩ := g
  exact ⟨T,s.trans t,p⟩

lemma regular (ph : ∀ x, 0 < h x) (pk : ∀ x, 0 < k x)
    (va : vacant h k A) (mx : ∀ W, A ⊆ W → vacant h k W → W = A) :
    Secure h k (covered h k) A := by
  classical
  have top (x) (hx : x ∉ A) (l : covered h k (insert x A)) : False := by
    obtain ⟨W,s,v⟩ := l
    exact hx (mx W ((subset_insert _ _).trans s) v ▸ s (mem_insert_self _ _))
  have d : ∀ U W, U ⊆ W → covered h k W → covered h k U := fun _ _ => down
  have a : ∀ W, vacant h k W → covered h k W := fun W p => ⟨W,Subset.rfl,p⟩
  obtain ⟨B,C,t,b,c⟩ := va
  by_cases y : covered h k B
  · by_cases z : covered h k C
    · exact ⟨B,C,t,b,c,fun x _ => down (erase_subset x _) y,fun x _ => down (erase_subset x _) z⟩
    exact switch ph pk d a top (C := B) ⟨t.bc,.inl b⟩ z
  exact switch ph pk d a top (C := C) ⟨t,.inr c⟩ y

lemma three (g : Fin m) (ph : ∀ x, 0 < h x) (pk : ∀ x, 0 < k x)
    (hi : Function.Injective (V h)) :
    ∃ A B C, Tri A B C ∧ vacant h k A ∧ vacant h k B ∧ vacant h k C := by
  obtain ⟨A,X,Y,w,l,top⟩ := extreme g ph pk hi k
  obtain ⟨B,C,⟨t,seat⟩,b,ab⟩ := trim pk pk w l
  have kc := seat.elim id id
  have ac : Pass h A C := by
    intro x hx
    exact top.three pk (t.move hx)
      (sm ph (ssubset_insert (disjoint_left.mp t.2.1.symm hx))) b
  have ha : Seat h A B C := ⟨ab,ac⟩
  have hb : Seat h B A C := ⟨pass_le ph b.le,fun x hx => (ac x hx).trans b.le⟩
  have va : vacant h k A := ⟨B,C,t,hb,kc⟩
  have vb : vacant h k B := ⟨A,C,t.ab,ha,And.symm kc⟩
  by_cases pass : Seat k A B C ∨ Seat k B A C
  · refine ⟨A,B,C,t,va,vb,?_⟩
    rcases pass with p|p
    · exact ⟨B,A,t.bc.ab.bc,And.symm hb,And.symm p⟩
    exact ⟨A,B,t.bc.ab,And.symm ha,And.symm p⟩
  obtain ⟨P,Q,s,u,v⟩ := split_force ph pk t b top pass
  obtain ⟨U,W,d,i,j,r,z⟩ := balanced pk s u v
  have tu := t.cut d
  have tw := t.cut d.rev
  have ks : Seat k U W B := ⟨r,pass_le pk i.le⟩
  have kt : Seat k W U B := ⟨z,pass_le pk j.le⟩
  have lo : V h U ≤ V h A := by
    by_contra! e
    exact (lt_min e b).not_ge (top U B W ⟨tu,.inl kt⟩)
  have lw : V h W ≤ V h A := by
    by_contra! e
    exact (lt_min e b).not_ge (top W B U ⟨tw,.inl ks⟩)
  have hu := pass_le ph (lo.trans b.le)
  have hw := pass_le ph (lw.trans b.le)
  exact ⟨U,B,W,tu,⟨B,W,tu,⟨hu,hw⟩,kt⟩,vb,⟨B,U,tw,⟨hw,hu⟩,ks⟩⟩

lemma blocks (ph : ∀ x, 0 < h x) (pk : ∀ x, 0 < k x) :
    ∃ A B C, Tri A B C ∧ vacant h k A ∧ vacant h k B ∧ vacant h k C := by
  classical
  by_cases ne : Nonempty (Fin m)
  · obtain ⟨u,p,g,c,_⟩ := efx_integer_independent_perturbation (fun _ : Fin 1 => h)
      (fun _ => ph) 1 one_pos
    obtain ⟨A,B,C,t,a,b,z⟩ := three ne.some (fun x => (p 0 x).1) pk (distinct (g 0))
    have back {W} (f : vacant (u 0) k W) : vacant h k W := by
      obtain ⟨P,Q,d,ha,kb⟩ := f
      have good {X} (q : Pass (u 0) P X) : Pass h P X := fun x hx =>
        le_of_not_gt (fun l => (q x hx).not_gt (c 0 _ _ l))
      exact ⟨P,Q,d,⟨good ha.1,good ha.2⟩,kb⟩
    exact ⟨A,B,C,t,back a,back b,back z⟩
  have t : Tri (∅ : Bag m) ∅ ∅ := by
    have e : (univ : Bag m) = ∅ := eq_empty_of_forall_notMem fun x _ => ne ⟨x⟩
    simp [Tri,e]
  have v : vacant h k ∅ := ⟨∅,∅,t,by simp [Seat,Pass]⟩
  exact ⟨∅,∅,∅,t,v,v,v⟩

lemma attain (ph : ∀ x, 0 < h x) (pk : ∀ x, 0 < k x)
    (f : Bag m → ℝ) (mono : Monotone f) :
    ∃ A B C, Tri A B C ∧ Seat h B A C ∧ Seat k C A B ∧
      (∀ W, vacant h k W → f W ≤ f A) ∧
      (∀ x ∈ B, f (B.erase x) ≤ f A) ∧ (∀ x ∈ C, f (C.erase x) ≤ f A) ∧
      ∃ P Q R, Tri P Q R ∧ max (f P) (max (f Q) (f R)) ≤ f A := by
  classical
  obtain ⟨P,Q,R,t,p,q,r⟩ := blocks ph pk
  let D := univ.filter (vacant h k)
  obtain ⟨Z,hz,maxz⟩ := D.exists_max_image f ⟨P,mem_filter.mpr ⟨mem_univ _,p⟩⟩
  let E := D.filter fun W => f W = f Z
  obtain ⟨A,ha,mx⟩ := E.exists_max_image card ⟨Z,mem_filter.mpr ⟨hz,rfl⟩⟩
  obtain ⟨a,eq⟩ := mem_filter.mp ha
  have best (U) (v : vacant h k U) : f U ≤ f A :=
    (maxz U (mem_filter.mpr ⟨mem_univ _,v⟩)).trans eq.ge
  have bound (U) (v : covered h k U) : f U ≤ f A := by
    obtain ⟨W,s,w⟩ := v
    exact (mono s).trans (best W w)
  have high (U) (s : A ⊆ U) (v : vacant h k U) : U = A := by
    have same := (le_antisymm (best U v) (mono s)).trans eq
    exact (eq_of_subset_of_card_le s (mx U (mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,v⟩,same⟩))).symm
  obtain ⟨B,C,t',b,c,l,z⟩ := regular ph pk (mem_filter.mp a).2 high
  exact ⟨A,B,C,t',b,c,best,fun x hx => bound _ (l x hx),fun y hy => bound _ (z y hy),
    P,Q,R,t,max_le (best P p) (max_le (best Q q) (best R r))⟩
end EfxVacantCover

open EfxVacantCover EfxTwin in

theorem efx_two_helpers_vacancy_cover {m : ℕ} (h k : Fin m → ℝ)
    (ph : ∀ x, 0 < h x) (pk : ∀ x, 0 < k x) :
    (∀ A B C, OpenPair h k A B C → covered h k A ∨ covered h k B) ∧
    (∀ A, vacant h k A → (∀ W, A ⊆ W → vacant h k W → W = A) →
      Secure h k (covered h k) A) ∧
    (∃ A B C, Tri A B C ∧ vacant h k A ∧ vacant h k B ∧ vacant h k C) ∧
    ∀ f : Bag m → ℝ, Monotone f →
      ∃ A B C, Tri A B C ∧ Seat h B A C ∧ Seat k C A B ∧
        (∀ W, vacant h k W → f W ≤ f A) ∧
        (∀ x ∈ B, f (B.erase x) ≤ f A) ∧ (∀ x ∈ C, f (C.erase x) ≤ f A) ∧
        ∃ P Q R, Tri P Q R ∧ max (f P) (max (f Q) (f R)) ≤ f A := by
  exact ⟨fun _ _ _ => oneCovered ph pk (fun _ _ => down) (fun W t => ⟨W,Finset.Subset.refl _,t⟩),
    fun _ => regular ph pk, blocks ph pk, attain ph pk⟩
