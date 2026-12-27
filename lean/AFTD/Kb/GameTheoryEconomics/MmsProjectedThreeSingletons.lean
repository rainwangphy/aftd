import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsFiveStars
import AFTD.Kb.GameTheoryEconomics.Game

/-!
# mms_projected_three_singletons

Topic: fair_division   Node: 0a3dbef06179

Provenance: helper lemma. OP-4106, IN-2838, session 1 of subadditive_half_mms_five. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. See state/campaigns/subadditive_half_mms_five/projection.md. Experiments 80913 and 80969 suggested the conclusion. Direct proof extraction timed out. This proof uses the case analysis instead.

Each of five rows and five columns has a monotone self-dual rule on the positions of the opposite side. On either side every pair of different positions is accepted by at least two opposite rules or at least one endpoint is a simple majority rule. Suppose cells cannot be assigned to their incident row or column without conflicts to make four distinct rows and four distinct columns win. Then three distinct row positions have singletons accepted by some column, with the column allowed to depend on the position.
-/

namespace MmsProj
open Finset
open scoped Classical
noncomputable section
abbrev I := Fin 5
abbrev Rule := Finset I → Prop
abbrev Game := I → Rule

def Maj (R : Rule) := ∀ t, R t ↔ 3 ≤ t.card
def active (A : Game) := univ.filter fun i => ¬ Maj (A i)
def full (A : Game) := 3 ≤ (univ.filter fun i => ∃ j, A j {i}).card
def edge (A : Game) (i j : I) := univ.filter fun k => A k {i,j}
def send (F : I → Finset I) (j : I) := univ.filter fun i => j ∈ F i
def Fan (R : Rule) (X : Finset I) (i : I) := ∀ j ∈ X, i ≠ j → R {i,j}

structure Model (A B : Game) : Prop where
  a : ∀ i, mms_self_dual univ (A i)
  b : ∀ i, mms_self_dual univ (B i)
  ab : ∀ i ∈ active A, ∀ j ∈ active A, i ≠ j → 2 ≤ (edge B i j).card
  ba : ∀ i ∈ active B, ∀ j ∈ active B, i ≠ j → 2 ≤ (edge A i j).card
  no : ¬ ∃ (a b : I) (F G : I → Finset I), (∀ i, i ≠ a → A i (F i)) ∧
    (∀ j, j ≠ b → B j (G j)) ∧ ∀ i j, j ∈ F i → i ∉ G j

variable {A B : Game} {R : Rule} {S T : Finset I} {i j : I}

theorem Model.swap (m : Model A B) : Model B A := by
  refine ⟨m.b,m.a,m.ba,m.ab,?_⟩
  rintro ⟨a,b,F,G,u,v,w⟩
  exact m.no ⟨b,a,G,F,v,u,fun i j h k => w j i k h⟩

theorem Model.block (m : Model A B) (a b : I) (F : I → Finset I)
    (w : ∀ i, i ≠ a → A i (F i)) (v : ∀ j, j ≠ b → ¬ B j (send F j)) : False := by
  refine m.no ⟨a,b,F,fun j => univ \ send F j,w,?_,?_⟩
  · exact fun j h => not_not.mp (fun n => v j h (((m.b j).2 _).mpr n))
  exact fun i j h k => (mem_sdiff.mp k).2 (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem meet (h : mms_self_dual univ R) (s : R S) (t : R T) : ¬ Disjoint S T :=
  fun d => ((h.2 S).mp s) (h.1 T _ (fun _ h => mem_sdiff.mpr
    ⟨mem_univ _,disjoint_left.mp d.symm h⟩) t)

theorem comp (h : mms_self_dual univ R) (s : ¬ R S) : R (univ \ S) :=
  not_not.mp (fun n => s ((h.2 S).mpr n))

theorem single (h : mms_self_dual univ R) (p : R {i}) (q : R {j}) : i = j := by
  by_contra n
  exact meet h p q (by simp [n])

@[simp] theorem active_iff : i ∈ active A ↔ ¬ Maj (A i) := by simp [active]
@[simp] theorem edge_iff {k} : k ∈ edge A i j ↔ A k {i,j} := by simp [edge]
@[simp] theorem send_iff {F : I → Finset I} : i ∈ send F j ↔ j ∈ F i := by simp [send]

theorem edgeSub : edge A i j ⊆ active A := by
  intro k h
  apply active_iff.mpr
  intro v
  have q := (v _).mp (edge_iff.mp h)
  have := card_insert_le i ({j} : Finset I)
  rw [card_singleton] at this
  omega

end
end MmsProj
namespace MmsProj
open Finset
open scoped Classical
noncomputable section
variable {A B : Game} {S T : Finset I} {p q r s i j k l : I}

theorem fourNames (n : S.card = 4) (u : p ∈ S) (v : q ∈ S) (d : p ≠ q) :
    ∃ r s, r ∈ S ∧ s ∈ S ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧ S = {p,q,r,s} := by
  have sub : ({p,q} : Finset I) ⊆ S := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact u
    · exact v
  have num : (S \ {p,q}).card = 2 := by
    rw [card_sdiff_of_subset sub,n,card_pair d]
  obtain ⟨r,s,rs,e⟩ := card_eq_two.mp num
  have hr : r ∈ S \ {p,q} := by rw [e]; simp
  have hs : s ∈ S \ {p,q} := by rw [e]; simp
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hr hs
  refine ⟨r,s,hr.1,hs.1,Ne.symm hr.2.1,Ne.symm hs.2.1,Ne.symm hr.2.2,Ne.symm hs.2.2,rs,?_⟩
  ext t
  have a := Finset.ext_iff.mp e t
  simp only [mem_sdiff,mem_insert,mem_singleton] at a ⊢
  grind

theorem omitOne (n : (active A).card = 4) :
    ∃ o, o ∉ active A ∧ Maj (A o) ∧ ∀ i, i ≠ o → i ∈ active A := by
  have k : (univ \ active A).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _),n,card_univ,Fintype.card_fin]
  obtain ⟨o,g⟩ := card_eq_one.mp k
  have z : o ∉ active A := (mem_sdiff.mp (show o ∈ univ \ active A by rw [g]; simp)).2
  refine ⟨o,z,not_not.mp (mt active_iff.mpr z),?_⟩
  intro i hi
  by_contra no
  have u := mem_sdiff.mpr (show i ∈ (univ : Finset I) ∧ i ∉ active A from ⟨mem_univ _,no⟩)
  rw [g] at u
  exact hi (mem_singleton.mp u)

theorem edge_dis (m : Model A B) (pr : p ≠ r) (ps : p ≠ s) (qr : q ≠ r) (qs : q ≠ s) :
    Disjoint (edge A p q) (edge A r s) := by
  refine disjoint_left.mpr fun i u v => meet (m.a i) (edge_iff.mp u) (edge_iff.mp v) ?_
  simp [pr,ps,qr,qs,ne_comm]

theorem fourCount (m : Model A B) (n : 4 ≤ (active A).card) : 4 ≤ (active B).card := by
  obtain ⟨F,f,g⟩ := exists_subset_card_eq n
  obtain ⟨i,j,k,l,ij,ik,il,jk,jl,kl,rfl⟩ := card_eq_four.mp g
  have u := m.ab i (f (by simp)) j (f (by simp)) ij
  have v := m.ab k (f (by simp)) l (f (by simp)) kl
  have t := card_le_card (union_subset (edgeSub (A := B) (i := i) (j := j))
    (edgeSub (i := k) (j := l)))
  rw [card_union_of_disjoint (edge_dis m.swap ik il jk jl)] at t
  omega

theorem crossPair (m : Model A B) (n : (active A).card = 4)
    (P : p ∈ active B) (Q : q ∈ active B) (R : r ∈ active B) (S : s ∈ active B)
    (pq : p ≠ q) (pr : p ≠ r) (ps : p ≠ s) (qr : q ≠ r) (qs : q ≠ s) (rs : r ≠ s) :
    (edge A p q).card = 2 ∧ (edge A p q ∪ edge A r s = active A) := by
  have u := m.ba p P q Q pq
  have v := m.ba r R s S rs
  have sub : edge A p q ∪ edge A r s ⊆ active A := union_subset edgeSub edgeSub
  have h := card_le_card sub
  have e := card_union_of_disjoint (edge_dis m pr ps qr qs)
  exact ⟨by omega,eq_of_subset_of_card_le sub (by omega)⟩

theorem countTwo (m : Model A B) (n : (active A).card = 4) (l : (active B).card = 4)
    (P : p ∈ active B) (Q : q ∈ active B) (pq : p ≠ q) : (edge A p q).card = 2 := by
  obtain ⟨_,_,R,S,pr,ps,qr,qs,rs,_⟩ := fourNames l P Q pq
  exact (crossPair m n P Q R S pq pr ps qr qs rs).1

theorem flipPair (m : Model A B) (n : (active A).card = 4)
    (P : p ∈ active B) (Q : q ∈ active B) (R : r ∈ active B) (S : s ∈ active B)
    (pq : p ≠ q) (pr : p ≠ r) (ps : p ≠ s) (qr : q ≠ r) (qs : q ≠ s) (rs : r ≠ s) :
    edge A r s = active A \ edge A p q := by
  rw [← (crossPair m n P Q R S pq pr ps qr qs rs).2]
  ext i
  have h : i ∈ edge A p q → i ∈ edge A r s → False :=
    fun u v => disjoint_left.mp (edge_dis m pr ps qr qs) u v
  simp only [mem_sdiff,mem_union]
  tauto

theorem edge_symm (A : Game) (i j : I) : edge A i j = edge A j i := by
  ext
  simp only [edge_iff,pair_comm i j]

theorem fiveFans (m : Model A B) (n : (active A).card = 5) :
    (active B).card = 5 ∧ ∃ f : I ≃ I, ∀ i, Fan (B (f i)) (active A) i := by
  have all : active A = univ := eq_of_subset_of_card_le (subset_univ _) (by simp [n,I])
  let R := fun t x => univ.filter fun y => x ≠ y ∧ B t {x,y}
  have hx (t x) : x ∉ R t x := by simp [R]
  have sym (t x y) (hy : y ∈ R t x) : x ∈ R t y := by
    obtain ⟨_,xy,h⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_univ _,xy.symm,by rw [pair_comm]; exact h⟩
  have inter (t x y u v) (hy : y ∈ R t x) (hv : v ∈ R t u) :
      x = u ∨ x = v ∨ y = u ∨ y = v := by
    by_contra! neg
    exact meet (m.b t) (mem_filter.mp hy).2.2 (mem_filter.mp hv).2.2 (by
      simp [neg.1,neg.2.1,neg.2.2.1,neg.2.2.2,ne_comm])
  have many (x y : I) (xy : x ≠ y) : ∃ i j, i ≠ j ∧ y ∈ R i x ∧ y ∈ R j x := by
    obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp
      (m.ab x (by rw [all]; simp) y (by rw [all]; simp) xy)
    exact ⟨i,j,ij,mem_filter.mpr ⟨mem_univ _,xy,edge_iff.mp hi⟩,
      mem_filter.mpr ⟨mem_univ _,xy,edge_iff.mp hj⟩⟩
  obtain ⟨f,inj,w⟩ := mms_five_stars R hx sym inter many
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have h : active B = univ := by
    refine eq_univ_of_forall fun i => ?_
    obtain ⟨x,neq⟩ := exists_ne (f i)
    exact edgeSub (edge_iff.mpr (mem_filter.mp (w i x neq.symm)).2.2)
  refine ⟨by simp [h,I],e.symm,?_⟩
  intro i j _ ij
  have b : f (e.symm i) = i := e.apply_symm_apply i
  have s := (mem_filter.mp (w (e.symm i) j (by rw [b]; exact ij))).2.2
  rwa [b] at s

end
end MmsProj
namespace MmsProj
open Finset
open scoped Classical
noncomputable section
variable {A B : Game} {p q r s i j k l o : I}

def Center (A B : Game) (p : I) := ∃ i ∈ active A, Fan (B p) (active A) i

theorem quiet (m : Model A B) (x : (active A).card = 4) (y : (active B).card = 4)
    (R : r ∈ active B) (rc : ¬ Center A B r) (om : o ∉ active A)
    (u : i ∈ active A) : ¬ B r {o,i} := by
  intro v
  apply rc
  refine ⟨i,u,?_⟩
  intro j jh ij
  obtain ⟨k,l,kh,lh,ik,il,jk,jl,kl,_⟩ := fourNames x u jh ij
  have h := (crossPair m.swap y u jh kh lh ij ik il jk jl kl).2
  have key : r ∈ edge B i j ∪ edge B k l := by rw [h]; exact R
  rcases mem_union.mp key with w|w
  · exact edge_iff.mp w
  have ok : o ≠ k := fun e => om (e ▸ kh)
  have ol : o ≠ l := fun e => om (e ▸ lh)
  exact (meet (m.b r) v (edge_iff.mp w) (by simp [ok,ol,ik,il,ne_comm])).elim

theorem noThree (m : Model A B) (x : (active A).card = 4) (y : (active B).card = 4)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) (u : i ∈ active A)
    (hp : Fan (B p) (active A) i) (hq : Fan (B q) (active A) i)
    (hr : Center A B r) : False := by
  obtain ⟨k,kh,f⟩ := hr
  have get (j) (jh : j ∈ active A) (ij : i ≠ j) (w : B r {i,j}) : False := by
    have sub : ({p,q,r} : Finset I) ⊆ edge B i j := by
      simp only [insert_subset_iff,singleton_subset_iff,edge_iff]
      exact ⟨hp j jh ij,hq j jh ij,w⟩
    have n := card_le_card sub
    rw [countTwo m.swap y x u jh ij] at n
    simp [pq,pr,qr] at n
  by_cases e : i = k
  · subst k
    obtain ⟨j,g⟩ := card_pos.mp (show 0 < ((active A).erase i).card by
      rw [card_erase_of_mem u,x]; decide)
    obtain ⟨ji,hj⟩ := mem_erase.mp g
    exact get j hj ji.symm (f j hj ji.symm)
  exact get k kh e (by rw [pair_comm]; exact f i u (Ne.symm e))

theorem fourth (m : Model A B) (x : (active A).card = 4) (y : (active B).card = 4)
    (d : active B = {p,q,r,s}) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (hp : Center A B p) (hq : Center A B q) (hr : Center A B r) : Center A B s := by
  obtain ⟨i,hi,u⟩ := hp
  obtain ⟨j,hj,v⟩ := hq
  obtain ⟨k,hk,w⟩ := hr
  have ij : i ≠ j := by
    rintro rfl
    exact noThree m x y pq pr qr hi u v ⟨k,hk,w⟩
  have ik : i ≠ k := by
    rintro rfl
    exact noThree m x y pr pq qr.symm hi u w ⟨j,hj,v⟩
  have jk : j ≠ k := by
    rintro rfl
    exact noThree m x y qr pq.symm pr.symm hj v w ⟨i,hi,u⟩
  obtain ⟨l,hl,no⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j,k} : Finset I).card < (active A).card by rw [x]; simp [ij,ik,jk])
  simp only [mem_insert,mem_singleton,not_or] at no
  obtain ⟨li,lj,lk⟩ := no
  refine ⟨l,hl,?_⟩
  intro a ha la
  have aux {t g : I} (hg : g ∈ active A) (c : Fan (B t) (active A) g)
      (l' : l ≠ g) (r' : a ≠ g) : ¬ B t {l,a} := by
    obtain ⟨b,hb,z⟩ := exists_mem_notMem_of_card_lt_card
      (show ({l,a,g} : Finset I).card < (active A).card by rw [x]; simp [la,l',r'])
    simp only [mem_insert,mem_singleton,not_or] at z
    exact fun f => meet (m.b t) f (c b hb (Ne.symm z.2.2)) (by
      simp [l',r',z.1,z.2.1,ne_comm])
  have high := m.ab l hl a ha la
  obtain ⟨b,hb,c,hc,bc⟩ := one_lt_card.mp high
  have X := edgeSub hb
  have Y := edgeSub hc
  rw [d] at X Y
  simp only [mem_insert,mem_singleton] at X Y
  have k1 := edge_iff.mp hb
  have k2 := edge_iff.mp hc
  have p1 := aux hi u li
  have p2 := aux hj v lj
  have p3 := aux hk w lk
  grind

end
end MmsProj
namespace MmsProj
open Finset
open scoped Classical
noncomputable section
variable {A B : Game} {p q r s t i j k : I}

theorem layout (m : Model A B) (x : (active A).card = 4) (y : (active B).card = 4)
    (P : p ∈ active B) (Q : q ∈ active B) (R : r ∈ active B) (S : s ∈ active B)
    (_pq : p ≠ q) (pr : p ≠ r) (_ps : p ≠ s) (qr : q ≠ r) (qs : q ≠ s) (rs : r ≠ s)
    (d : active B = {p,q,r,s}) (nr : ¬ Center A B r) (ns : ¬ Center A B s)
    (what : t = p ∨ t = q)
    (u : i ∈ edge A p q) (v : j ∈ edge A p r) (w : k ∈ edge A t s)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {H : Finset I} (no : ¬ B q H) (yes : i ∈ H) (more : t = q → k ∈ H) : False := by
  obtain ⟨o,om,wo,oa⟩ := omitOne x
  obtain ⟨z,zm,_,zb⟩ := omitOne y
  have ai := edgeSub u
  have aj := edgeSub v
  have ak := edgeSub w
  have oi : o ≠ i := by grind
  have oj : o ≠ j := by grind
  have ok : o ≠ k := by grind
  have zp : z ≠ p := by grind
  have zq : z ≠ q := by grind
  have zr : z ≠ r := by grind
  have zs : z ≠ s := by grind
  let F : I → Finset I := fun b =>
    if b = i then {p,q} else if b = j then {p,r} else if b = k then {t,s}
    else if b = o then {z,p,r} else ∅
  obtain ⟨a,_,g⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j,k,o} : Finset I).card < (univ : Finset I).card by
      simp [ij,ik,jk,oi.symm,oj.symm,ok.symm,I])
  have all : ({a,i,j,k,o} : Finset I) = univ := eq_of_subset_of_card_le
    (subset_univ _) (by rw [card_insert_of_notMem g]; simp [ij,ik,jk,oi.symm,oj.symm,ok.symm,I])
  apply m.block a p F
  · intro b ba
    have h : b ∈ ({a,i,j,k,o} : Finset I) := all.symm ▸ mem_univ b
    simp only [mem_insert,mem_singleton] at h
    rcases h with e|e|e|e|e
    · exact (ba e).elim
    · subst b; simpa [F] using edge_iff.mp u
    · subst b; simpa [F,ij.symm] using edge_iff.mp v
    · subst b; simpa [F,ik.symm,jk.symm] using edge_iff.mp w
    subst b
    apply (wo _).mpr
    simp [F,oi,oj,ok,zp,zr,pr]
  intro b bp
  by_cases bz : b = z
  · subst b
    intro win
    have h : send F z ⊆ {o} := by
      intro a ha
      have f := send_iff.mp ha
      simp only [F] at f
      split_ifs at f <;> simp only [notMem_empty,mem_insert,mem_singleton] at f <;> simp only [mem_singleton] <;> grind
    have hs := (m.b z).1 _ _ h win
    have maj := not_not.mp (mt active_iff.mpr zm)
    have := (maj _).mp hs
    simp at this
  have yb := zb b bz
  rw [d] at yb
  simp only [mem_insert,mem_singleton] at yb
  rcases yb with e|e|e|e
  · exact (bp e).elim
  · subst b
    refine mt ((m.b q).1 _ H ?_) no
    intro a ha
    have f := send_iff.mp ha
    simp only [F] at f
    split_ifs at f <;> simp only [notMem_empty,mem_insert,mem_singleton] at f <;> grind
  · subst b
    refine mt ((m.b r).1 _ {o,j} ?_) (quiet m x y R nr om aj)
    intro a ha
    have f := send_iff.mp ha
    simp only [F] at f
    simp only [mem_insert,mem_singleton]
    split_ifs at f <;> simp only [notMem_empty,mem_insert,mem_singleton] at f <;> grind
  subst b
  refine mt ((m.b s).1 _ {o,k} ?_) (quiet m x y S ns om ak)
  intro a ha
  have f := send_iff.mp ha
  simp only [F] at f
  simp only [mem_insert,mem_singleton]
  split_ifs at f <;> simp only [notMem_empty,mem_insert,mem_singleton] at f <;> grind

theorem avoidSingle (m : Model A B) (x : (active A).card = 4) (y : (active B).card = 4)
    (P : p ∈ active B) (Q : q ∈ active B) (pq : p ≠ q) :
    ∃ i ∈ edge A p q, ¬ B q {i} := by
  obtain ⟨i,j,ij,e⟩ := card_eq_two.mp (countTwo m x y P Q pq)
  rw [e]
  by_cases w : B q {i}
  · exact ⟨j,by simp,fun v => ij (single (m.b q) w v)⟩
  exact ⟨i,by simp,w⟩

theorem diffPair {U V : Finset I} (hu : U.card = 2) (hv : V.card = 2)
    (d : U ≠ V ∨ i ∉ U) :
    ∃ j ∈ U, ∃ k ∈ V, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp hu
  obtain ⟨c,e,ce,rfl⟩ := card_eq_two.mp hv
  by_contra no
  have q (x y) (m : x = a ∨ x = b) (n : y = c ∨ y = e) :
      i = x ∨ i = y ∨ x = y := by
    by_contra! h
    exact no ⟨x,by simpa only [mem_insert,mem_singleton] using m,y,by simpa only [mem_insert,mem_singleton] using n,h.1,h.2.1,h.2.2⟩
  have h1 := q a c (.inl rfl) (.inl rfl)
  have h2 := q a e (.inl rfl) (.inr rfl)
  have h3 := q b c (.inr rfl) (.inl rfl)
  have h4 := q b e (.inr rfl) (.inr rfl)
  have eq := pair_comm a b
  simp only [mem_insert,mem_singleton] at d
  grind

end
end MmsProj
namespace MmsProj
open Finset
open scoped Classical
noncomputable section
variable {A B : Game} {p q r s t i j k : I}

theorem normal (m : Model A B) (x : (active A).card = 4) (y : (active B).card = 4)
    (P : p ∈ active B) (Q : q ∈ active B) (R : r ∈ active B) (S : s ∈ active B)
    (pq : p ≠ q) (pr : p ≠ r) (ps : p ≠ s) (qr : q ≠ r) (qs : q ≠ s) (rs : r ≠ s)
    (d : active B = {p,q,r,s}) (nr : ¬ Center A B r) (ns : ¬ Center A B s)
    (u : i ∈ edge A p q) (no : ¬ B q {i}) : i ∈ edge A p r ∧ i ∈ edge A p s := by
  by_cases exc : edge A p r ≠ edge A p s ∨ i ∉ edge A p r
  · obtain ⟨j,v,k,w,ij,ik,jk⟩ := diffPair (countTwo m x y P R pr) (countTwo m x y P S ps) exc
    exact (layout m x y P Q R S pq pr ps qr qs rs d nr ns (.inl rfl) u v w ij ik jk no
      (mem_singleton_self _) (fun e => (pq e).elim)).elim
  push Not at exc
  exact ⟨exc.2,exc.1 ▸ exc.2⟩

theorem twoMissing (m : Model A B) (x : (active A).card = 4) (y : (active B).card = 4)
    (P : p ∈ active B) (Q : q ∈ active B) (R : r ∈ active B) (S : s ∈ active B)
    (pq : p ≠ q) (pr : p ≠ r) (ps : p ≠ s) (qr : q ≠ r) (qs : q ≠ s) (rs : r ≠ s)
    (d : active B = {p,q,r,s}) (nr : ¬ Center A B r) (ns : ¬ Center A B s) : False := by
  obtain ⟨a,ha,na⟩ := avoidSingle m x y P Q pq
  obtain ⟨b,hb,nb⟩ := avoidSingle m x y Q P pq.symm
  have d' : active B = {q,p,r,s} := by rw [d,insert_comm p q]
  have U := (normal m x y P Q R S pq pr ps qr qs rs d nr ns ha na).1
  have V := (normal m x y Q P R S pq.symm qr qs pr ps rs d' nr ns hb nb).2
  have dis {a : I} (u : a ∈ edge A p r) (v : a ∈ edge A q s) : False :=
    disjoint_left.mp (edge_dis m pq ps qr.symm rs) u v
  have apart {a b} (u : a ∈ edge A p r) (v : b ∈ edge A q s) : a ≠ b := by
    rintro rfl
    exact dis u v
  have ab := apart U V
  have win : B q {b} := by
    by_contra h
    rw [edge_symm A q p] at hb
    exact dis (normal m x y P Q R S pq pr ps qr qs rs d nr ns hb h).1 V
  have other {T : Finset I} (h : 2 ≤ T.card) (a : I) : ∃ b ∈ T, a ≠ b := by
    obtain ⟨b,hb,c,hc,bc⟩ := one_lt_card.mp h
    by_cases e : a = b
    · exact ⟨c,hc,e.symm ▸ bc⟩
    exact ⟨b,hb,e⟩
  obtain ⟨c,hc,ac⟩ := other (m.ba p P r R pr) a
  obtain ⟨k,hk,bk⟩ := other (m.ba q Q s S qs) b
  have lose : ¬ B q {a,k} := by
    intro h
    refine meet (m.b q) win h (disjoint_left.mpr ?_)
    intro z hz vz
    rw [mem_singleton.mp hz] at vz
    simp [ab.symm,bk] at vz
  exact layout m x y P Q R S pq pr ps qr qs rs d nr ns (.inr rfl) ha hc hk ac
    (apart U hk) (apart hc hk) lose (by simp) (by simp)
end
end MmsProj
namespace MmsProj
open Finset
open scoped Classical
noncomputable section
variable {A B : Game} {s : I}

theorem allCenters (m : Model A B) (x : (active A).card = 4) (y : (active B).card = 4)
    (S : s ∈ active B) : Center A B s := by
  by_contra ns
  have rest (r : I) (R : r ∈ active B) (rs : r ≠ s) : Center A B r := by
    by_contra nr
    obtain ⟨p,q,P,Q,rp,rq,sp,sq,pq,e⟩ := fourNames y R S rs
    refine twoMissing m x y P Q R S pq rp.symm sp.symm rq.symm sq.symm rs ?_ nr ns
    rw [e]
    ext i
    simp only [mem_insert,mem_singleton]
    tauto
  obtain ⟨r,R,rs⟩ := exists_mem_ne (show 1 < (active B).card by omega) s
  obtain ⟨p,q,P,Q,rp,rq,sp,sq,pq,e⟩ := fourNames y R S rs
  apply ns
  refine fourth m x y ?_ pq rp.symm rq.symm (rest p P sp.symm) (rest q Q sq.symm) (rest r R rs)
  rw [e]
  ext i
  simp only [mem_insert,mem_singleton]
  tauto

theorem fourFans (m : Model A B) (x : (active A).card = 4) (y : (active B).card = 4) :
    ∃ f : I ≃ I, (∀ i, i ∈ active A ↔ f i ∈ active B) ∧
      ∀ i ∈ active A, Fan (B (f i)) (active A) i := by
  obtain ⟨a,ha,_,_⟩ := omitOne x
  obtain ⟨b,_,_,others⟩ := omitOne y
  -- Map each active column to its center and the remaining column to a.
  have pick (j : I) : ∃ i : I, (i ∈ active A ↔ j ∈ active B) ∧
      (j ∈ active B → Fan (B j) (active A) i) := by
    by_cases h : j ∈ active B
    · obtain ⟨i,hi,w⟩ := allCenters m x y h
      exact ⟨i,⟨fun _ => h,fun _ => hi⟩,fun _ => w⟩
    exact ⟨a,⟨fun u => (ha u).elim,fun u => (h u).elim⟩,fun u => (h u).elim⟩
  choose g act fan using pick
  have inj : Function.Injective g := by
    intro p q e
    have same : p ∈ active B ↔ q ∈ active B := by rw [← act p,← act q,e]
    by_cases P : p ∈ active B
    · have Q := same.mp P
      by_contra pq
      obtain ⟨r,_,R,_,pr,_,qr,_,_,_⟩ := fourNames y P Q pq
      have fq : Fan (B q) (active A) (g p) := by rw [e]; exact fan q Q
      exact noThree m x y pq pr qr ((act p).mpr P) (fan p P) fq (allCenters m x y R)
    have pb : p = b := by
      by_contra ne
      exact P (others p ne)
    have qb : q = b := by
      by_contra ne
      exact P (same.mpr (others q ne))
    exact pb.trans qb.symm
  let e := Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj)
  have inv (i : I) : g (e.symm i) = i := e.apply_symm_apply i
  have align (i : I) : i ∈ active A ↔ e.symm i ∈ active B := by
    have h := act (e.symm i)
    rwa [inv i] at h
  refine ⟨e.symm,align,?_⟩
  intro i hi
  have h := fan (e.symm i) ((align i).mp hi)
  rwa [inv i] at h

end
end MmsProj
namespace MmsProj
open Finset
open scoped Classical
noncomputable section
namespace Small

variable {A B : Game} {R : Rule} {i j : I} {S : Finset I}

theorem fourCard {r s t u : I} (rs : r ≠ s) (rt : r ≠ t) (ru : r ≠ u)
    (st : s ≠ t) (su : s ≠ u) (tu : t ≠ u) :
    ({r,s,t,u} : Finset I).card = 4 :=
  card_eq_four.mpr ⟨r,s,t,u,rs,rt,ru,st,su,tu,rfl⟩

theorem omitOne (h : S.card = 4) : ∃ a : I, a ∉ S ∧ ∀ i, i ≠ a → i ∈ S := by
  have hc : (univ \ S).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ S),h]
    simp [I]
  obtain ⟨a,ha⟩ := card_eq_one.mp hc
  have hm : a ∈ univ \ S := by rw [ha]; exact mem_singleton_self _
  refine ⟨a,(mem_sdiff.mp hm).2,?_⟩
  intro i hi
  by_contra hn
  have he : i ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _,hn⟩
  rw [ha] at he
  exact hi (mem_singleton.mp he)

-- An upper bound on the incoming set at one column of a four-row assignment.
def routes (r s t u : I) (X Y Z W : Finset I) (j : I) (T : Finset I) :=
  (j ∈ X → r ∈ T) ∧ (j ∈ Y → s ∈ T) ∧ (j ∈ Z → t ∈ T) ∧ (j ∈ W → u ∈ T)

theorem four (m : Model A B) {r s t u p q v w : I}
    {X Y Z W P Q V L : Finset I}
    (ca : ({r,s,t,u} : Finset I).card = 4) (cb : ({p,q,v,w} : Finset I).card = 4)
    (ar : A r X) (as' : A s Y) (at' : A t Z) (au : A u W)
    (bp : ¬ B p P) (bq : ¬ B q Q) (bv : ¬ B v V) (bw : ¬ B w L)
    (hp : routes r s t u X Y Z W p P) (hq : routes r s t u X Y Z W q Q)
    (hv : routes r s t u X Y Z W v V) (hw : routes r s t u X Y Z W w L) : False := by
  obtain ⟨a,_,ha⟩ := omitOne ca
  obtain ⟨b,_,hb⟩ := omitOne cb
  let F : I → Finset I := fun i =>
    if i = r then X else if i = s then Y else if i = t then Z else if i = u then W else ∅
  have lose {j : I} {T : Finset I} (n : ¬ B j T) (h : routes r s t u X Y Z W j T) :
      ¬ B j (send F j) := by
    intro win
    apply n
    refine (m.b j).1 _ _ ?_ win
    intro i hi
    have e := send_iff.mp hi
    dsimp only [F] at e
    split_ifs at e with er es et eu
    · rw [er]; exact h.1 e
    · rw [es]; exact h.2.1 e
    · rw [et]; exact h.2.2.1 e
    · rw [eu]; exact h.2.2.2 e
    · exact (notMem_empty _ e).elim
  apply m.block a b F
  · intro i hi
    dsimp only [F]
    split_ifs with er es et eu
    · rw [er]; exact ar
    · rw [es]; exact as'
    · rw [et]; exact at'
    · rw [eu]; exact au
    · have h := ha i hi
      simp [er,es,et,eu] at h
  · intro j hj
    have h := hb j hj
    simp only [mem_insert,mem_singleton] at h
    rcases h with e | e | e | e
    · rw [e]; exact lose bp hp
    · rw [e]; exact lose bq hq
    · rw [e]; exact lose bv hv
    · rw [e]; exact lose bw hw

theorem triple (h : Maj R) {p q r : I} (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    R {p,q,r} := by
  have hc : ({p,q,r} : Finset I).card = 3 := card_eq_three.mpr ⟨p,q,r,pq,pr,qr,rfl⟩
  exact (h _).mpr hc.ge

theorem losePair (h : Maj R) (p q : I) : ¬ R {p,q} := by
  intro w
  have hw := (h _).mp w
  have hc := card_insert_le p ({q} : Finset I)
  rw [card_singleton] at hc
  omega

theorem different (hi : i ∈ active A) (hj : Maj (A j)) : i ≠ j := by
  rintro rfl
  exact active_iff.mp hi hj

theorem majorSet {n : ℕ} (h : (active A).card + n ≤ 5) :
    ∃ T : Finset I, T.card = n ∧ ∀ i ∈ T, Maj (A i) := by
  have enough : n ≤ (univ \ active A).card := by
    rw [card_sdiff_of_subset (subset_univ _)]
    have sz : (univ : Finset I).card = 5 := by simp [I]
    omega
  obtain ⟨T,ht,ct⟩ := exists_subset_card_eq enough
  refine ⟨T,ct,fun i hi => ?_⟩
  exact not_not.mp (fun n => (mem_sdiff.mp (ht hi)).2 (active_iff.mpr n))

theorem major4 (h : (active A).card ≤ 1) :
    ∃ r s t u, r ≠ s ∧ r ≠ t ∧ r ≠ u ∧ s ≠ t ∧ s ≠ u ∧ t ≠ u ∧
      Maj (A r) ∧ Maj (A s) ∧ Maj (A t) ∧ Maj (A u) := by
  obtain ⟨T,ht,hm⟩ := majorSet (A := A) (n := 4) (by omega)
  obtain ⟨r,s,t,u,rs,rt,ru,st,su,tu,rfl⟩ := card_eq_four.mp ht
  exact ⟨r,s,t,u,rs,rt,ru,st,su,tu,hm r (by simp),hm s (by simp),hm t (by simp),hm u (by simp)⟩

theorem major3 (h : (active A).card = 2) :
    ∃ r s t, r ≠ s ∧ r ≠ t ∧ s ≠ t ∧ Maj (A r) ∧ Maj (A s) ∧ Maj (A t) := by
  obtain ⟨T,ht,hm⟩ := majorSet (A := A) (n := 3) (by omega)
  obtain ⟨r,s,t,rs,rt,st,rfl⟩ := card_eq_three.mp ht
  exact ⟨r,s,t,rs,rt,st,hm r (by simp),hm s (by simp),hm t (by simp)⟩

theorem major2 (h : (active A).card = 3) :
    ∃ r s, r ≠ s ∧ Maj (A r) ∧ Maj (A s) := by
  obtain ⟨T,ht,hm⟩ := majorSet (A := A) (n := 2) (by omega)
  obtain ⟨r,s,rs,rfl⟩ := card_eq_two.mp ht
  exact ⟨r,s,rs,hm r (by simp),hm s (by simp)⟩

theorem others (h : S.card = 3) (hi : i ∈ S) :
    ∃ j k, j ≠ k ∧ j ∈ S ∧ k ∈ S ∧ j ≠ i ∧ k ≠ i := by
  have hc : (S.erase i).card = 2 := by rw [card_erase_of_mem hi,h]
  obtain ⟨j,hj,k,hk,jk⟩ := one_lt_card.mp (show 1 < (S.erase i).card by omega)
  exact ⟨j,k,jk,(mem_erase.mp hj).2,(mem_erase.mp hk).2,(mem_erase.mp hj).1,(mem_erase.mp hk).1⟩

theorem avoid (h : 2 ≤ S.card) (i : I) : ∃ j ∈ S, j ≠ i := by
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp h
  by_cases e : a = i
  · subst i; exact ⟨b,hb,ab.symm⟩
  exact ⟨a,ha,e⟩

theorem avoidSingle (m : Model A B) {p q : I} (h : 2 ≤ (edge A p q).card) :
    ∃ r ∈ edge A p q, ¬ B q {r} := by
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp h
  by_cases w : B q {a}
  · exact ⟨b,hb,fun v => ab (single (m.b q) w v)⟩
  exact ⟨a,ha,w⟩

theorem fewOther (m : Model A B) (x : (active A).card ≤ 1) : (active B).card ≤ 1 := by
  by_contra! h
  obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp h
  have le := (m.ba p hp q hq pq).trans (card_le_card edgeSub)
  omega

theorem tiny (m : Model A B) (x : (active A).card ≤ 1) (y : (active B).card ≤ 1) :
    False := by
  obtain ⟨r,s,t,u,rs,rt,ru,st,su,tu,hr,hs,ht,hu⟩ := major4 x
  obtain ⟨p,q,v,w,pq,pv,pw,qv,qw,vw,hp,hq,hv,hw⟩ := major4 y
  have ca := fourCard rs rt ru st su tu
  have cb := fourCard pq pv pw qv qw vw
  obtain ⟨k,hk,_⟩ := omitOne cb
  have kn : k ≠ p ∧ k ≠ q ∧ k ≠ v ∧ k ≠ w := by
    simpa only [mem_insert,mem_singleton,not_or] using hk
  obtain ⟨kp,kq,kv,kw⟩ := kn
  refine four m ca cb
    (triple hr pq kp.symm kq.symm) (triple hs qv kq.symm kv.symm)
    (triple ht vw kv.symm kw.symm) (triple hu pw.symm kw.symm kp.symm)
    (losePair hp r u) (losePair hq r s) (losePair hv s t) (losePair hw t u) ?_ ?_ ?_ ?_
  · simp [routes,pq,pv,pw,kp.symm]
  · simp [routes,pq.symm,qv,qw,kq.symm]
  · simp [routes,pv.symm,qv.symm,vw,kv.symm]
  · simp [routes,pw.symm,qw.symm,vw.symm,kw.symm]

theorem twoTwo (m : Model A B) (x : (active A).card = 2) (y : (active B).card = 2) :
    False := by
  obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp (show 1 < (active B).card by omega)
  obtain ⟨r,hr,wr⟩ := avoidSingle m (m.ba p hp q hq pq)
  have ra := edgeSub hr
  obtain ⟨s,t,u,st,su,tu,hs,ht,hu⟩ := major3 x
  obtain ⟨v,w,z,vw,vz,wz,hv,hw,hz⟩ := major3 y
  have ca := fourCard (different ra hs) (different ra ht) (different ra hu) st su tu
  have qv := different hq hv
  have qw := different hq hw
  have qz := different hq hz
  have pv := different hp hv
  have pw := different hp hw
  have pz := different hp hz
  refine four m ca (fourCard qv qw qz vw vz wz)
    (edge_iff.mp hr) (triple hs pv pw vw) (triple ht pw pz wz) (triple hu pz pv vz.symm)
    wr (losePair hv s u) (losePair hw s t) (losePair hz t u) ?_ ?_ ?_ ?_
  · simp [routes,pq.symm,qv,qw,qz]
  · simp [routes,pv.symm,qv.symm,vw,vz]
  · simp [routes,pw.symm,qw.symm,vw.symm,wz]
  · simp [routes,pz.symm,qz.symm,vz.symm,wz.symm]

-- With two active columns, both must take the pair of active rows other than s.
theorem missTwo (m : Model A B) (x : (active A).card = 3) (y : (active B).card = 2)
    {q s t u : I} (hq : q ∈ active B) (hs : s ∈ active A) (ht : Maj (A t)) (hu : Maj (A u)) :
    ¬ B q {s,t,u} := by
  obtain ⟨i,j,ij,hi,hj,is',js⟩ := others x hs
  have he : edge B i j = active B := eq_of_subset_of_card_le edgeSub (by
    rw [y]; exact m.ab i hi j hj ij)
  have w : B q {i,j} := edge_iff.mp (show q ∈ edge B i j by rw [he]; exact hq)
  have it' := different hi ht
  have iu := different hi hu
  have jt := different hj ht
  have ju := different hj hu
  intro z
  exact meet (m.b q) w z (by
    simp [is'.symm,js.symm,it'.symm,iu.symm,jt.symm,ju.symm])

theorem threeTwoAux (m : Model A B) (x : (active A).card = 3) (y : (active B).card = 2)
    {p q r s : I} (hp : p ∈ active B) (hq : q ∈ active B) (pq : p ≠ q)
    (hr : r ∈ active A) (hs : s ∈ active A) (rs : r ≠ s) (wr : ¬ A r {q}) (ws : A s {p,q}) :
    False := by
  obtain ⟨t,u,tu,ht,hu⟩ := major2 x
  obtain ⟨v,w,z,vw,vz,wz,hv,hw,hz⟩ := major3 y
  have ca := fourCard rs (different hr ht) (different hr hu) (different hs ht) (different hs hu) tu
  have qv := different hq hv
  have qw := different hq hw
  have qz := different hq hz
  have pv := different hp hv
  have pw := different hp hw
  have pz := different hp hz
  refine four m ca (fourCard qv qw qz vw vz wz)
    (comp (m.a r) wr) ws (triple ht pq pv qv) (triple hu pq pw qw)
    (missTwo m x y hq hs ht hu) (losePair hv r t) (losePair hw r u) (losePair hz r t)
    ?_ ?_ ?_ ?_
  · simp [routes]
  · simp [routes,pv.symm,qv.symm,vw]
  · simp [routes,pw.symm,qw.symm,vw.symm]
  · simp [routes,pz.symm,qz.symm,wz.symm]

theorem threeTwo (m : Model A B) (x : (active A).card = 3) (y : (active B).card = 2) :
    False := by
  obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp (show 1 < (active B).card by omega)
  obtain ⟨r,hr,s,hs,rs⟩ := one_lt_card.mp (m.ba p hp q hq pq)
  by_cases w : A r {q}
  · have n : ¬ A r {p} := fun z => pq (single (m.a r) z w)
    apply threeTwoAux m x y hq hp pq.symm (edgeSub hr) (edgeSub hs) rs n
    rw [pair_comm q p]
    exact edge_iff.mp hs
  exact threeTwoAux m x y hp hq pq (edgeSub hr) (edgeSub hs) rs w (edge_iff.mp hs)

-- With three active positions on both sides every active column accepts a
-- singleton from the active rows. Otherwise use two distinct representatives.
theorem accepts (m : Model A B) (x : (active A).card = 3) (y : (active B).card = 3)
    {q : I} (hq : q ∈ active B) : ∃ i ∈ active A, B q {i} := by
  by_contra no
  obtain ⟨p,z,pz,hp,hz,pq,zq⟩ := others y hq
  obtain ⟨r,hr,wr⟩ := avoidSingle m (m.ba p hp z hz pz)
  obtain ⟨s,hs,sr⟩ := avoid (m.ba p hp q hq pq) r
  have ra := edgeSub hr
  have sa := edgeSub hs
  have ws : ¬ B q {s} := fun w => no ⟨s,sa,w⟩
  obtain ⟨t,u,tu,ht,hu⟩ := major2 x
  obtain ⟨v,w,vw,hv,hw⟩ := major2 y
  have ca := fourCard sr.symm (different ra ht) (different ra hu) (different sa ht) (different sa hu) tu
  have qv := different hq hv
  have qw := different hq hw
  have zv := different hz hv
  have zw := different hz hw
  have pv := different hp hv
  have pw := different hp hw
  refine four m ca (fourCard zq zv zw qv qw vw)
    (edge_iff.mp hr) (edge_iff.mp hs) (triple ht pv pw vw) (triple hu pv pw vw)
    wr ws (losePair hv t u) (losePair hw t u) ?_ ?_ ?_ ?_
  · simp [routes,pz.symm,zq,zv,zw]
  · simp [routes,pq.symm,zq.symm,qv,qw]
  · simp [routes,pv.symm,qv.symm,zv.symm]
  · simp [routes,pw.symm,qw.symm,zw.symm]

theorem uniqueColumn (m : Model A B) (x : (active A).card = 3) (y : (active B).card = 3)
    {i p q : I} (hi : i ∈ active A) (hp : p ∈ active B) (hq : q ∈ active B)
    (wp : B p {i}) (wq : B q {i}) : p = q := by
  by_contra pq
  obtain ⟨r,s,rs,hr,hs,ri,si⟩ := others x hi
  have sub : edge B r s ⊆ ((active B).erase p).erase q := by
    intro j hj
    have lose : ¬ B j {i} := fun h =>
      meet (m.b j) (edge_iff.mp hj) h (by simp [ri.symm,si.symm])
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,edgeSub hj⟩⟩
    · intro e; subst j; exact lose wq
    · intro e; subst j; exact lose wp
  have le := (m.ab r hr s hs rs).trans (card_le_card sub)
  have qmem : q ∈ (active B).erase p := mem_erase.mpr ⟨Ne.symm pq,hq⟩
  rw [card_erase_of_mem qmem,card_erase_of_mem hp,y] at le
  omega

theorem threeThree (m : Model A B) (x : (active A).card = 3) (y : (active B).card = 3) :
    full B := by
  obtain ⟨p,q,r,pq,pr,qr,e⟩ := card_eq_three.mp y
  have hp : p ∈ active B := by rw [e]; simp
  have hq : q ∈ active B := by rw [e]; simp
  have hr : r ∈ active B := by rw [e]; simp
  obtain ⟨i,hi,wi⟩ := accepts m x y hp
  obtain ⟨j,hj,wj⟩ := accepts m x y hq
  obtain ⟨k,_,wk⟩ := accepts m x y hr
  have ij : i ≠ j := by
    intro he
    apply pq
    exact uniqueColumn m x y hi hp hq wi (by rw [he]; exact wj)
  have ik : i ≠ k := by
    intro he
    apply pr
    exact uniqueColumn m x y hi hp hr wi (by rw [he]; exact wk)
  have jk : j ≠ k := by
    intro he
    apply qr
    exact uniqueColumn m x y hj hq hr wj (by rw [he]; exact wk)
  have sub : ({i,j,k} : Finset I) ⊆ univ.filter (fun v => ∃ z, B z {v}) := by
    intro v hv
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨p,wi⟩
    · exact ⟨q,wj⟩
    · exact ⟨r,wk⟩
  have hc : ({i,j,k} : Finset I).card = 3 := card_eq_three.mpr ⟨i,j,k,ij,ik,jk,rfl⟩
  exact hc.ge.trans (card_le_card sub)

end Small

theorem small {A B : Game} (m : Model A B) (x : (active A).card ≤ 3)
    (y : (active B).card ≤ 3) : full B := by
  by_cases a : (active A).card ≤ 1
  · exact (Small.tiny m a (Small.fewOther m a)).elim
  by_cases b : (active B).card ≤ 1
  · exact (Small.tiny m (Small.fewOther m.swap b) b).elim
  have ax : (active A).card = 2 ∨ (active A).card = 3 := by omega
  have by' : (active B).card = 2 ∨ (active B).card = 3 := by omega
  rcases ax with ha | ha <;> rcases by' with hb | hb
  · exact (Small.twoTwo m ha hb).elim
  · exact (Small.threeTwo m.swap hb ha).elim
  · exact (Small.threeTwo m ha hb).elim
  · exact Small.threeThree m ha hb

end
end MmsProj
namespace MmsProj
open Finset
open scoped Classical
noncomputable section

namespace StarCase
variable {A B : Game} {R : Rule} {S : Finset I} {i d k : I}

theorem majority (h : i ∉ active A) : Maj (A i) :=
  not_not.mp (mt active_iff.mpr h)

theorem missPair (h : mms_self_dual univ R) (w : R {d,k})
    (u : d ∉ S) (v : k ∉ S) : ¬ R S := by
  intro t
  apply meet h w t
  refine disjoint_left.mpr ?_
  intro a ha hs
  rcases mem_insert.mp ha with e | e
  · exact u (e ▸ hs)
  · exact v ((mem_singleton.mp e) ▸ hs)

theorem missThree (h : mms_self_dual univ R) (w : Maj R)
    (id : i ≠ d) (ik : i ≠ k) (dk : d ≠ k)
    (u : i ∉ S) (v : d ∉ S) (z : k ∉ S) : ¬ R S := by
  have c : ({i,d,k} : Finset I).card = 3 := by
    rw [card_insert_of_notMem (show i ∉ ({d,k} : Finset I) by simp [id,ik]),card_pair dk]
  intro t
  apply meet h ((w {i,d,k}).mpr c.ge) t
  refine disjoint_left.mpr ?_
  intro a ha hs
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with e | e | e
  · exact u (e ▸ hs)
  · exact v (e ▸ hs)
  · exact z (e ▸ hs)

-- Omit k. A distinguished row d sends only to active columns. Every
-- other active row avoids its own column. Of the columns f d and f k
-- at least one misses both d and k, leaving at most one failure.
theorem special (m : Model A B) (nb : 4 ≤ (active B).card)
    (f : I ≃ I) (mf : ∀ i, i ∈ active A ↔ f i ∈ active B)
    (fan : ∀ i ∈ active A, Fan (B (f i)) (active A) i)
    (hd : d ∈ active A) (hk : k ∈ active A) (dk : d ≠ k)
    (other : ∀ i ∈ active A, i ≠ d → i ≠ k → ¬ A i {f i})
    (win : A d S) (sub : S ⊆ active B) (avoid : f d ∉ S ∨ f k ∉ S) : False := by
  let F (i : I) := if i = k then (∅ : Finset I) else if i = d then S
    else if i ∈ active A then univ \ {f i} else active B
  have fk : F k = ∅ := by simp [F]
  have fd : F d = S := by simp [F,dk]
  have off (j : I) : k ∉ send F j := by
    intro t
    have q := send_iff.mp t
    rw [fk] at q
    exact notMem_empty _ q
  have w (i : I) (ik : i ≠ k) : A i (F i) := by
    by_cases id : i = d
    · subst i
      rw [fd]
      exact win
    by_cases hi : i ∈ active A
    · simp only [F,if_neg ik,if_neg id,if_pos hi]
      exact comp (m.a i) (other i hi id ik)
    · simp only [F,if_neg ik,if_neg id,if_neg hi]
      exact (majority hi _).mpr (by omega)
  have rest (i : I) (id : i ≠ d) (ik : i ≠ k) : ¬ B (f i) (send F (f i)) := by
    by_cases hi : i ∈ active A
    · refine missPair (m.b _) (fan i hi k hk ik) ?_ (off _)
      intro t
      have q := send_iff.mp t
      simp only [F,if_neg ik,if_neg id,if_pos hi] at q
      exact (mem_sdiff.mp q).2 (mem_singleton_self _)
    · have h : f i ∉ active B := mt (mf i).mpr hi
      refine missThree (m.b _) (majority h) id ik dk ?_ ?_ (off _)
      · intro t
        have q := send_iff.mp t
        simp only [F,if_neg ik,if_neg id,if_neg hi] at q
        exact h q
      · intro t
        have q := send_iff.mp t
        rw [fd] at q
        exact h (sub q)
  rcases avoid with ha | ha
  · refine m.block k (f k) F w ?_
    intro j hj
    obtain ⟨i,rfl⟩ := f.surjective j
    by_cases id : i = d
    · subst i
      refine missPair (m.b _) (fan d hd k hk dk) ?_ (off _)
      intro t
      exact ha (by simpa only [fd] using send_iff.mp t)
    exact rest i id (fun e => hj (congrArg f e))
  · refine m.block k (f d) F w ?_
    intro j hj
    obtain ⟨i,rfl⟩ := f.surjective j
    by_cases ik : i = k
    · subst i
      refine missPair (m.b _) (fan k hk d hd dk.symm) (off _) ?_
      intro t
      exact ha (by simpa only [fd] using send_iff.mp t)
    exact rest i (fun e => hj (congrArg f e)) ik

-- If fewer than three positions receive singletons, no active row can
-- accept its matched singleton. Otherwise omit the only other such row.
theorem unaligned (m : Model A B) (na : 4 ≤ (active A).card) (nb : 4 ≤ (active B).card)
    (f : I ≃ I) (mf : ∀ i, i ∈ active A ↔ f i ∈ active B)
    (fan : ∀ i ∈ active A, Fan (B (f i)) (active A) i)
    (low : ¬ full A) : ∀ i ∈ active A, ¬ A i {f i} := by
  let T := (active A).filter fun i => A i {f i}
  have inc : T.image f ⊆ univ.filter (fun j => ∃ i, A i {j}) := by
    intro j hj
    obtain ⟨i,h,rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨mem_univ _,i,(mem_filter.mp h).2⟩
  have small := card_le_card inc
  rw [card_image_of_injective _ f.injective] at small
  unfold full at low
  intro d hd win
  have td : d ∈ T := mem_filter.mpr ⟨hd,win⟩
  have one : (T.erase d).card ≤ 1 := by rw [card_erase_of_mem td]; omega
  obtain ⟨k,hk,dk,sole⟩ : ∃ k ∈ active A, d ≠ k ∧ ∀ i ∈ T.erase d, i = k := by
    by_cases h : (T.erase d).Nonempty
    · obtain ⟨k,tk⟩ := h
      obtain ⟨kd,u⟩ := mem_erase.mp tk
      exact ⟨k,(mem_filter.mp u).1,kd.symm,fun i hi => card_le_one.mp one i hi k tk⟩
    · obtain ⟨k,hk,kd⟩ := exists_mem_ne (show 1 < (active A).card by omega) d
      exact ⟨k,hk,kd.symm,fun i hi => (h ⟨i,hi⟩).elim⟩
  refine special m nb f mf fan hd hk dk ?_ win
    (singleton_subset_iff.mpr ((mf d).mp hd)) (Or.inr ?_)
  · exact fun i hi id ik t => ik (sole i (mem_erase.mpr ⟨id,mem_filter.mpr ⟨hi,t⟩⟩))
  · exact fun t => dk (f.injective (mem_singleton.mp t).symm)

-- Each active row rejects the other active columns. Thus each active
-- column pair can be accepted only by its two preimages, and needs both.
theorem reversePair (m : Model A B) (na : 4 ≤ (active A).card) (nb : 4 ≤ (active B).card)
    (f : I ≃ I) (mf : ∀ i, i ∈ active A ↔ f i ∈ active B)
    (fan : ∀ i ∈ active A, Fan (B (f i)) (active A) i)
    (ua : ∀ i ∈ active A, ¬ A i {f i})
    (hi : i ∈ active A) (hk : k ∈ active A) (ik : i ≠ k) : A i {f i,f k} := by
  have lose (d : I) (hd : d ∈ active A) : ¬ A d ((active B).erase (f d)) := by
    obtain ⟨l,hl,ld⟩ := exists_mem_ne (show 1 < (active A).card by omega) d
    exact fun t => special m nb f mf fan hd hl ld.symm (fun a ha _ _ => ua a ha)
      t (erase_subset _ _) (Or.inl (notMem_erase _ _))
  have u := (mf i).mp hi
  have v := (mf k).mp hk
  have many := m.ba (f i) u (f k) v (f.injective.ne ik)
  by_contra bad
  have sub : edge A (f i) (f k) ⊆ {k} := by
    intro d hd
    apply mem_singleton.mpr
    by_contra dk
    have di : d ≠ i := by
      intro e
      subst d
      exact bad (edge_iff.mp hd)
    apply lose d (edgeSub hd)
    refine (m.a d).1 _ _ ?_ (edge_iff.mp hd)
    exact insert_subset_iff.mpr ⟨mem_erase.mpr ⟨f.injective.ne di.symm,u⟩,
      singleton_subset_iff.mpr (mem_erase.mpr ⟨f.injective.ne (Ne.symm dk),v⟩)⟩
  have small := card_le_card sub
  rw [card_singleton] at small
  omega

-- Omit d and send majority rows only to active columns other than f d.
-- All other active columns miss their centers and d. If f d also loses,
-- the sole possible majority column can be omitted.
theorem column (m : Model A B) (na : 4 ≤ (active A).card) (nb : 4 ≤ (active B).card)
    (f : I ≃ I) (mf : ∀ i, i ∈ active A ↔ f i ∈ active B)
    (fan : ∀ i ∈ active A, Fan (B (f i)) (active A) i)
    (ua : ∀ i ∈ active A, ¬ A i {f i}) (d : I) : B (f d) ((active A).erase d) := by
  by_cases hd : d ∈ active A
  · have small : (univ \ active B).card ≤ 1 := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      omega
    obtain ⟨b,hb⟩ := card_le_one_iff_subset_singleton.mp small
    let F (i : I) := if i = d then (∅ : Finset I) else
      if i ∈ active A then univ \ {f i} else (active B).erase (f d)
    have fd : F d = ∅ := by simp [F]
    have w (i : I) (id : i ≠ d) : A i (F i) := by
      by_cases hi : i ∈ active A
      · simp only [F,if_neg id,if_pos hi]
        exact comp (m.a i) (ua i hi)
      · simp only [F,if_neg id,if_neg hi]
        apply (majority hi _).mpr
        rw [card_erase_of_mem ((mf d).mp hd)]
        omega
    by_contra bad
    refine m.block d b F w ?_
    intro j jb
    have hj : j ∈ active B := by
      by_contra t
      exact jb (mem_singleton.mp (hb (mem_sdiff.mpr ⟨mem_univ _,t⟩)))
    obtain ⟨i,rfl⟩ := f.surjective j
    have hi := (mf i).mpr hj
    by_cases id : i = d
    · subst i
      intro t
      apply bad
      refine (m.b (f d)).1 _ _ ?_ t
      intro x hx
      have q := send_iff.mp hx
      by_cases xd : x = d
      · subst x
        rw [fd] at q
        exact (notMem_empty _ q).elim
      by_cases h : x ∈ active A
      · exact mem_erase.mpr ⟨xd,h⟩
      · simp only [F,if_neg xd,if_neg h] at q
        exact ((mem_erase.mp q).1 rfl).elim
    · refine missPair (m.b _) (fan i hi d hd id) ?_ ?_
      · intro t
        have q := send_iff.mp t
        simp only [F,if_neg id,if_pos hi] at q
        exact (mem_sdiff.mp q).2 (mem_singleton_self _)
      · intro t
        have q := send_iff.mp t
        rw [fd] at q
        exact notMem_empty _ q
  · apply (majority (mt (mf d).mpr hd) _).mpr
    rw [erase_eq_of_notMem hd]
    omega

end StarCase

theorem stars {A B : Game} (m : Model A B) (n : 4 ≤ (active A).card)
    (eq : (active A).card = (active B).card) (f : I ≃ I)
    (matchf : ∀ i, i ∈ active A ↔ f i ∈ active B)
    (star : ∀ i ∈ active A, Fan (B (f i)) (active A) i)
    (_back : ∀ i ∈ active B, ∃ j ∈ active A, Fan (A j) (active B) i) : full A := by
  by_contra low
  have nb : 4 ≤ (active B).card := eq ▸ n
  have ua := StarCase.unaligned m n nb f matchf star low
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (active A).card by omega)
  let F (i : I) : Finset I := if i ∈ active A then {f i,f k} else active B
  refine m.block k (f k) F ?_ ?_
  · intro i ik
    by_cases hi : i ∈ active A
    · simp only [F,if_pos hi]
      exact StarCase.reversePair m n nb f matchf star ua hi hk ik
    · simp only [F,if_neg hi]
      exact (StarCase.majority hi _).mpr (by omega)
  · intro j jk
    obtain ⟨i,rfl⟩ := f.surjective j
    intro t
    apply meet (m.b (f i)) (StarCase.column m n nb f matchf star ua i) t
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨xi,ha⟩ := mem_erase.mp hx
    have q := send_iff.mp hy
    simp only [F,if_pos ha,mem_insert,mem_singleton] at q
    exact xi (f.injective (q.resolve_right jk).symm)

end
end MmsProj
namespace MmsProj
open Finset
open scoped Classical
noncomputable section

theorem large {A B : Game} (m : Model A B) (x : 4 ≤ (active A).card) :
    (active A).card = (active B).card ∧
      ∃ f : I ≃ I, (∀ i, i ∈ active A ↔ f i ∈ active B) ∧
        ∀ i ∈ active A, Fan (B (f i)) (active A) i := by
  have y := fourCount m x
  have u : (active A).card ≤ 5 := by simpa [I] using card_le_univ (active A)
  have v : (active B).card ≤ 5 := by simpa [I] using card_le_univ (active B)
  by_cases p : (active A).card = 5
  · obtain ⟨q,f,w⟩ := fiveFans m p
    have h1 : active A = univ := eq_of_subset_of_card_le (subset_univ _) (by simp [p,I])
    have h2 : active B = univ := eq_of_subset_of_card_le (subset_univ _) (by simp [q,I])
    exact ⟨p.trans q.symm,f,by simp [h1,h2],fun i _ => w i⟩
  have q : (active B).card ≠ 5 := fun h => p (fiveFans m.swap h).1
  exact ⟨by omega,fourFans m (by omega) (by omega)⟩

theorem finish {A B : Game} (m : Model A B) : full B := by
  by_cases x : 4 ≤ (active A).card
  · have y := fourCount m x
    obtain ⟨eq,f,hf,u⟩ := large m.swap y
    obtain ⟨_,g,hg,v⟩ := large m x
    exact stars m.swap y eq f hf u fun i hi => ⟨g i,(hg i).mp hi,v i hi⟩
  have y : ¬ 4 ≤ (active B).card := mt (fourCount m.swap) x
  exact small m (by omega) (by omega)
end
end MmsProj
open Finset MmsProj

theorem mms_projected_three_singletons
    (A B : Fin 5 → Finset (Fin 5) → Prop)
    (ha : ∀ i, mms_self_dual Finset.univ (A i))
    (hb : ∀ j, mms_self_dual Finset.univ (B j))
    (pair : ∀ R S : Fin 5 → Finset (Fin 5) → Prop, (R = A ∧ S = B) ∨ (R = B ∧ S = A) →
      ∀ i j : Fin 5, i ≠ j →
        (∃ x y, x ≠ y ∧ S x {i,j} ∧ S y {i,j}) ∨
        (∃ k, (k = i ∨ k = j) ∧ ∀ T, R k T ↔ 3 ≤ T.card))
    (no : ¬ ∃ (a b : Fin 5) (F G : Fin 5 → Finset (Fin 5)),
      (∀ i, i ≠ a → A i (F i)) ∧ (∀ j, j ≠ b → B j (G j)) ∧
      (∀ i j, j ∈ F i → i ∉ G j)) :
    ∃ x y z : Fin 5, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      (∃ t, B t {x}) ∧ (∃ t, B t {y}) ∧ (∃ t, B t {z}) := by
  classical
  have cov (R S : Game) (ok : (R = A ∧ S = B) ∨ (R = B ∧ S = A)) :
      ∀ i ∈ active R, ∀ j ∈ active R, i ≠ j → 2 ≤ (edge S i j).card := by
    intro i hi j hj ij
    rcases pair R S ok i j ij with ⟨x,y,xy,u,v⟩ | ⟨k,e,w⟩
    · exact one_lt_card.mpr ⟨x,edge_iff.mpr u,y,edge_iff.mpr v,xy⟩
    rcases e with rfl|rfl
    · exact (active_iff.mp hi w).elim
    exact (active_iff.mp hj w).elim
  have h : full B := MmsProj.finish (A := A) (B := B)
    ⟨ha,hb,cov A B (.inl ⟨rfl,rfl⟩),cov B A (.inr ⟨rfl,rfl⟩),no⟩
  unfold full at h
  obtain ⟨U,hu,nu⟩ := exists_subset_card_eq h
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp nu
  exact ⟨x,y,z,xy,xz,yz,(mem_filter.mp (hu (by simp))).2,
    (mem_filter.mp (hu (by simp))).2,(mem_filter.mp (hu (by simp))).2⟩
