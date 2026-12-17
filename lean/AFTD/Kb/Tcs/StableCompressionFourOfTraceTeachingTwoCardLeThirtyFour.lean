import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.HasTraceNoClashTeaching
import AFTD.Kb.Tcs.StableCompressionFailureShattersOfCardLePowAddOne
import AFTD.Kb.Tcs.StableCompressionLeTwoMulTraceTeachingSmallClass
import AFTD.Kb.Tcs.OrderedSampleRulesIffNoForkFamily
import AFTD.Kb.Tcs.NoClashTeachingFiveLeTwentyFive
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.M

/-!
# stable_compression_four_of_trace_teaching_two_card_le_thirty_four

Topic: learning   Node: 49adefd000f2

Provenance: original. Related work: OP-3800, motivated by arXiv:2612.23478 Lemma 39 and Theorem 2, and arXiv:2612.21318 Proposition 2. These give lower bounds via teaching. If halving and the earlier threshold theorem do not apply, select successive forks on the excess counts of active samples. Force all triples on four axes tight and count at least 26 projected words on adding the fifth axis, contradicting the sharp five-axis bound.

Let H be a binary class on a finite domain, with at most 34 words and projected no-clash teaching budget two. It has a stable learner of size four. Projected no-clash teaching with budget p requires, for every coordinate subset separately, an assignment of at most p coordinates to each distinct projected word so that two words disagree on the union of their assignments. A stable learner of size k predicts a total binary function extending each realizable labeled sample S. Some subset of at most k labeled examples in S preserves the entire prediction under every deletion of the other examples. Predictions may lie outside the class.
-/

open Finset SampleFork ForkTrace
namespace ForkFour
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] {H : Set (X → Bool)} {D : Finset (Sample X)}

def num (H : Set (X → Bool)) (B W : Sample X) := (cell H B W).ncard
def cnt (H : Set (X → Bool)) (B : Sample X) := (versions H B).ncard

@[simp] lemma num_nil (B : Sample X) : num H B ∅=cnt H B := by
  have e : cell H B ∅ = versions H B := by ext; simp [cell]
  rw [num,cnt,e]

@[simp] lemma cnt_nil : cnt H ∅=H.ncard := by
  have e : versions H ∅ = H := by ext; simp [versions,Matches]
  rw [cnt,e]

lemma rec_cell (B W : Sample X) (e : X × Bool) :
    num H B (insert e W) + num H (insert e B) W = num H B W := by
  unfold num
  rw [←Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
  · congr 1
    ext g
    by_cases he : g e.1=e.2 <;> simp [cell,versions,Matches,he]
  · apply Set.disjoint_left.mpr
    intro g h j
    exact h.2 e (mem_insert_self _ _) (j.1.2 e (mem_insert_self _ _))

lemma hole_formula (B : Sample X) (x y z : X × Bool) :
    num H B {x,y,z} + cnt H (insert x B) + cnt H (insert y B) + cnt H (insert z B) +
      cnt H (insert z (insert y (insert x B))) =
    cnt H B + cnt H (insert y (insert x B)) + cnt H (insert z (insert x B)) +
      cnt H (insert z (insert y B)) := by
  have a := rec_cell (H:=H) B {y,z} x
  have b := rec_cell (H:=H) B {z} y
  have c := rec_cell (H:=H) (insert x B) {z} y
  have d := rec_cell (H:=H) B ∅ z
  have e := rec_cell (H:=H) (insert x B) ∅ z
  have f := rec_cell (H:=H) (insert y B) ∅ z
  have h := rec_cell (H:=H) (insert y (insert x B)) ∅ z
  simp only [num_nil,insert_empty_eq] at d e f h
  omega

lemma hi_count (t : Tree H 4 D) (P : Sample X) (m : P∈D) (size : P.card=4)
    (s : ∀ B⊆P, 3≤B.card → Tight H 4 B)
    (x : X) (f : ∀ b,(x,b)∉P ∧ insert (x,b) P∈D)
    (b : Bool) (W B : Sample X) (w : W⊆P) (u : B⊆P) (d : Disjoint B W)
    (q : 2≤B.card) :
    2^(4-(B.card+W.card)) ≤ num H (insert (x,b) B) W ∧
    (3≤B.card → num H (insert (x,b) B) W=2^(4-(B.card+W.card))) := by
  induction W using Finset.induction_on generalizing B with
  | empty =>
    have le := card_le_card u
    rw [size] at le
    have z : (x,b)∉B := fun h => (f b).1 (u h)
    have a := quota t (t.down _ (f b).2 _ (insert_subset_insert _ u))
      (by rw [card_insert_of_notMem z];omega)
    rw [card_insert_of_notMem z,show 4+1-(B.card+1)=4-B.card by omega] at a
    rw [num_nil,card_empty,add_zero]
    refine ⟨a,fun r => ?_⟩
    have tb := s B u r
    have o := extend_tight t (b:=b) (fun v h => (f v).1 (u h))
      (fun v => t.down _ (f v).2 _ (insert_subset_insert _ u)) le tb
    unfold Tight at o
    rw [card_insert_of_notMem z,show 4+1-(B.card+1)=4-B.card by omega] at o
    exact o
  | @insert e W a ih =>
    obtain ⟨l,r⟩ := insert_subset_iff.mp w
    obtain ⟨n,d'⟩ := disjoint_insert_right.mp d
    have sub := insert_subset l u
    have ds : Disjoint (insert e B) W := disjoint_insert_left.mpr ⟨a,d'⟩
    have p := card_le_card (union_subset sub r)
    rw [card_union_of_disjoint ds,card_insert_of_notMem n,size] at p
    have v := ih B r u d' q
    have c := (ih _ r sub ds (by rw [card_insert_of_notMem n];omega)).2
      (by rw [card_insert_of_notMem n];omega)
    have h := rec_cell (H:=H) (insert (x,b) B) W e
    rw [insert_comm e (x,b)] at h
    rw [card_insert_of_notMem n,show B.card+1+W.card=B.card+(W.card+1) by omega] at c
    rw [card_insert_of_notMem a]
    rw [show 4-(B.card+W.card)=4-(B.card+(W.card+1))+1 by omega,pow_succ] at v
    exact ⟨by omega,fun r => by have := v.2 r;omega⟩

lemma fork_limits (t : Tree H 4 D) (N : H.ncard=34) {P : Sample X}
    {x : X} (f : ∀ b,(x,b)∉P ∧ insert (x,b) P∈D) :
    (∀ b,16 ≤ cnt H {(x,b)} ∧ cnt H {(x,b)}≤18) ∧
    (∀ a∈P,∀ b,8 ≤ cnt H {(x,b),a} ∧ cnt H {(x,b),a}+8 ≤ cnt H {a}) ∧
    ∀ a∈P,∀ c∈P, a≠c → ∀ b, 4 ≤ cnt H {(x,b),a,c} := by
  have lo (b : Bool) : 16 ≤ cnt H {(x,b)} := by
    have h := t.down _ (f b).2 _ (singleton_subset_iff.mpr (mem_insert_self _ _))
    exact quota t h (by simp)
  have pair (a : X × Bool) (m : a∈P) (b) : 8 ≤ cnt H {(x,b),a} := by
    have n : (x,b)≠a := by rintro rfl;exact (f b).1 m
    have h := t.down _ (f b).2 _ (insert_subset_insert _ (singleton_subset_iff.mpr m))
    have r := quota t h (by rw [card_eq_two.mpr ⟨_,_,n,rfl⟩];decide)
    rw [card_eq_two.mpr ⟨_,_,n,rfl⟩] at r
    exact r
  refine ⟨fun b => ⟨lo b,?_⟩,fun a m b => ⟨pair a m b,?_⟩,?_⟩
  · have e : cnt H {(x,b)}+cnt H {(x,!b)}=cnt H ∅ := partition H ∅ x b
    rw [cnt_nil,N] at e
    have := lo (!b)
    omega
  · have e : cnt H {(x,b),a}+cnt H {(x,!b),a}=cnt H {a} := partition H {a} x b
    have := pair _ m (!b)
    omega
  intro a ha c hc ac b
  have z : ({(x,b),a,c} : Sample X).card=3 :=
    card_eq_three.mpr ⟨(x,b),a,c,fun e => (f b).1 (e.symm ▸ ha),fun e => (f b).1 (e.symm ▸ hc),ac,rfl⟩
  have h := t.down _ (f b).2 _ (insert_subset_insert _ (insert_subset ha (singleton_subset_iff.mpr hc)))
  have r := quota t h (by rw [z];decide)
  rw [z] at r
  exact r

lemma choose_four (t : Tree H 4 D) (N : H.ncard=34) (m : ∅∈D) :
    ∃ a b c d : X × Bool, {a,b,c,d}∈D ∧
    a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧
    cnt H {a} ≤ 17 ∧ cnt H {b} ≤ 18 ∧ cnt H {c} ≤ 18 ∧
    cnt H {a,b}=8 ∧ cnt H {a,c}+cnt H {b,c}≤17 ∧
    cnt H {a,d}+8≤cnt H {a} ∧ cnt H {b,d}+8≤cnt H {b} ∧ cnt H {c,d}+8≤cnt H {c} ∧
    cnt H {a,b,c}=4 ∧ cnt H {a,b,d}=4 ∧ cnt H {a,c,d}=4 ∧
    cnt H {b,c,d}=4 ∧ cnt H {a,b,c,d}=2 := by
  obtain ⟨x,hx⟩ := t.step _ m (by simp)
  obtain ⟨a,ma,la⟩ : ∃ a : X × Bool, {a}∈D ∧ cnt H {a}≤17 := by
    have e : cnt H {(x,false)}+cnt H {(x,true)}=cnt H ∅ := partition H ∅ x false
    rw [cnt_nil,N] at e
    by_cases r : cnt H {(x,false)}≤17
    · exact ⟨_,(hx false).2,r⟩
    exact ⟨_,(hx true).2,by omega⟩
  obtain ⟨y,hy⟩ := t.step _ ma (by simp)
  obtain ⟨ly,py,_⟩ := fork_limits t N hy
  obtain ⟨v,ev⟩ : ∃ v,cnt H {(y,v),a}=8 := by
    have e : cnt H {(y,false),a}+cnt H {(y,true),a}=cnt H {a} := partition H {a} y false
    have := (py a (by simp) false).1
    have := (py a (by simp) true).1
    by_cases r : cnt H {(y,false),a}=8
    · exact ⟨_,r⟩
    exact ⟨true,by omega⟩
  let b := (y,v)
  have ba : b≠a := by simpa using (hy v).1
  have lb : cnt H {b}≤18 := (ly v).2
  have mb : {b,a}∈D := (hy v).2
  have eba : cnt H {b,a}=8 := ev
  obtain ⟨z,hz⟩ := t.step _ mb (by rw [card_eq_two.mpr ⟨_,_,ba,rfl⟩];decide)
  obtain ⟨lz,pz,rz⟩ := fork_limits t N hz
  obtain ⟨u,eu⟩ : ∃ u,cnt H {(z,u),a}+cnt H {(z,u),b}≤17 := by
    have e (w : X × Bool) : cnt H {(z,false),w}+cnt H {(z,true),w}=cnt H {w} :=
      partition H {w} z false
    have := e a
    have := e b
    by_cases h : cnt H {(z,false),a}+cnt H {(z,false),b}≤17
    · exact ⟨_,h⟩
    exact ⟨true,by omega⟩
  let c := (z,u)
  have mc : {c,b,a}∈D := (hz u).2
  have n : c≠b ∧ c≠a := by simpa [not_or] using (hz u).1
  have eca : cnt H {c,a}+cnt H {c,b}≤17 := eu
  have e3 : cnt H {c,b,a}=4 := by
    have h := rz b (by simp) a (by simp) ba
    have e : cnt H {c,b,a}+cnt H {(z,!u),b,a}=cnt H {b,a} := partition H {b,a} z u
    have hu : 4 ≤ cnt H {c,b,a} := h u
    have := h (!u)
    omega
  obtain ⟨w,hw⟩ := t.step _ mc (by rw [card_eq_three.mpr ⟨_,_,_,n.1,n.2,ba,rfl⟩];decide)
  obtain ⟨lw,pw,rw'⟩ := fork_limits t N hw
  have l (v : Bool) : 4≤cnt H {(w,v),c,b} ∧ 4≤cnt H {(w,v),c,a} ∧ 4≤cnt H {(w,v),b,a} :=
    ⟨rw' _ (by simp) _ (by simp) n.1 v,rw' _ (by simp) _ (by simp) n.2 v,
      rw' _ (by simp) _ (by simp) ba v⟩
  obtain ⟨j,f,g,k⟩ : ∃ j,cnt H {(w,j),c,b}=4 ∧ cnt H {(w,j),c,a}=4 ∧ cnt H {(w,j),b,a}=4 := by
    have e (p q : X × Bool) : cnt H {(w,false),p,q}+cnt H {(w,true),p,q}=cnt H {p,q} :=
      partition H {p,q} w false
    have := e c b
    have := e c a
    have := e b a
    obtain ⟨f,g,k⟩ := l false
    obtain ⟨f',g',k'⟩ := l true
    by_cases r : cnt H {(w,false),c,b}+cnt H {(w,false),c,a}+cnt H {(w,false),b,a}=12
    · exact ⟨false,by omega,by omega,by omega⟩
    exact ⟨true,by omega,by omega,by omega⟩
  let d := (w,j)
  have p : d≠c ∧ d≠b ∧ d≠a := by simpa [not_or] using (hw j).1
  have t4 : cnt H {d,c,b,a}=2 := by
    have q : Tight H 4 {c,b,a} := by
      unfold Tight
      rw [card_eq_three.mpr ⟨_,_,_,n.1,n.2,ba,rfl⟩];exact e3
    have size : ({c,b,a} : Sample X).card=3 := card_eq_three.mpr ⟨_,_,_,n.1,n.2,ba,rfl⟩
    have r := extend_tight t (b:=j) (fun v => (hw v).1) (fun v => (hw v).2) (by omega) q
    unfold Tight at r
    rw [card_insert_of_notMem (hw j).1,size] at r
    exact r
  refine ⟨a,b,c,d,?_,ba.symm,n.2.symm,p.2.2.symm,n.1.symm,p.2.1.symm,p.1.symm,la,lb,(lz u).2,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have : {d,c,b,a}∈D := (hw j).2
    rwa [show ({a,b,c,d} : Sample X)={d,c,b,a} by ext;simp;tauto]
  · rwa [pair_comm]
  · rwa [pair_comm a,pair_comm b]
  · rw [pair_comm];exact (pw a (by simp) j).2
  · rw [pair_comm];exact (pw b (by simp) j).2
  · rw [pair_comm];exact (pw c (by simp) j).2
  · rwa [show ({a,b,c} : Sample X)={c,b,a} by ext;simp;tauto]
  · rw [show ({a,b,d} : Sample X)={d,b,a} by ext;simp;tauto];exact k
  · rw [show ({a,c,d} : Sample X)={d,c,a} by ext;simp;tauto];exact g
  · rw [show ({b,c,d} : Sample X)={d,c,b} by ext;simp;tauto];exact f
  rwa [show ({a,b,c,d} : Sample X)={d,c,b,a} by ext;simp;tauto]


lemma free_one (a b c d : X × Bool)
    (p : cnt H {a,b}+cnt H {a,c}+cnt H {a,d} ≤ cnt H {a}+9)
    (x : cnt H {a,b,c}=4) (y : cnt H {a,b,d}=4) (z : cnt H {a,c,d}=4)
    (q : cnt H {a,b,c,d}=2) : 0 < num H {a} {b,c,d} := by
  have r := hole_formula (H:=H) {a} b c d
  have rv (i j k : X × Bool) : ({i,j,k} : Sample X)={k,j,i} := by ext;simp;tauto
  rw [show ({d,c,b,a}:Sample X)={a,b,c,d} by ext;simp;tauto,rv c b a,rv d b a,rv d c a,
      pair_comm b a,pair_comm c a,pair_comm d a] at r
  omega

lemma lows (t : Tree H 4 D) (N : H.ncard=34) (m : ∅∈D) :
    ∃ P∈D, P.card=4 ∧ (∀ B⊆P,3≤B.card → Tight H 4 B) ∧
      ∃ L : Finset (Sample X), L.card=4 ∧ ∀ B∈L, B⊆P ∧ B.card≤1 ∧ 0<num H B (P \ B) := by
  obtain ⟨a,b,c,d,h,ab,ac,ad,bc,bd,cd,la,lb,lc,p,q,r,s,t',u,v,w,y,k⟩ := choose_four t N m
  let P : Sample X := {a,b,c,d}
  have size : P.card=4 := card_eq_four.mpr ⟨_,_,_,_,ab,ac,ad,bc,bd,cd,rfl⟩
  have j (x y : X × Bool) (i : x∈P) (l : y∈P) (ne : x≠y) : 8≤cnt H {x,y} := by
    have e := quota t (t.down _ h _ (show ({x,y}:Sample X)⊆P from
      insert_subset i (singleton_subset_iff.mpr l))) (by rw [card_eq_two.mpr ⟨_,_,ne,rfl⟩];decide)
    rw [card_eq_two.mpr ⟨_,_,ne,rfl⟩] at e
    exact e
  have hac := j a c (by simp [P]) (by simp [P]) ac
  have hbc := j b c (by simp [P]) (by simp [P]) bc
  have e0 : 0 < num H ∅ {a,b,c} := by
    have l := hole_formula (H:=H) ∅ a b c
    rw [cnt_nil,N] at l
    simp only [insert_empty_eq] at l
    rw [show ({c,b,a}:Sample X)={a,b,c} by ext;simp;tauto,pair_comm b a,pair_comm c a,pair_comm c b] at l
    omega
  have ea := free_one a b c d (by omega) u v w k
  have eb : 0 < num H {b} {a,c,d} := by
    apply free_one
    · rw [pair_comm b a];omega
    · rwa [insert_comm b a]
    · rwa [insert_comm b a]
    · exact y
    rwa [insert_comm b a]
  have ec : 0 < num H {c} {a,b,d} := by
    apply free_one
    · rw [pair_comm c a,pair_comm c b];omega
    · rwa [insert_comm c a,pair_comm c b]
    · rwa [insert_comm c a]
    · rwa [insert_comm c b]
    rwa [insert_comm c a,insert_comm c b]
  refine ⟨P,h,size,?_,?_⟩
  · intro B sub le
    by_cases e : P=B
    · rw [←e]
      unfold Tight
      rw [size]
      exact k
    have ne : (P \ B).card=1 := by
      rw [card_sdiff_of_subset sub]
      have l := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,Ne.symm e⟩)
      omega
    obtain ⟨z,ze⟩ := card_eq_one.mp ne
    have mz : z∈P := (mem_sdiff.mp (show z∈P \ B by rw [ze];simp)).1
    have eq : B=P.erase z := by
      ext i
      have l := Finset.ext_iff.mp ze i
      simp only [mem_sdiff,mem_singleton] at l
      rw [mem_erase]
      have := @sub i
      grind
    unfold Tight
    rw [eq,card_erase_of_mem mz,size]
    change cnt H (P.erase z)=4
    simp only [P,mem_insert,mem_singleton] at mz
    rcases mz with j|j|j|j <;> rw [j]
    · rw [show P.erase a = {b,c,d} by ext i;simp [P];grind];exact y
    · rw [show P.erase b = {a,c,d} by ext i;simp [P];grind];exact w
    · rw [show P.erase c = {a,b,d} by ext i;simp [P];grind];exact v
    rw [show P.erase d = {a,b,c} by ext i;simp [P];grind];exact u
  have z := rec_cell (H:=H) ∅ {a,b,c} d
  have : ∃ E : Sample X,E⊆{d} ∧ 0<num H E (P \ E) := by
    by_cases m : 0<num H ∅ P
    · exact ⟨∅,empty_subset _,by simpa using m⟩
    refine ⟨{d},Subset.rfl,?_⟩
    rw [show P \ {d}={a,b,c} by ext i;simp [P];grind]
    rw [show ({d,a,b,c}:Sample X)=P by ext;simp [P];tauto,insert_empty_eq] at z
    omega
  obtain ⟨E,se,l⟩ := this
  have f : ∀ x,x≠d → ({x}:Sample X)≠E := by
    rintro x ne rfl
    exact ne (by simpa using se)
  refine ⟨{{a},{b},{c},E},card_eq_four.mpr ⟨_,_,_,_,by simpa using ab,by simpa using ac,
    f a ad,by simpa using bc,f b bd,f c cd,rfl⟩,?_⟩
  intro B hb
  simp only [mem_insert,mem_singleton] at hb
  rcases hb with rfl|rfl|rfl|rfl
  · refine ⟨by simp [P],by simp,?_⟩
    rwa [show P \ {a}={b,c,d} by ext i;simp [P];grind]
  · refine ⟨by simp [P],by simp,?_⟩
    rwa [show P \ {b}={a,c,d} by ext i;simp [P];grind]
  · refine ⟨by simp [P],by simp,?_⟩
    rwa [show P \ {c}={a,b,d} by ext i;simp [P];grind]
  exact ⟨se.trans (by simp [P]),(card_le_card se).trans (by simp),l⟩


lemma many (t : Tree H 4 D) (N : H.ncard=34) (m : ∅∈D) :
    ∃ U : Finset X, U.card=5 ∧ 26 ≤ (U.restrict '' H).ncard := by
  obtain ⟨P,hp,size,s,L,nL,small⟩ := lows t N m
  obtain ⟨x,f⟩ := t.step _ hp (by omega)
  let U := (insert (x,true) P).image Prod.fst
  let Y := (U.restrict '' H).toFinset
  have sub (e : X × Bool) (a : e∈P) : e.1∈U := mem_image_of_mem _ (mem_insert_of_mem a)
  let F := fun g : (↥U → Bool) => P.filter (fun e => if h : e.1∈U then g ⟨e.1,h⟩=e.2 else False)
  let X0 : U := ⟨x,mem_image.mpr ⟨(x,true),mem_insert_self _ _,rfl⟩⟩
  have cover (B : Sample X) (b : B⊆P) (w : X → Bool) (p : w ∈ cell H B (P \ B)) :
      U.restrict w ∈ Y ∧ F (U.restrict w)=B := by
    refine ⟨Set.mem_toFinset.mpr ⟨w,p.1.1,rfl⟩,?_⟩
    ext e
    rw [mem_filter]
    constructor
    · rintro ⟨a,c⟩
      rw [dif_pos (sub e a)] at c
      by_contra r
      exact p.2 _ (mem_sdiff.mpr ⟨a,r⟩) c
    intro a
    refine ⟨b a,?_⟩
    rw [dif_pos (sub e (b a))]
    exact p.1.2 e a
  let A := P.powerset.filter (fun B => 2≤B.card)
  have nA : 11 ≤ A.card := by
    let M := insert (∅ : Sample X) (P.image fun e => ({e}:Sample X))
    have r : P.powerset ⊆ A ∪ M := by
      intro B hb
      by_cases b : 2≤B.card
      · exact mem_union_left _ (mem_filter.mpr ⟨hb,b⟩)
      refine mem_union_right _ ?_
      by_cases q : B.card=0
      · rw [card_eq_zero.mp q];exact mem_insert_self _ _
      obtain ⟨e,rfl⟩ := card_eq_one.mp (show B.card=1 by omega)
      exact mem_insert_of_mem (mem_image_of_mem _ (singleton_subset_iff.mp (mem_powerset.mp hb)))
    have l := (card_le_card r).trans (card_union_le A M)
    have r : M.card ≤ P.card+1 := (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
    rw [card_powerset,size] at l
    omega
  have hi (B : Sample X) (b : B∈A) : 2 ≤ (Y.filter (fun g => F g=B)).card := by
    obtain ⟨r,c⟩ := mem_filter.mp b
    have u := mem_powerset.mp r
    have both (v : Bool) : ∃ g∈Y.filter (fun g => F g=B),g X0=v := by
      have a := (hi_count t P hp size s x f v (P \ B) B sdiff_subset u disjoint_sdiff_self_right c).1
      obtain ⟨w,p⟩ := (Set.ncard_pos (Set.toFinite _)).mp
        (show 0 < (cell H (insert (x,v) B) (P \ B)).ncard from lt_of_lt_of_le (by positivity) a)
      have j : w∈cell H B (P \ B) :=
        ⟨⟨p.1.1,fun e he => p.1.2 _ (mem_insert_of_mem he)⟩,p.2⟩
      exact ⟨U.restrict w,mem_filter.mpr (cover B u w j),p.1.2 _ (mem_insert_self _ _)⟩
    obtain ⟨a,ha,fa⟩ := both false
    obtain ⟨b,hb,fb⟩ := both true
    exact one_lt_card.mpr ⟨a,ha,b,hb,fun e => Bool.false_ne_true (fa.symm.trans ((congrFun e _).trans fb))⟩
  have lo (B : Sample X) (b : B∈L) : 1 ≤ (Y.filter (fun g => F g=B)).card := by
    obtain ⟨u,_,a⟩ := small B b
    obtain ⟨w,p⟩ := (Set.ncard_pos (Set.toFinite _)).mp a
    exact card_pos.mpr ⟨U.restrict w,mem_filter.mpr (cover B u w p)⟩
  have dj : Disjoint A L := disjoint_left.mpr (fun B h l =>
    not_le_of_gt (show 1<B.card from (mem_filter.mp h).2) (small _ l).2.1)
  refine ⟨U,?_,?_⟩
  · obtain ⟨w,_,v⟩ := t.seen _ (f true).2
    refine (card_image_of_injOn ?_).trans ?_
    · intro e he q hq e'
      exact Prod.ext e' ((v _ he).symm.trans ((congrArg w e').trans (v _ hq)))
    rw [card_insert_of_notMem (f true).1,size]
  have j := sum_le_sum hi
  have k := sum_le_sum lo
  have z := card_filter_le Y (fun g => F g∈A∪L)
  rw [←sum_card_fiberwise_eq_card_filter Y (A∪L) F,sum_union dj] at z
  rw [sum_const,smul_eq_mul] at j k
  have eq : Y.card=(U.restrict '' H).ncard := by rw [←Set.ncard_coe_finset];simp [Y]
  rw [←eq]
  exact le_trans (show 26 ≤ A.card*2 + L.card*1 by omega) ((Nat.add_le_add j k).trans z)

end
end ForkFour

theorem stable_compression_four_of_trace_teaching_two_card_le_thirty_four {X : Type*} [Fintype X] (H : Set (X → Bool)) (ht : has_trace_no_clash_teaching H 2)
    (N : H.ncard ≤ 34) : has_stable_sample_compression H 4 := by
  classical
  by_cases h : H.ncard≤33
  · exact stable_compression_le_two_mul_trace_teaching_small_class H 2 ht h
  by_contra bad
  obtain ⟨D,t,m⟩ := ForkTrace.tree_of_failure bad
  obtain ⟨U,u,l⟩ := ForkFour.many t (by omega) m
  obtain ⟨T,a,b⟩ := ht U
  have r := no_clash_teaching_five_le_twenty_five (X:=↥U) (by simpa using u) _ T a b
  omega
