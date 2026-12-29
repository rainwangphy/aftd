import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteBalancedBlockUniqueExit
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# bipartite_partition_four_or_six

Topic: graphs   Node: 411bd119dd61

Provenance: original. Related work: OP-3897, arXiv:2612.27174 section 6 asks for all fours. The source gives asymptotic coverage and exact results for unbalanced sizes. The marked-tile reduction to a six-edge block is from this campaign, IN-3375.

Let E be a finite type of arcs and V a vertex type with a Boolean side map. Arcs have endpoints s and t on different sides. There is exactly one arc in one of the two directions between each two vertices on different sides. Suppose the incoming and outgoing arc counts agree at each vertex. Among all partitions of E into nonempty sets of arcs separately balanced at every vertex, there exists one having the maximum number of blocks and satisfying the following alternative. Either all its blocks have four arcs, or some block has six arcs. Other sizes are permitted in the second alternative. Partitions are multisets of blocks with each arc covered exactly once.
-/

namespace SixReduction
open Finset
variable {E V : Type} [DecidableEq E] [DecidableEq V]
variable {s t : E → V} {side : V → Bool} {P R F : Multiset (Finset E)}
  {B T U : Finset E} {a b c d : E}


lemma triple (G : Board s t side) (ab : t a = s b) (bc : t b = s c) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ t c ≠ t a ∧ side (s a) ≠ side (t c) := by
  have aa := G.cross a
  have bb := G.cross b
  have cc := G.cross c
  have eq : side (t a) = side (t c) := by
    rw [bc] at bb
    rw [ab]
    cases e : side (s b) <;> cases f : side (s c) <;> cases j : side (t c) <;> grind
  exact ⟨fun e => aa (congrArg side (by grind : s a = t a)),
    fun e => G.noRev a b (by grind) ab, fun e => bb (congrArg side (by grind : s b = t b)),
    fun e => G.noRev c b bc.symm (by grind),fun e => aa (e.trans eq.symm)⟩

lemma tripleSize (G : Board s t side) (ab : t a = s b) (bc : t b = s c) :
    ({a,b,c} : Finset E).card = 3 := by
  obtain ⟨p,q,r,_⟩ := triple G ab bc
  simp [p,q,r]

lemma tripleFlow (G : Board s t side) (ab : t a = s b) (bc : t b = s c) (v : V) :
    flow s t {a,b,c} v = (if s a = v then (1 : ℤ) else 0) - (if t c = v then 1 else 0) := by
  obtain ⟨p,q,r,_⟩ := triple G ab bc
  unfold flow
  rw [sum_insert (by simp [p,q] : a ∉ ({b,c} : Finset E)),sum_insert (by simp [r] : b ∉ ({c} : Finset E)),sum_singleton,ab,bc]
  ring

lemma walk4 (G : Board s t side) (ab : t a = s b) (bc : t b = s c) (cd : t c = s d) :
    d ∉ ({a,b,c} : Finset E) := by
  have h := triple G ab bc
  have i := triple G bc cd
  have ha : a ≠ d := fun e => h.2.2.2.2 (congrArg side (by grind : s a = t c))
  simp [Ne.symm ha, Ne.symm i.2.1, Ne.symm i.2.2.1]

lemma four (bal : Balanced s t B) (ha : a ∈ B) :
    ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B, t a = s b ∧ t b = s c ∧ t c = s d := by
  obtain ⟨b,hb,ab⟩ := bal.next ha
  obtain ⟨c,hc,bc⟩ := bal.next hb
  obtain ⟨d,hd,cd⟩ := bal.next hc
  exact ⟨b,hb,c,hc,d,hd,ab,bc,cd⟩

lemma lower (G : Board s t side) (ne : B.Nonempty) (bal : Balanced s t B) :
    4 ≤ B.card := by
  obtain ⟨a,ha⟩ := ne
  obtain ⟨b,hb,c,hc,d,hd,ab,bc,cd⟩ := four bal ha
  have sub : insert d ({a,b,c} : Finset E) ⊆ B := by simp [insert_subset_iff,ha,hb,hc,hd]
  have z := card_le_card sub
  rw [card_insert_of_notMem (walk4 G ab bc cd),tripleSize G ab bc] at z
  exact z

lemma replaceBlock {X : Finset E} (h : Part s t (B ::ₘ T ::ₘ R)) (sub : X ⊆ B ∪ T)
    (bal : Balanced s t X) (pos : 0 < X.card) (lt : X.card < B.card + T.card) :
    ∃ Y, Part s t (Y ::ₘ X ::ₘ R) ∧ Y.card + X.card = B.card + T.card ∧
      ∀ e, e ∈ Y ↔ (e ∈ B ∨ e ∈ T) ∧ e ∉ X := by
  have dd := separated h
  let Y := (B ∪ T) \ X
  have size : Y.card + X.card = B.card + T.card :=
    (card_sdiff_add_card_eq_card sub).trans (card_union_of_disjoint dd)
  have hy : Balanced s t Y := by
    intro v
    have hh := flow_diff sub s t v
    have hu : flow s t (B ∪ T) v = flow s t B v + flow s t T v := sum_union dd
    rw [bal v,hu,(h.2 B (by simp)).2 v,(h.2 T (by simp)).2 v] at hh
    exact (add_zero _).symm.trans (hh.trans (by simp))
  exact ⟨Y,exchange h (card_pos.mp (by omega : 0 < Y.card)) (card_pos.mp pos) hy bal
    sdiff_disjoint (sdiff_union_of_subset sub),size,fun e => by simp [Y]⟩

lemma chordOutside {f : E} (G : Board s t side) (h : Best s t (B ::ₘ R))
    (len : 4 < B.card) (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B)
    (ab : t a = s b) (bc : t b = s c)
    (hf : (s f = s a ∧ t f = t c) ∨ (s f = t c ∧ t f = s a)) : f ∉ B := by
  intro mem
  rcases hf with ⟨sf,tf⟩|⟨sf,tf⟩
  · have eq := bipartite_balanced_block_unique_exit h.valid h.mx mem ha sf
    exact (triple G ab bc).2.2.2.1 (tf.symm.trans (congrArg t eq))
  · have df := walk4 G ab bc sf.symm
    have sub : insert f ({a,b,c} : Finset E) ⊆ B := by simp [insert_subset_iff,ha,hb,hc,mem]
    have eq := minimal h.valid h.mx sub (insert_nonempty _ _) (by
      intro v
      have hh := tripleFlow G ab bc v
      unfold flow at hh ⊢
      rw [sum_insert df,hh,sf,tf]
      ring)
    rw [← eq,card_insert_of_notMem df,tripleSize G ab bc] at len
    omega

lemma noForward {f : E} (G : Board s t side) (h : Best s t (B ::ₘ T ::ₘ R))
    (len : 4 < B.card) (short : 4 < T.card → B.card ≤ T.card)
    (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (ab : t a = s b) (bc : t b = s c)
    (hf : f ∈ T) (sf : s f = s a) (tf : t f = t c) : False := by
  let U : Finset E := {a,b,c}
  let X := insert f (B \ U)
  have sub : U ⊆ B := by simp [U,insert_subset_iff,ha,hb,hc]
  have df : f ∉ B := fun hm => disjoint_left.mp (separated h.valid) hm hf
  have ff : f ∉ B \ U := fun h => df (mem_sdiff.mp h).1
  have us : U.card = 3 := tripleSize G ab bc
  have xx : X.card + 2 = B.card := by
    dsimp [X]
    rw [card_insert_of_notMem ff]
    have := card_sdiff_add_card_eq_card sub
    omega
  have bx : Balanced s t X := by
    intro v
    have hh := flow_diff sub s t v
    have hU : flow s t U v = _ := tripleFlow G ab bc v
    rw [hU,(h.valid.2 B (by simp)).2 v] at hh
    unfold flow at hh ⊢
    dsimp only [X]
    rw [sum_insert ff,sf,tf]
    omega
  have sx : X ⊆ B ∪ T := by
    intro e he
    rcases mem_insert.mp he with rfl|hn
    · exact mem_union_right _ hf
    · exact mem_union_left _ (mem_sdiff.mp hn).1
  obtain ⟨Y,part,size,_⟩ := replaceBlock h.valid sx bx (by omega) (by omega)
  have ne := h.noSix _ part (by simp) Y (by simp)
  obtain ⟨tn,tb⟩ := h.valid.2 T (by simp)
  have lo := lower G tn tb
  have le := short (by omega)
  have sq := h.sq _ part (by simp)
  simp only [squares_cons] at sq
  have yy : Y.card = T.card + 2 := by omega
  rw [yy,← xx] at sq
  nlinarith

lemma ticket {f : E} (G : Board s t side) (h : Best s t (B ::ₘ T ::ₘ R))
    (len : 4 < B.card) (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B)
    (ab : t a = s b) (bc : t b = s c)
    (hf : f ∈ T) (sf : s f = t c) (tf : t f = s a) :
    T.card = 4 ∧ ∃ Y, Best s t (Y ::ₘ insert f {a,b,c} ::ₘ R) ∧ Y.card = B.card ∧
      ∀ e, e ∈ Y ↔ (e ∈ B ∨ e ∈ T) ∧ e ∉ insert f ({a,b,c} : Finset E) := by
  let X := insert f ({a,b,c} : Finset E)
  have df := walk4 G ab bc sf.symm
  have xx : X.card = 4 := by
    dsimp [X]
    rw [card_insert_of_notMem df,tripleSize G ab bc]
  have bx : Balanced s t X := by
    intro v
    have hh := tripleFlow G ab bc v
    unfold flow at hh ⊢
    dsimp only [X]
    rw [sum_insert df,hh,sf,tf]
    ring
  have sx : X ⊆ B ∪ T := by simp [X,insert_subset_iff,ha,hb,hc,hf]
  obtain ⟨Y,part,size,cov⟩ := replaceBlock h.valid sx bx (by omega) (by omega)
  obtain ⟨tn,tb⟩ := h.valid.2 T (by simp)
  have lo := lower G tn tb
  have sq := h.sq _ part (by simp)
  simp only [squares_cons] at sq
  have teq : T.card = 4 := by
    by_contra ne
    have big : 4 < T.card := by omega
    have eq : Y.card + 4 = B.card + T.card := by omega
    rw [xx] at sq
    have prod : 0 < (B.card - 4) * (T.card - 4) :=
      Nat.mul_pos (by omega) (by omega)
    let i := B.card - 4
    let j := T.card - 4
    have hprod : 0 < i * j := prod
    have bi : B.card = i + 4 := by dsimp [i]; omega
    have tj : T.card = j + 4 := by dsimp [j]; omega
    have yr : Y.card = i + j + 4 := by omega
    rw [bi,tj,yr] at sq
    nlinarith
  have yeq : Y.card = B.card := by omega
  refine ⟨teq,Y,⟨part,?_,?_,?_⟩,yeq,cov⟩
  · intro Q hQ
    simpa only [Multiset.card_cons] using h.mx Q hQ
  · intro Q hQ n
    have hsq := h.sq Q hQ (by simpa only [Multiset.card_cons] using n)
    dsimp only [X] at xx
    simpa only [squares_cons,yeq,teq,xx] using hsq
  · intro Q hQ n
    exact h.noSix Q hQ (by simpa only [Multiset.card_cons] using n)

lemma closeFour {f : E} (G : Board s t side) (bal : Balanced s t T) (size : T.card = 4)
    (hf : f ∈ T) : ∃ p ∈ T, ∃ q ∈ T, ∃ r ∈ T, p ≠ f ∧ q ≠ f ∧ r ≠ f ∧
      t f = s p ∧ t p = s q ∧ t q = s r ∧ t r = s f := by
  obtain ⟨p,hp,q,hq,r,hr,fp,pq,qr⟩ := four bal hf
  have dr := walk4 G fp pq qr
  have sub : insert r ({f,p,q} : Finset E) ⊆ T := by simp [insert_subset_iff,hf,hp,hq,hr]
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_insert_of_notMem dr,tripleSize G fp pq,size])
  have diff := triple G fp pq
  refine ⟨p,hp,q,hq,r,hr,diff.1.symm,diff.2.1.symm,fun h => dr (by simp [h]),fp,pq,qr,?_⟩
  have e := bal (t r)
  rw [← eq] at e
  have tr := tripleFlow G fp pq (t r)
  unfold flow at e tr
  rw [sum_insert dr,tr,qr] at e
  by_contra ne
  simp [Ne.symm ne] at e
  omega

def Mark (s t : E → V) (F : Multiset (Finset E)) (u v : V) :=
  ∃ e, 0 < occ F e ∧ s e = u ∧ t e = v

lemma mark_more {u v : V} :
    Mark s t (T ::ₘ F) u v ↔ Mark s t F u v ∨ ∃ e ∈ T, s e = u ∧ t e = v := by
  constructor
  · rintro ⟨e,he,r,w⟩
    by_cases hm : e ∈ T
    · exact Or.inr ⟨e,hm,r,w⟩
    · exact Or.inl ⟨e,by simpa [hm] using he,r,w⟩
  · rintro (⟨e,he,r,w⟩|⟨e,he,r,w⟩)
    · exact ⟨e,by rw [occ_cons]; omega,r,w⟩
    · exact ⟨e,by simp [he],r,w⟩

lemma mark_rev {u v : V} : Mark t s F v u ↔ Mark s t F u v := by
  unfold Mark
  constructor <;> rintro ⟨e,he,h,k⟩ <;> exact ⟨e,he,k,h⟩

structure Guard (s t : E → V) (F : Multiset (Finset E)) (a d : E) : Prop where
  left : ∀ z, Mark s t F z (s a) → Mark s t F z (t d)
  right : ∀ z, Mark s t F (t d) z → Mark s t F (s a) z ∨ z = t a

lemma renew {f p : E} (G : Board s t side) (guard : Guard s t F a d)
    (ab : t a = s b) (bc : t b = s c) (cd : t c = s d)
    (ne : t d ≠ s a) (sf : s f = t c) (_tf : t f = s a) (sp : s p = s a) :
    Guard t s (insert f {a,b,c} ::ₘ F) d p := by
  have ea : t a ≠ s a := fun h => G.cross a (congrArg side h.symm)
  have eb : t b ≠ s a := fun h => G.noRev a b h.symm ab
  have ec : t c ≠ s a := fun h => (triple G ab bc).2.2.2.2 (congrArg side h.symm)
  have eb' : t d ≠ s b := fun h => (triple G bc cd).2.2.2.2 (congrArg side h.symm)
  have ec' : t d ≠ s c := fun h => G.noRev c d h.symm cd
  have ef' : t d ≠ s f := fun h => G.cross d (congrArg side (cd.symm.trans (sf.symm.trans h.symm)))
  constructor
  · intro z hz
    rw [mark_rev,mark_more] at hz ⊢
    rw [sp]
    rcases hz with h|⟨e,he,ee,_⟩
    · rcases guard.right z h with h'|h'
      · exact Or.inl h'
      · exact Or.inr ⟨a,by simp,rfl,h'.symm⟩
    · simp only [mem_insert,mem_singleton] at he
      grind
  · intro z hz
    rw [mark_rev,mark_more,sp] at hz
    rw [mark_rev,mark_more]
    rcases hz with h|⟨e,he,ee,eq⟩
    · exact Or.inl (Or.inl (guard.left z h))
    · simp only [mem_insert,mem_singleton] at he
      grind

lemma backward {f : E} (G : Board s t side) (h : Best s t (B ::ₘ R))
    (len : 4 < B.card) (short : ∀ T ∈ R, 4 < T.card → B.card ≤ T.card)
    (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (ab : t a = s b) (bc : t b = s c)
    (hf : (s f = s a ∧ t f = t c) ∨ (s f = t c ∧ t f = s a)) :
    0 < occ R f ∧ s f = t c ∧ t f = s a := by
  have df := chordOutside G h len ha hb hc ab bc hf
  have o := h.valid.1 f
  rw [occ_cons,if_neg df] at o
  have pos : 0 < occ R f := by omega
  refine ⟨pos,?_⟩
  rcases hf with ⟨sf,tf⟩|hbac
  · obtain ⟨T,hT,mem⟩ := occ_pos.mp pos
    have st := short T hT
    obtain ⟨Q,rfl⟩ := Multiset.exists_cons_of_mem hT
    exact (noForward G h len st ha hb hc ab bc mem sf tf).elim
  · exact hbac

lemma fresh {f : E} (G : Board s t side) (h : Part s t (B ::ₘ (R + F)))
    (guard : Guard s t F a d) (hd : d ∈ B) (cd : t c = s d)
    (pos : 0 < occ (R + F) f) (sf : s f = t c) (tf : t f = s a) : 0 < occ R f := by
  rw [occ_add] at pos
  by_contra! bad
  obtain ⟨e,he,se,te⟩ := guard.left (s d) ⟨f,by omega,sf.trans cd,tf⟩
  have eq := G.uniq e d se te
  subst e
  have z := h.1 d
  rw [occ_cons,if_pos hd,occ_add] at z
  omega

set_option maxHeartbeats 1700000 in
lemma exhaust (n : ℕ) (G : Board s t side) (h : Best s t (B ::ₘ (R + F)))
    (len : 4 < B.card) (short : ∀ T ∈ R + F, 4 < T.card → B.card ≤ T.card)
    (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B)
    (ab : t a = s b) (bc : t b = s c) (cd : t c = s d)
    (guard : Guard s t F a d) (bound : R.card < n) : False := by
  induction n generalizing s t B R F a b c d with
  | zero => omega
  | succ n ih =>
    obtain ⟨f,hf⟩ := G.full _ _ (triple G ab bc).2.2.2.2
    obtain ⟨pos,sf,tf⟩ := backward G h len short ha hb hc ab bc hf
    have ne : t d ≠ s a := fun e =>
      chordOutside G h len ha hb hc ab bc (Or.inr ⟨cd.symm,e⟩) hd
    obtain ⟨T,hT,mem⟩ := occ_pos.mp (fresh G h.valid guard hd cd pos sf tf)
    obtain ⟨Q,rfl⟩ := Multiset.exists_cons_of_mem hT
    rw [Multiset.cons_add] at h short
    obtain ⟨fourT,Y,nextBest,sy,cov⟩ := ticket G h len ha hb hc ab bc mem sf tf
    obtain ⟨p,hp,q,hq,r,hr,pf,qf,rf,fp,pq,qr,rf'⟩ :=
      closeFour G (h.valid.2 T (by simp)).2 fourT mem
    let X := insert f ({a,b,c} : Finset E)
    have hX : X.card = 4 := by
      dsimp [X]
      rw [card_insert_of_notMem (walk4 G ab bc sf.symm),tripleSize G ab bc]
    have cy : d ∈ Y := by
      have df : d ≠ f := fun e => ne ((congrArg t e).trans tf)
      exact (cov d).mpr ⟨Or.inl hd,by simp [df,walk4 G ab bc cd]⟩
    have into {u : E} (hu : u ∈ T) (uf : u ≠ f) : u ∈ Y := by
      have no : u ∉ B := fun e => disjoint_left.mp (separated h.valid) e hu
      refine (cov u).mpr ⟨Or.inr hu,?_⟩
      simp only [mem_insert,mem_singleton]
      grind
    have hnext : Best t s (Y ::ₘ (Q + (X ::ₘ F))) := by
      rw [Multiset.add_cons]
      exact nextBest.rev
    have nextShort : ∀ Z ∈ Q + (X ::ₘ F), 4 < Z.card → Y.card ≤ Z.card := by
      intro Z hz zl
      rw [sy]
      refine short Z ?_ zl
      simp only [Multiset.mem_add,Multiset.mem_cons] at hz ⊢
      have : Z ≠ X := by intro e; rw [e,hX] at zl; omega
      tauto
    have newGuard := renew G guard ab bc cd ne sf tf (fp.symm.trans tf)
    rw [Multiset.card_cons] at bound
    exact ih G.rev hnext (by omega) nextShort cy (into hr rf) (into hq qf) (into hp pf)
      (cd.symm.trans (sf.symm.trans rf'.symm)) qr.symm pq.symm newGuard (by omega)

lemma four_only (G : Board s t side) (h : Best s t P) : ∀ B ∈ P, B.card = 4 := by
  intro C hC
  by_contra hc
  have cL := lower G (h.valid.2 C hC).1 (h.valid.2 C hC).2
  let S := P.toFinset.filter fun D => 4 < D.card
  have cS : C ∈ S := mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hC,by omega⟩
  obtain ⟨B,hB,least⟩ := exists_min_image S Finset.card ⟨_,cS⟩
  obtain ⟨bp,len⟩ := mem_filter.mp hB
  obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_toFinset.mp bp)
  obtain ⟨hn,hb⟩ := h.valid.2 B (by simp)
  obtain ⟨a,ha⟩ := hn
  obtain ⟨b,bb,c,cc,d,dd,ab,bc,cd⟩ := four hb ha
  have g : Guard s t 0 a d := by
    constructor <;> simp [Mark,occ]
  have part : Best s t (B ::ₘ (R + 0)) := by simpa using h
  refine exhaust (R.card+1) G part len ?_ ha bb cc dd ab bc cd g (Nat.lt_succ_self _)
  intro T ht lt
  exact least T (mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
    (Multiset.mem_cons_of_mem (by simpa using ht)),lt⟩)

lemma maximum {α : Type} (D : α → Prop) (f : α → ℕ) (b : ℕ)
    (ne : ∃ x, D x) (bd : ∀ x, D x → f x ≤ b) :
    ∃ x, D x ∧ ∀ y, D y → f y ≤ f x := by
  classical
  let S := (range (b+1)).filter fun n => ∃ x, D x ∧ f x = n
  have mem (x) (hx : D x) : f x ∈ S :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bd _ hx)),x,hx,rfl⟩
  obtain ⟨a,ha⟩ := ne
  obtain ⟨n,hn,mx⟩ := exists_max_image S id ⟨_,mem a ha⟩
  obtain ⟨x,hx,ex⟩ := (mem_filter.mp hn).2
  exact ⟨x,hx,fun y hy => by rw [ex]; exact mx _ (mem y hy)⟩

variable [Fintype E]

lemma partBounds (h : Part s t P) :
    P.card ≤ Fintype.card E ∧ squares P ≤ Fintype.card E ^ 2 := by
  have bd (Q : Multiset (Finset E)) (hn : ∀ B ∈ Q, B.Nonempty) :
      Q.card ≤ ∑ e, occ Q e ∧ squares Q ≤ (∑ e, occ Q e)^2 := by
    induction Q using Multiset.induction_on with
    | empty => simp [occ,squares]
    | cons B Q ih =>
      obtain ⟨q,sq⟩ := ih fun C hc => hn C (Multiset.mem_cons_of_mem hc)
      have p := card_pos.mpr (hn B (by simp))
      have e : ∑ a : E, (if a ∈ B then (1 : ℕ) else 0) = B.card := by
        rw [← sum_filter]
        simp
      simp only [Multiset.card_cons,occ_cons,sum_add_distrib,e,squares_cons]
      constructor
      · omega
      · nlinarith [Nat.zero_le (B.card * (∑ x, occ Q x))]
  have z := bd P fun B hB => (h.2 B hB).1
  simpa [h.1] using z

end SixReduction

theorem bipartite_partition_four_or_six {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    (s t : E → V) (side : V → Bool) (G : SixReduction.Board s t side)
    (bal : SixReduction.Balanced s t Finset.univ) :
    ∃ P : Multiset (Finset E), SixReduction.Part s t P ∧
      (∀ Q, SixReduction.Part s t Q → Q.card ≤ P.card) ∧
      ((∀ B ∈ P, B.card = 4) ∨ ∃ B ∈ P, B.card = 6) := by
  classical
  have ne : ∃ P, SixReduction.Part s t P := by
    by_cases e : (Finset.univ : Finset E).Nonempty
    · refine ⟨Finset.univ ::ₘ 0, fun a => by simp [SixReduction.occ], ?_⟩
      intro B hB
      have : B = Finset.univ := by simpa using hB
      subst B
      exact ⟨e,bal⟩
    · exact ⟨0,fun a => (e ⟨a,Finset.mem_univ _⟩).elim,by simp⟩
  obtain ⟨P,p,m⟩ := SixReduction.maximum (SixReduction.Part s t) Multiset.card
    (Fintype.card E) ne (fun Q hQ => (SixReduction.partBounds hQ).1)
  by_cases ex : ∃ Q, SixReduction.Part s t Q ∧ Q.card = P.card ∧ ∃ B ∈ Q, B.card = 6
  · obtain ⟨Q,hQ,eq,w⟩ := ex
    exact ⟨Q,hQ,fun X hX => (m X hX).trans_eq eq.symm,Or.inr w⟩
  obtain ⟨Q,⟨hQ,eq⟩,sq⟩ := SixReduction.maximum
    (fun Q => SixReduction.Part s t Q ∧ Q.card = P.card) SixReduction.squares
    (Fintype.card E ^ 2) ⟨P,p,rfl⟩ (fun X hX => (SixReduction.partBounds hX.1).2)
  have best : SixReduction.Best s t Q := by
    refine ⟨hQ,fun X hX => (m X hX).trans_eq eq.symm,?_,?_⟩
    · exact fun X hX e => sq X ⟨hX,e.trans eq⟩
    · exact fun X hX e B hB six => ex ⟨X,hX,e.trans eq,B,hB,six⟩
  exact ⟨Q,hQ,best.mx,Or.inl (SixReduction.four_only G best)⟩
