import AFTD.Prelude
import AFTD.Kb.Tcs.BipartitePartitionFourOrSix
import AFTD.Kb.Tcs.BipartiteBalancedBlockUniqueExit
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# bipartite_optimal_partition_separation

Topic: graphs   Node: 9d1760d43a5b

Provenance: original. Related work: OP-3897, arXiv:2612.27174 section 6. The paper treats approximate and restricted exact decompositions of complete bipartite orientations. This is a path-preserving separation theorem even for incomplete underlying graphs with prescribed pairs of twins. See IN-3425 and the session 5 cycle separation note.

Let E be a finite type of directed arcs. Give E and the vertex type V decidable equality, and let s and t give the two endpoints of each arc. The assumptions TwinBoard s t side M and Pairing side M mean that arcs go between the two Boolean sides without parallel or opposite arcs, M is a symmetric irreflexive matching of vertices on side false, and matched vertices have identical undirected neighbor sets. Let P be an arbitrary multiset of finite arc sets. Assume Part s t P, i.e. P covers every arc exactly once with nonempty blocks separately balanced in incoming and outgoing arc counts at every vertex. Assume also that for every R satisfying Part s t R the number of blocks of R is at most the number of blocks of P. These are the only assumptions on P. In particular there is no saturation or secondary optimality hypothesis involving M. Then there exists Q satisfying Part s t Q with the same number of blocks as P and with Keeps s t M P Q. This last condition says that any two arcs a,b in a common block of P with t(a)=s(b) and endpoints s(a),t(b) paired by M in either order remain in a common block of Q. Moreover for every block B of Q of size greater than four and every ordered pair i,j in M, if B is incident to i then B is not incident to j. Incidence means that some arc of B has the vertex as either endpoint.
-/

namespace SixReduction.Mated
open Finset
variable {E V : Type} [DecidableEq E] [DecidableEq V]
  {s t : E → V} {side : V → Bool} {M : V → V → Prop} {P R F : Multiset (Finset E)}
  {B T U W X Y : Finset E} {a b c d f : E} {i j z : V}

structure Pairing (side : V → Bool) (M : V → V → Prop) : Prop where
  row : ∀ {i j}, M i j → side i = false
  symm : ∀ {i j}, M i j → M j i
  ne : ∀ {i j}, M i j → i ≠ j
  uniq : ∀ {i j z}, M i j → M i z → j = z

def Incident (s t : E → V) (B : Finset E) (i : V) :=
  ∃ e ∈ B, s e = i ∨ t e = i

def Together (P : Multiset (Finset E)) (a b : E) :=
  ∃ B ∈ P, a ∈ B ∧ b ∈ B

def Keeps (s t : E → V) (M : V → V → Prop) (P Q : Multiset (Finset E)) :=
  ∀ a b, t a = s b → (M (s a) (t b) ∨ M (t b) (s a)) →
    Together P a b → Together Q a b

omit [DecidableEq E] [DecidableEq V] in
lemma Keeps.rev {Q : Multiset (Finset E)} (h : Keeps s t M P Q) : Keeps t s M P Q := by
  rintro a b ab m ⟨B,hB,ha,hb⟩
  obtain ⟨T,hT,hb',ha'⟩ := h b a ab.symm m.symm ⟨B,hB,hb,ha⟩
  exact ⟨T,hT,ha',hb'⟩

omit [DecidableEq E] [DecidableEq V] in
lemma Keeps.trans {Q : Multiset (Finset E)} (h : Keeps s t M P Q)
    (k : Keeps s t M Q R) : Keeps s t M P R :=
  fun a b e m h0 => k a b e m (h a b e m h0)

structure Opt (s t : E → V) (M : V → V → Prop) (P : Multiset (Finset E)) : Prop where
  part : Part s t P
  mx : ∀ Q, Part s t Q → Q.card ≤ P.card
  sat : ∀ Q, Part s t Q → Q.card = P.card → Keeps s t M P Q → Keeps s t M Q P

lemma Opt.rev (h : Opt s t M P) : Opt t s M P :=
  ⟨h.part.rev,fun Q p => h.mx Q p.rev,fun Q p e k => (h.sat Q p.rev e k.rev).rev⟩

lemma Opt.change (h : Opt s t M (B ::ₘ T ::ₘ R))
    (next : Part s t (X ::ₘ Y ::ₘ R))
    (kept : Keeps s t M (B ::ₘ T ::ₘ R) (X ::ₘ Y ::ₘ R)) :
    Opt s t M (X ::ₘ Y ::ₘ R) := by
  have size : (X ::ₘ Y ::ₘ R).card = (B ::ₘ T ::ₘ R).card := by simp
  refine ⟨next,fun Q hq => size.symm ▸ h.mx Q hq,?_⟩
  intro Q p e k
  exact (h.sat Q p (e.trans size) (kept.trans k)).trans kept

lemma same_block (h : Part s t P) (hB : B ∈ P) (hT : T ∈ P)
    (ha : a ∈ B) (ha' : a ∈ T) : B = T := by
  obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem hB
  rcases Multiset.mem_cons.mp hT with e|e
  · exact e.symm
  obtain ⟨Q,rfl⟩ := Multiset.exists_cons_of_mem e
  exact (disjoint_left.mp (separated h) ha ha').elim

structure TwinBoard (s t : E → V) (side : V → Bool) (M : V → V → Prop) : Prop where
  cross : ∀ a, side (s a) ≠ side (t a)
  uniq : ∀ a b, s a = s b → t a = t b → a = b
  noRev : ∀ a b, s a = t b → t a = s b → False
  near : ∀ i j z, M i j → (∃ e, (s e = j ∧ t e = z) ∨ (s e = z ∧ t e = j)) →
    ∃ e, (s e = i ∧ t e = z) ∨ (s e = z ∧ t e = i)

omit [DecidableEq E] [DecidableEq V] in
lemma TwinBoard.rev (G : TwinBoard s t side M) : TwinBoard t s side M := by
  refine ⟨fun a => (G.cross a).symm,fun a b h k => G.uniq a b k h,
    fun a b h k => G.noRev a b k h,?_⟩
  rintro i j z m ⟨e,he⟩
  obtain ⟨f,hf⟩ := G.near i j z m ⟨e,by tauto⟩
  exact ⟨f,by tauto⟩

omit [DecidableEq E] [DecidableEq V] in
lemma twinsOfFull (G : Board s t side) (mt : Pairing side M) : TwinBoard s t side M := by
  refine ⟨G.cross,G.uniq,G.noRev,?_⟩
  rintro i j z m ⟨e,h⟩
  apply G.full
  have e1 := G.cross e
  have e2 := mt.row m
  have e3 := mt.row (mt.symm m)
  grind

lemma TwinBoard.three (G : TwinBoard s t side M) (ne : B.Nonempty)
    (bal : Balanced s t B) : 3 ≤ B.card := by
  obtain ⟨a,ha⟩ := ne
  obtain ⟨b,hb,ab⟩ := bal.next ha
  obtain ⟨c,hc,bc⟩ := bal.next hb
  have p : a ≠ b := fun e => G.cross b (congrArg side (ab.symm.trans (congrArg t e)))
  have q : a ≠ c := fun e => G.noRev a b ((congrArg s e).trans bc.symm) ab
  have r : b ≠ c := fun e => G.cross c (congrArg side (bc.symm.trans (congrArg t e)))
  have sub : ({a,b,c} : Finset E) ⊆ B := by simp [insert_subset_iff,ha,hb,hc]
  simpa [p,q,r] using card_le_card sub

structure Frame (s t : E → V) (B W : Finset E) (a d : E) : Prop where
  sub : W ⊆ B
  ha : a ∈ B
  hd : d ∈ B
  na : a ∉ W
  nd : d ∉ W
  beg : ∃ c ∈ W, s c = t d
  last : ∃ b ∈ W, t b = s a
  bal : ∀ v, flow s t W v = (if t d = v then (1:ℤ) else 0) - (if s a = v then 1 else 0)
  len : W.card + 2 < B.card

lemma Opt.exit (h : Opt s t M (B ::ₘ R)) (ha : a ∈ B) (hb : b ∈ B)
    (e : s a = s b) : a = b :=
  bipartite_balanced_block_unique_exit h.part h.mx ha hb e

lemma Frame.min_size (F : Frame s t B W a d) (G : TwinBoard s t side M)
    (mt : Pairing side M) (mk : M (s a) (t d)) : 2 ≤ W.card := by
  obtain ⟨c,hc,sc⟩ := F.beg
  obtain ⟨b,hb,tb⟩ := F.last
  have ne : c ≠ b := by
    intro eq
    subst c
    exact G.cross b (by rw [sc,tb,mt.row mk,mt.row (mt.symm mk)])
  have sub : ({c,b} : Finset E) ⊆ W := by simp [insert_subset_iff,hc,hb]
  simpa [ne] using card_le_card sub

lemma Frame.outside (F : Frame s t B W a d) (G : TwinBoard s t side M)
    (mt : Pairing side M) (mk : M (s a) (t d)) (h : Opt s t M (B ::ₘ R))
    (hf : (s f = s a ∧ t f = s d) ∨ (s f = s d ∧ t f = s a)) :
    f ∉ B := by
  intro mem
  rcases hf with ⟨sf,tf⟩|⟨sf,tf⟩
  · have eq := h.exit mem F.ha sf
    subst f
    have ne : a ≠ d := fun eq => G.cross d (by rw [← congrArg s eq,mt.row mk,mt.row (mt.symm mk)])
    have na : a ∉ insert d W := by simp [ne,F.na]
    have sub : insert a (insert d W) ⊆ B :=
      insert_subset F.ha (insert_subset F.hd F.sub)
    have bal : Balanced s t (insert a (insert d W)) := by
      intro v
      have z := F.bal v
      unfold flow at z ⊢
      rw [sum_insert na,sum_insert F.nd,tf,z]
      omega
    have e := minimal h.part h.mx sub (insert_nonempty _ _) bal
    have l := F.len
    rw [← e,card_insert_of_notMem na,card_insert_of_notMem F.nd] at l
    omega
  · have e := h.exit mem F.hd sf
    exact mt.ne mk (tf.symm.trans (congrArg t e))


lemma unique_sum (h : Opt s t M (B ::ₘ R)) (sub : W ⊆ B)
    (ha : a ∈ W) (e : s a = i) :
    (∑ b ∈ W, (if s b = i then (1:ℤ) else 0)) = 1 := by
  rw [sum_eq_single_of_mem a ha,if_pos e]
  intro b hb ne
  exact if_neg (fun z => ne (h.exit (sub hb) (sub ha) (z.trans e.symm)))


lemma kept (G : TwinBoard s t side M) (mt : Pairing side M)
    (mk : M (s a) (t d)) (h : Opt s t M (B ::ₘ T ::ₘ R)) (w : Frame s t B W a d)
    (_mem : f ∈ T) (hf : (s f = s a ∧ t f = s d) ∨ (s f = s d ∧ t f = s a))
    (cov : ∀ e, e ∈ Y ↔ (e ∈ B ∨ e ∈ T) ∧ e ∉ X)
    (bx : ∀ e ∈ B, e ≠ d → (e ∈ X ↔ e ∈ W))
    (tx : ∀ e ∈ T, e ≠ f → (e ∈ X ↔ f ∉ X)) :
    Keeps s t M (B ::ₘ T ::ₘ R) (X ::ₘ Y ::ₘ R) := by
  rintro i j ij m ⟨C,hc,hi,hj⟩
  have mij := m.elim id (fun e => mt.symm e)
  have use_eq (ic : i ∈ B ∨ i ∈ T) (jc : j ∈ B ∨ j ∈ T) (z : i ∈ X ↔ j ∈ X) :
      Together (X ::ₘ Y ::ₘ R) i j := by
    by_cases e : i ∈ X
    · exact ⟨X,by simp,e,z.mp e⟩
    exact ⟨Y,by simp,(cov _).mpr ⟨ic,e⟩,(cov _).mpr ⟨jc,fun jx => e (z.mpr jx)⟩⟩
  have cross : side (t i) ≠ false := by rw [← mt.row mij]; exact (G.cross i).symm
  have cold : side (s d) ≠ false := by rw [← mt.row (mt.symm mk)]; exact G.cross d
  rcases Multiset.mem_cons.mp hc with eqC|other
  · subst C
    have nd : i ≠ d := fun e => cold ((congrArg side (congrArg s e.symm)).trans (mt.row mij))
    have nj : j ≠ d := by
      intro e
      subst j
      have eq := h.exit hi w.ha (mt.uniq (mt.symm mij) (mt.symm mk))
      subst i
      have sub : insert a (insert d W) ⊆ B := insert_subset w.ha (insert_subset w.hd w.sub)
      have no : a ∉ insert d W := by simp [nd,w.na]
      have bal : Balanced s t (insert a (insert d W)) := by
        intro v
        have z := w.bal v
        unfold flow at z ⊢
        rw [sum_insert no,sum_insert w.nd,z,ij]
        omega
      have eq := minimal h.part h.mx sub (insert_nonempty _ _) bal
      have len := w.len
      rw [← eq,card_insert_of_notMem no,card_insert_of_notMem w.nd] at len
      omega
    apply use_eq (Or.inl hi) (Or.inl hj)
    rw [bx i hi nd,bx j hj nj]
    have z := w.bal (t i)
    have l : t d ≠ t i := fun e =>
      cross ((congrArg side e.symm).trans (mt.row (mt.symm mk)))
    have r : s a ≠ t i := fun e => cross ((congrArg side e.symm).trans (mt.row mk))
    unfold flow at z
    rw [sum_sub_distrib,if_neg l,if_neg r] at z
    constructor
    · intro iw
      rw [unique_sum h.rev w.sub iw rfl] at z
      by_contra jw
      have emp : (∑ e ∈ W, if s e = t i then (1:ℤ) else 0) = 0 := by
        apply sum_eq_zero
        intro e he
        exact if_neg (fun (se : s e = t i) => jw (h.exit (w.sub he) hj (se.trans ij) ▸ he))
      omega
    · intro jw
      rw [unique_sum h w.sub jw ij.symm] at z
      by_contra iw
      have emp : (∑ e ∈ W, if t e = t i then (1:ℤ) else 0) = 0 := by
        apply sum_eq_zero
        intro e he
        exact if_neg (fun te => iw (h.rev.exit (w.sub he) hi te ▸ he))
      omega
  rcases Multiset.mem_cons.mp other with eqC|o
  · subst C
    have no : i ≠ f ∧ j ≠ f := by
      rcases hf with ⟨sf,tf⟩|⟨sf,tf⟩
      · constructor
        · intro e
          subst i
          rw [sf] at mij
          have eq := G.uniq j d (ij.symm.trans tf) (mt.uniq mij mk)
          exact disjoint_left.mp (separated h.part) w.hd (eq ▸ hj)
        · intro e
          subst j
          exact cross ((congrArg side (ij.trans sf)).trans (mt.row mk))
      · constructor
        · intro e
          subst i
          exact cross ((congrArg side tf).trans (mt.row mk))
        · intro e
          subst j
          rw [tf] at mij
          exact G.noRev i d (mt.uniq (mt.symm mij) mk) (ij.trans sf)
    exact use_eq (Or.inr hi) (Or.inr hj) ((tx i hi no.1).trans (tx j hj no.2).symm)
  exact ⟨C,Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem o),hi,hj⟩
lemma shorten_forward (G : TwinBoard s t side M) (mt : Pairing side M)
    (mk : M (s a) (t d)) (h : Opt s t M (B ::ₘ T ::ₘ R)) (w : Frame s t B W a d)
    (mem : f ∈ T) (sf : s f = s a) (tf : t f = s d) :
    False := by
  have nf : f ∉ insert d W := fun e => disjoint_left.mp (separated h.part)
    (insert_subset w.hd w.sub e) mem
  let X := insert f (insert d W)
  have sub : X ⊆ B ∪ T := insert_subset (mem_union_right _ mem)
    ((insert_subset w.hd w.sub).trans subset_union_left)
  have size : X.card = W.card + 2 := by
    dsimp [X]
    rw [card_insert_of_notMem nf,card_insert_of_notMem w.nd]
  have bal : Balanced s t X := by
    intro v
    have z := w.bal v
    unfold flow at z ⊢
    dsimp [X]
    rw [sum_insert nf,sum_insert w.nd,tf,sf,z]
    omega
  have len := w.len
  have minW := w.min_size G mt mk
  obtain ⟨Y,next,_,cov⟩ := replaceBlock h.part sub bal (by omega) (by omega)
  rw [Multiset.cons_swap] at next
  have sep := separated h.part
  have keep := kept G mt mk h w mem (Or.inl ⟨sf,tf⟩) cov (by
    intro e he ne
    have ef : e ≠ f := fun eq => disjoint_left.mp sep he (eq.symm ▸ mem)
    simp [X,ne,ef]) (by
    intro e he ne
    have off : e ∉ insert d W := fun z => disjoint_left.mp sep (insert_subset w.hd w.sub z) he
    simp [X,ne,off])
  obtain ⟨C,hC,fc,dc⟩ := h.sat _ next (by simp) keep f d tf (Or.inl (sf.symm ▸ mk))
    ⟨X,by simp,mem_insert_self _ _,by simp [X]⟩
  have eq := same_block h.part hC (B := C) (T := B) (by simp) dc w.hd
  exact disjoint_left.mp sep (eq ▸ fc) mem

lemma carry {p : E} (h : Opt s t M (B ::ₘ R)) (w : Frame s t B W a d)
    (guard : Guard s t F a d) (sf : s f = s d) (_tf : t f = s a)
    (sp : s p = s a) (sub : ∀ e ∈ Y, (e ∈ B ∧ e ∉ W) ∨ e = f)
    (ha : a ∈ Y) (G : TwinBoard s t side M) :
    Guard t s (Y ::ₘ F) d p := by
  obtain ⟨c,hc,sc⟩ := w.beg
  obtain ⟨b,hb,tb⟩ := w.last
  constructor
  · intro z hz
    rw [mark_rev,mark_more] at hz
    rw [mark_rev,mark_more,sp]
    rcases hz with hz|⟨e,he,se,te⟩
    · rcases guard.right z hz with alt|alt
      · exact Or.inl alt
      · exact Or.inr ⟨a,ha,rfl,alt.symm⟩
    · rcases sub e he with ⟨mem,off⟩|rfl
      · exact (off ((h.exit mem (w.sub hc) (se.trans sc.symm)).symm ▸ hc)).elim
      · exact (G.cross d (congrArg side (sf.symm.trans se))).elim
  · intro z hz
    rw [mark_rev,mark_more,sp] at hz
    rw [mark_rev,mark_more]
    rcases hz with hz|⟨e,he,se,te⟩
    · exact Or.inl (Or.inl (guard.left z hz))
    · rcases sub e he with ⟨mem,off⟩|rfl
      · exact (off ((h.rev.exit mem (w.sub hb) (te.trans tb.symm)).symm ▸ hb)).elim
      · exact Or.inr (se.symm.trans sf)

set_option maxHeartbeats 1000000 in
lemma transfer (G : TwinBoard s t side M) (mt : Pairing side M)
    (mk : M (s a) (t d)) (h : Opt s t M (B ::ₘ T ::ₘ (R + F))) (w : Frame s t B W a d)
    (guard : Guard s t F a d) (mem : f ∈ T) (sf : s f = s d) (tf : t f = s a) :
    ∃ (X Y : Finset E) (p : E), Opt t s M (X ::ₘ (R + (Y ::ₘ F))) ∧
      Frame t s X W d p ∧ Guard t s (Y ::ₘ F) d p ∧ M (t d) (s p) := by
  have sep := separated h.part
  have tt := h.part.2 T (by simp)
  have l := G.three tt.1 tt.2
  let X := insert d W ∪ T.erase f
  have sub : X ⊆ B ∪ T := union_subset_union (insert_subset w.hd w.sub) (erase_subset _ _)
  have dis : Disjoint (insert d W) (T.erase f) :=
    Disjoint.mono (insert_subset w.hd w.sub) (erase_subset _ _) sep
  have size : X.card = W.card + T.card := by
    dsimp [X]
    rw [card_union_of_disjoint dis,card_insert_of_notMem w.nd,card_erase_of_mem mem]
    omega
  have bal : Balanced s t X := by
    intro v
    have z := w.bal v
    have z' := tt.2 v
    have r : flow s t (T.erase f) v +
        ((if s f = v then (1:ℤ) else 0) - (if t f = v then 1 else 0)) = flow s t T v :=
      sum_erase_add T _ mem
    unfold flow at z z' r ⊢
    dsimp [X]
    rw [sum_union dis,sum_insert w.nd]
    rw [sf,tf] at r
    omega
  have len := w.len
  have minW := w.min_size G mt mk
  obtain ⟨Y,next,_,cov⟩ := replaceBlock h.part sub bal (by omega) (by omega)
  rw [Multiset.cons_swap] at next
  have keep := kept G mt mk h w mem (Or.inr ⟨sf,tf⟩) cov (by
    intro e he ne
    have off := disjoint_left.mp sep he
    simp [X,ne,off]) (by
    intro e he ne
    have off : f ∉ insert d W := fun z => disjoint_left.mp sep (insert_subset w.hd w.sub z) mem
    simpa [X,he,ne] using off)
  have o := h.change next keep
  obtain ⟨p,hp,fp⟩ := tt.2.next mem
  have sp : s p = s a := fp.symm.trans tf
  have pf : p ≠ f := fun eq => G.cross f (by rw [← congrArg s eq,← fp])
  have dp : d ∈ X := mem_union_left _ (mem_insert_self _ _)
  have pp : p ∈ X := mem_union_right _ (mem_erase.mpr ⟨pf,hp⟩)
  have ay : a ∈ Y := by
    refine (cov a).mpr ⟨Or.inl w.ha,?_⟩
    have ad : a ≠ d := fun eq => G.cross d (by rw [← congrArg s eq,mt.row mk,mt.row (mt.symm mk)])
    have at' := disjoint_left.mp sep w.ha
    simp [X,ad,w.na,at']
  have ys : ∀ e ∈ Y, (e ∈ B ∧ e ∉ W) ∨ e = f := by
    intro e he
    obtain ⟨k,off⟩ := (cov e).mp he
    rcases k with k|k
    · exact Or.inl ⟨k,fun m => off (mem_union_left _ (mem_insert_of_mem m))⟩
    · exact Or.inr (Classical.byContradiction fun ne => off (mem_union_right _ (mem_erase.mpr ⟨ne,k⟩)))
  refine ⟨X,Y,p,?_,?_,carry h w guard sf tf sp ys ay G,by rw [sp]; exact mt.symm mk⟩
  · rw [Multiset.add_cons]
    exact o.rev
  obtain ⟨c,hc,sc⟩ := w.beg
  obtain ⟨b,hb,tb⟩ := w.last
  refine ⟨fun _ he => mem_union_left _ (mem_insert_of_mem he),dp,pp,w.nd,
    fun he => disjoint_left.mp sep (w.sub he) hp,
    ⟨b,hb,tb.trans sp.symm⟩,⟨c,hc,sc⟩,?_,by omega⟩
  intro v
  have z := w.bal v
  unfold flow at z ⊢
  rw [sum_sub_distrib] at z ⊢
  rw [sp]
  omega

lemma shorten (n : ℕ) (G : TwinBoard s t side M) (mt : Pairing side M)
    (mk : M (s a) (t d)) (h : Opt s t M (B ::ₘ (R + F))) (w : Frame s t B W a d)
    (guard : Guard s t F a d) (bound : R.card < n) : False := by
  induction n generalizing s t B R F a d with
  | zero => omega
  | succ n ih =>
    obtain ⟨f,hf⟩ := G.near _ _ (s d) mk ⟨d,Or.inr ⟨rfl,rfl⟩⟩
    have off := w.outside G mt mk h hf
    have pos : 0 < occ (R + F) f := by
      have e := h.part.1 f
      rw [occ_cons,if_neg off] at e
      omega
    rcases hf with ⟨sf,tf⟩|⟨sf,tf⟩
    · obtain ⟨T,hT,mem⟩ := occ_pos.mp pos
      obtain ⟨Q,e⟩ := Multiset.exists_cons_of_mem hT
      rw [e] at h
      exact shorten_forward G mt mk h w mem sf tf
    · have ok : 0 < occ R f := by
        rw [occ_add] at pos
        by_contra! bad
        obtain ⟨e,he,se,te⟩ := guard.left (s d) ⟨f,by omega,sf,tf⟩
        have eq := G.uniq e d se te
        subst e
        have z := h.part.1 d
        rw [occ_cons,if_pos w.hd,occ_add] at z
        omega
      obtain ⟨T,hT,mem⟩ := occ_pos.mp ok
      obtain ⟨Q,rfl⟩ := Multiset.exists_cons_of_mem hT
      rw [Multiset.cons_add] at h
      obtain ⟨X,Y,p,new,fr,gd,mk'⟩ := transfer G mt mk h w guard mem sf tf
      rw [Multiset.card_cons] at bound
      exact ih G.rev mk' new fr gd (by omega)

lemma shorten_start (G : TwinBoard s t side M) (mt : Pairing side M)
    (mk : M (s a) (t d)) (h : Opt s t M (B ::ₘ R)) (w : Frame s t B W a d) :
    False := by
  have gd : Guard s t (0 : Multiset (Finset E)) a d := by
    constructor <;> simp [Mark,occ]
  exact shorten (R.card+1) G mt mk (by simpa using h : Opt s t M (B ::ₘ (R + 0))) w gd
    (Nat.lt_succ_self _)

lemma no_adj (G : TwinBoard s t side M) (mt : Pairing side M)
    (h : Opt s t M (B ::ₘ R)) (len : 4 < B.card) (ha : a ∈ B) (hd : d ∈ B)
    (ad : t a = s d) (mk : M (s a) (t d)) : False := by
  have bal := (h.part.2 B (by simp)).2
  obtain ⟨p,hp,dp⟩ := bal.next hd
  obtain ⟨q,hq,aq⟩ := bal.rev.next ha
  have k : M (s p) (t q) := by rw [← dp,← aq]; exact mt.symm mk
  have ax : a ≠ d := fun eq => G.cross d (by rw [← congrArg s eq,mt.row mk,mt.row (mt.symm mk)])
  have px : p ≠ a := fun eq => mt.ne mk ((congrArg s eq.symm).trans dp.symm)
  have pd : p ≠ d := fun eq => G.cross d (by rw [dp,eq])
  have qd : q ≠ d := fun eq => mt.ne mk (aq.trans (congrArg t eq))
  have qa : q ≠ a := fun eq => G.cross a (by rw [aq,eq])
  have size : ({a,d} : Finset E).card = 2 := by simp [ax]
  have fr : Frame s t B {a,d} p q := by
    refine ⟨by simp [insert_subset_iff,ha,hd],hp,hq,by simp [px,pd],by simp [qa,qd],
      ⟨a,by simp,aq⟩,⟨d,by simp,dp⟩,?_,by omega⟩
    intro v
    have no : a ∉ ({d} : Finset E) := by simp [ax]
    unfold flow
    rw [sum_insert no,sum_singleton,ad,dp,aq]
    omega
  exact shorten_start G mt k h fr
lemma endpoints (h : Opt s t M (B ::ₘ R)) (sub : W ⊆ B)
    (ha : a ∈ W) (hd : d ∈ W) (ne : s a ≠ t d)
    (bal : ∀ v, flow s t W v = (if s a = v then (1:ℤ) else 0) -
      (if t d = v then 1 else 0)) : ∀ e ∈ W, s e ≠ t d ∧ t e ≠ s a := by
  intro e he
  constructor
  · intro se
    have z := bal (t d)
    unfold flow at z
    rw [sum_sub_distrib,unique_sum h sub he se,unique_sum h.rev sub hd rfl,if_neg ne,
      if_pos rfl] at z
    omega
  · intro te
    have z := bal (s a)
    unfold flow at z
    rw [sum_sub_distrib,unique_sum h sub ha rfl,unique_sum h.rev sub he te,if_neg ne.symm,
      if_pos rfl] at z
    omega

lemma build_path (n : ℕ) (h : Opt s t M (B ::ₘ R)) (sub : W ⊆ B)
    (ha : a ∈ W) (hd : d ∈ W) (hc : c ∈ B) (miss : c ∉ W)
    (bal : ∀ v, flow s t W v = (if s a = v then (1:ℤ) else 0) -
      (if t d = v then 1 else 0))
    (bound : B.card < W.card + n) :
    ∃ (U : Finset E) (b : E), U ⊆ B ∧ a ∈ U ∧ b ∈ U ∧ c ∉ U ∧ t b = s c ∧
      ∀ v, flow s t U v = (if s a = v then (1:ℤ) else 0) - (if s c = v then 1 else 0) := by
  induction n generalizing W d with
  | zero =>
    have := card_le_card sub
    omega
  | succ n ih =>
    by_cases e : t d = s c
    · exact ⟨W,d,sub,ha,hd,miss,e,by simpa [e] using bal⟩
    have ne : s a ≠ t d := by
      intro same
      have eq := minimal h.part h.mx sub ⟨a,ha⟩ (fun v => by rw [bal v,same,sub_self])
      exact miss (eq.symm ▸ hc)
    obtain ⟨f,hf,df⟩ := (h.part.2 B (by simp)).2.next (sub hd)
    have fresh : f ∉ W := fun hw => (endpoints h sub ha hd ne bal f hw).1 df.symm
    have cf : c ≠ f := fun q => e (df.trans (congrArg s q.symm))
    refine ih (insert_subset hf sub) (mem_insert_of_mem ha) (mem_insert_self f W)
      (by simp [cf,miss]) ?_ ?_
    · intro v
      have z := bal v
      unfold flow at z ⊢
      rw [sum_insert fresh,z,df]
      omega
    · rw [card_insert_of_notMem fresh]
      omega

lemma separate (G : TwinBoard s t side M) (mt : Pairing side M)
    (h : Opt s t M (B ::ₘ R)) (len : 4 < B.card) (ha : a ∈ B) (hb : b ∈ B)
    (pair : M (s a) (s b)) : False := by
  have bal := (h.part.2 B (by simp)).2
  obtain ⟨d,hd,db⟩ := bal.rev.next hb
  have mk : M (s a) (t d) := by rw [← db]; exact pair
  have ab : a ≠ b := fun e => mt.ne pair (congrArg s e)
  obtain ⟨W,c,sub,bw,cw,na,tc,flowW⟩ :=
    build_path (B.card+1) h (singleton_subset_iff.mpr hb) (mem_singleton_self b)
      (mem_singleton_self b) ha (by simp [ab]) (by intro v; simp only [flow, sum_singleton]) (by omega)
  have ne : s b ≠ t c := fun e => mt.ne pair (tc.symm.trans e.symm)
  have nd : d ∉ W := fun dw =>
    (endpoints h sub bw cw ne (by rw [tc]; exact flowW) d dw).2 db.symm
  have ad : a ≠ d := fun eq => G.cross d (by rw [← congrArg s eq,mt.row mk,mt.row (mt.symm mk)])
  have off : a ∉ insert d W := by simp [ad,na]
  have long : W.card + 2 < B.card := by
    have ss := insert_subset ha (insert_subset hd sub)
    by_contra! le
    have eq := eq_of_subset_of_card_le ss (by
      rw [card_insert_of_notMem off,card_insert_of_notMem nd]
      exact le)
    have z := bal (t a)
    have f := flowW (t a)
    rw [← eq] at z
    unfold flow at f z
    rw [sum_insert off,sum_insert nd] at z
    rw [db] at f
    have adj : t a = s d := by
      by_contra n
      rw [if_neg (Ne.symm n),if_pos rfl] at z
      omega
    exact no_adj G mt h len ha hd adj mk
  have fr : Frame s t B W a d :=
    ⟨sub,ha,hd,na,nd,⟨b,bw,db⟩,⟨c,cw,tc⟩,by rw [← db]; exact flowW,long⟩
  exact shorten_start G mt mk h fr

lemma leave (bal : Balanced s t B) (m : Incident s t B i) : ∃ e ∈ B, s e = i := by
  obtain ⟨f,hf,sf|tf⟩ := m
  · exact ⟨f,hf,sf⟩
  obtain ⟨e,he,fe⟩ := bal.next hf
  exact ⟨e,he,fe.symm.trans tf⟩

variable [Fintype E]

open scoped Classical in
noncomputable def links (s t : E → V) (M : V → V → Prop) (P : Multiset (Finset E)) :=
  (univ : Finset (E × E)).filter fun x =>
    t x.1 = s x.2 ∧ (M (s x.1) (t x.2) ∨ M (t x.2) (s x.1)) ∧ Together P x.1 x.2

omit [DecidableEq E] in
lemma keeps_iff {Q : Multiset (Finset E)} :
    Keeps s t M P Q ↔ links s t M P ⊆ links s t M Q := by
  classical
  constructor
  · intro h x hx
    obtain ⟨u,e,m,hx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨u,e,m,h x.1 x.2 e m hx⟩
  intro h a b e p hp
  have mem : (a,b) ∈ links s t M P := mem_filter.mpr ⟨mem_univ _,e,p,hp⟩
  exact (mem_filter.mp (h mem)).2.2.2

lemma saturate (M : V → V → Prop)
    (valid : Part s t P) (mx : ∀ Q, Part s t Q → Q.card ≤ P.card) :
    ∃ Q, Opt s t M Q ∧ Keeps s t M P Q ∧ Q.card = P.card := by
  obtain ⟨Q,⟨p,sz,k⟩,best⟩ := SixReduction.maximum
    (fun Q => Part s t Q ∧ Q.card = P.card ∧ Keeps s t M P Q)
    (fun Q => (links s t M Q).card) (Fintype.card (E × E))
    ⟨P,valid,rfl,fun _ _ _ _ h => h⟩ (fun _ _ => card_le_univ _)
  refine ⟨Q,⟨p,fun T ht => (mx T ht).trans_eq sz.symm,?_⟩,k,sz⟩
  intro T ht e z
  have le := best T ⟨ht,e.trans sz,k.trans z⟩
  have eq := eq_of_subset_of_card_le (keeps_iff.mp z) le
  exact keeps_iff.mpr eq.symm.subset
omit [Fintype E] in
lemma Opt.no_pair
    (G : TwinBoard s t side M) (mt : Pairing side M) (h : Opt s t M P) :
    ∀ B ∈ P, 4 < B.card → ∀ i j, M i j → Incident s t B i → ¬ Incident s t B j := by
  intro B mem len i j mk mi mj
  obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem mem
  have bal := (h.part.2 B (by simp)).2
  obtain ⟨a,ha,sa⟩ := SixReduction.Mated.leave bal mi
  obtain ⟨b,hb,sb⟩ := SixReduction.Mated.leave bal mj
  exact SixReduction.Mated.separate G mt h len ha hb (by rw [sa,sb]; exact mk)

end SixReduction.Mated

open SixReduction SixReduction.Mated Finset in
theorem bipartite_optimal_partition_separation {E V : Type} [Fintype E] [DecidableEq E]
    [DecidableEq V] {s t : E → V} {side : V → Bool} {M : V → V → Prop}
    {P : Multiset (Finset E)} (G : TwinBoard s t side M) (mt : Pairing side M)
    (valid : Part s t P) (mx : ∀ Q, Part s t Q → Q.card ≤ P.card) :
    ∃ Q, Part s t Q ∧ Q.card = P.card ∧ Keeps s t M P Q ∧
      ∀ B ∈ Q, 4 < B.card → ∀ i j, M i j → Incident s t B i → ¬ Incident s t B j := by
  obtain ⟨Q,h,k,sz⟩ := SixReduction.Mated.saturate M valid mx
  exact ⟨Q,h.part,sz,k,h.no_pair G mt⟩
