import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteHexagonHalfWidth
import AFTD.Kb.Tcs.BipartiteFreeHexagonSlide
import AFTD.Kb.Tcs.BipartiteSixLinkRepairOfTwelveCells
import AFTD.Kb.Tcs.BipartiteTilingOfOverlappingExtensions
import AFTD.Kb.Tcs.BipartiteMobileHexagonThreeRows
import AFTD.Kb.Tcs.BipartitePackingSeparateThree
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# bipartite_packing_pair_agreement

Topic: graphs   Node: b39b723cd6e9

Provenance: original. Related work: OP-3897. Motivated by arXiv:2612.27174 section 6. Session 6, IN-3520. See state/campaigns/brualdi_shen_eulerian_bipartite_four_cycles_agreement.md.

In any m by n Boolean matrix A take three distinct rows d,o,e. Omit the cells on d,o in any common set Q of columns. Given an alternating rectangle packing L on the remaining board (Fits A {d,o} e Q L), there is a packing F reachable by additions and one-cell replacements (Grow A {d,o} e Q L F), satisfying Fits A {d,o} e Q F and having at least as many tiles. At the end all initial tiles using d and o together remain, meaning PairTiles d o L is a subset of PairTiles d o F. For every Boolean g, rows a,b,x and columns p,q,y giving a free directed hexagon (Six A F g a b x p q y) such that each site of Ring a b x p q y is Admissible {d,o} e Q, if a=d then RestrictPair A F d o g b x p y holds and if a=o then RestrictPair A F o d g b x p y holds. For a=d this means neither b nor x is o, there are adjacent donors at p and y with signs g and its opposite respectively, and the two rows agree throughout the component of the extra edge p,y. Include that edge and all horizontal tile pairs on these two rows. Every vertex in the component has at least two distinct neighbors. At each of p,y both rows have the specified sign and a tile using o there has another column distinct from both p and y with the opposite sign on both rows. For a=o interchange d and o.
-/

namespace LinkSquare.Paving.Trident
open DistantSwitch Finset LinkSquare.Paving.Slide LinkSquare.Paving.Stride
variable {m n : ℕ} {A : Fin m → Fin n → Bool} {a b x h d o : Fin m} {p q y v : Fin n}
  {F L G : Layout m n} {T : Pane m n} {g : Bool} {U : Fin m → Fin n → Prop}

def PairTiles (d o : Fin m) (L : Layout m n) : Layout m n :=
  L.filter fun B => (d = B.1 ∨ d = B.2.1) ∧ (o = B.1 ∨ o = B.2.1)

def Up (A : Fin m → Fin n → Bool) (U : Fin m → Fin n → Prop) (d o : Fin m)
    (F L : Layout m n) : Prop := Travel A U F L ∧ PairTiles d o F ⊆ PairTiles d o L

structure Cage (A : Fin m → Fin n → Bool) (U : Fin m → Fin n → Prop) (d o : Fin m)
    (F : Layout m n) : Prop where
  ne : d ≠ o
  top : ∀ ⦃L⦄, Up A U d o F L → PairTiles d o L ⊆ PairTiles d o F
  donor : ∀ ⦃L⦄, Up A U d o F L → ∀ ⦃g a b x p q y⦄, Frame A U L g a b x p q y →
    (a = d ∨ a = o ∨ b = d ∨ b = o) → ∃ T ∈ L, Appears T x p
  hit : ∀ ⦃L⦄, Up A U d o F L → ∀ ⦃g a b x p q y⦄, Frame A U L g a b x p q y →
    a = d ∨ a = o ∨ b = d ∨ b = o ∨ x = d ∨ x = o

lemma pair_tiles_symm (d o : Fin m) (L : Layout m n) : PairTiles d o L = PairTiles o d L := by
  ext B
  simp only [PairTiles,mem_filter]
  tauto

lemma Up.symm (r : Up A U d o F L) : Up A U o d F L :=
  ⟨r.1,by rw [pair_tiles_symm o d,pair_tiles_symm o d]; exact r.2⟩

lemma Cage.symm (c : Cage A U d o F) : Cage A U o d F := by
  refine ⟨c.ne.symm,?_,?_,?_⟩
  · intro L r
    rw [pair_tiles_symm o d,pair_tiles_symm o d]
    exact c.top r.symm
  · intro L r g a b x p q y f h
    exact c.donor r.symm f (by tauto)
  · intro L r g a b x p q y f
    have := c.hit r.symm f
    tauto

lemma up_go (r : Up A U d o F L) (f : Frame A U L g a b x p q y) (u : A x p = g)
    (l : T ∈ L) (e : Appears T x p) (marked : a = d ∨ a = o ∨ b = d ∨ b = o) :
    Up A U d o F (insert (x,b,p,q) (L.erase T)) := by
  refine ⟨(go r.1 f u l e).1,?_⟩
  intro B w
  obtain ⟨lb,bd,bo⟩ := mem_filter.mp (r.2 w)
  refine mem_filter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨?_,lb⟩),bd,bo⟩
  rintro rfl
  rcases marked with m|m|m|m
  · exact f.six.fap _ l ⟨m.symm ▸ bd,e.2⟩
  · exact f.six.fap _ l ⟨m.symm ▸ bo,e.2⟩
  · exact f.six.fbp _ l ⟨m.symm ▸ bd,e.2⟩
  · exact f.six.fbp _ l ⟨m.symm ▸ bo,e.2⟩


private lemma both_walk (c : Cage A U d o F)
    (r : Up A U d o F L) (f : Frame A U L g d o x p q y)
    {D : Finset (Fin n)} (ad : Passed A L d o g D)
    (fresh : q ∉ D) (k : ℕ) (small : n < D.card + k) : False := by
  induction k generalizing L d o x q y g D with
  | zero =>
    have sz := Finset.card_le_univ D
    rw [Fintype.card_fin] at sz
    omega
  | succ k ih =>
    obtain ⟨T,l,e⟩ := c.donor r f.rot (.inr (.inl rfl))
    by_cases s : A d q = g
    · obtain ⟨h,v,al,hq,av,hv⟩ := open_tile f.law l e
      have hit := f.rot.pivot s l e al hq av hv
      have next : Frame A U (insert (d,x,q,y) (L.erase T)) (!g) o d h p v q :=
        hit.rot.rot.flip
      have reached := up_go r f.rot s l e (.inr (.inl rfl))
      have na : A d v = (!g) := by rw [← s]; exact Bool.eq_not_iff.mpr al.2.2.symm
      have fr : v ∉ insert q D := by
        intro vt
        exact fresh ((ad v ((mem_insert.mp vt).resolve_left al.ne.2.1.symm) _ l q).2 na av e)
      have sm : n < (insert q D).card + k := by rw [card_insert_of_notMem fresh]; omega
      exact ih c.symm reached.symm next (next_set ad f.six s (erase_subset T L)) fr sm
    · have reached := up_go r f.rot.flip (Bool.eq_not_iff.mpr s) l e (.inr (.inr (.inr rfl)))
      have marked : (d,o,q,p) ∈ PairTiles d o (insert (d,o,q,p) (L.erase T)) :=
        mem_filter.mpr ⟨mem_insert_self _ _,.inl rfl,.inr rfl⟩
      have old := r.2 (c.top reached marked)
      exact f.six.fbp _ (mem_filter.mp old).1 ⟨.inr rfl,.inr rfl⟩

lemma not_both (c : Cage A U d o F)
    (r : Up A U d o F L) (f : Frame A U L g d o x p q y) : False :=
  both_walk c r f (D := ∅) (by simp [Passed]) (by simp) (n+1) (by simp)


lemma away (c : Cage A U d o F) (r : Up A U d o F L)
    (f : Frame A U L g d b x p q y) : b ≠ o ∧ x ≠ o := by
  constructor
  · rintro rfl
    exact not_both c r f
  · rintro rfl
    exact not_both c r f.rot.rot.flip

def Still (d o : Fin m) (J L : Layout m n) :=
  ∀ T i u, (i = d ∨ i = o) → Appears T i u → (T ∈ J ↔ T ∈ L)

variable {J : Layout m n} {I R : Finset (Fin m)}

lemma Still.refl (d o : Fin m) (J : Layout m n) : Still d o J J :=
  fun _ _ _ _ _ => Iff.rfl

lemma Still.trans (u : Still d o J L) (w : Still d o L G) : Still d o J G :=
  fun B i t m e => (u B i t m e).trans (w B i t m e)

def Arrive (A : Fin m → Fin n → Bool) (U : Fin m → Fin n → Prop) (d o : Fin m)
    (F J : Layout m n) (g : Bool) (p y : Fin n) (I : Finset (Fin m)) : Prop :=
  ∃ L, Up A U d o F L ∧ Still d o J L ∧
    ∃ b x q, Frame A U L g d b x p q y ∧ A x p ≠ g ∧ x ∉ I

def Seen (A : Fin m → Fin n → Bool) (L : Layout m n) (o : Fin m)
    (g : Bool) (p y : Fin n) (R : Finset (Fin m)) : Prop :=
  ∀ i ∈ R, ∀ T ∈ L, ∀ j, j ≠ o →
    (A i p = (!g) → Appears T i p → Appears T j p → j ∈ R) ∧
    (A i y = g → Appears T i y → Appears T j y → j ∈ R)

lemma continue_seen (s : Seen A L o g p y R) (f : Frame A U L g d b x p q y)
    (u : A x p = g) (T : Pane m n) :
    Seen A (insert (x,b,p,q) (L.erase T)) o (!g) y p (insert x R) := by
  have ⟨_,_,_,_,qy,py⟩ := f.ne
  intro i hi B lb j ne
  simp only [Bool.not_not]
  rcases mem_insert.mp lb with rfl|k
  · constructor
    · intro _ e
      exact (e.2.elim py.symm qy.symm).elim
    · intro v e h
      rcases h.1 with rfl|rfl
      · exact mem_insert_self _ _
      rcases e.1 with rfl|rfl
      · grind
      exact hi
  · have l := mem_of_mem_erase k
    rcases mem_insert.mp hi with rfl|iR
    · constructor
      · intro _ e
        exact (f.six.fxy _ l e).elim
      · intro v
        grind
    have z := s i iR B l j ne
    exact ⟨fun w e h => mem_insert_of_mem (z.2 w e h),fun w e h => mem_insert_of_mem (z.1 w e h)⟩

lemma inside (c : Cage A U d o F) (r : Up A U d o F L)
    (f : Frame A U L g d b x p q y)
    (keep : Still d o J L) (s : Seen A L o g p y R) (fresh : x ∉ R)
    (small : I ⊆ R) (k : ℕ) (fuel : m < R.card + k) :
    Arrive A U d o F J g p y I ∨ Arrive A U d o F J (!g) y p I := by
  induction k generalizing L b x p q y g R with
  | zero =>
    have sz := card_le_univ R
    rw [Fintype.card_fin] at sz
    omega
  | succ k ih =>
    by_cases z : A x p = g
    · obtain ⟨B,l,e⟩ := c.donor r f (.inl rfl)
      obtain ⟨h,v,al,hp,xv,hv⟩ := open_tile f.law l e
      have w := up_go r f z l e (.inl rfl)
      have t := f.pivot z l e al hp xv hv
      have ⟨bo,xo⟩ := away c r f
      have ho := (away c w t).1
      have ⟨db,_,dx,_⟩ := f.ne
      have dh := t.ne.1
      have xh := al.ne.1
      have rest : Still d o J (insert (x,b,p,q) (L.erase B)) := by
        apply keep.trans
        intro D i u mi ap
        have ai := ap.1
        have dn : D ≠ (x,b,p,q) := by
          rintro rfl
          change i = x ∨ i = b at ai
          grind only
        have dn' : D ≠ B := by
          rintro rfl
          have ex := e.1
          have eh := hp.1
          grind only
        simp [dn,dn']
      have hp' : A h p = (!g) := by rw [← z]; exact Bool.eq_not_iff.mpr al.1.symm
      have ff : h ∉ insert x R := by
        intro m0
        exact fresh ((s h ((mem_insert.mp m0).resolve_left xh.symm) B l x xo).1 hp' hp e)
      have fuel' : m < (insert x R).card + k := by rw [card_insert_of_notMem fresh]; omega
      have path := ih w t.rot.rot.flip rest (continue_seen s f z B) ff
        (small.trans (subset_insert _ _)) fuel'
      rw [Bool.not_not] at path
      exact path.symm
    · exact .inl ⟨_,r,keep,_,_,_,f,z,fun i => fresh (small i)⟩

lemma at_end (c : Cage A U d o F) (r : Up A U d o F L)
    (f : Frame A U L g d b x p q y) (z : A x p ≠ g)
    (l : T ∈ L) (e : Appears T x p) (al : Alt A x h p v)
    (hp : Appears T h p) (xv : Appears T x v) (hv : Appears T h v) : h = o := by
  have u := Bool.eq_not_iff.mpr z
  have w := up_go r f.flip u l e (.inr (.inr (.inl rfl)))
  have t := f.flip.pivot u l e al hp xv hv
  have h' := c.hit w t
  have ⟨bo,xo⟩ := away c r f
  have ⟨db,_,dx,_⟩ := f.ne
  have dh := (fourth f l hp).1
  grind only

lemma to_first (c : Cage A U d o F) (r : Up A U d o F L)
    (f : Frame A U L g d b x p q y) : Arrive A U d o F L g p y ∅ := by
  rcases inside c r f (Still.refl d o L) (R := ∅) (by simp [Seen]) (by simp)
      (I := ∅) (by simp) (m+1) (by simp) with w|⟨M,rm,km,i,j,v,t,z,_⟩
  · exact w
  obtain ⟨B,l,e⟩ := c.donor rm t (.inl rfl)
  obtain ⟨h,u,al,hp,xv,hv⟩ := open_tile t.law l e
  have eq := at_end c rm t z l e al hp xv hv
  subst h
  have start := t.rot.rot.flip
  rw [Bool.not_not] at start
  have init : Seen A M o g p y {j} := by
    intro a aj D ld b ne
    have ja := mem_singleton.mp aj
    subst a
    constructor
    · intro _ d
      exact (start.six.fbp _ ld d).elim
    · intro _ d k
      have de := t.law.2 _ ld _ l _ _ d e
      subst D
      have dj := e.1
      have oo := hp.1
      have bj := k.1
      have no := al.ne.1
      rw [mem_singleton]
      grind only
  rcases inside c rm start km init (by simpa using t.ne.2.1) (Subset.refl _)
      (m+1) (by simp; omega) with ⟨G,w,s,a,b,u',f',sign,_⟩|⟨G,w,s,a,b,u',f',sign,out⟩
  · exact ⟨_,w,s,_,_,_,f',sign,by simp⟩
  have lb := (s _ _ _ (.inr rfl) hp).mp ((km _ _ _ (.inr rfl) hp).mpr l)
  obtain ⟨D,l',e'⟩ := c.donor w f' (.inl rfl)
  obtain ⟨h',t',al',hp',xv',hv'⟩ := open_tile f'.law l' e'
  have eq' := at_end c w f' sign l' e' al' hp' xv' hv'
  subst h'
  have de := f'.law.2 _ l' _ lb _ _ hp' hp
  subst D
  have no := al.ne.1
  have no' := al'.ne.1
  have dj := e.1
  have oo := hp.1
  have bj := e'.1
  rw [mem_singleton] at out
  grind only


lemma common (c : Cage A U d o F) (r : Up A U d o F L)
    (f : Frame A U L g d b x p q y) : A o p = g := by
  obtain ⟨G,s,_,i,j,u,t,z,_⟩ := to_first c r f
  obtain ⟨T,l,e⟩ := c.donor s t (.inl rfl)
  obtain ⟨h,v,al,hp,xv,hv⟩ := open_tile t.law l e
  have eq := at_end c s t z l e al hp xv hv
  subst h
  exact (Bool.eq_not_iff.mpr al.1.symm).trans (Bool.eq_not_iff.mpr z.symm).symm

def AdjacentDonor (A : Fin m → Fin n → Bool) (L : Layout m n)
    (d o : Fin m) (g : Bool) (p y : Fin n) :=
  A d p = g ∧ A o p = g ∧
    ∃ T ∈ L, ∃ v, v ≠ p ∧ v ≠ y ∧ Appears T o p ∧ Appears T o v ∧
      A d v = (!g) ∧ A o v = (!g)

lemma common_extra (c : Cage A U d o F) (r : Up A U d o F L)
    (f : Frame A U L g d b x p q y) : AdjacentDonor A L d o g p y := by
  obtain ⟨G,s,stay,i,j,u,t,z,_⟩ := to_first c r f
  obtain ⟨T,l,e⟩ := c.donor s t (.inl rfl)
  obtain ⟨h,v,al,hp,xv,hv⟩ := open_tile t.law l e
  have eq := at_end c s t z l e al hp xv hv
  subst h
  have w := up_go s t.flip (Bool.eq_not_iff.mpr z) l e (.inr (.inr (.inl rfl)))
  have new := (t.flip.pivot (Bool.eq_not_iff.mpr z) l e al hp xv hv).rot
  have vy : v ≠ y := by rintro rfl; exact t.six.fxy _ l xv
  exact ⟨f.six.ap,common c r f,_,(stay _ _ _ (.inr rfl) hp).mpr l,v,
    al.ne.2.1.symm,vy,hp,hv,common c.symm w.symm new,new.six.ap⟩



def EdgeAt (u v i j : Fin n) : Prop := i = u ∧ j = v ∨ i = v ∧ j = u

def Track (d o : Fin m) (L : Layout m n) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∃ T ∈ L, ∃ a, (a = d ∨ a = o) ∧ Appears T a i ∧ Appears T a j

def TracePair (d o : Fin m) (L : Layout m n) (p y i j : Fin n) : Prop :=
  EdgeAt p y i j ∨ Track d o L i j

lemma trace_rev : TracePair d o L p y = TracePair d o L y p := by
  funext i j
  apply propext
  simp only [TracePair,EdgeAt]
  tauto

lemma edge_add {i j : Fin n} (e : Appears T d p) (e' : Appears T d y) (py : p ≠ y) :
    Track d o (insert T L) i j ↔ EdgeAt p y i j ∨ Track d o L i j := by
  constructor
  · rintro ⟨ne,B,lb,a,ma,h,k⟩
    rcases mem_insert.mp lb with rfl|l
    · left
      have u := e.2
      have v := e'.2
      have w := h.2
      have z := k.2
      unfold EdgeAt
      grind only
    · exact .inr ⟨ne,_,l,_,ma,h,k⟩
  · rintro ((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨ne,B,l,a,ma,h,k⟩)
    · exact ⟨py,_,mem_insert_self _ _,_,.inl rfl,e,e'⟩
    · exact ⟨py.symm,_,mem_insert_self _ _,_,.inl rfl,e',e⟩
    · exact ⟨ne,_,mem_insert_of_mem l,_,ma,h,k⟩

lemma track_symm : Track d o L = Track o d L := by
  funext i j
  apply propext
  simp only [Track,or_comm]

lemma track_still (s : Still d o L G) : Track d o L = Track d o G := by
  funext i j
  apply propext
  constructor
  · rintro ⟨ne,B,l,a,m,h,k⟩
    exact ⟨ne,_,(s _ _ _ m h).mp l,_,m,h,k⟩
  · rintro ⟨ne,B,l,a,m,h,k⟩
    exact ⟨ne,_,(s _ _ _ m h).mpr l,_,m,h,k⟩

lemma trace_move (s : Still d o L G) (l : T ∈ G)
    (e : Appears T o p) (e' : Appears T o v) (pv : p ≠ v) (py : p ≠ y) :
    TracePair d o L p y = TracePair o d (insert (x,d,p,y) (G.erase T)) v p := by
  funext i j
  apply propext
  have u : Track o d G i j ↔ EdgeAt p v i j ∨ Track o d (G.erase T) i j := by
    simpa only [insert_erase l] using (edge_add (L := G.erase T) (o := d) (i := i) (j := j) e e' pv)
  have w : Appears (x,d,p,y) d p := ⟨.inr rfl,.inl rfl⟩
  have w' : Appears (x,d,p,y) d y := ⟨.inr rfl,.inr rfl⟩
  unfold TracePair
  rw [track_still s,track_symm (d:=d) (o:=o) (L:=G),u,
    track_symm (d:=o) (o:=d) (L:=insert _ _),edge_add w w' py,
    track_symm (d:=d) (o:=o) (L:=G.erase T)]
  unfold EdgeAt
  tauto

def Front (A : Fin m → Fin n → Bool) (U : Fin m → Fin n → Prop) (F : Layout m n)
    (d o : Fin m) (W : Fin n → Fin n → Prop) (p : Fin n) :=
  ∃ G, Up A U d o F G ∧ ∃ g b x q y, Frame A U G g d b x p q y ∧ W = TracePair d o G p y

variable {W : Fin n → Fin n → Prop}

lemma front_step (c : Cage A U d o F) (a0 : Front A U F d o W p) :
    A d p = A o p ∧ (∃ t u, t ≠ u ∧ W p t ∧ W p u) ∧
    ∀ t, W p t → Front A U F d o W t ∨ Front A U F o d W t := by
  obtain ⟨L,r,g,b,x,q,y,f,eq⟩ := a0
  subst W
  obtain ⟨G,s,stay,i,j,u,t,z,_⟩ := to_first c r f
  obtain ⟨T,l,e⟩ := c.donor s t (.inl rfl)
  obtain ⟨h,v,al,hp,xv,hv⟩ := open_tile t.law l e
  have eq := at_end c s t z l e al hp xv hv
  subst h
  have w := up_go s t.flip (Bool.eq_not_iff.mpr z) l e (.inr (.inr (.inl rfl)))
  have new := (t.flip.pivot (Bool.eq_not_iff.mpr z) l e al hp xv hv).rot
  have yv : y ≠ v := by rintro rfl; exact t.six.fxy _ l xv
  have lt := (stay _ _ _ (.inr rfl) hp).mpr l
  have pv := al.ne.2.1
  have py := f.ne.2.2.2.2.2
  refine ⟨f.six.ap.trans (common c r f).symm,⟨y,v,yv,.inl (.inl ⟨rfl,rfl⟩),
    .inr ⟨pv,_,lt,_,.inr rfl,hp,hv⟩⟩,?_⟩
  intro k hk
  have kv : k = y ∨ k = v := by
    rcases hk with (⟨_,a⟩|⟨a,_⟩)|⟨ne,B,lb,a,(rfl|rfl),ep,ek⟩
    · exact .inl a
    · exact (py a).elim
    · exact (f.six.fap B lb ep).elim
    · exact .inr (next_inv f.law ⟨ne.symm,_,lb,ek,ep⟩ ⟨pv.symm,_,lt,hv,hp⟩)
  rcases kv with rfl|rfl
  · exact .inl ⟨_,r,_,_,_,_,_,f.rot.rot.flip,trace_rev⟩
  · exact .inr ⟨_,w.symm,_,_,_,_,_,new,trace_move stay l hp hv pv py⟩

def Whole (A : Fin m → Fin n → Bool) (L : Layout m n) (d o : Fin m) (p y : Fin n) :=
  ∀ t, Relation.ReflTransGen (TracePair d o L p y) p t →
    A d t = A o t ∧ ∃ i j, i ≠ j ∧ TracePair d o L p y t i ∧ TracePair d o L p y t j

lemma cycle_law (c : Cage A U d o F) (r : Up A U d o F L)
    (f : Frame A U L g d b x p q y) : Whole A L d o p y := by
  let W := TracePair d o L p y
  intro t path
  have there : Front A U F d o W t ∨ Front A U F o d W t := by
    induction path with
    | refl => exact .inl ⟨_,r,_,_,_,_,_,f,rfl⟩
    | tail _ step ih =>
      rcases ih with h|h
      · exact (front_step c h).2.2 _ step
      · exact ((front_step c.symm h).2.2 _ step).symm
  rcases there with h|h
  · exact ⟨(front_step c h).1,(front_step c h).2.1⟩
  · exact ⟨(front_step c.symm h).1.symm,(front_step c.symm h).2.1⟩

def RestrictPair (A : Fin m → Fin n → Bool) (L : Layout m n)
    (d o : Fin m) (g : Bool) (b x : Fin m) (p y : Fin n) :=
  b ≠ o ∧ x ≠ o ∧ AdjacentDonor A L d o g p y ∧ AdjacentDonor A L d o (!g) y p ∧ Whole A L d o p y

lemma pair_rule (c : Cage A U d o F) (f : Frame A U F g d b x p q y) :
    RestrictPair A F d o g b x p y := by
  have r : Up A U d o F F := ⟨.refl,Subset.rfl⟩
  exact ⟨(away c r f).1,(away c r f).2,common_extra c r f,common_extra c r f.rot.rot.flip,cycle_law c r f⟩


variable {e : Fin m} {Q : Finset (Fin n)}

lemma choose_pair (ok : Fits A {d,o} e Q L) :
    ∃ F, Grow A {d,o} e Q L F ∧ Fits A {d,o} e Q F ∧ L.card ≤ F.card ∧
      PairTiles d o L ⊆ PairTiles d o F ∧
      ∀ G, Grow A {d,o} e Q F G → PairTiles d o F ⊆ PairTiles d o G →
        G.card ≤ F.card ∧ PairTiles d o G ⊆ PairTiles d o F ∧ Mass {d,o} F ≤ Mass {d,o} G := by
  classical
  let all := univ.filter fun J => Grow A {d,o} e Q L J ∧ PairTiles d o L ⊆ PairTiles d o J
  have nonempty : all.Nonempty := ⟨L,mem_filter.mpr ⟨mem_univ _,.refl,Finset.Subset.rfl⟩⟩
  obtain ⟨B,mb,hb⟩ := exists_max_image all Finset.card nonempty
  let full := all.filter fun J => B.card ≤ J.card
  have nb : full.Nonempty := ⟨B,mem_filter.mpr ⟨mb,le_rfl⟩⟩
  let score (J : Layout m n) := (PairTiles d o J).card
  obtain ⟨C,mc,hc⟩ := exists_max_image full score nb
  let best := full.filter fun J => score C ≤ score J
  have nc : best.Nonempty := ⟨C,mem_filter.mpr ⟨mc,le_rfl⟩⟩
  obtain ⟨F,mf,hf⟩ := exists_min_image best (Mass {d,o}) nc
  obtain ⟨ff,sf⟩ := mem_filter.mp mf
  obtain ⟨af,bf⟩ := mem_filter.mp ff
  obtain ⟨r,subF⟩ := (mem_filter.mp af).2
  obtain ⟨law,sz⟩ := grow_size ok r
  refine ⟨F,r,law,sz,subF,?_⟩
  intro G path subG
  have ag : G ∈ all := mem_filter.mpr ⟨mem_univ _,r.trans path,Finset.Subset.trans subF subG⟩
  have fg : G ∈ full := mem_filter.mpr ⟨ag,bf.trans (grow_size law path).2⟩
  have eq := eq_of_subset_of_card_le subG ((hc G fg).trans sf)
  exact ⟨(hb G ag).trans bf,eq.ge,hf G (mem_filter.mpr ⟨fg,sf.trans (card_le_card subG)⟩)⟩

lemma still_hits (f : Frame A U F g a b x p q y)
    (hit : a = d ∨ a = o ∨ b = d ∨ b = o ∨ x = d ∨ x = o)
    {g' : Bool} {i j k : Fin m} {u v w : Fin n} (z : Frame A U G g' i j k u v w)
    (low : Mass {d,o} F ≤ Mass {d,o} G) :
    i = d ∨ i = o ∨ j = d ∨ j = o ∨ k = d ∨ k = o := by
  have pos : 0 < (if a ∈ ({d,o} : Finset (Fin m)) then 2 else 0) +
      (if b ∈ ({d,o} : Finset (Fin m)) then 2 else 0) +
      (if x ∈ ({d,o} : Finset (Fin m)) then 2 else 0) := by
    have rows : a ∈ ({d,o} : Finset (Fin m)) ∨ b ∈ ({d,o} : Finset (Fin m)) ∨
        x ∈ ({d,o} : Finset (Fin m)) := by
      simp only [mem_insert,mem_singleton]
      tauto
    split_ifs <;> first | decide | tauto
  by_contra no
  have neg : i ∉ ({d,o} : Finset (Fin m)) ∧ j ∉ ({d,o} : Finset (Fin m)) ∧
      k ∉ ({d,o} : Finset (Fin m)) := by
    simp only [mem_insert,mem_singleton]
    tauto
  rw [mass_formula f {d,o},mass_formula z {d,o},if_neg neg.1,if_neg neg.2.1,
    if_neg neg.2.2] at low
  omega

lemma pair_donor (ed : e ≠ d) (eo : e ≠ o) (ok : Fits A {d,o} e Q F)
    (maximal : ∀ G, Grow A {d,o} e Q F G → PairTiles d o F ⊆ PairTiles d o G →
      G.card ≤ F.card)
    (use : ∀ i t, U i t → Admissible {d,o} e Q i t)
    (r : Up A U d o F L) (f : Frame A U L g a b x p q y)
    (hit : a = d ∨ a = o ∨ b = d ∨ b = o) :
    ∃ T ∈ L, Appears T x p := by
  by_contra no
  have gap : FreeSite L x p := fun B l h => no ⟨B,l,h⟩
  have adm : Admissible {d,o} e Q x p := by
    have u := use a p ((f.cover _ _).mpr (.inl (.inl ⟨rfl,.inl rfl⟩)))
    have v := use b p ((f.cover _ _).mpr (.inl (.inl ⟨rfl,.inr rfl⟩)))
    simp only [Admissible,mem_insert,mem_singleton] at u v ⊢
    grind only
  have gr := to_grow use r.1
  have block (i t) (w : Build A {d,o} e Q L (insert (x,i,p,t) L)) : False := by
    have sub : PairTiles d o F ⊆ PairTiles d o (insert (x,i,p,t) L) := by
      intro B h
      obtain ⟨l,u⟩ := mem_filter.mp (r.2 h)
      exact mem_filter.mpr ⟨mem_insert_of_mem l,u⟩
    have le := maximal _ (gr.tail w) sub
    have fresh : (x,i,p,t) ∉ L := fun l => gap _ l ⟨.inl rfl,.inl rfl⟩
    rw [card_insert_of_notMem fresh] at le
    exact (Nat.not_succ_le_self _) (le.trans (grow_size ok gr).2)
  by_cases sign : A x p = g
  · exact block _ _ (fill f use gap adm sign)
  · exact block _ _ (fill f.flip use gap adm (Bool.eq_not_iff.mpr sign))

end LinkSquare.Paving.Trident

open LinkSquare.Paving LinkSquare.Paving.Trident LinkSquare.Paving.Slide Finset in
/-- Choose two distinct rows d,o and any third row e in a Boolean matrix. Delete the cells on d,o in an arbitrary common set of columns. From any packing by alternating rectangles on this board, reach another by additions and one-cell replacements, keeping at the end every initial tile using both rows. Every free directed hexagon on the board uses at most one of d,o. If it uses one, join its two columns at that row by an extra edge and include all horizontal tile pairs in the two rows. In the component of this edge every vertex has two distinct neighbors and the two rows have equal entries throughout. In particular each endpoint has a donor tile in the other row leading to a column outside the two endpoints, with the opposite entry on both rows. -/
theorem bipartite_packing_pair_agreement {m n : ℕ} {A : Fin m → Fin n → Bool}
    {d o e : Fin m} {Q : Finset (Fin n)} {L : Layout m n}
    (ne : d ≠ o) (ed : e ≠ d) (eo : e ≠ o) (ok : Fits A {d,o} e Q L) :
    ∃ F, Grow A {d,o} e Q L F ∧ Fits A {d,o} e Q F ∧ L.card ≤ F.card ∧
      PairTiles d o L ⊆ PairTiles d o F ∧
      ∀ g a b x p q y, Six A F g a b x p q y →
        (∀ i t, LinkSquare.Paving.Trident.Ring a b x p q y i t → Admissible {d,o} e Q i t) →
        ((a = d → RestrictPair A F d o g b x p y) ∧
         (a = o → RestrictPair A F o d g b x p y)) := by
  obtain ⟨F,r,law,sz,sub,opt⟩ := choose_pair ok
  refine ⟨F,r,law,sz,sub,?_⟩
  intro g a b x p q y hx avail
  let U (i : Fin m) (t : Fin n) :=
    LinkSquare.Paving.Trident.Ring a b x p q y i t ∨ ∃ T ∈ F, Appears T i t
  have f : Frame A U F g a b x p q y := ⟨law.1,hx,fun _ _ => Iff.rfl⟩
  have use : ∀ i t, U i t → Admissible {d,o} e Q i t := by
    rintro i t (h|⟨T,l,ap⟩)
    · exact avail _ _ h
    · exact law.2 _ l _ _ ap
  have c (hit : a = d ∨ a = o) : Cage A U d o F := by
    refine ⟨ne,?_,?_,?_⟩
    · intro G s
      exact (opt G (to_grow use s.1) s.2).2.1
    · intro G s g' i j k u v w z mark
      exact pair_donor ed eo law (fun J h t => (opt J h t).1) use s z mark
    · intro G s g' i j k u v w z
      exact still_hits f (hit.elim Or.inl (fun h => .inr (.inl h))) z (opt G (to_grow use s.1) s.2).2.2
  constructor
  · intro ad
    exact pair_rule (c (.inl ad)) (ad ▸ f)
  · intro ao
    exact pair_rule (c (.inr ao)).symm (ao ▸ f)
