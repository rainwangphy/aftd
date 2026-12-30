import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteFreeHexagonSlide
import AFTD.Kb.Tcs.BipartiteSixLinkRepairOfTwelveCells
import AFTD.Kb.Tcs.BipartiteTilingOfOverlappingExtensions

/-!
# bipartite_hexagon_half_width

Topic: graphs   Node: 265540319cc5

Provenance: original. Related work: OP-3897, arXiv:2612.27174 section 6. The paper studies approximate and exact decompositions of Eulerian bipartite tournaments. This quantitative local exchange applies even to arbitrary orientations. See IN-3425, session 5, half-width note and experiment 92998.

Orient every cell of any m by n Boolean matrix from row to column for true and in reverse for false. A packing consists of arc-disjoint directed four-cycles, given as alternating rectangles. Suppose a directed six-cycle a,p,b,q,x,y,a or its reverse is uncovered, with row vertices a,b,x and column vertices p,q,y. In at most floor(n/2) replacements one can either get a packed rectangle covering both arcs at p of this six-cycle, or reach a packing to which another rectangle can be added without removing any. Each replacement removes one rectangle, inserts a new one meeting it in exactly one position whose other three positions were free, and preserves every current rectangle using both rows a,b or neither. The possible final addition is outside the count. In the ordered tuples recording tiles, the replacement tile can be written with its shared cell in the first row and first column of its tuple, and the tile on the requested path with p second among its two columns.
-/

namespace LinkSquare.Paving.Stride
open DistantSwitch Finset LinkSquare.Paving.Slide
variable {m n : ℕ} {A : Fin m → Fin n → Bool} {a b x h : Fin m} {p q y v u t : Fin n}
  {F J L G : Layout m n} {T : Pane m n} {g : Bool} {S : Finset (Fin n)}

def Turn (A : Fin m → Fin n → Bool) (a b : Fin m) (L G : Layout m n) : Prop :=
  Lawful A G ∧ Safe a b L G ∧ L.card = G.card ∧
  ∃ T ∈ L, ∃ i j u v, Appears T i u ∧ FreeSite L i v ∧ FreeSite L j u ∧ FreeSite L j v ∧
    G = insert (i,j,u,v) (L.erase T)

def Done (A : Fin m → Fin n → Bool) (a b : Fin m) (p : Fin n) (G : Layout m n) :=
  (∃ u, (a,b,u,p) ∈ G ∨ (b,a,u,p) ∈ G) ∨
  ∃ T, T ∉ G ∧ Lawful A (insert T G)

def Trail (A : Fin m → Fin n → Bool) (a b : Fin m)
    (L G : Layout m n) (k : ℕ) : Prop :=
  ∃ f : ℕ → Layout m n, f 0 = L ∧ f k = G ∧ ∀ i < k, Turn A a b (f i) (f (i+1))

def NextTo (F : Layout m n) (a : Fin m) (t u : Fin n) : Prop :=
  t ≠ u ∧ ∃ T ∈ F, Appears T a t ∧ Appears T a u

def Hop (A : Fin m → Fin n → Bool) (F : Layout m n) (a b : Fin m)
    (g : Bool) (t u : Fin n) : Prop :=
  (A a t = g ∧ A b t = g ∧ A a u = (!g) ∧ NextTo F a t u) ∨
  (A a t = (!g) ∧ A b t = (!g) ∧ A b u = g ∧ NextTo F b t u)

def Within (A : Fin m → Fin n → Bool) (F : Layout m n) (a b : Fin m)
    (g : Bool) (R : Fin n → Prop) :=
  ∀ t u, R t → Hop A F a b g t u → R u

def Old (F L : Layout m n) (S : Finset (Fin n)) :=
  ∀ B ∈ L, B.2.2.1 ∉ S → B.2.2.2 ∉ S → B ∈ F

def Finish (A : Fin m → Fin n → Bool) (a b : Fin m) (p : Fin n)
    (L : Layout m n) (R : Fin n → Prop) (S : Finset (Fin n)) : Prop :=
  ∃ (G : Layout m n) (k : ℕ) (D : Finset (Fin n)), Trail A a b L G k ∧ Done A a b p G ∧
    k + S.card = D.card ∧ p ∉ D ∧ (∀ t ∈ D, R t) ∧
    ∀ t ∈ D, ∀ u ∈ D, A a t ≠ A b t → A a u ≠ A b u → t = u

lemma addable (ok : Lawful A L) (alt : Alt A a x q y)
    (aq : FreeSite L a q) (ay : FreeSite L a y)
    (xq : FreeSite L x q) (xy : FreeSite L x y) :
    ∃ T, T ∉ L ∧ Lawful A (insert T L) :=
  ⟨(a,x,q,y),fun l => aq _ l ⟨.inl rfl,.inl rfl⟩, new_law ok alt aq ay xq xy⟩

lemma turn_one (ok : Lawful A L) (alt : Alt A a x q y)
    (l : T ∈ L) (e : Appears T a q) (fb : FreeSite L b q)
    (ay : FreeSite L a y) (xq : FreeSite L x q) (xy : FreeSite L x y) :
    Turn A a b L (insert (a,x,q,y) (L.erase T)) := by
  have le := erase_subset T L
  have new := new_law (lawful_sub ok le) alt (freed ok l e)
    (keep_free ay le) (keep_free xq le) (keep_free xy le)
  have out : (a,x,q,y) ∉ L.erase T := fun l => ay _ (le l) ⟨.inl rfl,.inr rfl⟩
  refine ⟨new,fun B d f => mem_insert_of_mem (trim_safe l e fb B d f),?_,
    T,l,a,x,q,y,e,ay,xq,xy,rfl⟩
  rw [card_insert_of_notMem out]
  exact (card_erase_add_one l).symm

lemma none_yet : Trail A a b L L 0 :=
  ⟨fun _ => L,rfl,rfl,fun _ i => (Nat.not_lt_zero _ i).elim⟩

lemma trail_head {M : Layout m n} {k : ℕ}
    (mv : Turn A a b L G) (path : Trail A b a G M k) :
    Trail A a b L M (k+1) := by
  obtain ⟨f,h0,hk,u⟩ := path
  refine ⟨fun j => Nat.casesOn j L f,rfl,hk,?_⟩
  intro j hj
  cases j with
  | zero =>
    change Turn A a b L (f 0)
    rwa [h0]
  | succ j =>
    have t := u j (Nat.lt_of_succ_lt_succ hj)
    exact ⟨t.1,fun B l e => t.2.1 B l (Iff.symm e),t.2.2⟩

lemma convert_end (h : Done A b a p G) : Done A a b p G := by
  rcases h with ⟨u,z⟩|e
  · exact .inl ⟨u,z.symm⟩
  · exact .inr e

lemma next_inv (ok : Lawful A F) (t1 : NextTo F a t v) (t2 : NextTo F a u v) :
    t = u := by
  obtain ⟨dn,T,l,d,e⟩ := t1
  obtain ⟨en,B,k,f,w⟩ := t2
  have eq := ok.2 T l B k _ _ e w
  subst B
  have ds := d.2
  have fs := f.2
  have es := e.2
  grind

lemma cannot_enter (h : NextTo F a t v) (f : FreeSite F a v) : False := by
  obtain ⟨_,T,l,_,z⟩ := h
  exact f T l z

lemma separate (ok : Lawful A F) (hx : Six A F g a b x p q y)
    (left : Relation.ReflTransGen (Hop A F a b g) q t)
    (eq : A a t = A b t)
    (right : Relation.ReflTransGen (Hop A F a b g) y t) : False := by
  have qin (i) (h : Hop A F a b g i q) (e : A a q = A b q) : False := by
    have := hx.bq
    rcases h with h|h
    · have := h.2.2.1
      grind
    exact cannot_enter h.2.2.2 hx.fbq
  have yin (i) (h : Hop A F a b g i y) (e : A a y = A b y) : False := by
    have := hx.ay
    rcases h with h|h
    · exact cannot_enter h.2.2.2 hx.fay
    have := h.2.2.1
    grind
  have qy : q ≠ y := by have := hx.xq; have := hx.xy; grind
  induction left with
  | refl =>
    cases right with
    | refl => exact qy rfl
    | tail _ h => exact qin _ h eq
  | @tail t v _ h ih =>
    have et : A a t = A b t := by unfold LinkSquare.Paving.Stride.Hop at h; grind
    cases right with
    | refl => exact yin _ h eq
    | @tail u _ path f =>
      have ne : t = u := by
        rcases h with h|h <;> rcases f with f|f
        · exact next_inv ok h.2.2.2 f.2.2.2
        · grind
        · grind
        · exact next_inv ok h.2.2.2 f.2.2.2
      exact ih et (ne.symm ▸ path)

lemma exchange_roles {R : Fin n → Prop} (w : Within A F a b g R) :
    Within A F b a (!g) R := by
  intro t u e h
  apply w t u e
  unfold LinkSquare.Paving.Stride.Hop at h ⊢
  simp only [Bool.not_not] at h
  grind

lemma go {R : Fin n → Prop} (ok : Lawful A L)
    (hx : Six A L g a b x p q y) (w : Within A F a b g R)
    (o : Old F L S) (ad : Passed A L a b g S) (fresh : q ∉ S) (away : p ∉ S)
    (rq : R q) (rs : ∀ t ∈ S, R t) (same : ∀ t ∈ S, A a t = A b t)
    (k : ℕ) (small : n < S.card + k) : Finish A a b p L R S := by
  induction k generalizing L a b x q y g S with
  | zero =>
    have sz := Finset.card_le_univ S
    rw [Fintype.card_fin] at sz
    omega
  | succ k ih =>
    have pa : p ≠ q := by have := hx.bp; have := hx.bq; grind
    have py : p ≠ y := by have := hx.ap; have := hx.ay; grind
    have ab : a ≠ b := by have := hx.ap; have := hx.bp; grind
    have bx : b ≠ x := by have := hx.bq; have := hx.xq; grind
    have pn : p ∉ insert q S := by simp [pa,away]
    have rs' : ∀ t ∈ insert q S, R t := by
      intro t d
      rcases mem_insert.mp d with rfl|d
      · exact rq
      · exact rs _ d
    have dir (s : A a q ≠ g) : Alt A a b q p := by
      rw [DistantSwitch.Alt,hx.ap,hx.bp,hx.bq]
      simp [s]
    have rev (s : A a q = g) : Alt A a x q y := by
      rw [DistantSwitch.Alt,s,hx.ay,hx.xy,hx.xq]
      simp
    by_cases fq : FreeSite L a q
    · refine ⟨L,0,S,none_yet,.inr ?_,by omega,away,rs,fun t d u _ ne _ => (ne (same t d)).elim⟩
      by_cases s : A a q = g
      · exact addable ok (rev s) fq hx.fay hx.fxq hx.fxy
      · exact addable ok (dir s) fq hx.fap hx.fbq hx.fbp
    unfold LinkSquare.Paving.FreeSite at fq
    push Not at fq
    obtain ⟨T,l,e⟩ := fq
    by_cases s : A a q = g
    · have mv := turn_one ok (rev s) l e hx.fbq hx.fay hx.fxq hx.fxy
      obtain ⟨h,v,al,hq,av,hv⟩ := open_tile ok l e
      have h1 : h ≠ a := al.ne.1.symm
      have h2 : h ≠ x := by rintro rfl; exact hx.fxq _ l hq
      have v1 : v ≠ q := al.ne.2.1.symm
      have v2 : v ≠ y := by rintro rfl; exact hx.fay _ l av
      have na : A a v = (!g) := by rw [← s]; exact Bool.eq_not_iff.mpr al.2.2.symm
      have nh : A h q = (!g) := by rw [← s]; exact Bool.eq_not_iff.mpr al.1.symm
      have nh' : A h v = g := by rw [← Bool.not_not g,← nh]; exact Bool.eq_not_iff.mpr al.ne.2.2.symm
      have fresh' : v ∉ insert q S := by
        intro vt
        exact fresh ((ad v ((mem_insert.mp vt).resolve_left v1) _ l q).2 na av e)
      have next : Six A (insert (a,x,q,y) (L.erase T)) (!g) b a h p v q := by
        refine ⟨hx.bp,by simpa using hx.ap,na,by simpa using nh',nh,by simpa using hx.bq,
          after_free (keep_free hx.fbp (erase_subset _ _)) (by simp [Appears,pa,py]),
          after_free (keep_free hx.fap (erase_subset _ _)) (by simp [Appears,pa,py]),
          after_free (freed ok l av) (by simp [Appears,v1,v2]),
          after_free (freed ok l hv) (by simp [Appears,h1,h2]),
          after_free (freed ok l hq) (by simp [Appears,h1,h2]),
          after_free (keep_free hx.fbq (erase_subset _ _)) (by simp [Appears,ab.symm,bx])⟩
      have ad' := next_set ad hx s (erase_subset T L)
      have sm : n < (insert q S).card + k := by rw [card_insert_of_notMem fresh]; omega
      have tf : T ∈ F := by
        have fvn : v ∉ S := fun vt => fresh' (mem_insert_of_mem vt)
        have c1 := av.2
        have c2 := e.2
        exact o T l (by grind) (by grind)
      have rv : R v := w q v rq (.inl ⟨s,hx.bq,na,al.ne.2.1,T,tf,e,av⟩)
      have old : Old F (insert (a,x,q,y) (L.erase T)) (insert q S) := by
        intro B d h1' h2'
        rcases mem_insert.mp d with rfl|d
        · exact (h1' (mem_insert_self _ _)).elim
        exact o _ (mem_erase.mp d).2 (fun e => h1' (mem_insert_of_mem e))
          (fun e => h2' (mem_insert_of_mem e))
      have sam : ∀ t ∈ insert q S, A b t = A a t := by
        intro t m
        rcases mem_insert.mp m with rfl|m
        · exact hx.bq.trans s.symm
        exact (same _ m).symm
      have sm : n < (insert q S).card + k := by rw [card_insert_of_notMem fresh]; omega
      obtain ⟨G,j,D,steps,dn,count,pd,rd,last⟩ :=
        ih mv.1 next (exchange_roles w) old ad' fresh' pn rv rs' sam sm
      rw [card_insert_of_notMem fresh] at count
      exact ⟨G,j+1,D,trail_head mv steps,convert_end dn,by omega,pd,rd,
        fun t l u m d e => last t l u m (Ne.symm d) (Ne.symm e)⟩
    · have mv := turn_one ok (dir s) l e hx.fbq hx.fap hx.fbq hx.fbp
      refine ⟨_,1,insert q S,trail_head mv none_yet,.inl ⟨q,.inl (mem_insert_self _ _)⟩,
        by rw [card_insert_of_notMem fresh]; omega,pn,rs',?_⟩
      intro t ht u hu nt nu
      have eq (v : Fin n) (d : v ∈ insert q S) (ne : A a v ≠ A b v) : v = q :=
        (mem_insert.mp d).resolve_right (fun l => ne (same _ l))
      exact (eq _ ht nt).trans (eq _ hu nu).symm

lemma start {R : Fin n → Prop} (ok : Lawful A L) (hx : Six A L g a b x p q y)
    (w : Within A L a b g R) (rq : R q) : Finish A a b p L R ∅ :=
  go ok hx w (fun _ h _ _ => h) (by simp [Passed]) (by simp) (by simp) rq
    (by simp) (by simp) (n+1) (by simp)

lemma backward (hx : Six A L g a b x p q y) : Six A L (!g) b a x p y q :=
  ⟨hx.bp,by simpa using hx.ap,hx.ay,by simpa using hx.xy,hx.xq,by simpa using hx.bq,
    hx.fbp,hx.fap,hx.fay,hx.fxy,hx.fxq,hx.fbq⟩

lemma trail_reverse_rows {k : ℕ} (path : Trail A b a L G k) : Trail A a b L G k := by
  obtain ⟨f,h0,hk,w⟩ := path
  exact ⟨f,h0,hk,fun i h => let u := w i h
                            ⟨u.1,fun B l e => u.2.1 B l (Iff.symm e),u.2.2⟩⟩

end LinkSquare.Paving.Stride

open LinkSquare.Paving LinkSquare.Paving.Slide LinkSquare.Paving.Stride Finset in
theorem bipartite_hexagon_half_width {m n : ℕ} {A : Fin m → Fin n → Bool}
    {L : Layout m n} {a b x : Fin m} {p q y : Fin n} {g : Bool}
    (ok : Lawful A L) (hx : Six A L g a b x p q y) :
    ∃ G k, k ≤ n / 2 ∧ Trail A a b L G k ∧ Done A a b p G := by
  let H := Hop A L a b g
  have cl (r) : Within A L a b g (Relation.ReflTransGen H r) := fun _ _ h e => h.tail e
  obtain ⟨G,k,D,s,d,hk,pd,rd,last⟩ := LinkSquare.Paving.Stride.start ok hx (cl q) .refl
  obtain ⟨K,j,E,u,f,hj,pe,re,_⟩ := LinkSquare.Paving.Stride.start ok (backward hx) (exchange_roles (cl y)) .refl
  have inter : (D ∩ E).card ≤ 1 := by
    apply card_le_one.mpr
    intro t ht v hv
    obtain ⟨td,te⟩ := mem_inter.mp ht
    obtain ⟨vd,ve⟩ := mem_inter.mp hv
    exact last t td v vd (fun e => separate ok hx (rd t td) e (re t te))
      (fun e => separate ok hx (rd v vd) e (re v ve))
  have sz := card_le_univ (insert p (D ∪ E))
  rw [Fintype.card_fin,card_insert_of_notMem (by simp [pd,pe])] at sz
  have incl := card_union_add_card_inter D E
  by_cases small : k ≤ n/2
  · exact ⟨G,k,small,s,d⟩
  · exact ⟨K,j,by omega,trail_reverse_rows u,convert_end f⟩
