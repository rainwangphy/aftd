import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteSixLinkRepairOfTwelveCells
import AFTD.Kb.Tcs.BipartiteTilingOfOverlappingExtensions

/-!
# bipartite_free_hexagon_slide

Topic: graphs   Node: b4e1d96db377

Provenance: helper lemma. OP-3897, IN-3425. Alternating horizontal paths on partial tilings in the session 5 walk note. Original auxiliary reduction for arXiv:2612.27174 section 6.

A packing is a collection of cell-disjoint alternating rectangles of a Boolean matrix. Fix two rows a,b and a marked tile using both of them or neither. A step retains the mark and all current tiles using both or neither of these rows. It may delete other tiles, and optionally insert one disjoint from the retained tiles with at least three of the new positions previously uncovered (order the rows and columns to put any overlap at the first intersection). At most six true cells may remain uncovered after any step. A free cell is an uncovered position. Start with at most six free true cells and the six free cells of a hexagon a,p,b,q,x,y,a, alternating in sign from either starting sign at (a,p). Then some finite path either installs a tile on rows a,b with one column p or leaves at most four true cells free with (a,p) and (b,p) still free.
-/

namespace LinkSquare.Paving.Slide
open Finset DistantSwitch
variable {m n : ℕ} {A : Fin m → Fin n → Bool} {a b x h : Fin m} {p q y v : Fin n}
  {J L G : Layout m n} {T Z : Pane m n} {g : Bool} {S : Finset (Fin n)}

def Both (T : Pane m n) (a b : Fin m) : Prop :=
  (a = T.1 ∨ a = T.2.1) ↔ (b = T.1 ∨ b = T.2.1)

def Safe (a b : Fin m) (L G : Layout m n) :=
  ∀ T ∈ L, Both T a b → T ∈ G

def Chain (A : Fin m → Fin n → Bool) (Z : Pane m n) (a b : Fin m) (L G : Layout m n) :=
  Relation.ReflTransGen (fun J K => Edit A Z J K ∧ Safe a b J K) L G

def Out (A : Fin m → Fin n → Bool) (a b : Fin m) (p : Fin n) (G : Layout m n) (relax : Prop) :=
  (∃ u, (a,b,u,p) ∈ G ∨ (b,a,u,p) ∈ G) ∨
  relax ∧ uncovered A G ≤ 4 ∧ FreeSite G a p ∧ FreeSite G b p

variable {relax : Prop}

structure Six (A : Fin m → Fin n → Bool) (L : Layout m n) (g : Bool)
    (a b x : Fin m) (p q y : Fin n) : Prop where
  ap : A a p = g
  bp : A b p = !g
  bq : A b q = g
  xq : A x q = !g
  xy : A x y = g
  ay : A a y = !g
  fap : FreeSite L a p
  fbp : FreeSite L b p
  fbq : FreeSite L b q
  fxq : FreeSite L x q
  fxy : FreeSite L x y
  fay : FreeSite L a y

def Passed (A : Fin m → Fin n → Bool) (L : Layout m n)
    (a b : Fin m) (g : Bool) (S : Finset (Fin n)) : Prop :=
  ∀ t ∈ S, ∀ B ∈ L, ∀ u,
    (A b t = g → Appears B b t → Appears B b u → u ∈ S) ∧
    (A a t = (!g) → Appears B a t → Appears B a u → u ∈ S)

lemma new_law (ok : Lawful A L) (alt : Alt A a x q y)
    (aq : FreeSite L a q) (ay : FreeSite L a y)
    (xq : FreeSite L x q) (xy : FreeSite L x y) :
    Lawful A (insert (a,x,q,y) L) := by
  have fresh (B) (l : B ∈ L) (i t) (e : Appears (a,x,q,y) i t) : ¬ Appears B i t := by
    rcases e with ⟨rfl|rfl,rfl|rfl⟩
    · exact aq B l
    · exact ay B l
    · exact xq B l
    · exact xy B l
  constructor
  · intro B l
    rcases mem_insert.mp l with rfl|l
    · exact alt
    · exact ok.1 _ l
  · intro B l C k i t e f
    rcases mem_insert.mp l with rfl|l <;> rcases mem_insert.mp k with rfl|k
    · rfl
    · exact (fresh C k i t e f).elim
    · exact (fresh B l i t f e).elim
    · exact ok.2 B l C k i t e f

open scoped Classical in
lemma two_less (ok : Lawful A (insert (a,x,q,y) L)) (out : (a,x,q,y) ∉ L) :
    uncovered A (insert (a,x,q,y) L) + 2 = uncovered A L := by
  let f (i : Fin m) (t : Fin n) := if A i t = true ∧ Appears (a,x,q,y) i t then 1 else 0
  have eq (i t) :
      (if A i t = true ∧ FreeSite (insert (a,x,q,y) L) i t then 1 else 0) + f i t =
      if A i t = true ∧ FreeSite L i t then 1 else 0 := by
    have cond : FreeSite (insert (a,x,q,y) L) i t ↔
        ¬ Appears (a,x,q,y) i t ∧ FreeSite L i t := by simp [FreeSite]
    by_cases e : Appears (a,x,q,y) i t
    · have av := new_free ok out e.1 e.2
      simp [cond,av,e,f]
    · simp [cond,e,f]
  have alt : Alt A a x q y := ok.1 _ (mem_insert_self _ _)
  have pair (i) (hi : i = a ∨ i = x) : ∑ t, f i t = 1 := by
    have d : A i q ≠ A i y := by
      rcases hi with rfl|rfl
      · exact alt.2.2
      · exact alt.ne.2.2
    have ne := alt.ne.2.1
    by_cases hq : A i q = true
    · have ff (t) : f i t = if t = q then 1 else 0 := by
        simp only [f,Appears,hi,true_and]
        split_ifs <;> grind
      simp [ff]
    · have hy : A i y = true := by cases h : A i y <;> cases h' : A i q <;> simp_all
      have ff (t) : f i t = if t = y then 1 else 0 := by
        simp only [f,Appears,hi,true_and]
        split_ifs <;> grind
      simp [ff]
  have cnt (i) : ∑ t, f i t = (if i = a then 1 else 0) + (if i = x then 1 else 0) := by
    by_cases hi : i = a ∨ i = x
    · rw [pair i hi]
      have d := alt.ne.1
      split_ifs <;> grind
    · have ha : i ≠ a := fun h => hi (.inl h)
      have hx : i ≠ x := fun h => hi (.inr h)
      simp [f,Appears,ha,hx]
  have total : ∑ i, ∑ t, f i t = 2 := by simp [cnt,sum_add_distrib]
  unfold LinkSquare.Paving.uncovered
  rw [← total,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  exact sum_congr rfl fun t _ => eq i t

lemma open_tile (ok : Lawful A L) (l : T ∈ L) (atq : Appears T a q) :
    ∃ h v, Alt A a h q v ∧ Appears T h q ∧ Appears T a v ∧ Appears T h v := by
  obtain ⟨i,j,u,w⟩ := T
  have al : Alt A i j u w := ok.1 _ l
  have oth := al.ne.2.2
  unfold DistantSwitch.Alt at al
  change (a = i ∨ a = j) ∧ (q = u ∨ q = w) at atq
  rcases atq with ⟨rfl|rfl,rfl|rfl⟩
  · exact ⟨j,w,al,⟨.inr rfl,.inl rfl⟩,⟨.inl rfl,.inr rfl⟩,⟨.inr rfl,.inr rfl⟩⟩
  · refine ⟨j,u,?_,⟨.inr rfl,.inr rfl⟩,⟨.inl rfl,.inl rfl⟩,⟨.inr rfl,.inl rfl⟩⟩
    unfold DistantSwitch.Alt; grind
  · refine ⟨i,w,?_,⟨.inl rfl,.inl rfl⟩,⟨.inr rfl,.inr rfl⟩,⟨.inl rfl,.inr rfl⟩⟩
    unfold DistantSwitch.Alt; grind
  · refine ⟨i,u,?_,⟨.inl rfl,.inr rfl⟩,⟨.inr rfl,.inl rfl⟩,⟨.inl rfl,.inl rfl⟩⟩
    unfold DistantSwitch.Alt; grind

lemma freed (ok : Lawful A L) (l : T ∈ L) (e : Appears T a q) :
    FreeSite (L.erase T) a q := by
  intro B mB d
  obtain ⟨ne,bL⟩ := mem_erase.mp mB
  exact ne (ok.2 B bL _ l _ _ d e)

lemma avoids (ok : Lawful A L) (l : T ∈ L) :
    uncovered A (L.erase T) = uncovered A L + 2 := by
  obtain ⟨a,x,q,y⟩ := T
  have h := insert_erase l
  have eh := two_less (A := A) (by rw [h]; exact ok) (notMem_erase (a,x,q,y) L)
  rw [h] at eh
  exact eh.symm

lemma keep_free (f : FreeSite L a q) (le : J ⊆ L) : FreeSite J a q :=
  fun B l => f B (le l)

lemma after_free (f : FreeSite J h v) (ne : ¬ Appears (a,x,q,y) h v) :
    FreeSite (insert (a,x,q,y) J) h v := by
  intro B l
  rcases mem_insert.mp l with rfl|k
  · exact ne
  · exact f B k

lemma place (ok : Lawful A L) (lim : uncovered A L ≤ 6)
    (pin : Z ∈ L) (pz : Both Z a b)
    (alt : Alt A a x q y)
    (ay : FreeSite L a y) (xq : FreeSite L x q) (xy : FreeSite L x y)
    (le : J ⊆ L) (safe : Safe a b L J) (openq : FreeSite J a q)
    (cnt : uncovered A J ≤ uncovered A L + 2) :
    Edit A Z L (insert (a,x,q,y) J) ∧ Safe a b L (insert (a,x,q,y) J) := by
  have new := new_law (lawful_sub ok le) alt openq
    (keep_free ay le) (keep_free xq le) (keep_free xy le)
  have out : (a,x,q,y) ∉ J := fun l => openq _ l ⟨.inl rfl,.inl rfl⟩
  have bound := two_less new out
  have jz := safe _ pin pz
  exact ⟨⟨new,mem_insert_of_mem jz,by omega,
    Or.inr ⟨J,le,jz,a,x,q,y,rfl,ay,xy,xq⟩⟩,fun B k e => mem_insert_of_mem (safe _ k e)⟩

lemma trim_safe (l : T ∈ L) (aq : Appears T a q) (fb : FreeSite L b q) :
    Safe a b L (L.erase T) := by
  intro B k both
  refine mem_erase.mpr ⟨?_,k⟩
  intro e
  subst B
  exact fb T l ⟨both.mp aq.1,aq.2⟩

lemma direct (ok : Lawful A L) (lim : uncovered A L ≤ 6)
    (pin : Z ∈ L) (pz : Both Z a b)
    (ap : A a p = g) (bp : A b p = (!g)) (bq : A b q = g)
    (fap : FreeSite L a p) (fbp : FreeSite L b p) (fbq : FreeSite L b q)
    (s : A a q ≠ g) :
    ∃ G, Chain A Z a b L G ∧ Out A a b p G relax := by
  have alt : Alt A a b q p := by
    rw [DistantSwitch.Alt,ap,bp,bq]
    simp [s]
  by_cases fq : FreeSite L a q
  · have mv := place ok lim pin pz alt fap fbq fbp
      (J := L) (by exact fun _ e => e) (fun _ l _ => l) fq (by omega)
    exact ⟨_,.single mv,.inl ⟨q,.inl (mem_insert_self _ _)⟩⟩
  · unfold LinkSquare.Paving.FreeSite at fq
    push Not at fq
    obtain ⟨T,l,e⟩ := fq
    have mv := place ok lim pin pz alt fap fbq fbp (erase_subset _ _)
      (trim_safe l e fbq) (freed ok l e) (avoids ok l).le
    exact ⟨_,.single mv,.inl ⟨q,.inl (mem_insert_self _ _)⟩⟩

lemma symmetry (path : Chain A Z b a L G) (out : Out A b a p G relax) :
    Chain A Z a b L G ∧ Out A a b p G relax := by
  constructor
  · unfold LinkSquare.Paving.Slide.Chain at path ⊢
    clear out
    induction path with
    | refl => exact .refl
    | tail _ mv ih =>
      exact ih.tail ⟨mv.1, fun B l d => mv.2 _ l (Iff.symm d)⟩
  · rcases out with ⟨v,k⟩|⟨r,cnt,hb,ha⟩
    · exact .inl ⟨v,k.symm⟩
    · exact .inr ⟨r,cnt,ha,hb⟩

lemma next_set (ad : Passed A L a b g S)
    (hx : Six A L g a b x p q y) (s : A a q = g) (le : J ⊆ L) :
    Passed A (insert (a,x,q,y) J) b a (!g) (insert q S) := by
  have ab : a ≠ b := by have := hx.ap; have := hx.bp; grind
  have bx : b ≠ x := by have := hx.bq; have := hx.xq; grind
  intro t mark B l u
  simp only [Bool.not_not]
  constructor
  · intro ht hit link
    have tn : t ≠ q := by grind
    rcases mem_insert.mp l with rfl|l
    · simp only [Appears] at hit link
      have tm := (mem_insert.mp mark).resolve_left tn
      rw [mem_insert]
      grind
    · exact mem_insert_of_mem ((ad t ((mem_insert.mp mark).resolve_left tn) _ (le l) u).2 ht hit link)
  · intro ht hit link
    rcases mem_insert.mp l with rfl|l
    · simp only [Appears] at hit
      grind
    · have tn : t ≠ q := fun e => hx.fbq B (le l) (e ▸ hit)
      exact mem_insert_of_mem ((ad t ((mem_insert.mp mark).resolve_left tn) _ (le l) u).1 ht hit link)

def Tight (A : Fin m → Fin n → Bool) (L : Layout m n)
    (a b : Fin m) (p : Fin n) (g : Bool) (S : Finset (Fin n)) : Prop :=
  ∀ t, t ≠ p → t ∉ S →
    (A a t = g → ¬ FreeSite L a t) ∧ (A b t = (!g) → ¬ FreeSite L b t)

lemma tighter (ht : Tight A L a b p g S) (l : T ∈ L) (e : Appears T a q)
    (av : Appears T a v) (na : A a v = (!g)) (vn : v ≠ q)
    (fb : FreeSite L b q) (le : L.erase T ⊆ G) :
    Tight A G b a p (!g) (insert q S) := by
  intro t tp fresh
  have tn : t ≠ q := fun eq => fresh (mem_insert.mpr (.inl eq))
  have ts : t ∉ S := fun m => fresh (mem_insert_of_mem m)
  have old := ht t tp ts
  simp only [Bool.not_not]
  constructor
  · intro sb f
    apply old.2 sb
    intro B k d
    by_cases eq : B = T
    · subst B
      exact fb _ l ⟨d.1,e.2⟩
    exact f B (le (mem_erase.mpr ⟨eq,k⟩)) d
  · intro sa f
    apply old.1 sa
    intro B k d
    by_cases eq : B = T
    · subst B
      have ea := e.2
      have ev := av.2
      have et := d.2
      grind
    exact f B (le (mem_erase.mpr ⟨eq,k⟩)) d

lemma forward (ok : Lawful A L) (lim : uncovered A L ≤ 6)
    (pin : Z ∈ L) (pz : Both Z a b)
    (hx : Six A L g a b x p q y)
    (ad : Passed A L a b g S) (fresh : q ∉ S) (tgt : ¬ relax → Tight A L a b p g S)
    (k : ℕ) (small : n < S.card + k) :
    ∃ G, Chain A Z a b L G ∧ Out A a b p G relax := by
  induction k generalizing L a b x q y g S with
  | zero =>
    have sz := Finset.card_le_univ S
    rw [Fintype.card_fin] at sz
    omega
  | succ k ih =>
    by_cases s : A a q = g
    · have alt : Alt A a x q y := by
        rw [DistantSwitch.Alt,s,hx.ay,hx.xy,hx.xq]
        simp
      have pa : p ≠ q := by have := hx.bp; have := hx.bq; grind
      have py : p ≠ y := by have := hx.ap; have := hx.ay; grind
      have ab : a ≠ b := by have := hx.ap; have := hx.bp; grind
      have bx : b ≠ x := by have := hx.bq; have := hx.xq; grind
      by_cases fq : FreeSite L a q
      · have mv := place ok lim pin pz alt hx.fay hx.fxq hx.fxy
          (J := L) (fun _ e => e) (fun _ l _ => l) fq (by omega)
        have cnt := two_less mv.1.1 (fun l => fq _ l ⟨.inl rfl,.inl rfl⟩)
        have allow : relax := Classical.byContradiction fun no => (tgt no q pa.symm fresh).1 s fq
        exact ⟨_,.single mv,.inr ⟨allow,by omega,
          after_free hx.fap (by simp [Appears,pa,py]),
          after_free hx.fbp (by simp [Appears,pa,py])⟩⟩
      unfold LinkSquare.Paving.FreeSite at fq
      push Not at fq
      obtain ⟨T,l,e⟩ := fq
      have mv := place ok lim pin pz alt hx.fay hx.fxq hx.fxy (erase_subset _ _)
        (trim_safe l e hx.fbq) (freed ok l e) (avoids ok l).le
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
      have tg' : ¬ relax → Tight A (insert (a,x,q,y) (L.erase T)) b a p (!g) (insert q S) :=
        fun no => tighter (tgt no) l e av na v1 hx.fbq (subset_insert _ _)
      obtain ⟨G,path,o⟩ := ih mv.1.1 mv.1.2.2.1 mv.1.2.1 (Iff.symm pz) next ad' fresh' tg' sm
      have rev := symmetry path o
      exact ⟨G,Relation.ReflTransGen.head mv rev.1,rev.2⟩
    · exact direct ok lim pin pz hx.ap hx.bp hx.bq hx.fap hx.fbp hx.fbq s

lemma gain (ok : Lawful A L) (lim : uncovered A L ≤ 4) (pin : Z ∈ L)
    (pz : Both Z a b) (ht : Tight A L a b p g ∅)
    (ap : A a p = g) (bp : A b p = (!g)) (bq : A b q = g)
    (fap : FreeSite L a p) (fbp : FreeSite L b p) (fbq : FreeSite L b q) :
    ∃ G, Chain A Z a b L G ∧ Out A a b p G False := by
  by_cases s : A a q = g
  · have qp : q ≠ p := by grind
    have fq := (ht q qp (notMem_empty _)).1 s
    unfold LinkSquare.Paving.FreeSite at fq
    push Not at fq
    obtain ⟨T,l,e⟩ := fq
    obtain ⟨h,v,al,hq,av,hv⟩ := open_tile ok l e
    have safe := trim_safe l e fbq
    have pin' := safe _ pin pz
    have sz := avoids ok l
    have ok' := lawful_sub ok (erase_subset T L)
    have bound : uncovered A (L.erase T) ≤ 6 := by omega
    have del : Edit A Z L (L.erase T) :=
      ⟨ok',pin',bound,Or.inl (erase_subset T L)⟩
    have na : A a v = (!g) := by rw [← s]; exact Bool.eq_not_iff.mpr al.2.2.symm
    have nh : A h q = (!g) := by rw [← s]; exact Bool.eq_not_iff.mpr al.1.symm
    have nh' : A h v = g := by rw [← Bool.not_not g,← nh]; exact Bool.eq_not_iff.mpr al.ne.2.2.symm
    have next : Six A (L.erase T) (!g) b a h p v q :=
      ⟨bp,by simpa using ap,na,by simpa using nh',nh,by simpa using bq,
        keep_free fbp (erase_subset T L),keep_free fap (erase_subset T L),
        freed ok l av,freed ok l hv,freed ok l hq,keep_free fbq (erase_subset T L)⟩
    have ad : Passed A (L.erase T) b a (!g) (insert q ∅) := by
      intro t tm B k u
      have eq : t = q := by simpa using tm
      subst t
      exact ⟨fun w => (by grind : False).elim,fun _ hit => (fbq B (mem_erase.mp k).2 hit).elim⟩
    have vn := al.ne.2.1.symm
    have fresh : v ∉ insert q (∅ : Finset (Fin n)) := by simp [vn]
    have tg' := tighter ht l e av na vn fbq (G := L.erase T) (fun _ w => w)
    obtain ⟨G,path,o⟩ := forward (relax := False) ok' bound pin' (Iff.symm pz)
      next ad fresh (fun _ => tg') (n+1) (by omega)
    have rev := symmetry path o
    exact ⟨G,Relation.ReflTransGen.head ⟨del,safe⟩ rev.1,rev.2⟩
  · exact direct ok (by omega) pin pz ap bp bq fap fbp fbq s

end LinkSquare.Paving.Slide

open LinkSquare.Paving LinkSquare.Paving.Slide in
theorem bipartite_free_hexagon_slide {m n : ℕ} {A : Fin m → Fin n → Bool}
    {L : Layout m n} {Z : Pane m n} {g : Bool} {a b x : Fin m} {p q y : Fin n}
    (ok : Lawful A L) (lim : uncovered A L ≤ 6) (pin : Z ∈ L)
    (pz : Both Z a b) (hx : Six A L g a b x p q y) :
    ∃ G, Chain A Z a b L G ∧
      ((∃ u, (a,b,u,p) ∈ G ∨ (b,a,u,p) ∈ G) ∨
        uncovered A G ≤ 4 ∧ FreeSite G a p ∧ FreeSite G b p) := by
  simpa only [LinkSquare.Paving.Slide.Out, true_and] using LinkSquare.Paving.Slide.forward (relax := True) ok lim pin pz hx
    (S := ∅) (by simp [LinkSquare.Paving.Slide.Passed]) (by simp) (by simp) (n+1) (by simp)
