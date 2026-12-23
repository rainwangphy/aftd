import AFTD.Prelude
import AFTD.Kb.Tcs.TwoListColoringOfRegularPatches
import AFTD.Kb.Tcs.CliqueChainGraph
import AFTD.Kb.Tcs.IsDiamondFree
import AFTD.Kb.Tcs.DiamondGraph

/-!
# five_clique_chain_branching_two_list

Topic: graphs   Node: e33fb2e21132

Provenance: helper lemma. Helper for OP-3007, IN-1653, specializing arXiv:2612.04413, Theorem 11 and Lemma 12 to five cliques. The distance-parity step uses the forced extra edges directly in place of invoking the full generality of Lemma 13.

Let r be at least three in a finite simple graph with no induced diamond, 4-cycle, 5-cycle or chain of five r-cliques. Let F consist of cliques of size at least r, each containing every common neighbor of any two of its distinct vertices. In every member, for any specified vertex there is a different vertex shared with another member. Then every member has size r and arbitrary lists of at least two colors admit a coloring with no monochromatic member.
-/

open Finset SimpleGraph
namespace FiveChain
variable {V : Type*} {G : SimpleGraph V} {A B C D E : Finset V} {x y z w v : V}
set_option maxHeartbeats 1000000

def Far (G : SimpleGraph V) (x y : V) := x ≠ y ∧ ¬ G.Adj x y

lemma Far.rev (h : Far G x y) : Far G y x := ⟨h.1.symm,fun a => h.2 a.symm⟩

structure Short (G : SimpleGraph V) : Prop where
  diamond : is_diamond_free G
  square : ¬ IsIndContained (cycleGraph 4) G
  pent : ¬ IsIndContained (cycleGraph 5) G

lemma Short.unique (h : Short G) (xy : Far G x y) (xz : G.Adj x z) (yz : G.Adj y z)
    (xw : G.Adj x w) (yw : G.Adj y w) : z = w := by
  by_contra ne
  have a := xz.ne
  have b := yz.ne
  have c := xw.ne
  have d := yw.ne
  have e := xy.1
  have n := xy.2
  have m := xy.rev.2
  by_cases zw : G.Adj z w
  · apply h.diamond
    refine ⟨⟨⟨![x,z,w,y],?_⟩,?_⟩⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp <;> grind
    · intro i j
      change G.Adj (![x,z,w,y] i) (![x,z,w,y] j) ↔ _
      fin_cases i <;> fin_cases j <;>
        simp [diamond_graph,deleteEdges_adj,top_adj,xz,yz,xw,yw,zw,
          xz.symm,yz.symm,xw.symm,yw.symm,zw.symm,n,m]
  have wz : ¬G.Adj w z := fun q => zw q.symm
  apply h.square
  refine ⟨⟨⟨![x,z,y,w],?_⟩,?_⟩⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp <;> grind
  · intro i j
    change G.Adj (![x,z,y,w] i) (![x,z,y,w] j) ↔ _
    fin_cases i <;> fin_cases j <;>
      simp [cycleGraph_adj,xz,yz,xw,yw,xz.symm,yz.symm,xw.symm,yw.symm,zw,wz,n,m] <;> decide

lemma Short.three (h : Short G) (xy : G.Adj x y) (yz : G.Adj y z) (zw : G.Adj z w)
    (xz : Far G x z) (yw : Far G y w) : Far G x w := by
  refine ⟨fun e => yw.2 (e ▸ xy.symm),fun xw => ?_⟩
  exact yw.1 (h.unique xz xy yz.symm xw zw)

lemma Short.four (h : Short G) (xy : G.Adj x y) (yz : G.Adj y z)
    (zw : G.Adj z w) (wv : G.Adj w v) (xz : Far G x z) (yw : Far G y w)
    (zv : Far G z v) : Far G x v := by
  have xw := h.three xy yz zw xz yw
  have yv := h.three yz zw wv yw zv
  refine ⟨fun e => xw.2 (e.symm ▸ wv.symm),fun xv => ?_⟩
  apply h.pent
  refine ⟨⟨⟨![x,y,z,w,v],?_⟩,?_⟩⟩
  · have ne := And.intro xy.ne (And.intro yz.ne (And.intro zw.ne (And.intro wv.ne xv.ne)))
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> grind [Far]
  · intro i j
    change G.Adj (![x,y,z,w,v] i) (![x,y,z,w,v] j) ↔ _
    fin_cases i <;> fin_cases j <;>
      simp [cycleGraph_adj,xy,yz,zw,wv,xv,xy.symm,yz.symm,zw.symm,wv.symm,xv.symm,
        xz.2,xz.rev.2,yw.2,yw.rev.2,zv.2,zv.rev.2,xw.2,xw.rev.2,yv.2,yv.rev.2] <;> decide

structure Block (G : SimpleGraph V) (A : Finset V) : Prop where
  edge : ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → x ≠ y → G.Adj x y
  close : ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → x ≠ y → ∀ ⦃z⦄, G.Adj z x → G.Adj z y → z ∈ A

lemma Block.same (a : Block G A) (b : Block G B) (xa : x ∈ A) (xb : x ∈ B)
    (ya : y ∈ A) (yb : y ∈ B) (ne : x ≠ y) : A = B := by
  ext z
  by_cases h : z = x
  · simp [h,xa,xb]
  by_cases k : z = y
  · simp [k,ya,yb]
  exact ⟨fun u => b.close xb yb ne (a.edge u xa h) (a.edge u ya k),
    fun u => a.close xa ya ne (b.edge u xb h) (b.edge u yb k)⟩

lemma Block.corner (a : Block G A) (b : Block G B) (ne : A ≠ B)
    (xa : x ∈ A) (ya : y ∈ A) (yb : y ∈ B) (zb : z ∈ B)
    (xy : x ≠ y) (yz : y ≠ z) : Far G x z := by
  have no : z ∉ A := fun h => ne (a.same b ya yb h zb yz)
  exact ⟨fun e => no (e ▸ xa),fun d => no (a.close xa ya xy d.symm (b.edge yb zb yz).symm)⟩
end FiveChain

open Finset SimpleGraph
namespace FiveChain
variable {V : Type*} {G : SimpleGraph V} {A B C D E : Finset V} {a b c d : V}
set_option maxHeartbeats 1500000

-- Fill the two prescribed endpoints and then the interior without replacement.
private lemma fill (A : Finset V) (x y : V) (hx : x ∈ A) (hy : y ∈ A)
    (ne : x ≠ y) (n : ℕ) (pos : 0 < n) (size : n+1 ≤ A.card) :
    ∃ f : ℕ → V, f 0=x ∧ f n=y ∧ (∀ i ≤ n, f i ∈ A) ∧
      ∀ i j : ℕ, i < j → j ≤ n → f i ≠ f j := by
  classical
  let S := (A.erase x).erase y
  have bound : Fintype.card (Fin (n-1)) ≤ Fintype.card ↥S := by
    have e : y ∈ A.erase x := mem_erase.mpr ⟨ne.symm,hy⟩
    rw [Fintype.card_fin,Fintype.card_coe]
    dsimp [S]
    rw [card_erase_of_mem e,card_erase_of_mem hx]
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le bound
  let f := fun i : ℕ => if hi : i=0 then x else if h : i<n then
    (g ⟨i-1,by omega⟩).val else y
  have inside (i : Fin (n-1)) : (g i).val ≠ y ∧ (g i).val ≠ x ∧ (g i).val ∈ A := by
    simpa only [S,mem_erase] using (show (g i).val ∈ S from (g i).property)
  refine ⟨f,by simp [f],by simp [f,pos.ne'],?_,?_⟩
  · intro i hi
    dsimp [f]
    split
    · exact hx
    split
    · exact (inside _).2.2
    exact hy
  intro i j lt le
  dsimp [f]
  rw [dif_neg (by omega : j ≠ 0)]
  split
  · split
    · exact (inside _).2.1.symm
    exact ne
  rw [dif_pos (by omega : i<n)]
  split
  · intro e
    have k := congrArg Fin.val (g.injective (Subtype.ext e))
    simp only at k
    omega
  exact (inside _).1

private lemma combine (n : ℕ) (hn : 0 < n) (F : Fin 5 → ℕ → V)
    (glue : ∀ i j : Fin 5, i.val+1 = j.val → F i n = F j 0)
    (inner : ∀ i, ∀ t u : ℕ, t < u → u ≤ n → G.Adj (F i t) (F i u))
    (outer : ∀ i j : Fin 5, i < j → ∀ t u : ℕ, t < n → 0 < u → u ≤ n →
      Far G (F i t) (F j u)) :
    IsIndContained (cliqueChainGraph 5 (n+1)) G := by
  classical
  let W := Fin (5*((n+1)-1)+1)
  have rep (x : W) : ∃ i : Fin 5, ∃ t ≤ n, x.val = i.val*n+t := by
    have p := x.isLt
    simp only [Nat.add_sub_cancel] at p
    by_cases h : x.val ≤ n
    · exact ⟨0,x.val,h,by simp⟩
    by_cases k : x.val ≤ 2*n
    · exact ⟨1,x.val-n,by omega,by simp; omega⟩
    by_cases l : x.val ≤ 3*n
    · exact ⟨2,x.val-2*n,by omega,by change x.val=2*n+_; omega⟩
    by_cases m : x.val ≤ 4*n
    · exact ⟨3,x.val-3*n,by omega,by change x.val=3*n+_; omega⟩
    exact ⟨4,x.val-4*n,by omega,by change x.val=4*n+_; omega⟩
  choose i t ht eq using rep
  let f := fun x : W => F (i x) (t x)
  have step (j k : Fin 5) (h : j < k) : j.val*n+n ≤ k.val*n := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ h
  have same (j k : Fin 5) (u v : ℕ) (hu : u ≤ n) (hv : v ≤ n)
      (e : j.val*n+u=k.val*n+v) (h : j < k) : F j u = F k v := by
    have le := step j k h
    have jk : j.val+1=k.val := by
      have := (Nat.mul_right_cancel hn (show (j.val+1)*n=k.val*n by rw [Nat.succ_mul]; omega))
      exact this
    rw [show u=n by omega,show v=0 by omega,glue j k jk]
  have read (x : W) (j : Fin 5) (u : ℕ) (hu : u ≤ n) (e : x.val=j.val*n+u) :
      f x = F j u := by
    dsimp [f]
    have p := (eq x).symm.trans e
    rcases lt_trichotomy (i x) j with h|h|h
    · exact same _ _ _ _ (ht x) hu p h
    · rw [h] at p ⊢
      rw [Nat.add_left_cancel p]
    exact (same _ _ _ _ hu (ht x) p.symm h).symm
  have pair (x y : W) (lt : x.val < y.val) :
      f x ≠ f y ∧ (G.Adj (f x) (f y) ↔ (cliqueChainGraph 5 (n+1)).Adj x y) := by
    have adj (q : (cliqueChainGraph 5 (n+1)).Adj x y) : G.Adj (f x) (f y) := by
      obtain ⟨_,j,xl,xr,yl,yr⟩ := q
      simp only [Nat.add_sub_cancel,Nat.succ_mul] at xl xr yl yr
      rw [read x j (x.val-j.val*n) (by omega) (by omega),
          read y j (y.val-j.val*n) (by omega) (by omega)]
      exact inner j _ _ (by omega) (by omega)
    by_cases q : (cliqueChainGraph 5 (n+1)).Adj x y
    · exact ⟨(adj q).ne,iff_of_true (adj q) q⟩
    have l (x : W) (p : x.val < 5*n) : ∃ j : Fin 5, ∃ u < n, x.val=j.val*n+u := by
      have h := ht x
      have e := eq x
      rcases h.eq_or_lt with k|k
      · have low : (i x).val+1 < 5 := by
          by_contra! m
          have a := Nat.mul_le_mul_right n m
          rw [Nat.succ_mul (i x).val] at a
          omega
        exact ⟨⟨_,low⟩,0,hn,by simp [Nat.succ_mul]; omega⟩
      exact ⟨_,_,k,e⟩
    have r (y : W) (p : 0 < y.val) : ∃ j : Fin 5, ∃ v ≤ n, 0 < v ∧ y.val=j.val*n+v := by
      have e := eq y
      by_cases k : t y = 0
      · have a : (i y).val ≠ 0 := by intro h; rw [h,k,Nat.zero_mul,Nat.zero_add] at e; omega
        exact ⟨⟨(i y).val-1,by omega⟩,n,le_rfl,hn,by
          change y.val=((i y).val-1)*n+n
          rw [← Nat.succ_mul,show ((i y).val-1).succ = (i y).val by omega]
          omega⟩
      exact ⟨_,_,ht y,by omega,e⟩
    have p := y.isLt
    simp only [Nat.add_sub_cancel] at p
    obtain ⟨j,u,hu,ex⟩ := l x (by omega)
    obtain ⟨k,v,hv,vp,ey⟩ := r y (by omega)
    have jk : j < k := by
      rcases lt_trichotomy j k with h|h|h
      · exact h
      · subst k
        exact (q ⟨fun e => by rw [e] at lt; omega,j,by simp only [Nat.add_sub_cancel]; omega,
          by simp only [Nat.add_sub_cancel,Nat.succ_mul]; omega,by simp only [Nat.add_sub_cancel]; omega,
          by simp only [Nat.add_sub_cancel,Nat.succ_mul]; omega⟩).elim
      have := step k j h
      omega
    have a := outer j k jk u v hu vp hv
    rw [read x j u hu.le ex,read y k v hv ey]
    exact ⟨a.1,iff_of_false a.2 q⟩
  refine ⟨⟨⟨f,?_⟩,?_⟩⟩
  · intro x y e
    rcases lt_trichotomy x.val y.val with h|h|h
    · exact ((pair x y h).1 e).elim
    · exact Fin.ext h
    exact ((pair y x h).1 e.symm).elim
  · intro x y
    change G.Adj (f x) (f y) ↔ _
    rcases lt_trichotomy x.val y.val with h|h|h
    · exact (pair x y h).2
    · rw [Fin.ext h]; simp
    exact ⟨fun a => ((pair y x h).2.mp a.symm).symm,fun a => ((pair y x h).2.mpr a.symm).symm⟩
end FiveChain

open Finset SimpleGraph
namespace FiveChain
variable {V : Type*} {G : SimpleGraph V} {A B C D E : Finset V} {a b c d x y : V}
set_option maxHeartbeats 1500000

structure Joint (G : SimpleGraph V) (A B : Finset V) (a : V) : Prop where
  l : Block G A
  r : Block G B
  ne : A ≠ B
  h : a ∈ A
  k : a ∈ B

lemma Joint.rev (p : Joint G A B a) : Joint G B A a := ⟨p.r,p.l,p.ne.symm,p.k,p.h⟩
lemma Joint.far (p : Joint G A B a) (hx : x ∈ A) (hy : y ∈ B)
    (nx : x ≠ a) (ny : y ≠ a) : Far G x y :=
  p.l.corner p.r p.ne hx p.h p.k hy nx ny.symm

lemma Joint.two (p : Joint G A B a) (g : Short G) (q : Joint G B C b) (ab : a ≠ b)
    (hx : x ∈ A) (hy : y ∈ C) (nx : x ≠ a) (ny : y ≠ b) : Far G x y :=
  g.three (p.l.edge hx p.h nx) (p.r.edge p.k q.h ab) (q.r.edge q.k hy ny.symm)
    (p.far hx q.h nx ab.symm) (q.far p.k hy ab ny)

lemma Joint.three (p : Joint G A B a) (g : Short G) (q : Joint G B C b) (s : Joint G C D c)
    (ab : a ≠ b) (bc : b ≠ c) (hx : x ∈ A) (hy : y ∈ D) (nx : x ≠ a) (ny : y ≠ c) :
    Far G x y :=
  g.four (p.l.edge hx p.h nx) (p.r.edge p.k q.h ab) (q.r.edge q.k s.h bc)
    (s.r.edge s.k hy ny.symm) (p.far hx q.h nx ab.symm) (q.far p.k s.h ab bc.symm)
    (s.far q.k hy bc ny)

private lemma chain (g : Short G) (p : Joint G A B a) (q : Joint G B C b)
    (s : Joint G C D c) (t : Joint G D E d) (ab : a ≠ b) (bc : b ≠ c) (cd : c ≠ d)
    (n : ℕ) (pos : 0 < n) (U : Finset V) (sub : U ⊆ A) (au : a ∈ U)
    (ca : n+1 ≤ U.card) (cb : n+1 ≤ B.card) (cc : n+1 ≤ C.card) (dd : n+1 ≤ D.card)
    (ce : n+1 ≤ E.card)
    (no : ∀ x ∈ U, x ≠ a → ∀ y ∈ E, y ≠ d → ¬ G.Adj x y) :
    IsIndContained (cliqueChainGraph 5 (n+1)) G := by
  obtain ⟨x,hx,nx⟩ := exists_mem_ne (by omega : 1 < U.card) a
  obtain ⟨y,hy,ny⟩ := exists_mem_ne (by omega : 1 < E.card) d
  obtain ⟨f,_,f1,fm,fi⟩ := fill U x a hx au nx n pos ca
  obtain ⟨j,j0,j1,jm,ji⟩ := fill B a b p.k q.h ab n pos cb
  obtain ⟨k,k0,k1,km,ki⟩ := fill C b c q.k s.h bc n pos cc
  obtain ⟨l,l0,l1,lm,li⟩ := fill D c d s.k t.h cd n pos dd
  obtain ⟨m,m0,_,mm,mi⟩ := fill E d y t.k hy ny.symm n pos ce
  refine combine n pos ![f,j,k,l,m] ?_ ?_ ?_
  · intro u v e
    fin_cases u <;> fin_cases v <;>
      first | exact absurd e (by decide) | simp [f1,j0,j1,k0,k1,l0,l1,m0]
  · intro i u v uv vn
    have un := uv.le.trans vn
    fin_cases i
    · exact p.l.edge (sub (fm u un)) (sub (fm v vn)) (fi u v uv vn)
    · exact p.r.edge (jm u un) (jm v vn) (ji u v uv vn)
    · exact q.r.edge (km u un) (km v vn) (ki u v uv vn)
    · exact s.r.edge (lm u un) (lm v vn) (li u v uv vn)
    · exact t.r.edge (mm u un) (mm v vn) (mi u v uv vn)
  intro i o io u v un vp vn
  have fn' : f u ≠ a := f1 ▸ fi u n un le_rfl
  have jn' : j u ≠ b := j1 ▸ ji u n un le_rfl
  have kn' : k u ≠ c := k1 ▸ ki u n un le_rfl
  have ln' : l u ≠ d := l1 ▸ li u n un le_rfl
  have jp : j v ≠ a := j0 ▸ (ji 0 v vp vn).symm
  have kp : k v ≠ b := k0 ▸ (ki 0 v vp vn).symm
  have lp : l v ≠ c := l0 ▸ (li 0 v vp vn).symm
  have mp : m v ≠ d := m0 ▸ (mi 0 v vp vn).symm
  have fa := sub (fm u un.le)
  fin_cases i <;> fin_cases o <;> try exact absurd io (by decide)
  · exact p.far fa (jm v vn) fn' jp
  · exact p.two g q ab fa (km v vn) fn' kp
  · exact p.three g q s ab bc fa (lm v vn) fn' lp
  · have miss := p.three g q s ab bc fa t.h fn' cd.symm
    change Far G (f u) (m v)
    exact ⟨fun eq => miss.2 (eq.symm ▸ t.r.edge (mm v vn) t.k mp),
      no _ (fm u un.le) fn' _ (mm v vn) mp⟩
  · exact q.far (jm u un.le) (km v vn) jn' kp
  · exact q.two g s bc (jm u un.le) (lm v vn) jn' lp
  · exact q.three g s t bc cd (jm u un.le) (mm v vn) jn' mp
  · exact s.far (km u un.le) (lm v vn) kn' lp
  · exact s.two g t cd (km u un.le) (mm v vn) kn' mp
  · exact t.far (lm u un.le) (mm v vn) ln' mp
end FiveChain

open Finset SimpleGraph
namespace FiveChain
variable {V : Type*} {G : SimpleGraph V} {A B C D E : Finset V} {a b c d x y : V}
  {F : Finset (Finset V)} {r : ℕ}
set_option maxHeartbeats 1000000

structure Setup (G : SimpleGraph V) (r : ℕ) (F : Finset (Finset V)) : Prop where
  short : Short G
  forbidden : ¬ IsIndContained (cliqueChainGraph 5 r) G
  hr : 3 ≤ r
  block : ∀ A ∈ F, Block G A
  size : ∀ A ∈ F, r ≤ A.card

lemma Setup.sub (h : Setup G r F) {H : Finset (Finset V)} (s : H ⊆ F) : Setup G r H :=
  ⟨h.short,h.forbidden,h.hr,fun A a => h.block A (s a),fun A a => h.size A (s a)⟩

structure Run (G : SimpleGraph V) (F : Finset (Finset V)) (a b c d : V)
    (B C D E : Finset V) : Prop where
  mb : B ∈ F
  mc : C ∈ F
  md : D ∈ F
  me : E ∈ F
  start : a ∈ B
  q : Joint G B C b
  s : Joint G C D c
  t : Joint G D E d
  ab : a ≠ b
  bc : b ≠ c
  cd : c ≠ d

lemma Run.far (w : Run G F a b c d B C D E) (g : Short G) (hy : y ∈ E) (ny : y ≠ d) :
    Far G a y := w.q.three g w.s w.t w.bc w.cd w.start hy w.ab ny

lemma Run.force (w : Run G F a b c d B C D E) (h : Setup G r F)
    (p : Joint G A B a) (U : Finset V) (sub : U ⊆ A) (au : a ∈ U) (sz : r ≤ U.card) :
    ∃ x ∈ U, x ≠ a ∧ ∃ y ∈ E, y ≠ d ∧ G.Adj x y := by
  by_contra no
  apply h.forbidden
  have hr := h.hr
  cases r with
  | zero => omega
  | succ n =>
    exact chain h.short p w.q w.s w.t w.ab w.bc w.cd n (by omega) U sub au sz
      (h.size B w.mb) (h.size C w.mc) (h.size D w.md) (h.size E w.me)
      (fun x hx nx y hy ny xy => no ⟨x,hx,nx,y,hy,ny,xy⟩)

lemma Run.exact_size (w : Run G F a b c d B C D E) (h : Setup G r F)
    (p : Joint G A B a) (m : A ∈ F) : A.card = r := by
  classical
  obtain ⟨x,hx,nx,y,hy,ny,xy⟩ := w.force h p A (by rfl) p.h (h.size A m)
  apply le_antisymm _ (h.size A m)
  by_contra! le
  have sz : r ≤ (A.erase x).card := by rw [card_erase_of_mem hx]; omega
  obtain ⟨z,hz,nz,v,hv,nv,zv⟩ := w.force h p _ (erase_subset x A)
    (mem_erase.mpr ⟨nx.symm,p.h⟩) sz
  obtain ⟨zx,za⟩ := mem_erase.mp hz
  have yd : y ∉ A := fun ya => (w.far h.short hy ny).2
    (p.l.edge p.h ya (w.far h.short hy ny).1)
  have zy : Far G z y := ⟨fun e => yd (e ▸ za),fun e => yd (p.l.close za hx zx e.symm xy.symm)⟩
  have vy : v ≠ y := fun e => zy.2 (e ▸ zv)
  have xv := h.short.unique zy (p.l.edge za hx zx) xy.symm zv (w.t.r.edge hy hv vy.symm)
  exact (p.three h.short w.q w.s w.ab w.bc hx w.t.h nx w.cd.symm).2
    (xv.symm ▸ w.t.r.edge hv w.t.k nv)

def Branching (F : Finset (Finset V)) : Prop :=
  ∀ A ∈ F, ∀ x : V, ∃ y ∈ A, y ≠ x ∧ ∃ B ∈ F, A ≠ B ∧ y ∈ B

lemma Setup.extend (h : Setup G r F) (br : Branching F) (m : B ∈ F) (u : a ∈ B) :
    ∃ b c d C D E, Run G F a b c d B C D E := by
  obtain ⟨b,hb,ba,C,mc,BC,cb⟩ := br B m a
  obtain ⟨c,hc,dc,D,md,CD,cd⟩ := br C mc b
  obtain ⟨d,hd,ed,E,me,DE,de⟩ := br D md c
  exact ⟨b,c,d,C,D,E,m,mc,md,me,u,
    ⟨h.block B m,h.block C mc,BC,hb,cb⟩,⟨h.block C mc,h.block D md,CD,hc,cd⟩,
    ⟨h.block D md,h.block E me,DE,hd,de⟩,ba.symm,dc.symm,ed.symm⟩

lemma Setup.uniform (h : Setup G r F) (br : Branching F) (m : A ∈ F) : A.card = r := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by have := h.size A m; have := h.hr; omega)
  obtain ⟨y,ya,_,B,mb,ne,yb⟩ := br A m x
  obtain ⟨b,c,d,C,D,E,w⟩ := h.extend br mb yb
  exact w.exact_size h ⟨h.block A m,h.block B mb,ne,ya,yb⟩ m

def Link (F : Finset (Finset V)) (x y : V) : Prop :=
  x ≠ y ∧ ∃ A ∈ F, x ∈ A ∧ y ∈ A

lemma Link.rev (h : Link F x y) : Link F y x := by
  obtain ⟨ne,A,m,u,v⟩ := h
  exact ⟨ne.symm,A,m,v,u⟩

lemma Link.adj (p : Link F x y) (h : Setup G r F) : G.Adj x y := by
  obtain ⟨ne,A,m,u,v⟩ := p
  exact (h.block _ m).edge u v ne

variable [DecidableEq V]
lemma Run.transfer (w : Run G F a b c d B C D E) (h : Setup G r F) :
    ∃ T ⊆ E, T.card = Degree F a ∧
      ∀ y ∈ T, y ≠ d → ∃ x, Link F a x ∧ G.Adj x y := by
  classical
  let R := F.filter (a ∈ ·)
  have pick (A : ↥R) : ∃ y ∈ E, if A.val=B then y=d else
      y ≠ d ∧ ∃ x ∈ A.val, x ≠ a ∧ G.Adj x y := by
    obtain ⟨ma,ha⟩ := mem_filter.mp A.property
    by_cases ne : A.val=B
    · simp only [if_pos ne]
      exact ⟨d,w.t.k,rfl⟩
    simp only [if_neg ne]
    obtain ⟨x,xa,nx,y,ye,ny,xy⟩ := w.force h
      ⟨h.block _ ma,w.q.l,ne,ha,w.start⟩ _ (by rfl) ha (h.size _ ma)
    exact ⟨y,ye,ny,x,xa,nx,xy⟩
  choose f hf test using pick
  have other (A : ↥R) (ny : f A ≠ d) : ∃ x ∈ A.val, x ≠ a ∧ G.Adj x (f A) := by
    have tt := test A
    split at tt
    · exact (ny tt).elim
    exact tt.2
  have inj : Function.Injective f := by
    intro A C eq
    by_cases z : f A=d
    · have u := test A
      have v := test C
      apply Subtype.ext
      split at u <;> split at v <;> grind
    obtain ⟨x,hx,nx,xy⟩ := other A z
    obtain ⟨y,hy,ny,yz⟩ := other C (fun d => z (eq.trans d))
    obtain ⟨ma,ha⟩ := mem_filter.mp A.property
    obtain ⟨mc,hc⟩ := mem_filter.mp C.property
    have p := h.block _ ma
    have q := h.block _ mc
    have e := h.short.unique (w.far h.short (hf A) z)
      (p.edge ha hx nx.symm) xy.symm (q.edge hc hy ny.symm) (eq.symm ▸ yz.symm)
    exact Subtype.ext (p.same q ha hc hx (e.symm ▸ hy) nx.symm)
  refine ⟨univ.image f,?_,?_,?_⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact hf i
  · rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]; rfl
  intro y hy ny
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  obtain ⟨x,hx,nx,xy⟩ := other i ny
  obtain ⟨m,ha⟩ := mem_filter.mp i.property
  exact ⟨x,⟨nx.symm,i.val,m,ha,hx⟩,xy⟩

lemma Setup.degree (h : Setup G r F) (br : Branching F) (a : V) : Degree F a ≤ r := by
  by_cases pos : 0 < Degree F a
  · obtain ⟨B,hb⟩ := card_pos.mp pos
    obtain ⟨mb,u⟩ := mem_filter.mp hb
    obtain ⟨b,c,d,C,D,E,w⟩ := h.extend br mb u
    obtain ⟨T,sub,k,_⟩ := w.transfer h
    rw [← k,← h.uniform br w.me]
    exact card_le_card sub
  omega
end FiveChain

open Finset SimpleGraph
namespace FiveChain
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A B C D E : Finset V}
  {a b c d e x y z : V} {F : Finset (Finset V)} {r : ℕ}
set_option maxHeartbeats 1000000

def Full (F : Finset (Finset V)) (r : ℕ) : Prop :=
  ∀ x ∈ F.biUnion id, Degree F x = r

private lemma Run.cover (w : Run G F a b c d B C D E) (h : Setup G r F)
    (u : ∀ X ∈ F, X.card=r) (full : Full F r) (ey : y ∈ E) (ny : y ≠ d) :
    ∃ x, Link F a x ∧ G.Adj x y := by
  obtain ⟨T,sub,sz,p⟩ := w.transfer h
  rw [full a (mem_biUnion.mpr ⟨B,w.mb,w.start⟩)] at sz
  have e := eq_of_subset_of_card_le sub ((u E w.me).trans sz.symm).le
  exact p _ (e.symm ▸ ey) ny

-- At both ends, the forced extra edge gives the same common neighbor.
private lemma Run.shorten (w : Run G F a b c d B C D E) (h : Setup G r F)
    (u : ∀ X ∈ F, X.card=r) (full : Full F r) (ey : y ∈ E) (ny : y ≠ d) :
    ∃ x, Link F a x ∧ Link F x y := by
  have z : Run G F y d c b E D C B :=
    ⟨w.me,w.md,w.mc,w.mb,ey,w.t.rev,w.s.rev,w.q.rev,ny,w.cd.symm,w.bc.symm⟩
  obtain ⟨x,s,t⟩ := w.cover h u full ey ny
  obtain ⟨v,p,q⟩ := z.cover h u full w.start w.ab
  have eq := h.short.unique (w.far h.short ey ny) (s.adj h) t.symm q.symm (p.adj h)
  exact ⟨x,s,eq.symm ▸ p.rev⟩

def Even (G : SimpleGraph V) (F : Finset (Finset V)) (a x : V) : Prop :=
  a = x ∨ Far G a x ∧ ∃ b, Link F a b ∧ Link F b x

omit [DecidableEq V] in
private lemma one (h : Setup G r F) (t : Link F a x) : ¬ Even G F a x := by
  rintro (e|⟨far,_⟩)
  · exact t.1 e
  exact far.2 (t.adj h)

omit [DecidableEq V] in
private lemma three (h : Setup G r F) (ab : G.Adj a b) (bc : G.Adj b c)
    (cd : G.Adj c d) (ac : Far G a c) (bd : Far G b d) : ¬ Even G F a d := by
  have ad := h.short.three ab bc cd ac bd
  rintro (e|⟨_,z,s,t⟩)
  · exact ad.1 e
  have az := s.adj h
  have dz := (t.adj h).symm
  have cz : Far G c z := by
    refine ⟨fun e => ac.2 (e.symm ▸ az),fun k => ?_⟩
    have bz := h.short.unique ac ab bc.symm az k
    exact bd.2 (bz.symm ▸ dz.symm)
  exact (h.short.four ab bc cd dz ac bd cz).2 az

omit [DecidableEq V] in
private lemma more (h : Setup G r F) (m : A ∈ F) (x : V) : ∃ y ∈ A, y ≠ x :=
  exists_mem_ne (by have := h.size _ m; have := h.hr; omega : 1 < A.card) x

private lemma fromOne (h : Setup G r F) (m : A ∈ F) (xa : x ∈ A) (l : Link F a x) :
    ∃ y ∈ A, Even G F a y := by
  by_cases aa : a ∈ A
  · exact ⟨a,aa,Or.inl rfl⟩
  obtain ⟨y,hy,ne⟩ := more h m x
  refine ⟨y,hy,Or.inr ⟨?_,x,l,ne.symm,A,m,xa,hy⟩⟩
  exact ⟨fun e => aa (e.symm ▸ hy),fun ay =>
    aa ((h.block _ m).close xa hy ne.symm (l.adj h) ay)⟩

private lemma fromTwo (h : Setup G r F) (m : A ∈ F) (xa : x ∈ A)
    (l : Link F a b) (t : Link F b x) : ∃ y ∈ A, Even G F a y := by
  by_cases eq : a=x
  · exact ⟨x,xa,Or.inl eq⟩
  by_cases ax : G.Adj a x
  · obtain ⟨ne,B,n,ba,bb⟩ := l
    have bx := (h.block _ n).close ba bb ne ax.symm (t.adj h).symm
    exact fromOne h m xa ⟨eq,B,n,ba,bx⟩
  exact ⟨x,xa,Or.inr ⟨⟨eq,ax⟩,b,l,t⟩⟩

private lemma around (h : Setup G r F) (u : ∀ X ∈ F, X.card=r) (full : Full F r)
    (m : D ∈ F) (n : E ∈ F) (dc : c ∈ D) (dd : d ∈ D) (de : d ∈ E) (ec : Even G F a c) :
    ∃ y ∈ E, Even G F a y := by
  by_cases ce : c ∈ E
  · exact ⟨c,ce,ec⟩
  have cd : c ≠ d := fun e => ce (e.symm ▸ de)
  rcases ec with eq|⟨ac,b,ab,bc⟩
  · subst c
    exact fromOne h n de ⟨cd,D,m,dc,dd⟩
  by_cases bd : b ∈ D
  · by_cases eq : b=d
    · subst d
      exact fromOne h n de ab
    exact fromTwo h n de ab ⟨eq,D,m,bd,dd⟩
  obtain ⟨nab,B,mb,ba,bb⟩ := ab
  obtain ⟨nbc,C,mc,cb,cc⟩ := bc
  have dif : B ≠ C := fun e => ac.2 ((h.block _ mc).edge (e ▸ ba) cc ac.1)
  have w : Run G F a b c d B C D E :=
    ⟨mb,mc,m,n,ba,⟨h.block _ mb,h.block _ mc,dif,bb,cb⟩,
      ⟨h.block _ mc,h.block _ m,fun e => bd (e ▸ cb),cc,dc⟩,
      ⟨h.block _ m,h.block _ n,fun e => ce (e ▸ dc),dd,de⟩,nab,nbc,cd⟩
  obtain ⟨y,ye,ny⟩ := more h n d
  exact ⟨y,ye,Or.inr ⟨w.far h.short ye ny,w.shorten h u full ye ny⟩⟩

private lemma otherSide (h : Setup G r F) (m : D ∈ F) (dc : c ∈ D) (ec : Even G F a c) :
    ∃ y ∈ D, ¬ Even G F a y := by
  obtain ⟨y,hy,ny⟩ := more h m c
  rcases ec with eq|⟨ac,b,ab,bc⟩
  · subst c
    exact ⟨y,hy,one h ⟨ny.symm,D,m,dc,hy⟩⟩
  by_cases bd : b ∈ D
  · exact ⟨b,bd,one h ab⟩
  have by' : Far G b y := ⟨fun eq => bd (eq.symm ▸ hy),
    fun z => bd ((h.block _ m).close dc hy ny.symm (bc.adj h) z)⟩
  exact ⟨y,hy,three h (ab.adj h) (bc.adj h) ((h.block _ m).edge dc hy ny.symm) ac by'⟩

lemma Setup.patch [Fintype V] (h : Setup G r F) (u : ∀ X ∈ F, X.card=r)
    (ne : F.Nonempty) (full : Full F r) : Patch F := by
  classical
  obtain ⟨A,m⟩ := ne
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by have := u _ m; have := h.hr; omega)
  let S := univ.filter (fun x => ∃ D ∈ F, x ∈ D ∧ ∃ c ∈ D, Even G F a c)
  have mem (D : Finset V) (n : D ∈ F) (x : V) (hx : x ∈ D) (c : V) (hc : c ∈ D)
      (e : Even G F a c) : x ∈ S := mem_filter.mpr ⟨mem_univ _,D,n,hx,c,hc,e⟩
  refine ⟨S,Even G F a,⟨A,m,a,ha,mem A m a ha a ha (.inl rfl)⟩,?_⟩
  rintro E n ⟨x,xe,sx⟩
  obtain ⟨_,D,k,xd,c,cd,ec⟩ := mem_filter.mp sx
  obtain ⟨y,ye,ey⟩ := around h u full k n cd xd xe ec
  obtain ⟨z,ze,ez⟩ := otherSide h n ye ey
  exact ⟨y,ye,mem E n y ye y ye ey,z,ze,mem E n z ze y ye ey,fun eq => ez (eq ▸ ey)⟩
end FiveChain

open FiveChain

theorem five_clique_chain_branching_two_list {V : Type*} [Fintype V]
    (G : SimpleGraph V) (r : ℕ) (hr : 3 ≤ r) (hd : is_diamond_free G)
    (hs : ¬ SimpleGraph.IsIndContained (SimpleGraph.cycleGraph 4) G)
    (hp : ¬ SimpleGraph.IsIndContained (SimpleGraph.cycleGraph 5) G)
    (hc : ¬ SimpleGraph.IsIndContained (cliqueChainGraph 5 r) G)
    (F : Finset (Finset V)) (size : ∀ A ∈ F, r ≤ A.card)
    (cl : ∀ A ∈ F, G.IsClique (A : Set V))
    (close : ∀ A ∈ F, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ z, G.Adj z x → G.Adj z y → z ∈ A)
    (br : ∀ A ∈ F, ∀ x : V, ∃ y ∈ A, y ≠ x ∧ ∃ B ∈ F, A ≠ B ∧ y ∈ B)
    (L : V → Finset ℕ) (sz : ∀ x, 2 ≤ (L x).card) :
    (∀ A ∈ F, A.card=r) ∧
      ∃ d : V → ℕ, (∀ x, d x ∈ L x) ∧ ∀ E ∈ F, ∃ x ∈ E, ∃ y ∈ E, d x ≠ d y := by
  classical
  have h : Setup G r F := ⟨⟨hd,hs,hp⟩,hc,hr,
    fun A m => ⟨cl A m,fun x hx y hy n z => close A m x hx y hy n z⟩,size⟩
  have u := fun A m => h.uniform br (A:=A) m
  exact ⟨u,two_list_coloring_of_regular_patches F (by omega : 0 < r) u (h.degree br)
    (fun H sub hn reg => (h.sub sub).patch (fun A m => u A (sub m)) hn reg) L sz⟩
