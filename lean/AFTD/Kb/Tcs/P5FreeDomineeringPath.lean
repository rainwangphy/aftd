import AFTD.Prelude
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.PkFreeHoleSingletonDeepRobberOfLengthAtLeastEight
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.SimpleGraphDelete

/-!
# p5_free_domineering_path

Topic: graphs   Node: 10a9ff7e04da

Provenance: formalization of a published result. Source: Cops and robbers on P5-free graphs, arXiv:2301.13175, Theorem 1.2 (also 3.1). Structural ingredient of Theorem 1.1, used for OP-606. Experiment 70607 checks the arithmetic for the alternative trace argument.

Let G be a simple graph on a finite type V. Assume G is connected, has no induced path on five vertices, and the complement contains three pairwise adjacent vertices, expressed directly as ∃ x y z, Gᶜ.Adj x y ∧ Gᶜ.Adj x z ∧ Gᶜ.Adj y z. Then there exist vertices a, b, r such that ab and br are edges of G, ar is an edge of its complement and for every vertex q adjacent to r in G, either a is adjacent to q or b is adjacent to q in G.
-/

namespace Op606Five
open SimpleGraph Matrix
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem projectionRank (P : Matrix V V ℝ) (idemp : P*P=P) : ∃ m : ℕ, P.trace=m := by
  have h : IsIdempotentElem P.toLin' := by
    change P.toLin'.comp P.toLin'=P.toLin'
    rw [← Matrix.toLin'_mul,idemp]
  rw [←Matrix.trace_toLin'_eq]
  exact ⟨_,((LinearMap.isProj_range_iff_isIdempotentElem _).mpr h).trace⟩

theorem projector (E M : Matrix V V ℝ) (e : E*E=E) (c : E*M=M*E) (s : ℝ)
    (pos : 0<s) (eq : M*M*E=(s^2) • E) :
    ∃ m : ℕ, (2*m-E.trace)*s=(M*E).trace := by
  let P := (1/2:ℝ) • (E + s⁻¹ • (M*E))
  have sq : (M*E)*(M*E)=(s^2) • E := by
    rw [←mul_assoc,mul_assoc M E M,c,←mul_assoc, mul_assoc (M*M),e,eq]
  have h1 : E*(M*E)=M*E:=by rw [←mul_assoc,c,mul_assoc,e]
  have h2 : M*E*E=M*E:=by rw [mul_assoc,e]
  have hi : P*P=P:=by
    simp only [P,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,h1,h2,e,sq,smul_smul]
    have f : (s⁻¹*(1/2))*(s⁻¹*s^2)=1/2:=by field_simp
    rw [smul_add (s⁻¹*(1/2)) (M*E), smul_smul _ (s⁻¹*s^2), f]
    module
  obtain ⟨m,hm⟩:=projectionRank P hi
  refine ⟨m,?_⟩
  simp only [P,trace_smul,trace_add,smul_eq_mul] at hm
  rw [←hm]
  field_simp
  <;> ring

theorem integerTrace (G : SimpleGraph V) [DecidableRel G.Adj] {n d l u : Nat}
    (h : G.IsSRGWith n d l u) (hn : 0<n)
    (pos : 0 < ((l:ℝ)-u)^2+4*(d-u:ℝ)) :
    ∃ z : ℤ, (((l:ℤ)-u)^2+4*(d-u:ℤ))*z^2=(2*(d:ℤ)+((n:ℤ)-1)*(l-u:ℤ))^2 := by
  classical
  let A:=G.adjMatrix ℝ
  let J : Matrix V V ℝ:=Matrix.of fun _ _ => 1
  let E : Matrix V V ℝ:=1-(n:ℝ)⁻¹ • J
  let M : Matrix V V ℝ:=(2:ℝ) • A - ((l:ℝ)-u) • (1 : Matrix V V ℝ)
  have hn' : 0 < (n:ℝ):=by exact_mod_cast hn
  have sq : J*J=(n:ℝ) • J:=by ext i j;simp [J,mul_apply,h.card]
  have aj : A*J=(d:ℝ) • J:=by
    ext i j
    simp [A,J,adjMatrix_mul_apply,h.regular.degree_eq]
  have ja : J*A=(d:ℝ) • J:=by
    ext i j
    simp [A,J,mul_adjMatrix_apply,h.regular.degree_eq]
  have je : J*E=0:=by
    rw [show E=1-(n:ℝ)⁻¹ • J from rfl,mul_sub,mul_one,mul_smul_comm,sq,smul_smul,
      inv_mul_cancel₀ hn'.ne',one_smul,sub_self]
  have e : E*E=E:=by
    change (1-(n:ℝ)⁻¹ • J)*E=E
    rw [sub_mul,one_mul,smul_mul_assoc,je,smul_zero,sub_zero]
  have c : E*M=M*E:=by
    simp only [E,M,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,aj,ja,one_mul,mul_one]
    module
  have comp : Gᶜ.adjMatrix ℝ=J-1-A := by
    ext i j
    by_cases ij : i=j
    · subst j;simp [J,A,adjMatrix_apply]
    by_cases a : G.Adj i j <;> simp [J,A,adjMatrix_apply,compl_adj,ij,a,one_apply]
  let D : ℝ:=((l:ℝ)-u)^2+4*(d-u:ℝ)
  have q : M*M = D • (1 : Matrix V V ℝ) + (4*(u:ℝ)) • J := by
    have mat : A*A=(d:ℝ) • (1 : Matrix V V ℝ)+(l:ℝ) • A+(u:ℝ) • (J-1-A):=by
      rw [←comp,←pow_two]
      simpa only [Nat.cast_smul_eq_nsmul] using (h.matrix_eq (α:=ℝ))
    simp only [M,D,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,mat,one_mul,mul_one]
    module
  have me : M*M*E=(Real.sqrt D)^2 • E:=by
    rw [q,add_mul,smul_mul_assoc,one_mul,smul_mul_assoc,je,smul_zero,add_zero,
      Real.sq_sqrt (show 0≤D from pos.le)]
  obtain ⟨m,hm⟩:=projector E M e c _ (Real.sqrt_pos.mpr pos) me
  have jt : J.trace=n:=by simp [trace,J,h.card]
  have et : E.trace=(n:ℝ)-1:=by
    rw [show E=1-(n:ℝ)⁻¹ • J from rfl,trace_sub,trace_smul,trace_one,jt,h.card,
      smul_eq_mul,inv_mul_cancel₀ hn'.ne']
  have at' : (A*E).trace=-(d:ℝ):=by
    rw [show E=1-(n:ℝ)⁻¹ • J from rfl,mul_sub,mul_one,mul_smul_comm,aj,trace_sub,trace_smul,
      trace_smul,jt,show A.trace=0 from G.trace_adjMatrix ℝ,smul_eq_mul,smul_eq_mul]
    field_simp <;> ring
  have mt : (M*E).trace= -(2*(d:ℝ)+((n:ℝ)-1)*(l-u:ℝ)):=by
    unfold M
    rw [sub_mul,smul_mul_assoc,smul_mul_assoc,one_mul,trace_sub,trace_smul,trace_smul,at',et,
      smul_eq_mul,smul_eq_mul]
    ring
  rw [et,mt] at hm
  have hh:=congrArg (fun x : ℝ => x^2) hm
  rw [mul_pow,Real.sq_sqrt (show 0≤D from pos.le),neg_sq,mul_comm] at hh
  refine ⟨2*(m:ℤ)-((n:ℤ)-1),?_⟩
  unfold D at hh
  exact_mod_cast hh
end Op606Five

namespace Op606Five
open SimpleGraph
set_option maxHeartbeats 1600000

theorem arithmetic {k n : ℕ} (lo : 2≤k)
    (par : (k^2+1)*(k^2+1-k-1)=(n-(k^2+1)-1)*2)
    (big : k^2+1<n)
    (x y : ℤ)
    (localEq : (4*(k:ℤ)-3)*x^2=((k:ℤ)*(k-2))^2)
    (wholeEq : ((k:ℤ)*(5*k-4))*y^2=(2*((k:ℤ)^2+1)+((n:ℤ)-1)*(k-2))^2) : False := by
  have dl : (4*(k:ℤ)-3) ∣ 225 := by
    refine ⟨256*x^2-(4*(k:ℤ)-5)*(16*(k:ℤ)*(k-2)-15),?_⟩
    linear_combination -256*localEq
  have bound:=Int.le_of_dvd (by decide : (0:ℤ)<225) dl
  have test : ∀ i : Fin 58, 2 ≤ i.val → (4*(i.val:ℤ)-3) ∣ 225 →
      i.val=2 ∨ i.val=3 ∨ i.val=7 ∨ i.val=12 ∨ i.val=57:=by decide +kernel
  have casesK : k=2 ∨ k=3 ∨ k=7 ∨ k=12 ∨ k=57:=test ⟨k,by omega⟩ lo dl
  rcases casesK with rfl|rfl|rfl|rfl|rfl
  · norm_num at par big wholeEq
    have : n=11:=by omega
    subst n;norm_num at wholeEq;omega
  · norm_num at par big wholeEq
    have : n=41:=by omega
    subst n;norm_num at wholeEq;omega
  · norm_num at par big wholeEq
    have : n=1101:=by omega
    subst n;norm_num at wholeEq;omega
  · norm_num at localEq
    rcases (show x≤ -18 ∨ 18≤x ∨ (-17≤x ∧ x≤17) by omega) with h|h|⟨h,j⟩
    · nlinarith
    · nlinarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr j)]
  · norm_num at par big wholeEq
    have : n=5190251:=by omega
    subst n;norm_num at wholeEq;omega

universe w5
theorem incompatible {U V : Type w5} [Fintype U] [Fintype V] (L : SimpleGraph U) (F : SimpleGraph V)
    [DecidableRel L.Adj] [DecidableRel F.Adj] {k m n : ℕ}
    (l : L.IsSRGWith m k 0 1) (g : F.IsSRGWith n m k 2) (hm : 0 < m) (hn : 0 < n) (lo : 2≤k) :
    False := by
  classical
  have sm {W : Type w5} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] {t d a b}
      (h : H.IsSRGWith t d a b) (p : 0 < t) : d<t := by
    obtain ⟨v⟩:=Fintype.card_pos_iff.mp (show 0<Fintype.card W from h.card.symm ▸ p)
    rw [←h.card,←h.regular.degree_eq v]
    exact H.degree_lt_card_verts v
  have sb:=sm L l hm
  have p:=IsSRGWith.param_eq L l hm
  have calcK : m=k^2+1 := by
    rw [Nat.sub_zero,Nat.mul_sub,Nat.mul_one,Nat.mul_one,←pow_two] at p
    have : k≤k^2:=by nlinarith
    omega
  subst m
  have lr : (2:ℝ)≤(k:ℝ):=by exact_mod_cast lo
  obtain ⟨x,hx⟩:=integerTrace L l hm (by push_cast;nlinarith)
  obtain ⟨y,hy⟩:=integerTrace F g hn (by push_cast;nlinarith [sq_nonneg ((k:ℝ)-2)])
  refine arithmetic lo (IsSRGWith.param_eq F g hn) (sm F g hn) x y ?_ ?_
  · push_cast at hx
    linear_combination hx
  · push_cast at hy
    linear_combination hy
end Op606Five

namespace Op606Five
open SimpleGraph
set_option maxHeartbeats 1800000
variable {V : Type*} (L : SimpleGraph V)

def Thin : Prop :=
  (∀ x y z, L.Adj x y → L.Adj x z → L.Adj y z → False) ∧
  (∀ x y, x≠y → ¬L.Adj x y → ∃! z, L.Adj x z ∧ L.Adj y z)

theorem pairMatch (h : Thin L) {x y : V} (ne : x≠y) (miss : ¬L.Adj x y)
    (a : L.neighborSet x) : ∃! b : L.neighborSet y, a.val=b.val ∨ L.Adj a.val b.val := by
  have xa : L.Adj x a:=a.property
  by_cases ya : L.Adj y a
  · refine ⟨⟨a.val,ya⟩,.inl rfl,?_⟩
    rintro b (e|ab)
    · exact Subtype.ext e.symm
    · exact (h.1 y _ _ ya b.property ab).elim
  obtain ⟨b,⟨yb,ab⟩,uniq⟩:=h.2 y a.val (fun e => miss (e.symm ▸ xa)) ya
  refine ⟨⟨b,yb⟩,.inr ab,?_⟩
  rintro c (e|ac)
  · exact (ya (e.symm ▸ (show L.Adj y c.val from c.property))).elim
  · exact Subtype.ext (uniq _ ⟨c.property,ac⟩)

theorem sameDegree [Fintype V] [DecidableRel L.Adj] (h : Thin L) {x y : V}
    (ne : x≠y) (miss : ¬L.Adj x y) : L.degree x=L.degree y := by
  have le {u v : V} (n : u≠v) (m : ¬L.Adj u v) : L.degree u≤L.degree v := by
    choose f hf using fun a => (pairMatch L h n m a).exists
    rw [←card_neighborSet_eq_degree,←card_neighborSet_eq_degree]
    apply Fintype.card_le_of_injective f
    intro a b e
    have rev (i) : (f i).val=i.val ∨ L.Adj (f i).val i.val :=
      (hf i).imp Eq.symm SimpleGraph.Adj.symm
    exact (pairMatch L h n.symm (fun e => m e.symm) (f a)).unique (rev a) (e.symm ▸ rev b)
  exact le_antisymm (le ne miss) (le ne.symm (fun e => miss e.symm))

theorem localRegular [Fintype V] [DecidableRel L.Adj] (h : Thin L)
    (around : ∀ x y, L.Adj x y → ∃ z, z≠x ∧ z≠y ∧ ¬L.Adj x z ∧ ¬L.Adj y z)
    (edge : ∃ x y, L.Adj x y) :
    ∃ k, 2≤k ∧ L.IsSRGWith (Fintype.card V) k 0 1 := by
  obtain ⟨x,y,e⟩:=edge
  obtain ⟨z,zx,zy,xz,yz⟩:=around x y e
  obtain ⟨w,⟨xw,zw⟩,_⟩:=h.2 _ _ zx.symm xz
  have reg : L.IsRegularOfDegree (L.degree w):=by
    intro t
    by_cases q : t=w
    · rw [q]
    by_cases tw : L.Adj t w
    · obtain ⟨u,ut,uw,tu,wu⟩:=around t w tw
      exact (sameDegree L h ut.symm tu).trans (sameDegree L h uw.symm wu).symm
    exact sameDegree L h q tw
  refine ⟨_,?_,rfl,reg,?_,?_⟩
  · change 1<L.degree w
    rw [←card_neighborSet_eq_degree]
    exact Fintype.one_lt_card_iff.mpr ⟨⟨x,xw.symm⟩,⟨z,zw.symm⟩,fun eq => zx (congrArg Subtype.val eq.symm)⟩
  · intro a b ab
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun c => h.1 _ _ _ ab c.property.1 c.property.2⟩
  · intro a b n m
    obtain ⟨c,hc,hc'⟩:=h.2 a b n m
    exact Fintype.card_eq_one_iff.mpr ⟨⟨c,hc⟩,fun d => Subtype.ext (hc' _ d.property)⟩
end Op606Five

namespace Op606Five
open SimpleGraph
set_option maxHeartbeats 2000000
variable {V : Type*} (F : SimpleGraph V)

def Joined : Prop :=
  ∀ x y, x≠y → ¬F.Adj x y → ∃ a b, F.Adj a b ∧
    ∀ z, F.Adj x z ∧ F.Adj y z ↔ z=a ∨ z=b

def NoFour : Prop := ∀ v x y z, F.Adj v x → F.Adj v y → F.Adj v z →
  F.Adj x y → F.Adj x z → F.Adj y z → False

theorem localThin (join : Joined F) (no : NoFour F) (v : V) :
    Thin (F.induce (F.neighborSet v)) := by
  refine ⟨fun x y z => no v x y z x.property y.property z.property,?_⟩
  intro x y ne miss
  obtain ⟨a,b,ab,full⟩:=join x y (fun e => ne (Subtype.ext e)) miss
  have xv : F.Adj x.val v := (show F.Adj v x.val from x.property).symm
  have yv : F.Adj y.val v := (show F.Adj v y.val from y.property).symm
  rcases (full v).mp ⟨xv,yv⟩ with eq|eq
  · subst a
    refine ⟨⟨b,ab⟩,(full b).mpr (.inr rfl),?_⟩
    intro c hc
    exact Subtype.ext (((full c).mp hc).resolve_left (show F.Adj v c.val from c.property).ne.symm)
  · subst b
    refine ⟨⟨a,ab.symm⟩,(full a).mpr (.inl rfl),?_⟩
    intro c hc
    exact Subtype.ext (((full c).mp hc).resolve_right (show F.Adj v c.val from c.property).ne.symm)

theorem localSize {W : Type*} [Fintype W] (L : SimpleGraph W) [DecidableRel L.Adj] {k}
    (r : L.IsSRGWith (Fintype.card W) k 0 1) (w : W) : Fintype.card W=k^2+1 := by
  have p:=IsSRGWith.param_eq L r (Fintype.card_pos_iff.mpr ⟨w⟩)
  rw [Nat.sub_zero,Nat.mul_sub,Nat.mul_one,Nat.mul_one,←pow_two] at p
  have : k<Fintype.card W:=by rw [←r.regular w];exact L.degree_lt_card_verts _
  have : k≤k^2:=by nlinarith
  omega

theorem noJoined [Fintype V] (v0 : V) (join : Joined F) (no : NoFour F)
    (tri : ∀ v, ∃ x y, F.Adj v x ∧ F.Adj v y ∧ F.Adj x y)
    (around : ∀ v x y, F.Adj v x → F.Adj v y → F.Adj x y →
        ∃ z, F.Adj v z ∧ z≠x ∧ z≠y ∧ ¬F.Adj x z ∧ ¬F.Adj y z) : False := by
  classical
  let L (v) := F.induce (F.neighborSet v)
  have reg (v) : ∃ k, 2≤k ∧ (L v).IsSRGWith (Fintype.card (F.neighborSet v)) k 0 1 := by
    apply localRegular (L v) (localThin F join no v)
    · intro x y e
      obtain ⟨z,vz,zx,zy,xz,yz⟩:=around v x y x.property y.property e
      exact ⟨⟨z,vz⟩,fun h => zx (congrArg Subtype.val h),fun h => zy (congrArg Subtype.val h),xz,yz⟩
    obtain ⟨x,y,vx,vy,xy⟩:=tri v
    exact ⟨⟨x,vx⟩,⟨y,vy⟩,xy⟩
  choose k lo r using reg
  have cc {v w} (e : F.Adj v w) : Fintype.card (F.commonNeighbors v w)=k v := by
    let u : F.neighborSet v:=⟨w,e⟩
    rw [←(r v).regular u,←card_neighborSet_eq_degree]
    exact Fintype.card_congr {
      toFun:=fun z => ⟨⟨z.val,z.property.1⟩,z.property.2⟩
      invFun:=fun z => ⟨z.val.val,z.val.property,z.property⟩
      left_inv:=fun _ => rfl
      right_inv:=fun _ => rfl }
  have same {v w} (e : F.Adj v w) : k v=k w:=by
    rw [←cc e,←cc e.symm]
    exact Fintype.card_congr (Equiv.setCongr (F.commonNeighbors_symm v w))
  have globalK (v) : k v=k v0:=by
    by_cases e : v=v0
    · rw [e]
    by_cases a : F.Adj v v0
    · exact same a
    obtain ⟨x,y,_,full⟩:=join v v0 e a
    obtain ⟨vx,wx⟩:=(full x).mpr (.inl rfl)
    exact (same vx).trans (same wx).symm
  have size (v) : Fintype.card (F.neighborSet v)=k v0^2+1:=by
    obtain ⟨x,y,vx,_⟩:=tri v
    rw [localSize (L v) (r v) ⟨x,vx⟩,globalK]
  have total : F.IsSRGWith (Fintype.card V) (Fintype.card (F.neighborSet v0)) (k v0) 2 := by
    refine ⟨rfl,fun v => ?_,fun v w e => (cc e).trans (globalK _),?_⟩
    · rw [←card_neighborSet_eq_degree,size,size]
    intro v w n m
    obtain ⟨a,b,ab,full⟩:=join v w n m
    have eq : F.commonNeighbors v w=({a,b}:Set V):=Set.ext fun z => full z
    refine (Fintype.card_congr (Equiv.setCongr eq)).trans ?_
    simp [←Set.toFinset_card,ab.ne]
  exact incompatible (L v0) F (r v0) total (by rw [size];omega)
    (Fintype.card_pos_iff.mpr ⟨v0⟩) (lo v0)
end Op606Five

namespace Op606Five
open SimpleGraph
set_option maxHeartbeats 1600000
variable {V : Type*} {G : SimpleGraph V} {a b c d e v x y z : V}

theorem missing (m : Gᶜ.Adj a b) : ¬G.Adj a b:=m.2

theorem path (p : IsPkFree G 5) (ab : G.Adj a b) (bc : G.Adj b c)
    (cd : G.Adj c d) (de : G.Adj d e) (ac : ¬G.Adj a c) (ad : ¬G.Adj a d)
    (ae : ¬G.Adj a e) (bd : ¬G.Adj b d) (be : ¬G.Adj b e) (ce : ¬G.Adj c e) : False := by
  refine Op606StretchedPath.forbid (by decide) p ![a,b,c,d,e] ?_
  have ac' : ¬G.Adj c a:=fun h => ac h.symm
  have ad' : ¬G.Adj d a:=fun h => ad h.symm
  have ae' : ¬G.Adj e a:=fun h => ae h.symm
  have bd' : ¬G.Adj d b:=fun h => bd h.symm
  have be' : ¬G.Adj e b:=fun h => be h.symm
  have ce' : ¬G.Adj e c:=fun h => ce h.symm
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Op606StretchedPath.consecutive,ab,bc,cd,de,ab.symm,bc.symm,cd.symm,de.symm,
      ac,ad,ae,bd,be,ce,ac',ad',ae',bd',be',ce']

def Extend (G : SimpleGraph V) : Prop :=
  ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → Gᶜ.Adj a c →
    ∃ d, G.Adj c d ∧ Gᶜ.Adj a d ∧ Gᶜ.Adj b d
def Near (G : SimpleGraph V) : Prop :=
  ∀ ⦃a b⦄, Gᶜ.Adj a b → ∃ c, G.Adj a c ∧ G.Adj b c
def Rich (G : SimpleGraph V) (v : V) : Prop :=
  ∃ x y, Gᶜ.Adj v x ∧ Gᶜ.Adj v y ∧ Gᶜ.Adj x y
def Pure (G : SimpleGraph V) : Prop :=
  ∀ ⦃v u⦄, G.Adj v u → ∃ w, Gᶜ.Adj v w ∧ G.Adj u w

theorem shorten (p : IsPkFree G 5) (ex : Extend G)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (ad : Gᶜ.Adj a d) :
    ∃ z, G.Adj a z ∧ G.Adj d z := by
  by_cases ac : G.Adj a c
  · exact ⟨c,ac,cd.symm⟩
  by_cases bd : G.Adj b d
  · exact ⟨b,ab,bd.symm⟩
  obtain ⟨e,de,be,ce⟩:=ex bc cd ⟨fun h => missing ad (h ▸ ab),bd⟩
  exact ⟨e,by by_contra ae;exact path p ab bc cd de ac (missing ad) ae bd (missing be) (missing ce),de⟩

theorem near (p : IsPkFree G 5) (ex : Extend G) (hc : G.Connected) : Near G := by
  intro a b m
  suffices ∀ {x y}, G.Walk x y → Gᶜ.Adj x y → ∃ c, G.Adj x c ∧ G.Adj y c from
    this (hc a b).some m
  intro x y w
  induction w with
  | nil => intro h;exact (h.ne rfl).elim
  | @cons x u y e w ih =>
    intro h
    by_cases uy : G.Adj u y
    · exact ⟨u,e,uy.symm⟩
    obtain ⟨z,uz,yz⟩:=ih ⟨fun h' => missing h (h' ▸ e),uy⟩
    exact shorten p ex e uz yz.symm h

theorem restrictP (p : IsPkFree G 5) (T : Set V) : IsPkFree (G.induce T) 5 :=
  fun ⟨f⟩ => p ⟨f.trans (SimpleGraph.Embedding.induce T)⟩

theorem antiEx (p : IsPkFree G 5) (ex : Extend G)
    (va : Gᶜ.Adj v a) (vb : Gᶜ.Adj v b) (vc : Gᶜ.Adj v c)
    (ab : G.Adj a b) (bc : G.Adj b c) (ac : Gᶜ.Adj a c) :
    ∃ d, Gᶜ.Adj v d ∧ G.Adj c d ∧ Gᶜ.Adj a d ∧ Gᶜ.Adj b d := by
  obtain ⟨d,cd,ad,bd⟩:=ex ab bc ac
  refine ⟨d,⟨fun h => missing vc (h.symm ▸ cd.symm),?_⟩,cd,ad,bd⟩
  intro vd
  exact path p ab bc cd vd.symm (missing ac) (missing ad) (missing va.symm)
    (missing bd) (missing vb.symm) (missing vc.symm)

theorem subEx (p : IsPkFree G 5) (ex : Extend G) (v : V) :
    Extend (G.induce (Gᶜ.neighborSet v)) := by
  intro a b c ab bc ac
  obtain ⟨d,vd,cd,ad,bd⟩:=antiEx p ex (v:=v) (a:=a.val) (b:=b.val) (c:=c.val)
    a.property b.property c.property ab bc ⟨fun e => ac.ne (Subtype.ext e),ac.2⟩
  exact ⟨⟨d,vd⟩,cd,⟨fun e => ad.ne (congrArg Subtype.val e),ad.2⟩,
    ⟨fun e => bd.ne (congrArg Subtype.val e),bd.2⟩⟩

theorem shortIn (p : IsPkFree G 5) (ex : Extend G)
    (va : Gᶜ.Adj v a) (vb : Gᶜ.Adj v b) (vc : Gᶜ.Adj v c) (vd : Gᶜ.Adj v d)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (ad : Gᶜ.Adj a d) :
    ∃ z, Gᶜ.Adj v z ∧ G.Adj a z ∧ G.Adj d z := by
  let T := Gᶜ.neighborSet v
  obtain ⟨z,f,g⟩:=shorten (a:=(⟨a,va⟩ : T)) (b:=⟨b,vb⟩) (c:=⟨c,vc⟩) (d:=⟨d,vd⟩)
    (restrictP p T) (subEx p ex v) ab bc cd ⟨fun e => ad.ne (congrArg Subtype.val e),ad.2⟩
  exact ⟨z,z.property,f,g⟩
end Op606Five

namespace Op606Five
open SimpleGraph
set_option maxHeartbeats 1700000
variable {V : Type*} {G : SimpleGraph V} {a b c d e v x y z u w : V}

theorem inside (p : IsPkFree G 5) (ex : Extend G) (n : Near G)
    (vx : Gᶜ.Adj v x) (vy : Gᶜ.Adj v y) (xy : Gᶜ.Adj x y) :
    ∃ z, Gᶜ.Adj v z ∧ G.Adj x z ∧ G.Adj y z := by
  have share {a b t} (va : Gᶜ.Adj v a) (vb : Gᶜ.Adj v b) (ab : Gᶜ.Adj a b)
      (vt : G.Adj v t) (at' : G.Adj a t) (bt : G.Adj b t) :
      ∃ z, Gᶜ.Adj v z ∧ G.Adj a z ∧ G.Adj b z := by
    obtain ⟨r,ar,vr,tr⟩:=ex vt at'.symm va
    obtain ⟨s,bs,vs,ts⟩:=ex vt bt.symm vb
    by_cases br : G.Adj b r
    · exact ⟨r,vr,ar,br⟩
    by_cases as' : G.Adj a s
    · exact ⟨s,vs,as',bs⟩
    have rs : G.Adj r s := by
      by_contra bad
      exact path p ar.symm at' bt.symm bs (missing tr.symm) (fun h => br h.symm) bad
        (missing ab) as' (missing ts)
    exact shortIn p ex va vr vs vb ar rs bs.symm ab
  obtain ⟨t,vt,xt⟩:=n vx
  obtain ⟨q,vq,yq⟩:=n vy
  by_cases yt : G.Adj y t
  · exact share vx vy xy vt xt yt
  by_cases xq : G.Adj x q
  · exact share vx vy xy vq xq yq
  obtain ⟨r,xr,vr,tr⟩:=ex vt xt.symm vx
  by_cases ry : G.Adj r y
  · exact ⟨r,vr,xr,ry.symm⟩
  have rq : G.Adj r q := by
    by_contra bad
    by_cases tq : G.Adj t q
    · exact path p xr.symm xt tq yq.symm (missing tr.symm) bad ry xq (missing xy)
        (fun h => yt h.symm)
    exact path p xr.symm xt vt.symm vq (missing tr.symm) (missing vr.symm) bad
      (missing vx.symm) xq tq
  obtain ⟨z,vz,rz,yz⟩:=share vr vy ⟨fun e => missing xy (e ▸ xr),ry⟩ vq rq yq
  exact shortIn p ex vx vr vz vy xr rz yz.symm xy

theorem subNear (p : IsPkFree G 5) (ex : Extend G) (n : Near G) (v : V) :
    Near (G.induce (Gᶜ.neighborSet v)) := by
  intro x y m
  obtain ⟨z,vz,xz,yz⟩:=inside p ex n (v:=v) (x:=x.val) (y:=y.val) x.property y.property
    ⟨fun e => m.ne (Subtype.ext e),m.2⟩
  exact ⟨⟨z,vz⟩,xz,yz⟩

theorem spare (p : IsPkFree G 5) (ex : Extend G) (h : Rich G v)
    (vx : Gᶜ.Adj v x) (vy : Gᶜ.Adj v y) (xy : G.Adj x y) :
    ∃ z, Gᶜ.Adj v z ∧ Gᶜ.Adj x z ∧ Gᶜ.Adj y z := by
  have alone : ∃ a, Gᶜ.Adj v a ∧ Gᶜ.Adj y a := by
    by_contra! cover
    obtain ⟨a,b,va,vb,ab⟩:=h
    have ya : G.Adj y a:=by
      by_contra no
      exact cover a va ⟨fun e => cover b vb (e.symm ▸ ab),no⟩
    have yb : G.Adj y b:=by
      by_contra no
      exact cover b vb ⟨fun e => cover a va (e.symm ▸ ab.symm),no⟩
    obtain ⟨d,vd,_,_,yd⟩:=antiEx p ex va vy vb ya.symm yb ab
    exact cover d vd yd
  obtain ⟨a,va,ya⟩:=alone
  by_cases xa : G.Adj x a
  · obtain ⟨z,vz,_,yz,xz⟩:=antiEx p ex vy vx va xy.symm xa ya
    exact ⟨z,vz,xz,yz⟩
  exact ⟨a,va,⟨fun e => missing ya (e ▸ xy.symm),xa⟩,ya⟩

def Split (G : SimpleGraph V) (v u : V) : Prop :=
  ∃ w, Gᶜ.Adj v w ∧ G.Adj u w ∧
    (∃ x, Gᶜ.Adj v x ∧ Gᶜ.Adj u x ∧ G.Adj w x) ∧
    (∃ y, Gᶜ.Adj v y ∧ Gᶜ.Adj u y ∧ ¬G.Adj w y)

theorem split (p : IsPkFree G 5) (ex : Extend G) (pu : Pure G) (h : Rich G v)
    (vu : G.Adj v u) : Split G v u := by
  obtain ⟨w,vw,uw⟩:=pu vu
  obtain ⟨x,wx,vx,ux⟩:=ex vu uw vw
  obtain ⟨z,vz,wz,xz⟩:=spare p ex h vw vx wx
  by_cases uz : G.Adj u z
  · obtain ⟨y,zy,vy,uy⟩:=ex vu uz vz
    exact ⟨z,vz,uz,⟨y,vy,uy,zy⟩,x,vx,ux,missing xz.symm⟩
  exact ⟨w,vw,uw,⟨x,vx,ux,wx⟩,z,vz,⟨fun e => missing vz (e ▸ vu),uz⟩,missing wz⟩

theorem uniform (p : IsPkFree G 5) (vu : G.Adj v u) (vw : Gᶜ.Adj v w) (uw : G.Adj u w)
    (vx : Gᶜ.Adj v x) (ux : Gᶜ.Adj u x) (vy : Gᶜ.Adj v y) (uy : Gᶜ.Adj u y)
    (wx : G.Adj w x) (xy : G.Adj x y) : G.Adj w y := by
  by_contra wy
  exact path p vu uw wx xy (missing vw) (missing vx) (missing vy) (missing ux) (missing uy) wy

theorem richStep (p : IsPkFree G 5) (ex : Extend G) (pu : Pure G) (h : Rich G v)
    (vu : G.Adj v u) : Rich G u := by
  obtain ⟨w,vw,uw,⟨x,vx,ux,wx⟩,y,vy,uy,wy⟩:=split p ex pu h vu
  exact ⟨x,y,ux,uy,fun e => wy (e ▸ wx),fun xy => wy (uniform p vu vw uw vx ux vy uy wx xy)⟩
end Op606Five

namespace Op606Five
open SimpleGraph
set_option maxHeartbeats 1800000
variable {V : Type*} {G : SimpleGraph V} {v u x y a b c w : V}

abbrev Both (G : SimpleGraph V) (v u x : V) := Gᶜ.Adj v x ∧ Gᶜ.Adj u x
def Blocks (G : SimpleGraph V) (v u : V) :=
  ∃ R : V → Prop, (∃ x, Both G v u x ∧ R x) ∧ (∃ y, Both G v u y ∧ ¬R y) ∧
    ∀ ⦃a b⦄, Both G v u a → Both G v u b → (Gᶜ.Adj a b ↔ ¬(R a ↔ R b))

theorem blocks (p : IsPkFree G 5) (ex : Extend G) (pu : Pure G) (h : Rich G v)
    (no : NoFour Gᶜ) (vu : G.Adj v u) : Blocks G v u := by
  obtain ⟨w,vw,uw,⟨x,vx,ux,wx⟩,y,vy,uy,wy⟩:=split p ex pu h vu
  have apart {a b} (ha : Both G v u a) (hb : Both G v u b) (diff : ¬(G.Adj w a ↔ G.Adj w b)) :
      Gᶜ.Adj a b := by
    refine ⟨fun e => diff (by rw [e]),fun ab => diff ⟨?_,?_⟩⟩
    · exact fun wa => uniform p vu vw uw ha.1 ha.2 hb.1 hb.2 wa ab
    · exact fun wb => uniform p vu vw uw hb.1 hb.2 ha.1 ha.2 wb ab.symm
  refine ⟨G.Adj w,⟨x,⟨vx,ux⟩,wx⟩,⟨y,⟨vy,uy⟩,wy⟩,?_⟩
  intro a b ha hb
  refine ⟨?_,apart ha hb⟩
  intro ab eq
  by_cases wa : G.Adj w a
  · have yy : Both G v u y:=⟨vy,uy⟩
    exact no v a b y ha.1 hb.1 vy ab (apart ha yy (fun e => wy (e.mp wa)))
      (apart hb yy (fun e => wy (e.mp (eq.mp wa))))
  have xx : Both G v u x:=⟨vx,ux⟩
  exact no v a b x ha.1 hb.1 vx ab (apart ha xx (fun e => wa (e.mpr wx)))
    (apart hb xx (fun e => wa (eq.mpr (e.mpr wx))))

theorem noChain (part : Blocks G v u) (ha : Both G v u a) (hb : Both G v u b)
    (hc : Both G v u c) (ab : G.Adj a b) (bc : G.Adj b c) (ac : Gᶜ.Adj a c) : False := by
  obtain ⟨R,_,_,rule⟩:=part
  exact (rule ha hc).mp ac ((not_not.mp (mt (rule ha hb).mpr (fun h => missing h ab))).trans
    (not_not.mp (mt (rule hb hc).mpr (fun h => missing h bc))))

theorem independent (p : IsPkFree G 5) (ex : Extend G) (n : Near G)
    (all : ∀ a b, G.Adj a b → Blocks G a b) (h : Rich G v)
    (vu : G.Adj v u) (hx : Both G v u x) (hy : Both G v u y) (xy : G.Adj x y) : False := by
  obtain ⟨R,⟨a,ha,ra⟩,⟨b,hb,rb⟩,rule⟩:=all v u vu
  have alt : ∃ z, Both G v u z ∧ Gᶜ.Adj x z := by
    by_cases rx : R x
    · exact ⟨b,hb,(rule hx hb).mpr (fun e => rb (e.mp rx))⟩
    exact ⟨a,ha,(rule hx ha).mpr (fun e => rx (e.mpr ra))⟩
  obtain ⟨z,hz,xz⟩:=alt
  obtain ⟨w,vw,xw,zw⟩:=inside p ex n hx.1 hz.1 xz
  have uw : G.Adj u w:=by
    by_contra no
    exact noChain (all v u vu) hx ⟨vw,fun e => missing vw (e ▸ vu),no⟩ hz xw zw.symm xz
  obtain ⟨t,vt,xt,wt⟩:=spare p ex h hx.1 vw xw
  by_cases ut : G.Adj u t
  · have yt : Gᶜ.Adj y t:=by
      refine ⟨fun e => missing xt (e ▸ xy),?_⟩
      intro yt
      exact missing xt.symm (uniform p vu vt ut hy.1 hy.2 hx.1 hx.2 yt.symm xy.symm)
    exact noChain (all x y xy) ⟨hx.1.symm,hy.1.symm⟩ ⟨hx.2.symm,hy.2.symm⟩
      ⟨xt,yt⟩ vu ut vt
  have ht : Both G v u t:=⟨vt,fun e => missing vt (e ▸ vu),ut⟩
  have eq : R z ↔ R t := by
    have:= (rule hx hz).mp xz
    have:= (rule hx ht).mp xt
    tauto
  by_cases e : z=t
  · exact missing wt (e ▸ zw.symm)
  have zt : G.Adj z t:=by by_contra bad;exact (rule hz ht).mp ⟨e,bad⟩ eq
  exact missing wt (uniform p vu vw uw hz.1 hz.2 ht.1 ht.2 zw.symm zt)

theorem joined (p : IsPkFree G 5) (ex : Extend G) (n : Near G) (pu : Pure G)
    (h : ∀ v, Rich G v) (no : NoFour Gᶜ) : Joined Gᶜ := by
  have all (a b) (ab : G.Adj a b) := blocks p ex pu (h a) no ab
  intro v u ne miss
  have vu : G.Adj v u:=by by_contra bad;exact miss ⟨ne,bad⟩
  obtain ⟨R,⟨a,ha,ra⟩,⟨b,hb,rb⟩,rule⟩:=all v u vu
  have ab:=(rule ha hb).mpr (fun e => rb (e.mp ra))
  refine ⟨a,b,ab,fun z => ⟨?_,?_⟩⟩
  · intro hz
    by_contra! diff
    exact no v z a b hz.1 ha.1 hb.1
      ⟨diff.1,independent p ex n all (h v) vu hz ha⟩
      ⟨diff.2,independent p ex n all (h v) vu hz hb⟩ ab
  rintro (rfl|rfl)
  · exact ha
  · exact hb
end Op606Five

namespace Op606Five
open SimpleGraph
set_option maxHeartbeats 2100000
variable {V : Type*} {G : SimpleGraph V} {v u : V}

theorem twin (ex : Extend G) (vu : G.Adj v u) (bad : ¬∃ w, Gᶜ.Adj v w ∧ G.Adj u w)
    (x : V) (xv : x≠v) (xu : x≠u) : G.Adj x u ↔ G.Adj x v := by
  have le {w} (wv : w≠v) (uw : G.Adj u w) : G.Adj w v:=by
    by_contra no
    exact bad ⟨w,⟨wv.symm,fun h => no h.symm⟩,uw⟩
  refine ⟨fun h => le xv h.symm,?_⟩
  intro h
  by_contra no
  obtain ⟨d,ud,_,vd⟩:=ex h vu ⟨xu,no⟩
  exact missing vd.symm (le vd.ne.symm ud)

theorem delete (ex : Extend G) (n : Near G) (vu : G.Adj v u)
    (tw : ∀ x, x≠v → x≠u → (G.Adj x u ↔ G.Adj x v)) (st : ∃ x, Rich G x) :
    ∃ T : Set V, u∉T ∧ Extend (G.induce T) ∧ Near (G.induce T) ∧ ∃ x, Rich (G.induce T) x := by
  classical
  let T := {x | x≠u}
  let f (x : V) : T := if h : x=u then ⟨v,vu.ne⟩ else ⟨x,h⟩
  have fx (x : T) : f x=x:=by simp [f,show x.val≠u from x.property]
  have miss {x} (e : Gᶜ.Adj x u) : Gᶜ.Adj x v := by
    have ne : x≠v:=fun a => missing e (a.symm ▸ vu)
    exact ⟨ne,fun h => missing e ((tw _ ne e.ne).mpr h)⟩
  have right {x y} (e : Gᶜ.Adj x y) : Gᶜ.Adj x (f y).val:=by
    by_cases h : y=u
    · subst y;simpa [f] using miss e
    simpa [f,h] using e
  have both {x y} (e : Gᶜ.Adj x y) : (G.induce T)ᶜ.Adj (f x) (f y):=by
    have h:=(right (right e).symm).symm
    exact ⟨fun eq => h.ne (congrArg Subtype.val eq),h.2⟩
  have edge {x : T} {y} (a : G.Adj x.val y) (ne : x.val≠v) : (G.induce T).Adj x (f y):=by
    change G.Adj x.val (f y).val
    by_cases h : y=u
    · subst y;simpa [f] using (tw _ ne x.property).mp a
    simpa [f,h] using a
  refine ⟨T,fun h => h rfl,?_,?_,?_⟩
  · intro a b c ab bc ac
    have ac' : Gᶜ.Adj a.val c.val:=⟨fun h => ac.ne (Subtype.ext h),ac.2⟩
    obtain ⟨d,cd,ad,bd⟩:=ex (a:=a.val) (b:=b.val) (c:=c.val) ab bc ac'
    by_cases du : d=u
    swap
    · exact ⟨⟨d,du⟩,cd,⟨fun h => ad.ne (congrArg Subtype.val h),ad.2⟩,
        ⟨fun h => bd.ne (congrArg Subtype.val h),bd.2⟩⟩
    subst d
    have cv : c.val≠v := by
      intro e
      exact missing (miss bd) (e ▸ (show G.Adj b.val c.val from bc))
    exact ⟨f u,edge cd cv,by simpa only [fx] using both ad,by simpa only [fx] using both bd⟩
  · intro a b ab
    have ab' : Gᶜ.Adj a.val b.val:=⟨fun h => ab.ne (Subtype.ext h),ab.2⟩
    obtain ⟨d,ad,bd⟩:=n ab'
    by_cases du : d=u
    swap
    · exact ⟨⟨d,du⟩,ad,bd⟩
    subst d
    have av : a.val≠v := by
      intro e
      have bv : b.val≠v:=fun h => ab'.ne (e.trans h.symm)
      exact missing ab'.symm (e.symm ▸ ((tw _ bv b.property).mp bd))
    have bv : b.val≠v := by
      intro e
      exact missing ab' (e.symm ▸ ((tw _ av a.property).mp ad))
    exact ⟨f u,edge ad av,edge bd bv⟩
  obtain ⟨a,b,c,ab,ac,bc⟩:=st
  exact ⟨f a,f b,f c,both ab,both ac,both bc⟩

universe w
theorem existence {V : Type w} (H : SimpleGraph V) [Fintype V] (p : IsPkFree H 5) (hc : H.Connected)
    (st : ∃ x, Rich H x) : ¬Extend H := by
  classical
  intro ex
  let claim (m : ℕ) := ∀ (W : Type w) [Fintype W] (G : SimpleGraph W), Fintype.card W=m →
    IsPkFree G 5 → Extend G → Near G → (∃ x, Rich G x) → False
  have all (m : ℕ) : claim m := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro W _ G card p ex n st
      have sub (T : Set W) (u) (nu : u∉T) := ih (Fintype.card T)
        (card ▸ Fintype.card_subtype_lt nu) T (G.induce T) rfl (restrictP p T)
      have pu : Pure G:=by
        intro v u vu
        by_contra no
        obtain ⟨T,nt,e,n',s⟩:=delete ex n vu (twin ex vu no) st
        exact sub T u nt e n' s
      have four : NoFour Gᶜ:=by
        intro v a b c va vb vc ab ac bc
        let T:=Gᶜ.neighborSet v
        apply sub T v (fun h => (show Gᶜ.Adj v v from h).ne rfl) (subEx p ex v) (subNear p ex n v)
        exact ⟨⟨a,va⟩,⟨b,vb⟩,⟨c,vc⟩,⟨fun e => ab.ne (congrArg Subtype.val e),ab.2⟩,
          ⟨fun e => ac.ne (congrArg Subtype.val e),ac.2⟩,⟨fun e => bc.ne (congrArg Subtype.val e),bc.2⟩⟩
      obtain ⟨v,h⟩:=st
      have rich (x) : Rich G x:=by
        by_cases e : v=x
        · exact e ▸ h
        by_cases vx : G.Adj v x
        · exact richStep p ex pu h vx
        obtain ⟨y,vy,xy⟩:=n (a:=v) (b:=x) ⟨e,vx⟩
        exact richStep p ex pu (richStep p ex pu h vy) xy.symm
      refine noJoined Gᶜ v (joined p ex n pu rich four) four rich ?_
      intro u x y ux uy xy
      obtain ⟨z,uz,xz,yz⟩:=inside p ex n ux uy xy
      exact ⟨z,uz,xz.ne.symm,yz.ne.symm,fun h => missing h xz,fun h => missing h yz⟩
  exact all _ V H rfl p ex (near p ex hc) st
end Op606Five

theorem Op606Five.rich_iff_triple {V : Type*} (G : SimpleGraph V) :
    (∃ x, Op606Five.Rich G x) ↔
      ∃ x y z, Gᶜ.Adj x y ∧ Gᶜ.Adj x z ∧ Gᶜ.Adj y z := Iff.rfl

theorem p5_free_domineering_path {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) (p : IsPkFree G 5)
    (st : ∃ x y z, Gᶜ.Adj x y ∧ Gᶜ.Adj x z ∧ Gᶜ.Adj y z) :
    ∃ a b r, G.Adj a b ∧ G.Adj b r ∧ Gᶜ.Adj a r ∧
      ∀ q, G.Adj r q → G.Adj a q ∨ G.Adj b q := by
  have no:=Op606Five.existence G p hc ((Op606Five.rich_iff_triple G).mpr st)
  unfold Op606Five.Extend at no
  push Not at no
  obtain ⟨a,b,r,ab,br,ar,h⟩:=no
  refine ⟨a,b,r,ab,br,ar,?_⟩
  intro q rq
  by_contra! bad
  have qa : a≠q:=fun e => Op606Five.missing ar (e.symm ▸ rq.symm)
  have qb : b≠q:=fun e => bad.1 (e ▸ ab)
  exact h q rq ⟨qa,bad.1⟩ ⟨qb,bad.2⟩
