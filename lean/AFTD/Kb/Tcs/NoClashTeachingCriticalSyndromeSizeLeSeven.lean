import AFTD.Prelude
import AFTD.Kb.Tcs.NoClashTeachingThreeFourFaceSources
import AFTD.Kb.Tcs.NoClashTeachingSyndromeSquareTwist
import AFTD.Kb.Tcs.NoClashTeachingThreeFaceAllMasks
import AFTD.Kb.Tcs.NoClashTeachingChartNormalization
import AFTD.Kb.Tcs.NoClashTeachingVerticalCase0
import AFTD.Kb.Tcs.NoClashTeachingVerticalCase1
import AFTD.Kb.Tcs.NoClashTeachingVerticalCase2
import AFTD.Kb.Tcs.StableCompressionPunctureSaturation
import AFTD.Kb.Tcs.StableCompressionPuncturesPerfectCode
import AFTD.Kb.Tcs.NoClashTeachingEdgeSaturation
import AFTD.Kb.Tcs.NoClashTeachingCriticalDensityOmittedPerfectCode
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G

/-!
# no_clash_teaching_critical_syndrome_size_le_seven

Topic: learning   Node: a240fa018296

Provenance: original. Related work: OP-3946, affine-syndrome case of the critical-density question posed here, related to arXiv:2205.02792 Open Problem 3 and arXiv:2612.23478 Lemma 39.

Let X be a finite set of 2p+1 coordinates with p a positive integer, and A an abelian group in which every element added to itself is zero. Label the coordinates bijectively by the nonzero elements of A. Suppose a function from Boolean words on X to A changes by addition of the corresponding label on each single-coordinate flip. Let H be precisely the words where the function is nonzero. If H has at least |X|·2^|X|/(|X|+1) members and admits teaching sets of at most p coordinates per member such that any two distinct members disagree somewhere in the union of their teaching sets, then |X| is at most seven.
-/

namespace NCExtend
open Finset StablePuncture NCTriple NCStack NCChart
open scoped Classical
variable {X : Type*} [Fintype X] {H : Set (Word X)} {T : Word X → Finset X}
local notation "F" => StablePuncture.flip

lemma splitFace (w : Word X) (i : X) (S : Finset X)
    (h0 : NCProjection.full H S w) (h1 : NCProjection.full H S (F i w)) :
    NCProjection.full H (insert i S) w := by
  intro u hu
  have off (j : X) (hj : j ∉ S) (ne : j ≠ i) : u j = w j :=
    hu j (by simp [hj,ne])
  by_cases he : u i = w i
  · apply h0
    intro j hj
    by_cases ne : j = i
    · rwa [ne]
    exact off _ hj ne
  apply h1
  intro j hj
  by_cases ne : j = i
  · rw [ne,same]; revert he; cases u i <;> cases w i <;> decide
  rw [off j hj ne,other ne]

lemma singleton (w : Word X) (i : X) (h0 : w ∈ H) (h1 : F i w ∈ H) :
    NCProjection.full H {i} w := by
  have h (a : Word X) (ha : a ∈ H) : NCProjection.full H ∅ a :=
    fun u hu => (show a=u from (funext (fun j => hu j (notMem_empty _))).symm) ▸ ha
  exact splitFace w i ∅ (h w h0) (h _ h1)

lemma three (p : ℕ) (hp : 1 ≤ p) (hn : Fintype.card X = 2*p+1)
    (hd : Fintype.card X * 2^Fintype.card X ≤ (Fintype.card X+1)*H.ncard)
    (ht : ∀ w ∈ H, (T w).card ≤ p)
    (hc : ∀ g ∈ H, ∀ h ∈ H, g ≠ h → ∃ i, (i ∈ T g ∨ i ∈ T h) ∧ g i ≠ h i)
    (w : Word X) (i j k : X) (ij : i ≠ j) (ik : i ≠ k)
    (hf : NCProjection.full H {i,j,k} w)
    (v : Word X) (eq : v = F k (F j (F i w)))
    (ei : Free H T w i ↔ Free H T v i)
    (ej : Free H T w j ↔ Free H T v j)
    (ek : Free H T w k ↔ Free H T v k) : False := by
  let S : Finset X := {i,j,k}
  have size : S.card ≤ 3 := by
    have sz1 := card_insert_le i ({j,k} : Finset X)
    have sz2 := card_insert_le j ({k} : Finset X)
    unfold S; rw [card_singleton] at sz2; omega
  have onv : On v w S := by
    intro l hl
    simp only [S,mem_insert,mem_singleton,not_or] at hl
    rw [eq,other hl.2.2,other hl.2.1,other hl.1]
  have u := no_clash_teaching_three_face_all_masks p hp hn H hd T ht hc (T w ∩ S) S w size hf
    inter_subset_right
  have hw : w ∈ H := hf _ (fun _ _ => rfl)
  have hv := hf _ onv
  have test (l : X) (hl : l ∈ S) : (l ∈ T v ↔ l ∈ T w ∩ S) := by
    have iff : Free H T w l ↔ Free H T v l := by
      simp only [S,mem_insert,mem_singleton] at hl
      rcases hl with rfl|rfl|rfl
      · exact ei
      · exact ej
      · exact ek
    simp [Free,hw,hv] at iff
    rw [mem_inter, and_iff_left hl]
    exact not_iff_not.mp iff.symm
  have h : v = w := u.unique ⟨onv,test⟩
    ⟨fun _ _ => rfl,fun l hl => by simp [hl]⟩
  have z := congrFun h i
  rw [eq,other ik,other ij,same] at z
  cases a : w i <;> simp [a] at z

lemma bad4 (G : GoodMap H T) (i j k l : X) (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l)
    (w v : Word X) (e : v = F l (F k (F j (F i w))))
    (w1 : Free H T w i) (w2 : Free H T w j) (w3 : Free H T w k) (w4 : Free H T w l)
    (v1 : Free H T v i) (v2 : Free H T v j) (v3 : Free H T v k) (v4 : Free H T v l) : False := by
  have ne : w ≠ v := by
    intro h
    have z := congrFun h l
    rw [e,same,other (Ne.symm kl),other (Ne.symm jl),other (Ne.symm il)] at z
    cases a : w l <;> simp [a] at z
  obtain ⟨x,hx,h⟩ := G.nc w w1.1 v v1.1 ne
  have nn (m : X) (a : Free H T w m) (b : Free H T v m) : x ≠ m := by
    intro e'; rw [e'] at hx; exact hx.elim a.2 b.2
  rw [e,other (nn _ w4 v4),other (nn _ w3 v3),other (nn _ w2 v2),other (nn _ w1 v1)] at h
  exact h rfl

def Twisted (H : Set (Word X)) (T : Word X → Finset X) :=
  ∀ w i j, i ≠ j → Free H T w i → Free H T w j →
    (Free H T (F i w) j ↔ ¬ Free H T (F j w) i)

lemma fourCorners (G : GoodMap H T) (p : ℕ) (hn : Fintype.card X = 2*p+1)
    (ht : ∀ w ∈ H, (T w).card ≤ p)
    (tw : Twisted H T) (x : Word X) (i j : X) (ne : i ≠ j) :
    (Free H T (F j x) i ↔ ¬ ((Free H T x i ↔ Free H T x j) ↔ Free H T (F i x) j)) := by
  have card : ({i,j} : Finset X).card = 2 := by simp [ne]
  obtain ⟨z,hz,oz,az⟩ := NCProjection.small G p hn ht {i,j} x (by omega) (by omega)
  have alt : z = x ∨ z = F i x ∨ z = F j x ∨ z = F j (F i x) := by
    have off (k : X) (h : k ≠ i) (h' : k ≠ j) := oz k (by simp [h,h'])
    by_cases h : z i = x i <;> by_cases h' : z j = x j
    · left; funext k; by_cases e : k = i
      · rwa [e]
      by_cases e' : k = j
      · rwa [e']
      exact off k e e'
    · right;right;left;funext k
      by_cases e' : k = j
      · rw [e',same]; revert h'; cases z j <;> cases x j <;> decide
      rw [other e']
      by_cases e : k = i
      · rwa [e]
      exact off k e e'
    · right;left;funext k
      by_cases e : k = i
      · rw [e,same]; revert h; cases z i <;> cases x i <;> decide
      rw [other e]
      by_cases e' : k = j
      · rwa [e']
      exact off k e e'
    · right;right;right;funext k
      by_cases e' : k = j
      · rw [e',same,other (Ne.symm ne)]; revert h'; cases z j <;> cases x j <;> decide
      rw [other e']
      by_cases e : k = i
      · rw [e,same]; revert h; cases z i <;> cases x i <;> decide
      rw [other e]
      exact off _ e e'
  have t := tw z i j ne ⟨hz,az _ (by simp)⟩ ⟨hz,az _ (by simp)⟩
  have fi : Free H T z i := ⟨hz,az _ (by simp)⟩
  have fj : Free H T z j := ⟨hz,az _ (by simp)⟩
  have edge (v : Word X) (k : X) : Free H T (F k v) k ↔ ¬ Free H T v k :=
    (G.uniqueEdge _ _).trans (by rw [twice];rfl)
  rcases alt with rfl|rfl|rfl|rfl
  · tauto
  · rw [twice,commute,edge] at t
    rw [edge] at fi
    tauto
  · rw [commute,edge,twice] at t
    rw [edge] at fj
    tauto
  · rw [commute,twice,twice,edge,edge] at t
    rw [commute,edge] at fi
    rw [edge] at fj
    tauto

def fits (d : ℕ) : Prop :=
  (∀ x : Fin 128, (row d x == 0) = hole x) ∧
  (∀ x : Fin 128, ∀ i : Fin 7, dir d (tick x i) (2^i.val) = !(dir d x (2^i.val)))

set_option maxHeartbeats 20000000 in
lemma allfit : fits tab0 ∧ fits tab1 ∧ fits tab2 := by
  unfold fits
  decide +kernel

lemma unpack {k : ℕ} (hk : axis k = true) : ∃ i < 7, k = 2^i := by
  simp only [axis,Bool.or_eq_true,beq_iff_eq] at hk
  rcases hk with (((((rfl|rfl)|rfl)|rfl)|rfl)|rfl)|rfl
  · exact ⟨0,by decide,rfl⟩
  · exact ⟨1,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩
  · exact ⟨3,by decide,rfl⟩
  · exact ⟨4,by decide,rfl⟩
  · exact ⟨5,by decide,rfl⟩
  · exact ⟨6,by decide,rfl⟩

variable {d : ℕ} {B : Chart X H} {l : X}

noncomputable def vert (B : Chart X H) (T : Word X → Finset X) (l : X) (x : ℕ) : Bool :=
  decide (Free H T (B.u x) l)

lemma vert_iff (x : ℕ) : vert B T l x = true ↔ Free H T (B.u x) l := by
  simp [vert]

lemma up_iff (G : GoodMap H T) (x : ℕ) :
    vert B T l x = false ↔ Free H T (F l (B.u x)) l := by
  rw [← Bool.not_eq_true,vert_iff]
  exact (not_congr (G.uniqueEdge _ _)).trans not_not

lemma here (ft : fits d) (x : ℕ) (hx : x < 128) :
    row d x ≠ 0 ↔ B.u x ∈ H := by
  have ht : (row d x == 0) = hole x := ft.1 ⟨x,hx⟩
  rw [← not_iff_not]
  simp only [not_ne_iff,← B.code x hx,← ht,beq_iff_eq]

lemma lower (G : GoodMap H T) (ft : fits d) (cov : cover B T d)
    (x i : ℕ) (hx : x < 128) (hi : i < 7) :
    dir d x (2^i) = true ↔ Free H T (B.u x) (B.f i) := by
  refine ⟨cov x hx i hi,fun h => ?_⟩
  by_contra hd
  have hit : dir d (tick x i) (2^i) = true := by
    rw [show dir d (tick x i) (2^i) = !(dir d x (2^i)) from ft.2 ⟨x,hx⟩ ⟨i,hi⟩]
    rw [Bool.of_not_eq_true hd];rfl
  have z := cov _ (tick_lt hx hi) _ hi hit
  unfold NCChart.out at z
  rw [B.comm _ _ hx hi] at z
  exact (G.uniqueEdge _ _).mp h z

lemma top (G : GoodMap H T) (p : ℕ) (hn : Fintype.card X = 2*p+1)
    (ht : ∀ w ∈ H, (T w).card ≤ p)
    (tw : Twisted H T) (ft : fits d) (cov : cover B T d)
    (ext : ∀ i < 7, B.f i ≠ l) (x i : ℕ) (hx : x < 128) (hi : i < 7) :
    upper d x (2^i) (vert B T l x) (vert B T l (tick x i)) = true ↔
      Free H T (F l (B.u x)) (B.f i) := by
  have a := fourCorners G p hn ht tw (B.u x) (B.f i) l (ext i hi)
  rw [a,← lower G ft cov x i hx hi,← B.comm x i hx hi,← vert_iff,← vert_iff]
  unfold NCStack.upper
  cases dir d x (2^i) <;> cases vert B T l x <;> cases vert B T l (tick x i) <;> decide

lemma tick_cancel (x i : ℕ) : tick (tick x i) i = x := by
  simp [tick]

lemma reach {x y k : ℕ} (e : (x ^^^ y) = 2^k) : y = tick x k := by
  rw [tick,← e,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

lemma sign {a b : Bool} {P Q : Prop} (e : a = b)
    (hp : a = true ↔ P) (hq : b = true ↔ Q) : P ↔ Q := by
  rw [← hp,← hq,e]

lemma match2 {x i j : ℕ} :
    tick (tick (tick x i) j) i = tick x j := by
  have e : tick (tick x i) j = tick (tick x j) i := by unfold tick; ac_rfl
  rw [e,tick_cancel]

lemma upfull (above : ∀ x < 128, F l (B.u x) ∈ H) (x i j k : ℕ)
    (hx : x < 128) (hi : i < 7) (hj : j < 7) (hk : k < 7) :
    NCProjection.full H {B.f i,B.f j,B.f k} (F l (B.u x)) := by
  have one (v : ℕ) (hv : v < 128) :
      NCProjection.full H {B.f k} (F l (B.u v)) := by
    apply singleton _ _ (above _ hv)
    rw [commute,← B.comm _ _ hv hk]
    exact above _ (tick_lt hv hk)
  have pair (v : ℕ) (hv : v < 128) :
      NCProjection.full H {B.f j,B.f k} (F l (B.u v)) := by
    apply splitFace _ _ _ (one _ hv)
    rw [commute,← B.comm _ _ hv hj]
    exact one _ (tick_lt hv hj)
  apply splitFace _ _ _ (pair _ hx)
  rw [commute,← B.comm _ _ hx hi]
  exact pair _ (tick_lt hx hi)

lemma crossfull (above : ∀ x < 128, F l (B.u x) ∈ H) (x i j : ℕ)
    (hx : x < 128) (hi : i < 7) (hj : j < 7)
    (a : B.u x ∈ H) (b : B.u (tick (tick x i) j) ∈ H)
    (c : B.u (tick x j) ∈ H) (e : B.u (tick x i) ∈ H) :
    NCProjection.full H {B.f i,B.f j,l} (B.u x) := by
  apply splitFace
  · apply splitFace
    · exact singleton _ _ a (above _ hx)
    rw [← B.comm _ _ hx hj]
    exact singleton _ _ c (above _ (tick_lt hx hj))
  rw [← B.comm _ _ hx hi]
  apply splitFace
  · exact singleton _ _ e (above _ (tick_lt hx hi))
  rw [← B.comm _ _ (tick_lt hx hi) hj]
  exact singleton _ _ b (above _ (tick_lt (tick_lt hx hi) hj))

lemma injPow {i j : ℕ} (ne : (2:ℕ)^i ≠ 2^j) : i ≠ j := fun he => ne (by rw [he])

lemma clash3 (G : GoodMap H T) (i j l : X) (il : i ≠ l) (jl : j ≠ l)
    (x v : Word X) (eq : v = F l (F j (F i x)))
    (x1 : Free H T x i) (x2 : Free H T x j) (x3 : Free H T x l)
    (ei : Free H T x i ↔ Free H T v i)
    (ej : Free H T x j ↔ Free H T v j)
    (v3 : Free H T v l) : False := by
  have ne : v ≠ x := by
    intro h
    have hv := congrFun h l
    rw [eq,same,other (Ne.symm jl),other (Ne.symm il)] at hv
    cases a : x l <;> simp [a] at hv
  obtain ⟨k,hk,hne⟩ := G.nc v v3.1 x x3.1 ne
  have neq (a) (b : Free H T x a) (c : Free H T v a) : k ≠ a := by
    intro h
    rw [h] at hk
    exact hk.elim c.2 b.2
  rw [eq,other (neq l x3 v3),other (neq j x2 (ej.mp x2)),other (neq i x1 (ei.mp x1))] at hne
  exact hne rfl

lemma across_test (G : GoodMap H T) (p : ℕ) (hp : 1 ≤ p) (hn : Fintype.card X = 2*p+1)
    (hd : Fintype.card X * 2^Fintype.card X ≤ (Fintype.card X+1)*H.ncard)
    (ht : ∀ w ∈ H, (T w).card ≤ p)
    (tw : Twisted H T) (ft : fits d) (cov : cover B T d)
    (ext : ∀ i < 7, B.f i ≠ l)
    (above : ∀ x < 128, F l (B.u x) ∈ H)
    (x y z w : ℕ) :
    across d x y z w (vert B T l x) (vert B T l y) (vert B T l z) (vert B T l w) = false := by
  rw [← Bool.not_eq_true]
  intro h
  simp only [across,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,
    decide_eq_true_eq,Bool.not_eq_true',and_assoc] at h
  obtain ⟨hx,a,b,ne,e,v,t,r,s,c⟩ := h
  obtain ⟨i,hi,ii⟩ := unpack a
  obtain ⟨j,hj,jj⟩ := unpack b
  rw [ii,jj] at ne e
  rw [ii,reach ii] at r
  rw [jj,reach jj] at s
  have hxi := tick_lt hx hi
  have hy : y < 128 := e ▸ tick_lt hxi hj
  have ei := sign r.symm (lower G ft cov x i hx hi) (top G p hn ht tw ft cov ext y i hy hi)
  have ej := sign s.symm (lower G ft cov x j hx hj) (top G p hn ht tw ft cov ext y j hy hj)
  have eq : F l (B.u y) = F l (F (B.f j) (F (B.f i) (B.u x))) := by
    rw [← B.comm _ _ hx hi,← B.comm _ _ hxi hj]
    exact congrArg (fun n => F l (B.u n)) e.symm
  have ax := (vert_iff _).mp v
  have ay := (up_iff G _).mp t
  rcases c with ⟨c1,c2⟩|⟨c1,c2,c3,c4⟩
  · rw [ii] at c1
    rw [jj] at c2
    exact clash3 G _ _ _ (ext i hi) (ext j hj) _ _ eq
      ((lower G ft cov x i hx hi).mp c1) ((lower G ft cov x j hx hj).mp c2) ax ei ej ay
  · have eq' : tick (tick x i) j = y := e
    rw [reach ii,← eq',match2] at c3
    rw [reach jj,← eq',tick_cancel] at c4
    rw [← eq'] at c2
    have hf := crossfull above x i j hx hi hj ((here ft _ hx).mp c1)
      ((here ft _ (tick_lt hxi hj)).mp c2)
      ((here ft _ (tick_lt hx hj)).mp c3) ((here ft _ hxi).mp c4)
    exact three p hp hn hd ht G.nc _ _ _ _ (B.inj i j hi hj (injPow ne)) (ext i hi)
      hf _ eq ei ej (iff_of_true ax ay)

lemma across4_test (G : GoodMap H T) (p : ℕ) (hn : Fintype.card X = 2*p+1)
    (ht : ∀ w ∈ H, (T w).card ≤ p)
    (tw : Twisted H T) (ft : fits d) (cov : cover B T d)
    (ext : ∀ i < 7, B.f i ≠ l)
    (x y z w t : ℕ) :
    across4 d x y z w t (vert B T l x) (vert B T l y)
      (vert B T l z) (vert B T l w) (vert B T l t) = false := by
  rw [← Bool.not_eq_true]
  intro h
  simp only [across4,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq,
    Bool.not_eq_true',and_assoc] at h
  obtain ⟨hx,a,b,c,_,_,_,e,v,u,r,s,h',r',s',t'⟩ := h
  obtain ⟨i,hi,ii⟩ := unpack a
  obtain ⟨j,hj,jj⟩ := unpack b
  obtain ⟨k,hk,kk⟩ := unpack c
  rw [ii,jj,kk] at e
  rw [ii] at r r'
  rw [jj] at s s'
  rw [kk] at h' t'
  rw [reach ii] at r'
  rw [reach jj] at s'
  rw [reach kk] at t'
  have xi := tick_lt hx hi
  have xj := tick_lt xi hj
  have hy : y < 128 := e ▸ tick_lt xj hk
  refine bad4 G _ _ _ _ (ext i hi) (ext j hj) (ext k hk) _ _ ?_
    ((lower G ft cov _ _ hx hi).mp r) ((lower G ft cov _ _ hx hj).mp s)
    ((lower G ft cov _ _ hx hk).mp h') ((vert_iff _).mp v)
    ((top G p hn ht tw ft cov ext _ _ hy hi).mp r')
    ((top G p hn ht tw ft cov ext _ _ hy hj).mp s')
    ((top G p hn ht tw ft cov ext _ _ hy hk).mp t') ((up_iff G _).mp u)
  rw [← B.comm _ _ hx hi,← B.comm _ _ xi hj,← B.comm _ _ xj hk]
  exact congrArg (fun n => F l (B.u n)) e.symm

lemma upstairs_test (G : GoodMap H T) (p : ℕ) (hp : 1 ≤ p) (hn : Fintype.card X = 2*p+1)
    (hd : Fintype.card X * 2^Fintype.card X ≤ (Fintype.card X+1)*H.ncard)
    (ht : ∀ w ∈ H, (T w).card ≤ p)
    (tw : Twisted H T) (ft : fits d) (cov : cover B T d)
    (ext : ∀ i < 7, B.f i ≠ l)
    (above : ∀ x < 128, F l (B.u x) ∈ H)
    (x y u v w a b c : ℕ) :
    upstairs d x y u v w a b c (vert B T l x) (vert B T l y) (vert B T l u)
      (vert B T l v) (vert B T l w) (vert B T l a) (vert B T l b) (vert B T l c) = false := by
  rw [← Bool.not_eq_true]
  intro h
  simp only [upstairs,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
    decide_eq_true_eq,and_assoc] at h
  obtain ⟨hx,pi,pj,pk,ij,ik,_,e,ei,ej,ek,r,s,t⟩ := h
  obtain ⟨i,hi,ii⟩ := unpack pi
  obtain ⟨j,hj,jj⟩ := unpack pj
  obtain ⟨k,hk,kk⟩ := unpack pk
  rw [ii,jj,kk] at e
  rw [ii,jj] at ij
  rw [ii,kk] at ik
  rw [ii] at ei
  rw [jj] at ej
  rw [kk] at ek
  rw [ii,reach ii,← ei] at r
  rw [jj,reach jj,← ej] at s
  rw [kk,reach kk,← ek] at t
  have xi := tick_lt hx hi
  have xj := tick_lt xi hj
  have hy : y < 128 := e ▸ tick_lt xj hk
  have tp := top G p hn ht tw ft cov ext
  refine three p hp hn hd ht G.nc _ _ _ _ (B.inj i j hi hj (injPow ij))
    (B.inj i k hi hk (injPow ik)) (upfull above _ _ _ _ hx hi hj hk) _ ?_
    (sign r (tp _ _ hx hi) (tp _ _ hy hi)) (sign s (tp _ _ hx hj) (tp _ _ hy hj))
    (sign t (tp _ _ hx hk) (tp _ _ hy hk))
  have eq : tick (tick (tick x i) j) k = y := e
  rw [← eq,B.comm _ _ xj hk,B.comm _ _ xi hj,B.comm _ _ hx hi,
    commute _ l (B.f k),commute _ l (B.f j),commute _ l (B.f i)]

lemma compatible (G : GoodMap H T) (p : ℕ) (hp : 1 ≤ p) (hn : Fintype.card X = 2*p+1)
    (hd : Fintype.card X * 2^Fintype.card X ≤ (Fintype.card X+1)*H.ncard)
    (ht : ∀ w ∈ H, (T w).card ≤ p)
    (tw : Twisted H T) (ft : fits d) (cov : cover B T d)
    (ext : ∀ i < 7, B.f i ≠ l)
    (above : ∀ x < 128, F l (B.u x) ∈ H) :
    Compatible d (vert B T l) := by
  refine ⟨?_,across_test G p hp hn hd ht tw ft cov ext above,
    across4_test G p hn ht tw ft cov ext,upstairs_test G p hp hn hd ht tw ft cov ext above⟩
  intro x
  rw [← Bool.not_eq_true]
  intro h
  simp only [single,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  exact ((here (B := B) ft _ h.1.1).mpr ((vert_iff x).mp h.2).1) h.1.2
end NCExtend



namespace NCAffine
open NCStack NCChart NCTriple StablePuncture Finset
open scoped Classical
abbrev Gp (r : ℕ) := Fin r → ZMod 2

def encode (u : ℕ) : Gp 3 := fun i => if u.testBit i.val then 1 else 0
def sig (x : ℕ) : Gp 3 := encode ((0x1233210456776545476674510322301674554762301103232100123765445677654456732100123230110326745547610322301547667454567765401233210 >>> (4*x)) &&& 15)
def label (i : Fin 7) : Gp 3 := encode (i.val+1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
lemma table :
    (∀ x : Fin 128, hole x = true ↔ sig x = 0) ∧
    (∀ x : Fin 128, x.val ≠ 0 → ∃ i : Fin 7,
      tick x i < x.val ∧ sig x = sig (tick x i) + label i) ∧
    (∀ i : Fin 7, label i ≠ 0) ∧
    (∀ i j : Fin 7, label i = label j → i = j) := by
  decide +kernel


variable {X A : Type*} [Fintype X] [AddCommGroup A]

def part (a : A) (i : ZMod 2) := if i=0 then (0:A) else a

lemma piece (two : ∀ a : A, a+a=0) (a : A) (i j : ZMod 2) :
    part a (i+j) = part a i + part a j := by
  have binary : ∀ u : ZMod 2, u=0 ∨ u=1 := by decide
  rcases binary i with rfl|rfl <;> rcases binary j with rfl|rfl <;>
    simp [part,show (1:ZMod 2)+1=0 by decide,two]

def emb (a b c : A) (v : Gp 3) := part a (v 0) + part b (v 1) + part c (v 2)

lemma emb_add (two : ∀ a : A, a+a=0) (a b c : A) (v w : Gp 3) :
    emb a b c (v+w) = emb a b c v + emb a b c w := by
  simp only [emb,Pi.add_apply,piece two]
  abel

lemma emb_zero (a b c : A) : emb a b c 0 = 0 := by simp [emb,part]

lemma outside (L : X → A) (inj : Function.Injective L) (s : Finset A)
    (h : s.card < Fintype.card X) : ∃ i, L i ∉ s := by
  classical
  by_contra! h'
  have sub : univ.image L ⊆ s := by
    intro a ha
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact h' x
  have := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ] at this
  omega

lemma space (two : ∀ a : A, a+a=0) (L : X → A) (inj : Function.Injective L)
    (nz : ∀ x, L x ≠ 0) (hall : ∀ z : A, z ≠ 0 → ∃ i, L i = z)
    (hn : 7 < Fintype.card X) :
    ∃ (φ : Gp 3 → A) (e : Fin 7 → X) (l : X),
      (∀ v w, φ (v+w) = φ v + φ w) ∧ (∀ v, φ v = 0 ↔ v = 0) ∧
      (∀ i, L (e i) = φ (label i)) ∧ (∀ v, φ v ≠ L l) ∧ Function.Injective e := by
  classical
  obtain ⟨i,_⟩ := outside L inj ∅ (by simp; omega)
  obtain ⟨j,hj⟩ := outside L inj {L i} (by simp;omega)
  simp only [mem_singleton] at hj
  obtain ⟨k,hk⟩ := outside L inj {L i,L j,L i+L j} (by
    have a := card_insert_le (L i) ({L j,L i+L j} : Finset A)
    have b := card_insert_le (L j) ({L i+L j} : Finset A)
    rw [card_singleton] at b
    omega)
  simp only [mem_insert,mem_singleton,not_or] at hk
  have plus (a b : A) (hne : b ≠ a) : a+b ≠ 0 :=
    fun e => hne (add_left_cancel (e.trans (two a).symm))
  let φ := emb (L i) (L j) (L k)
  have ne (q : Fin 7) : φ (label q) ≠ 0 := by
    have h01 : L i+L j ≠ 0 := plus _ _ hj
    have h02 : L i+L k ≠ 0 := plus _ _ hk.1
    have h12 : L j+L k ≠ 0 := plus _ _ hk.2.1
    have h012 : L i+L j+L k ≠ 0 := plus _ _ hk.2.2
    have hi := nz i
    have hj' := nz j
    have hk' := nz k
    have lh : ∀ q : Fin 7, label q =
        (![![1,0,0],![0,1,0],![1,1,0],![0,0,1],![1,0,1],![0,1,1],![1,1,1]] :
        Fin 7 → Gp 3) q := by decide
    rw [lh]
    fin_cases q <;> simp [φ,emb,part,h01,h02,h12,h012,hi,hj',hk']
  have ker (v : Gp 3) : φ v = 0 ↔ v = 0 := by
    have all : ∀ u : Gp 3, u = 0 ∨ ∃ q, u = label q := by decide
    rcases all v with rfl|⟨q,rfl⟩
    · exact iff_of_true (emb_zero _ _ _) rfl
    exact iff_of_false (ne q) (table.2.2.1 q)
  have lin : ∀ u v, φ (u+v)=φ u + φ v := emb_add two (L i) (L j) (L k)
  have mono : Function.Injective φ := by
    intro u v h
    have sum : φ (u+v) = 0 := by
      rw [lin,h,two]
    have zz : v+v=0 := by funext t; exact (show ∀ x : ZMod 2, x+x=0 by decide) (v t)
    exact add_right_cancel (((ker _).mp sum).trans zz.symm)
  choose e he using (fun q => hall _ (ne q))
  obtain ⟨l,hl⟩ := outside L inj (univ.image (fun q => L (e q))) (by
    have h := card_image_le (s := (univ : Finset (Fin 7))) (f := fun q => L (e q))
    simp only [card_univ,Fintype.card_fin] at h
    omega)
  refine ⟨φ,e,l,lin,ker,he,?_,?_⟩
  · intro v hv
    have all : ∀ u : Gp 3, u = 0 ∨ ∃ q, u = label q := by decide
    rcases all v with rfl|⟨q,rfl⟩
    · exact nz l (hv.symm.trans ((ker _).mpr rfl))
    exact hl (mem_image.mpr ⟨q,mem_univ _,(he q).trans hv⟩)
  intro u v h
  exact table.2.2.2 u v (mono ((he u).symm.trans ((congrArg L h).trans (he v))))

noncomputable def W (e : Fin 7 → X) (v : Word X) (x : ℕ) : Word X :=
  fun a => if ∃ i, e i = a ∧ x.testBit i.val = true then !(v a) else v a

lemma Wtick (e : Fin 7 → X) (inj : Function.Injective e) (v : Word X) (x : ℕ) (i : Fin 7) :
    W e v (tick x i) = StablePuncture.flip (e i) (W e v x) := by
  funext a
  by_cases h : a = e i
  · subst a
    rw [same]
    simp [W,inj.eq_iff,tick,Nat.testBit_two_pow_self]
    cases x.testBit i.val <;> simp
  rw [other h]
  have iff : (∃ j, e j = a ∧ (tick x i).testBit j.val = true) ↔
      (∃ j, e j = a ∧ x.testBit j.val = true) := by
    refine exists_congr fun j => and_congr_right fun hj => ?_
    have ne : i.val ≠ j.val := fun he => h (hj.symm.trans (congrArg e (Fin.ext he.symm)))
    simp [tick,Nat.testBit_two_pow_of_ne ne]
  simp only [W,iff]

lemma makeChart (two : ∀ a : A, a+a=0) (L : X → A) (inj : Function.Injective L)
    (nz : ∀ x, L x ≠ 0) (hall : ∀ z : A, z ≠ 0 → ∃ i, L i = z)
    (hn : 7 < Fintype.card X) (σ : Word X → A) (H : Set (Word X))
    (hσ : ∀ i w, σ (StablePuncture.flip i w) = σ w + L i)
    (hmem : ∀ w, w ∈ H ↔ σ w ≠ 0) (v : Word X) (hv : v ∉ H) :
    ∃ (B : Chart X H) (l : X), (∀ i < 7, B.f i ≠ l) ∧
      ∀ x < 128, StablePuncture.flip l (B.u x) ∈ H := by
  obtain ⟨φ,e,l,lin,ker,lab,hl,ie⟩ := space two L inj nz hall hn
  have sv : σ v = 0 := not_ne_iff.mp (mt (hmem v).mpr hv)
  have chart (x : ℕ) (hx : x < 128) : σ (W e v x) = φ (sig x) := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases hz : x = 0
      · subst x
        have eq : sig 0 = 0 := (table.1 0).mp (by decide)
        have w0 : W e v 0 = v := by funext a;simp [W]
        rw [w0,sv,(ker _).mpr eq]
      obtain ⟨i,lt,eq⟩ := table.2.1 ⟨x,hx⟩ hz
      change tick x i < x at lt
      change sig x = sig (tick x i) + label i at eq
      rw [eq,lin,← ih _ lt (lt_trans lt hx),← lab,← hσ,← Wtick e ie,NCExtend.tick_cancel]
  let B : Chart X H := {
    u := W e v
    f := fun i => e ⟨i%7,Nat.mod_lt _ (by decide)⟩
    inj := by
      intro i j hi hj ne eq
      have h := congrArg Fin.val (ie eq)
      simp only [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at h
      exact ne h
    comm := by
      intro x i _ hi
      simpa only [Nat.mod_eq_of_lt hi] using Wtick e ie v x ⟨i,hi⟩
    code := by
      intro x hx
      have a : hole x = true ↔ sig x = 0 := table.1 ⟨x,hx⟩
      rw [a,hmem,not_ne_iff,chart x hx,ker] }
  refine ⟨B,l,?_,?_⟩
  · intro i _ he
    exact hl _ ((lab ⟨i%7,by omega⟩).symm.trans (congrArg L he))
  · intro x hx
    rw [hmem,hσ]
    change σ (W e v x) + L l ≠ 0
    rw [chart x hx]
    exact fun h => hl _ (add_right_cancel (h.trans (two _).symm))

end NCAffine
open NCAffine NCChart NCStack NCExtend NCTriple StablePuncture

theorem no_clash_teaching_critical_syndrome_size_le_seven
    {X A : Type*} [Fintype X] [AddCommGroup A] (two : ∀ z : A, z+z=0)
    (p : ℕ) (hp : 1 ≤ p) (hn : Fintype.card X = 2*p+1)
    (H : Set (X → Bool))
    (hd : Fintype.card X * 2^Fintype.card X ≤ (Fintype.card X+1)*H.ncard)
    (T : (X → Bool) → Finset X)
    (ht : ∀ w ∈ H, (T w).card ≤ p)
    (hc : ∀ g ∈ H, ∀ h ∈ H, g ≠ h → ∃ i, (i ∈ T g ∨ i ∈ T h) ∧ g i ≠ h i)
    (σ : (X → Bool) → A) (L : X → A)
    (hlab : Function.Injective L) (hnz : ∀ i, L i ≠ 0)
    (hall : ∀ z : A, z ≠ 0 → ∃ i, L i = z)
    (hσ : ∀ i w, σ (StablePuncture.flip i w) = σ w + L i)
    (hmem : ∀ w, w ∈ H ↔ σ w ≠ 0) :
    Fintype.card X ≤ 7 := by
  classical
  by_contra! large
  have e (x : Word X) (k : X) :
      (x ∈ H ∧ k ∉ T x) ↔ ¬ (StablePuncture.flip k x ∈ H ∧ k ∉ T (StablePuncture.flip k x)) := by
    apply no_clash_teaching_edge_saturation p hn H hd T ht hc
    · rw [same]; cases x k <;> decide
    exact fun _ h => (other h x).symm
  have G : GoodMap H T :=
    ⟨no_clash_teaching_critical_density_omitted_perfect_code p hp hn H hd T ht hc,hc,e,
     fun x k hx => (e x k).mpr (fun hh => hx hh.1)⟩
  have tw : Twisted H T := by
    intro w i j hij wi wj
    exact no_clash_teaching_syndrome_square_twist two p hp hn H hd T ht hc σ L hlab hnz hall
      hσ hmem w wi.1 i j hij wi.2 wj.2
  obtain ⟨v,⟨hv,_⟩,_⟩ := G.perf (fun _ => false)
  obtain ⟨B,l,out,entire⟩ := makeChart two L hlab hnz hall large σ H hσ hmem v hv
  obtain ⟨P,ha⟩ := no_clash_teaching_chart_normalization p hn ht G B
  have key (d) (ft : fits d) (h : cover (B.turn P) T d) :=
    compatible G p hp hn hd ht tw ft h (l := l) (fun i hi => out _ (P.valid i hi))
      (fun x hx => entire _ (P.bounded x hx))
  rcases ha with h|h|h
  · exact no_clash_teaching_vertical_case_0 _ (key _ allfit.1 h)
  · exact no_clash_teaching_vertical_case_1 _ (key _ allfit.2.1 h)
  · exact no_clash_teaching_vertical_case_2 _ (key _ allfit.2.2 h)
