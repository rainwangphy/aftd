import AFTD.Prelude
import AFTD.Kb.Tcs.HammingGridPlanePath

/-!
# hamming_grid_line_paths

Topic: graphs   Node: 665dd9e8b0d7

Provenance: helper lemma. OP-4398, IN-3367. arXiv:2612.38329, §3, Lemmas 3.1–3.3. The proof uses only a finite alphabet.

Over a nontrivial finite alphabet F of size q ≥ 3 and in dimension l+2 for any natural l, any two distinct words on the same coordinate line can be joined by a simple path using each coordinate line at most once, of length one or any length from 3 to (2q+1)q^l−1 inclusive.
-/

set_option maxHeartbeats 2200000
namespace WGS
open Finset

lemma pieces {q M k : ℕ} (hq : 3 ≤ q) (hM : 6 ≤ M) (lo : 4 ≤ k)
    (hi : k ≤ q*(M+1)) (ne : k ≠ 5) :
    ∃ (s : ℕ) (m : ℕ → ℕ), 2 ≤ s ∧ s ≤ q ∧ (∀ i < s, Allowed M (m i)) ∧
      (∑ i ∈ range s, (m i+1)) = k := by
  have build : ∀ r t : ℕ, 2 ≤ r → 4 ≤ t → t ≤ r*(M+1) → t ≠ 5 →
      ∃ (s : ℕ) (m : ℕ → ℕ), 2 ≤ s ∧ s ≤ r ∧ (∀ i < s, Allowed M (m i)) ∧
        (∑ i ∈ range s, (m i+1)) = t := by
    intro r
    induction r with
    | zero => intro t hr; omega
    | succ r ih =>
      intro t hr ht top nt
      by_cases small : t ≤ 2*(M+1)
      · have pair : ∃ a b : ℕ, Allowed M a ∧ Allowed M b ∧ a+1+(b+1) = t := by
          unfold Allowed
          by_cases first : t ≤ M+3
          · exact ⟨1, t-3, by omega⟩
          by_cases second : t ≤ M+5
          · exact ⟨3, t-5, by omega⟩
          exact ⟨M, t-(M+2), by omega⟩
        obtain ⟨a, b, ha, hb, ab⟩ := pair
        refine ⟨2, fun i => if i = 0 then a else b, le_rfl, hr, ?_, ?_⟩
        · intro i _
          dsimp only
          split
          · exact ha
          · exact hb
        · change (∑ i ∈ range (0+1+1), ((if i = 0 then a else b)+1)) = t
          rw [sum_range_succ, sum_range_succ, sum_range_zero]
          simpa using ab
      · have hr' : 2 ≤ r := by
          by_contra h
          have ub := Nat.mul_le_mul_right (M+1) (show r+1 ≤ 2 by omega)
          omega
        rw [Nat.succ_mul] at top
        obtain ⟨s, m, hs, sr, ok, sm⟩ :=
          ih (t-(M+1)) hr' (by omega) (by omega) (by omega)
        let m' : ℕ → ℕ := fun i => if i < s then m i else M
        have old : (∑ i ∈ range s, (m' i+1)) = t-(M+1) := by
          refine Eq.trans ?_ sm
          apply sum_congr rfl
          intro i hi'
          simp only [m', if_pos (mem_range.mp hi')]
        refine ⟨s+1, m', by omega, by omega, ?_, ?_⟩
        · intro i _
          unfold m'
          split
          · exact ok i (by assumption)
          · exact Or.inr ⟨by omega, le_rfl⟩
        · have last : m' s = M := by simp [m']
          rw [sum_range_succ, old, last]
          omega
  exact build q k (by omega) lo hi ne

lemma piecesPath {q M k : ℕ} (hq : 3 ≤ q) (hM : 6 ≤ M) (lo : M < k)
    (hi : k+1 ≤ q*(M+1)) :
    ∃ (s : ℕ) (m : ℕ → ℕ), 2 ≤ s ∧ s ≤ q ∧ (∀ i < s, Allowed M (m i)) ∧
      (∑ i ∈ range s, (m i+1)) = k+1 :=
  pieces hq hM (by omega) hi (by omega)

end WGS

open Finset
namespace WGS
variable {F : Type*} {d : ℕ}
abbrev Lift (z : F) (a : Word d F) : Word (d+1) F :=
  Fin.cons (α := fun _ => F) z a
abbrev rest (a : Word (d+1) F) : Word d F := fun i => a i.succ

lemma vertical {a b : Word (d+1) F} :
    same a b 0 ↔ rest a = rest b := by
  constructor
  · intro h
    exact funext fun i => h i.succ (Fin.succ_ne_zero i)
  intro h i ne
  cases i using Fin.cases with
  | zero => contradiction
  | succ i => exact congrFun h i

lemma flip {a b : Word d F} {j : Fin d} (h : same a b j) : same b a j :=
  fun l ne => (h l ne).symm

lemma orderLines {x : ℕ → Word d F} {t : ℕ → Fin d} {m : ℕ}
    (h : ∀ i j : ℕ, i < j → j < m → t i = t j → same (x i) (x j) (t i) → False)
    (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < m)
    (eq : t i = t j) (s : same (x i) (x j) (t i)) : i = j := by
  rcases lt_trichotomy i j with l|e|g
  · exact (h i j l hj eq s).elim
  · exact e
  exact (h j i g hi eq.symm (eq ▸ flip s)).elim

structure Seg (k : ℕ) (a b : Word (d+1) F)
    (V : Word (d+1) F → Prop) (L : Word d F → Prop) : Prop where
  pos : 0 < k
  data : ∃ (x : ℕ → Word (d+1) F) (t : ℕ → Fin (d+1)), x 0 = a ∧ x (k-1) = b ∧
    Set.InjOn x (Set.Iio k) ∧ Route x t (k-1) ∧
    (∀ i < k, V (x i)) ∧ (∀ i < k-1, t i = 0 → L (rest (x i)))

variable {k m : ℕ} {a b c e : Word (d+1) F}
    {V W S : Word (d+1) F → Prop} {L M N : Word d F → Prop}

lemma Seg.join (h : Seg k a b V L) (g : Seg m c e W M)
    (edge : rest b = rest c)
    (away : ∀ u, V u → W u → False)
    (heads : ∀ u v, V u → W v → u 0 = v 0 → k = 1 ∨ m = 1)
    (apart : ∀ z, L z → M z → False)
    (left : ¬ L (rest b)) (right : ¬ M (rest b))
    (sv : ∀ u, V u → S u) (sw : ∀ u, W u → S u)
    (nl : ∀ z, L z → N z) (nm : ∀ z, M z → N z) (nb : N (rest b)) :
    Seg (k+m) a e S N := by
  have pk := h.pos
  have pm := g.pos
  obtain ⟨x,t,x0,xb,xi,rx,vx,lx⟩ := h.data
  obtain ⟨y,r,y0,ye,yi,ry,wy,my⟩ := g.data
  let f := fun i => if i < k then x i else y (i-k)
  let p : ℕ → Fin (d+1) := fun i => if i < k-1 then t i else if i < k then 0 else r (i-k)
  have fl (i) (l : i < k) : f i = x i := if_pos l
  have fr (i) (l : k ≤ i) : f i = y (i-k) := if_neg (by omega)
  have pl (i) (l : i < k-1) : p i = t i := if_pos l
  have pr (i) (l : k ≤ i) : p i = r (i-k) := by
    simp [p,show ¬ i < k-1 by omega, show ¬ i < k by omega]
  have mid : p (k-1) = 0 := by simp [p,show k-1 < k by omega]
  have center : f (k-1) = b := (fl (k-1) (by omega)).trans xb
  refine ⟨by omega,f,p,(fl _ pk).trans x0,?_,?_,⟨?_,?_⟩,?_,?_⟩
  · rw [fr (k+m-1) (by omega), show k + m - 1 - k = m - 1 by omega, ye]
  · intro i hi j hj eq
    change i < k+m at hi
    change j < k+m at hj
    by_cases l : i < k <;> by_cases l' : j < k
    · rw [fl _ l,fl _ l'] at eq
      exact xi l l' eq
    · rw [fl _ l,fr j (by omega)] at eq
      exact (away _ (vx _ l) (eq.symm ▸ wy (j-k) (by omega))).elim
    · rw [fr i (by omega),fl _ l'] at eq
      exact (away _ (vx _ l') (eq ▸ wy (i-k) (by omega))).elim
    rw [fr i (by omega),fr j (by omega)] at eq
    have z := yi (show i-k < m by omega) (show j-k < m by omega) eq
    omega
  · intro i hi
    rcases lt_trichotomy i (k-1) with l|eq|big
    · rw [fl i (by omega),fl (i+1) (by omega),pl _ l]
      exact rx.step _ l
    · subst i
      rw [center, show k-1+1 = k by omega,fr k le_rfl,Nat.sub_self,y0,mid,vertical,edge]
    rw [fr i (by omega),fr (i+1) (by omega),pr i (by omega),show i+1-k = i-k+1 by omega]
    exact ry.step _ (by omega)
  · apply orderLines
    intro i j ij hj eq w
    by_cases jl : j < k-1
    · rw [pl i (by omega),pl j jl] at eq
      rw [fl i (by omega),fl j (by omega),pl i (by omega)] at w
      exact ij.ne (rx.lines i (by omega) j jl eq w)
    by_cases il : k ≤ i
    · rw [pr i il,pr j (by omega)] at eq
      rw [fr i il,fr j (by omega),pr i il] at w
      have := ry.lines (i-k) (by omega) (j-k) (by omega) eq w
      omega
    by_cases jm : j = k-1
    · subst j
      rw [pl _ ij,mid] at eq
      rw [fl i (by omega),center,pl _ ij,eq,vertical] at w
      exact left (w ▸ lx i ij eq)
    by_cases im : i = k-1
    · subst i
      rw [mid,pr j (by omega)] at eq
      rw [center,fr j (by omega),mid,vertical] at w
      exact right (w.symm ▸ my (j-k) (by omega) eq.symm)
    have ll : i < k-1 := by omega
    rw [pl _ ll,pr j (by omega)] at eq
    rw [fl i (by omega),fr j (by omega),pl _ ll] at w
    by_cases z : t i = 0
    · rw [z,vertical] at w
      exact apart _ (lx _ ll z) (w.symm ▸ my (j-k) (by omega) (eq.symm.trans z))
    have := heads _ _ (vx i (by omega)) (wy (j-k) (by omega)) (w 0 (Ne.symm z))
    omega
  · intro i hi
    by_cases l : i < k
    · rw [fl _ l]
      exact sv _ (vx _ l)
    rw [fr i (by omega)]
    exact sw _ (wy _ (by omega))
  intro i hi eq
  rcases lt_trichotomy i (k-1) with l|q|big
  · rw [pl _ l] at eq
    rw [fl i (by omega)]
    exact nl _ (lx i l eq)
  · subst i
    rwa [center]
  rw [pr i (by omega)] at eq
  rw [fr i (by omega)]
  exact nm _ (my (i-k) (by omega) eq)

end WGS

open Finset
namespace WGS
variable {F : Type*} {d : ℕ}
variable {k m : ℕ} {a b : Word (d+1) F}
    {V : Word (d+1) F → Prop} {L : Word d F → Prop}

@[simp] lemma lift0 (u : F) (v : Word d F) : Lift u v 0 = u := by simp [Lift]
@[simp] lemma liftS (u : F) (v : Word d F) (i : Fin d) : Lift u v i.succ = v i := by simp [Lift]
@[simp] lemma restLift (u : F) (v : Word d F) : rest (Lift u v) = v := by
  funext i
  exact liftS _ _ _
@[simp] lemma unpack (v : Word (d+1) F) : Lift (v 0) (rest v) = v := by
  funext i
  cases i using Fin.cases with
  | zero => exact lift0 _ _
  | succ i => exact liftS _ _ _

lemma Seg.toPath (h : Seg k a b V L) : Path a b (k-1) := by
  obtain ⟨x,t,p,q,u,r,_⟩ := h.data
  have pk := h.pos
  exact ⟨x,t,p,q,u.mono (fun i (hi : i ≤ k-1) => show i < k by omega),r⟩

lemma Seg.close (h : Seg k a b V L) (eq : rest b = rest a) (free : ¬ L (rest b)) :
    Loop F (d+1) k := by
  obtain ⟨x,t,p,q,u,r,_,lt⟩ := h.data
  have pk := h.pos
  let y (i : ℕ) := if i < k then x i else a
  let w (i : ℕ) := if i < k-1 then t i else (0 : Fin (d+1))
  have yy (i) (hi : i < k) : y i = x i := if_pos hi
  have ww (i) (hi : i < k-1) : w i = t i := if_pos hi
  have last : w (k-1) = 0 := by simp [w]
  refine ⟨y,w,by simp [y,pk,p],?_,⟨?_,?_⟩⟩
  · intro i hi j hj h'
    rw [yy i hi,yy j hj] at h'
    exact u hi hj h'
  · intro i hi
    rw [yy _ hi]
    by_cases l : i < k-1
    · rw [ww _ l,yy (i+1) (by omega)]
      exact r.step i l
    rw [show i=k-1 by omega,last,q,show k-1+1=k by omega,show y k=a by simp [y],vertical,eq]
  apply orderLines
  intro i j ij hj dir loc
  have hi : i < k-1 := by omega
  rw [ww _ hi] at dir
  rw [yy i (by omega),yy j hj,ww _ hi] at loc
  by_cases l : j < k-1
  · rw [ww j l] at dir
    exact ij.ne (r.lines _ hi _ l dir loc)
  have e : j=k-1 := by omega
  subst j
  rw [last] at dir
  rw [q,dir,vertical] at loc
  exact free (loc ▸ lt i hi dir)

lemma single (a : Word (d+1) F) :
    Seg 1 a a (fun v => v = a) (fun _ => False) := by
  refine ⟨by omega,fun _ => a,fun _ => 0,rfl,rfl,?_,⟨?_,?_⟩,fun _ _ => rfl,?_⟩
  · intro i hi j hj _
    change i < 1 at hi
    change j < 1 at hj
    omega
  all_goals intro i hi; omega

lemma layer {u v : Word d F} (z : F) (h : Path u v m)
    {R : Word (d+1) F → Prop} (ok : ∀ w : Word d F, R (Lift z w)) :
    Seg (m+1) (Lift z u) (Lift z v) R (fun _ => False) := by
  obtain ⟨x,t,hx,hy,inj,p⟩ := h
  refine ⟨by omega,fun i => Lift z (x i),fun i => (t i).succ,
    congrArg _ hx,?_,?_,⟨?_,?_⟩,fun i _ => ok _,fun i _ => Fin.succ_ne_zero (t i)⟩
  · simpa using congrArg (Lift z) hy
  · intro i hi j hj eq
    change i < m+1 at hi
    change j < m+1 at hj
    have := congrArg rest eq
    simp only [restLift] at this
    exact inj (show i ≤ m by omega) (show j ≤ m by omega) this
  · intro i hi l ne
    cases l using Fin.cases with
    | zero => simp
    | succ l =>
      rw [liftS,liftS]
      exact p.step i (by omega) l (fun he => ne (congrArg Fin.succ he))
  intro i hi j hj dir loc
  apply p.lines i (by omega) j (by omega) (Fin.succ_injective _ dir)
  intro l ne
  simpa only [liftS] using loc l.succ (fun e => ne (Fin.succ_injective _ e))

def Rich (F : Type*) (d M : ℕ) :=
  ∀ (a b : Word d F) (j : Fin d), a ≠ b → same a b j →
    ∀ k, Allowed M k → Path a b k


lemma tower {s : ℕ} (hs : 0 < s) (z : ℕ → F) (A : ℕ → Word d F) (r : ℕ → ℕ)
    (iz : ∀ i < s, ∀ j < s, z i = z j → i = j)
    (ia : ∀ i, 0 < i → i < s → ∀ j, 0 < j → j < s → A i = A j → i = j)
    (p : ∀ i < s, Path (A i) (A (i+1)) (r i)) :
    Seg (∑ i ∈ range s, (r i+1)) (Lift (z 0) (A 0)) (Lift (z (s-1)) (A s))
      (fun v => ∃ i < s, v 0 = z i) (fun w => ∃ i, 0 < i ∧ i < s ∧ w = A i) := by
  induction s with
  | zero => omega
  | succ s ih =>
    rw [sum_range_succ, Nat.succ_sub_one]
    by_cases h : s = 0
    · subst s
      simp only [sum_range_zero,zero_add]
      obtain ⟨pos,x,t,l,q,inj,rte,hv,hl⟩ := layer (z 0) (p 0 (by omega))
        (R:=fun v => ∃ i < 1, v 0 = z i) (fun _ => ⟨0,by omega,lift0 _ _⟩)
      exact ⟨pos,x,t,l,q,inj,rte,hv,fun i hi eq => (hl i hi eq).elim⟩
    have old := ih (by omega) (fun i a j b => iz i (by omega) j (by omega))
      (fun i a b j c e => ia i a (by omega) j c (by omega)) (fun i a => p i (by omega))
    have new := layer (z s) (p s (by omega)) (R:=fun v => v 0 = z s) (lift0 (z s))
    refine old.join new (by simp) ?_ ?_ (fun _ _ h => h) ?_ (fun h => h)
      ?_ ?_ ?_ (fun _ h => h.elim) ?_
    · rintro v ⟨i,hi,e⟩ f
      exact hi.ne (iz i (by omega) s (by omega) (e.symm.trans f))
    · rintro u v ⟨i,hi,e⟩ f eq
      exact (hi.ne (iz i (by omega) s (by omega) (e.symm.trans (eq.trans f)))).elim
    · rintro ⟨i,ip,il,e⟩
      rw [restLift] at e
      exact il.ne (ia i ip (by omega) s (by omega) (by omega) e.symm)
    · rintro v ⟨i,hi,e⟩
      exact ⟨i,by omega,e⟩
    · exact fun v e => ⟨s,by omega,e⟩
    · rintro w ⟨i,ip,il,e⟩
      exact ⟨i,ip,by omega,e⟩
    exact ⟨s,by omega,by omega,restLift _ _⟩

end WGS

open Finset
namespace WGS
variable {F : Type*} {d M : ℕ}
lemma tailSeg (w : F) {x : ℕ → Word d F} {t : ℕ → Fin d} {m : ℕ}
    (pm : 0 < m) (p : Route x t m) (inj : Set.InjOn x (Set.Iic m)) :
    Seg m (Lift w (x 1)) (Lift w (x m)) (fun v => v 0 = w ∧ v ≠ Lift w (x 0))
      (fun _ => False) := by
  refine ⟨pm,fun i => Lift w (x (i+1)),fun i => (t (i+1)).succ,rfl,?_,?_,⟨?_,?_⟩,
    ?_,fun i _ => Fin.succ_ne_zero (t (i+1))⟩
  · dsimp only
    rw [show m-1+1=m by omega]
  · intro i hi j hj eq
    change i < m at hi
    change j < m at hj
    have h := congrArg rest eq
    simp only [restLift] at h
    exact Nat.succ.inj (inj (show i+1 ≤ m by omega) (show j+1 ≤ m by omega) h)
  · intro i hi l ne
    cases l using Fin.cases with
    | zero => simp
    | succ l =>
      rw [liftS,liftS]
      exact p.step (i+1) (by omega) l (fun he => ne (congrArg Fin.succ he))
  · intro i hi j hj dir loc
    apply Nat.succ.inj
    apply p.lines (i+1) (by omega) (j+1) (by omega) (Fin.succ_injective _ dir)
    intro l ne
    simpa only [liftS] using loc l.succ (fun e => ne (Fin.succ_injective _ e))
  intro i hi
  refine ⟨lift0 _ _,fun eq => ?_⟩
  have h := congrArg rest eq
  simp only [restLift] at h
  have := inj (show i+1 ≤ m by omega) (show 0 ≤ m by omega) h
  omega

variable [Fintype F]
lemma anchors {u v : Word d F} {j : Fin d} (ne : u ≠ v) (eq : same u v j)
    (s : ℕ) (ps : 0 < s) (lt : s < Fintype.card F) :
    ∃ A : ℕ → Word d F, A 0 = u ∧ A s = v ∧
      (∀ i ≤ s, ∀ l ≤ s, A i = A l → i = l) ∧
      (∀ i l, same (A i) (A l) j) := by
  have diff : u j ≠ v j := by
    intro h
    apply ne
    funext i
    by_cases e : i = j
    · exact e.symm ▸ h
    exact eq i e
  obtain ⟨f,h0,hs,inj⟩ := planeEnum (u j) (v j) diff s ps lt
  let A : ℕ → Word d F := fun i r => if r = j then f i else u r
  refine ⟨A,?_,?_,?_,?_⟩
  · funext r
    by_cases e : r = j <;> simp [A,e,h0]
  · funext r
    by_cases e : r = j
    · simp [A,e,hs]
    simp [A,e,eq r e]
  · intro i hi l hl e
    apply inj i (by omega) l (by omega)
    simpa [A] using congrFun e j
  intro i l r e
  simp [A,e]

lemma extend [Nontrivial F] (hq : 3 ≤ Fintype.card F) (hM : 6 ≤ M)
    (rich : Rich F d M) (u v : Word d F) (j : Fin d) (ne : u ≠ v) (eq : same u v j)
    (w : F) (k : ℕ) (a : Allowed (Fintype.card F*(M+1)-1) k) :
    Path (Lift w u) (Lift w v) k := by
  by_cases small : k ≤ M
  · have h := rich u v j ne eq k (by unfold Allowed at *; omega)
    exact (layer w h (R := fun _ => True) (fun _ => trivial)).toPath
  obtain ⟨s,m,hs,sq,ok,total⟩ := piecesPath hq hM (show M < k by omega)
    (by unfold Allowed at a; omega)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  rw [sum_range_succ] at total
  have last := ok s (by omega)
  have pm : 0 < m s := by unfold Allowed at last; omega
  obtain ⟨x,t,rfl,rfl,inj,rte⟩ := rich u v j ne eq (m s) last
  have fresh : x 0 ≠ x 1 := by
    intro e
    have := inj (show 0 ≤ m s by omega) (show 1 ≤ m s by omega) e
    omega
  obtain ⟨A,h0,he,ia,al⟩ := anchors fresh (rte.step 0 pm) s (by omega) (by omega)
  obtain ⟨w',hw⟩ := exists_ne w
  obtain ⟨z,zw,_,iz⟩ := planeEnum w w' hw.symm 1 (by omega) (by omega)
  have zne (i : ℕ) (hi : i < s) : z (i+1) ≠ w := by
    intro e
    have := iz (i+1) (by omega) 0 (by omega) (e.trans zw.symm)
    omega
  have high := tower (show 0 < s by omega) (fun i => z (i+1)) A m
    (fun i hi l hl e => Nat.succ.inj (iz (i+1) (by omega) (l+1) (by omega) e))
    (fun i _ hi l _ hl => ia i (by omega) l (by omega)) (by
      intro i hi
      exact rich _ _ (t 0) (fun e => hi.ne' (by
        have := ia i (by omega) (i+1) (by omega) e
        omega)) (al _ _) _ (ok i (by omega)))
  rw [h0,he] at high
  have inner : Seg ((∑ i ∈ range s, (m i+1)) + m s)
      (Lift (z 1) (x 0)) (Lift w (x (m s))) (fun v => v ≠ Lift w (x 0))
      (fun y => y ≠ x 0) := by
    refine high.join (tailSeg w pm rte inj) (by simp) ?_ ?_ (fun _ _ h => h) ?_
      (fun h => h) ?_ (fun _ h => h.2) ?_ (fun _ h => h.elim) ?_
    · rintro v ⟨i,hi,h⟩ g
      exact zne _ hi (h.symm.trans g.1)
    · rintro v y ⟨i,hi,h⟩ g e
      exact (zne _ hi (h.symm.trans (e.trans g.1))).elim
    · rintro ⟨i,ip,il,e⟩
      rw [restLift] at e
      exact il.ne (ia i (by omega) s le_rfl (e.symm.trans he.symm))
    · rintro v ⟨i,hi,h⟩ rfl
      exact zne _ hi (h.symm.trans (lift0 _ _))
    · rintro y ⟨i,ip,il,rfl⟩ e
      exact ip.ne' (ia i (by omega) 0 (by omega) (e.trans h0.symm))
    simp [fresh.symm]
  have res := (single (Lift w (x 0))).join inner (S:=fun _ => True) (N:=fun _ => True)
    (by simp) (fun v e h => h e) (fun _ _ _ _ _ => Or.inl rfl)
    (fun _ h => h.elim) (fun h => h) (by simp)
    (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) trivial
  have len : 1 + ((∑ i ∈ range s, (m i+1)) + m s) - 1 = k := by omega
  exact len ▸ res.toPath

end WGS

open Finset
namespace WGS
variable {F : Type*} {d M : ℕ}
lemma permute {u v : Word d F} {k : ℕ} (e : Equiv.Perm (Fin d))
    (p : Path (u ∘ e) (v ∘ e) k) : Path u v k := by
  obtain ⟨x,t,h0,hk,inj,r⟩ := p
  refine ⟨fun i => x i ∘ e.symm, fun i => e (t i), ?_, ?_, ?_, ⟨?_,?_⟩⟩
  · funext l
    simp [h0]
  · funext l
    simp [hk]
  · intro i hi j hj eq
    apply inj hi hj
    funext l
    simpa using congrFun eq (e l)
  · intro i hi l ne
    apply r.step _ hi
    intro eq
    exact ne ((e.apply_symm_apply l).symm.trans (congrArg e eq))
  intro i hi j hj dir loc
  apply r.lines _ hi _ hj (e.injective dir)
  intro l ne
  simpa using loc (e l) (fun eq => ne (e.injective eq))

lemma edge {u v : Word d F} {j : Fin d} (ne : u ≠ v) (eq : same u v j) :
    Path u v 1 := by
  refine ⟨fun i => if i = 0 then u else v,fun _ => j,by simp, by simp, ?_, ⟨?_,?_⟩⟩
  · intro i hi l hl e
    change i ≤ 1 at hi
    change l ≤ 1 at hl
    interval_cases i <;> interval_cases l <;> simp_all [ne.symm]
  · intro i hi
    have : i = 0 := by omega
    subst i
    exact eq
  intro i hi l hl
  omega

variable [Fintype F] [Nontrivial F]
lemma nextRich (hq : 3 ≤ Fintype.card F) (hM : 6 ≤ M) (hd : 0 < d)
    (rich : Rich F d M) : Rich F (d+1) (Fintype.card F*(M+1)-1) := by
  have step (a b : Word (d+1) F) (j : Fin d) (ne : a ≠ b) (eq : same a b j.succ)
      (k : ℕ) (ok : Allowed (Fintype.card F*(M+1)-1) k) : Path a b k := by
    have heads := eq 0 (Fin.succ_ne_zero j).symm
    have diff : rest a ≠ rest b := by
      intro e
      apply ne
      exact (unpack a).symm.trans (by rw [e,heads,unpack])
    have line : same (rest a) (rest b) j :=
      fun i h => eq i.succ (fun e => h (Fin.succ_injective _ e))
    have p := extend hq hM rich _ _ j diff line (a 0) k ok
    rwa [unpack,heads,unpack] at p
  intro a b j ne eq k ok
  cases j using Fin.cases with
  | succ j => exact step a b j ne eq k ok
  | zero =>
    let i : Fin d := ⟨0,hd⟩
    let e := Equiv.swap 0 i.succ
    apply permute e
    refine step _ _ i ?_ ?_ k ok
    · intro h
      apply ne
      funext l
      simpa using congrFun h (e.symm l)
    intro l h
    apply eq
    intro q
    exact h (e.injective (q.trans (Equiv.swap_apply_right 0 i.succ).symm))
end WGS
open WGS

theorem hamming_grid_line_paths {F : Type*} [Fintype F] [Nontrivial F] (hq : 3 ≤ Fintype.card F) (l : ℕ) :
    Rich F (l+2) ((2*Fintype.card F+1)*Fintype.card F^l-1) := by
  induction l with
  | zero =>
    rw [pow_zero,mul_one,Nat.add_sub_cancel]
    intro a b j ne eq k ok
    rcases ok with rfl|⟨lo,hi⟩
    · exact edge ne eq
    exact hamming_grid_plane_path hq a b ne k lo hi
  | succ l ih =>
    have lb := Nat.mul_le_mul_left (2*Fintype.card F+1) (Nat.one_le_pow l (Fintype.card F) (by omega))
    rw [mul_one] at lb
    have res := nextRich hq (by omega) (by omega) ih
    rw [Nat.sub_add_cancel (by omega),mul_comm (Fintype.card F),mul_assoc,← pow_succ] at res
    exact res
