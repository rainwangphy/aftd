import AFTD.Prelude
import AFTD.Kb.Tcs.HammingFirstArrayOwnership
import AFTD.Kb.Tcs.HammingSecondArrayLift
import AFTD.Kb.Tcs.WengerExtensionLongCycles
import AFTD.Kb.Tcs.WengerTernaryExtensionLongCycles
import AFTD.Kb.Tcs.WengerFiveExtensionLongCycles
import AFTD.Kb.Tcs.CyclicJoinDisjointPaths
import AFTD.Kb.Tcs.HammingShortOppositePaths
import AFTD.Kb.Tcs.HammingGridPlanePath

/-!
# hamming_product_cell_loop

Topic: graphs   Node: c253896ceec8

Provenance: helper lemma. OP-4852, IN-4003. Extends the incidence model of arXiv:2612.38329, Proposition 2.3 and Corollary 3.9. For the Hamilton case compare arXiv:2406.00401v1 Question 7.2 and the revised paper on page 13. See state/campaigns/hamming_incidence_cycle_lengths/product.md, experiments 102246 and 102899, and the OP-4398 technique of fixing both ends of each cell.

Let a be at least two and p an odd prime. Assume a line-rainbow Hamilton cycle in dimension a on the alphabet of residues modulo a. Put M=a^(ap)*p^j for any j between zero and (a-1)p with M at least p^p. For every k between M times max(6,p) and M times p^p there is a k-cycle with distinct words and coordinate lines in dimension ap on pairs of residues modulo a and p.
-/

set_option maxHeartbeats 1500000
open Finset
namespace HProd
abbrev Letter (a p : ℕ) := ZMod a × ZMod p
abbrev Sheet (a p : ℕ) := Grid a p → Letter a p
abbrev Row (p : ℕ) := ZMod p → ZMod p
abbrev Second (a p : ℕ) := Fin a → Row p
abbrev Marked (a p : ℕ) := Sheet a p × Grid a p

variable {a p m k : ℕ} [NeZero a] [Fact p.Prime]

def pack (x : First a p) (y : Second a p) (r : Fin a) (u : Row p) : Sheet a p :=
  fun z => (x z, if z.1 = r then u z.2 else y z.1 z.2)

def mark (x : Sheet a p) (b : Grid a p) : Marked a p :=
  (Function.update x b 0,b)

def E (x y : Marked a p) := x.2 = (0,0) ∧ mark x.1 y.2 = y

omit [NeZero a] in
lemma onLine {x y : Sheet a p} {b : Grid a p} :
    mark x b = mark y b ↔ ∀ z, z ≠ b → x z = y z := by
  constructor
  · intro h z hz
    simpa [mark,hz] using congrFun (congrArg Prod.fst h) z
  · intro h
    suffices Function.update x b 0 = Function.update y b 0 by exact Prod.ext this rfl
    funext z
    by_cases hz : z=b
    · simp [hz]
    simp [hz,h z hz]

lemma toLoop {F : Type*} (e : F ≃ Letter a p) (f : Fin (a*p) ≃ Grid a p)
    (x y : ℕ → Marked a p) (cl : x k = x 0)
    (ix : Set.InjOn x (Set.Iio k)) (iy : Set.InjOn y (Set.Iio k))
    (rel : ∀ i < k, E (x i) (y i) ∧ E (x (i+1)) (y i)) : WGS.Loop F (a*p) k := by
  let X (i : ℕ) (u : Fin (a*p)) := e.symm ((x i).1 (f u))
  let t (i : ℕ) := f.symm (y i).2
  have lift (i j : ℕ) (h : WGS.same (X i) (X j) (t i)) :
      ∀ z, z ≠ (y i).2 → (x i).1 z = (x j).1 z := by
    intro z hz
    have eq := e.symm.injective (h (f.symm z) (fun b => hz (f.symm.injective b)))
    simpa using eq
  refine ⟨X,t,by unfold X; rw [cl],?_,⟨?_,?_⟩⟩
  · intro i hi j hj h
    apply ix hi hj
    refine Prod.ext ?_ ((rel _ hi).1.1.trans (rel _ hj).1.1.symm)
    funext z
    have eq := e.symm.injective (congrFun h (f.symm z))
    simpa using eq
  · intro i hi z hz
    have h := (rel i hi).1.2.trans (rel i hi).2.2.symm
    exact congrArg e.symm (onLine.mp h (f z) (fun eq => hz (by simp [t,← eq])))
  · intro i hi j hj te loc
    have dir : (y i).2 = (y j).2 := f.symm.injective te
    apply iy hi hj
    calc
      y i = mark (x i).1 (y i).2 := (rel i hi).1.2.symm
      _ = mark (x j).1 (y i).2 := onLine.mpr (lift _ _ loc)
      _ = y j := by rw [dir]; exact (rel j hj).1.2

lemma sizes (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (M k : ℕ) (hm : p^p ≤ M) (hk : M*max 6 p ≤ k) (hu : k ≤ M*p^p)
    (w u : ℕ → Row p) (e : ℕ → ZMod p) :
    ∃ L : ℕ → ℕ, ∑ i ∈ range M, L i = k ∧
      ∀ i < M, 0 < L i ∧ WGSmall.Path (L i) (w i) (u i) (e i) := by
  have h := (Fact.out : p.Prime)
  have cases : p=3 ∨ p=5 ∨ 7 ≤ p := by
    have : p ≠ 4 := by rintro rfl; exact absurd h (by decide)
    have : p ≠ 6 := by rintro rfl; exact absurd h (by decide)
    omega
  rcases cases with rfl|rfl|big
  · exact WGTriAssembly.choose_paths M k (.inl hm) hk hu w u e
  · exact WGFivAssembly.choose_paths M k hm hk hu w u e
  rw [max_eq_right (show 6 ≤ p by omega)] at hk
  exact WGAssembly.choose_paths p big M k hm hk hu w u e

structure Tour (X : ℕ → First a p) (Y : ℕ → Second a p) (r : ℕ → Fin a)
    (c : ℕ → ZMod p) (M : ℕ) : Prop where
  pos : 0 < M
  point : ∀ i < M, ∀ j < M, X i = X j → r i = r j
  line : ∀ i < M, ∀ j < M, r i = r j → ∀ b : ZMod p,
    (∀ z, z ≠ (r i,b) → X i z = X j z) → (∀ u, u ≠ r i → Y i u = Y j u) → i=j
  link : ∀ i < M, ∃ y : Second a p, (∀ u, u ≠ r i → y u = Y i u) ∧
    (∀ u, u ≠ r ((i+1)%M) → y u = Y ((i+1)%M) u) ∧
    ∀ z, z ≠ (r i,c i) → X ((i+1)%M) z = X i z

omit [NeZero a] in
lemma makeTour (ha : 2 ≤ a) {X : ℕ → First a p} {r : ℕ → Fin a}
    (G : Good X r m) (j : ℕ) (hj : j ≤ (a-1)*p) :
    ∃ (A : ℕ → First a p) (Y : ℕ → Second a p) (R : ℕ → Fin a)
      (c : ℕ → ZMod p), Tour A Y R c (m*p^j) := by
  have cover (u) : ∃ i < m, r i = u := by
    obtain ⟨i,hi,h,_⟩ := G.unit u
    exact ⟨i,hi,h⟩
  have hm := G.pos
  have pos : 0 < m*p^j := Nat.mul_pos hm (pow_pos (Fact.out : p.Prime).pos _)
  obtain ⟨Y,cl,inj,step⟩ := hamming_second_array_lift (by omega) hm r cover j hj
  choose! t ht using G.step
  refine ⟨fun i => X (i%m),Y,fun i => r (i%m),fun i => t (i%m),⟨pos,?_,?_,?_⟩⟩
  · intro i _ l _ eq
    exact congrArg r (G.inj (Nat.mod_lt i hm) (Nat.mod_lt l hm) eq)
  · intro i hi l hl eq b loc off
    exact inj i hi l hl (G.lines _ (Nat.mod_lt i hm) _ (Nat.mod_lt l hm) eq b loc) off
  · intro i hi
    have rem : (i+1)%(m*p^j)%m = (i+1)%m := Nat.mod_mod_of_dvd _ (dvd_mul_right m _)
    have stepY : Y ((i+1)%(m*p^j)) = Y (i+1) := by
      rw [periodic cl pos,Nat.mod_eq_of_lt hi]
    obtain ⟨y,old,next⟩ := step _ hi
    refine ⟨y,old,?_,?_⟩
    · rw [stepY,rem]
      exact next
    · rw [rem,periodic G.close hm]
      exact ht _ (Nat.mod_lt i hm)

variable {X : ℕ → First a p} {Y : ℕ → Second a p} {r : ℕ → Fin a} {c : ℕ → ZMod p}

omit [NeZero a] [Fact p.Prime] in
lemma outside (i j : ℕ) (u v : Row p) (t : ZMod p)
    (eq : ∀ z, z ≠ (r i,t) → pack (X i) (Y i) (r i) u z = pack (X j) (Y j) (r j) v z)
    (d : Fin a) (ha : d ≠ r i) (hb : d ≠ r j) : Y i d = Y j d := by
  funext b
  have e := congrArg Prod.snd (eq (d,b) (by simp [ha]))
  simpa [pack,ha,hb] using e

omit [NeZero a] in
lemma owners (G : Tour X Y r c m)
    {i j : ℕ} (hi : i < m) (hj : j < m) (u v : Row p) :
    (pack (X i) (Y i) (r i) u = pack (X j) (Y j) (r j) v → i=j ∧ u=v) ∧
    (∀ b d, mark (pack (X i) (Y i) (r i) u) (r i,b) =
      mark (pack (X j) (Y j) (r j) v) (r j,d) → i=j ∧ b=d ∧ ∀ z, z ≠ b → u z = v z) := by
  constructor
  · intro e
    have eq : X i = X j := funext fun z => congrArg Prod.fst (congrFun e z)
    have same := G.point i hi j hj eq
    have ij := G.line i hi j hj same 0 (fun z _ => congrFun eq z)
      (fun a ha => outside i j u v 0 (fun z _ => congrFun e z) a ha (same ▸ ha))
    subst j
    refine ⟨rfl,funext fun z => ?_⟩
    simpa [pack] using congrArg Prod.snd (congrFun e (r i,z))
  · intro b d e
    have dir : (r i,b) = (r j,d) := congrArg Prod.snd e
    have same : r i = r j := congrArg Prod.fst dir
    have loc : ∀ z, z ≠ (r i,b) → pack (X i) (Y i) (r i) u z = pack (X j) (Y j) (r j) v z := by
      apply onLine.mp
      exact e.trans (congrArg (mark _) dir.symm)
    have ij := G.line i hi j hj same b (fun z hz => congrArg Prod.fst (loc z hz))
      (fun a ha => outside i j u v b loc a ha (same ▸ ha))
    subst j
    refine ⟨rfl,congrArg Prod.snd dir, fun z hz => ?_⟩
    simpa [pack] using congrArg Prod.snd (loc (r i,z) (by simp [hz]))

omit [NeZero a] [Fact p.Prime] in
lemma ends (G : Tour X Y r c m) :
    ∃ w v : ℕ → Row p, ∀ i < m, ∀ z, z ≠ (r i,c i) →
      pack (X ((i+1)%m)) (Y ((i+1)%m)) (r ((i+1)%m)) (w ((i+1)%m)) z =
      pack (X i) (Y i) (r i) (v i) z := by
  choose! B old next move using G.link
  let prev (n : ℕ) := if n=0 then m-1 else n-1
  refine ⟨fun i => B (prev i) (r i),fun i => B i (r i),?_⟩
  intro i hi z hz
  have back : prev ((i+1)%m) = i := by
    unfold prev
    rcases (show i+1 ≤ m by omega).eq_or_lt with e|lt
    · rw [e,Nat.mod_self,if_pos rfl]; omega
    rw [Nat.mod_eq_of_lt lt,if_neg (by omega)]
    omega
  dsimp only
  rw [back]
  refine Prod.ext (move i hi z hz) ?_
  simp only [pack]
  split_ifs with h g g
  · rw [← h,← g]
  · rw [← h]
    exact congrFun (old i hi z.1 g) z.2
  · rw [← g]
    exact congrFun (next i hi z.1 h).symm z.2
  · rw [← old i hi _ g,← next i hi _ h]

lemma assemble (hp : 3 ≤ p) (G : Tour X Y r c m)
    (hm : p^p ≤ m) (hk : m*max 6 p ≤ k) (hu : k ≤ m*p^p) :
    WGS.Loop (Letter a p) (a*p) k := by
  obtain ⟨w,v,hlink⟩ := ends G
  obtain ⟨L,len,paths⟩ := sizes p hp m k hm hk hu w v c
  choose! x t ix it st start final last using fun i hi => (paths i hi).2
  let z (i j : ℕ) := pack (X i) (Y i) (r i) (x i j)
  let pt (i j : ℕ) : Marked a p := (z i j,(0,0))
  let ln (i j : ℕ) := mark (z i j) (r i,t i j)
  have pts (i) (hi : i < m) (l) (hl : l < m) (b) (hb : b < L i) (d) (hd : d < L l)
      (e : pt i b = pt l d) : i=l ∧ b=d := by
    obtain ⟨rfl,eq⟩ := (owners G hi hl (x i b) (x l d)).1 (congrArg Prod.fst e)
    exact ⟨rfl,ix i hi hb hd eq⟩
  have lines (i) (hi : i < m) (l) (hl : l < m) (b) (hb : b < L i) (d) (hd : d < L l)
      (e : ln i b = ln l d) : i=l ∧ b=d := by
    obtain ⟨rfl,eq,loc⟩ := (owners G hi hl (x i b) (x l d)).2 _ _ e
    exact ⟨rfl,it i hi b hb d hd eq loc⟩
  have inside (i) (_ : i < m) (b) (_ : b < L i) : E (pt i b) (ln i b) := ⟨rfl,rfl⟩
  have step (i) (hi : i < m) (b) (h : b+1 < L i) : E (pt i (b+1)) (ln i b) := by
    refine ⟨rfl,onLine.mpr ?_⟩
    rintro ⟨u,s⟩ ne
    by_cases e : u = r i
    · have diff : s ≠ t i b := by rintro rfl; exact ne (by rw [e]; rfl)
      simp [pt,z,pack,e,st i hi b h s diff]
    simp [pt,z,pack,e]
  have link (i) (hi : i < m) : E (pt ((i+1)%m) 0) (ln i (L i-1)) := by
    refine ⟨rfl,onLine.mpr ?_⟩
    intro u ne
    change u ≠ (r i,t i (L i-1)) at ne
    rw [final i hi] at ne
    change z ((i+1)%m) 0 u = z i (L i-1) u
    unfold z
    rw [start _ (Nat.mod_lt _ G.pos),hlink i hi u ne]
    by_cases e : u.1 = r i
    · have diff : u.2 ≠ c i := fun b => ne (Prod.ext e b)
      simp [pack,e,last i hi u.2 diff]
    simp [pack,e]
  have all := cyclic_join_disjoint_paths E m G.pos L (fun i hi => (paths i hi).1)
    pt ln pts lines inside step link
  dsimp only at all
  rw [len] at all
  obtain ⟨A,B,cl,ia,ib,rel⟩ := all
  let f : Fin (a*p) ≃ Grid a p := (Fintype.equivFinOfCardEq
    (show Fintype.card (Grid a p) = a*p by simp [Grid,ZMod.card])).symm
  exact toLoop (Equiv.refl _) f A B cl ia ib rel
end HProd
open HProd

theorem hamming_product_cell_loop {a p : ℕ} [NeZero a] [Fact p.Prime] (ha : 2 ≤ a)
    (hp : 3 ≤ p) (base : WGS.Loop (ZMod a) a (a^a)) (j : ℕ) (hj : j ≤ (a-1)*p)
    (k : ℕ) (hm : p^p ≤ a^(a*p)*p^j) (hk : a^(a*p)*p^j*max 6 p ≤ k)
    (hu : k ≤ a^(a*p)*p^j*p^p) : WGS.Loop (Letter a p) (a*p) k := by
  obtain ⟨X,r,g⟩ := hamming_first_array_ownership (p := p) ha base
  obtain ⟨A,Y,R,c,G⟩ := makeTour ha g j hj
  exact assemble hp G hm hk hu
