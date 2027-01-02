import AFTD.Prelude
import AFTD.Kb.Tcs.UlamAnchorGapCoupling
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_unit_shift_embedding

Topic: combinatorics   Node: a6e6eeeecf1a

Provenance: helper lemma. IN-3959, toward ulam_three_regular_slices for OP-4544, arXiv:2403.02276. See state/campaigns/ulam_anticode_conjecture/slices.md and cells-3959.md.

Two permutations with no common ordered triple admit rational times increasing strictly in the first order, with pairwise distinct nonzero fractional parts and integer parts between zero and the corresponding zero-based first ranks. Adding zero or one to each time gives exactly the reverse of the second order.
-/

set_option maxHeartbeats 2000000
namespace UStair
open Finset UBound
open scoped Classical
noncomputable section
variable {n : ℕ} {a b : Word n} {i j : Fin n}
def near (a b : Word n) (i j : Fin n) :=
  ∃ h k, pos a h ≤ pos a i ∧ pos a j ≤ pos a k ∧ pos b h < pos b k

def raise (a b : Word n) (i : Fin n) :=
  ∃ k, pos a i < pos a k ∧ pos b i < pos b k

def step (a b : Word n) (i : Fin n) : ℕ := if raise a b i then 1 else 0

def time (r : Fin n → ℕ) (u : Fin n → ℚ) (i : Fin n) := (r i : ℚ) + u i
def Good (a b : Word n) (d : ℕ) (r : Fin n → ℕ) (u : Fin n → ℚ) :=
  (∀ i, pos a i < d → r i ≤ pos a i ∧ 0 < u i ∧ u i < 1) ∧
  ∀ i j, pos a i < pos a j → pos a j < d →
    u i ≠ u j ∧ time r u i < time r u j ∧
    (near a b i j → time r u j < time r u i + 1) ∧
    (¬ near a b i j → time r u i + 1 < time r u j)

lemma inj {x y : Fin n} (h : pos a x = pos a y) : x = y :=
  a.symm.injective (Fin.ext h)


lemma place (d : ℕ) (L H F : Finset ℚ)
    (lo : ∀ x ∈ L, x < (d:ℚ)+1) (up : ∀ y ∈ H, 0 < y)
    (order : ∀ x ∈ L, ∀ y ∈ H, x < y) :
    ∃ (r : ℕ) (u : ℚ), r ≤ d ∧ 0 < u ∧ u < 1 ∧ u ∉ F ∧
      (∀ x ∈ L, x < (r:ℚ)+u) ∧ ∀ y ∈ H, (r:ℚ)+u < y := by
  let P := insert (0 : ℚ) L
  let Q := insert ((d : ℚ) + 1) H
  have p0 : (0 : ℚ) ∈ P := mem_insert_self _ _
  have qd : (d : ℚ) + 1 ∈ Q := mem_insert_self _ _
  have cross : ∀ x ∈ P, ∀ y ∈ Q, x < y := by
    intro x hx y hy
    rcases mem_insert.mp hx with rfl | hx
    · rcases mem_insert.mp hy with rfl | hy
      · positivity
      · exact up y hy
    · rcases mem_insert.mp hy with rfl | hy
      · exact lo x hx
      · exact order x hx y hy
  let x := P.max' ⟨_, p0⟩
  let y := Q.min' ⟨_, qd⟩
  have hx : x ∈ P := P.max'_mem ⟨_, p0⟩
  have hy : y ∈ Q := Q.min'_mem ⟨_, qd⟩
  have x0 : 0 ≤ x := P.le_max' _ p0
  have xy : x < y := cross x hx y hy
  let r := Nat.floor x
  have rd : r ≤ d := by
    apply Nat.le_of_lt_succ
    apply (Nat.floor_lt x0).mpr
    rw [Nat.cast_succ]
    exact cross x hx _ qd
  have rx : (r : ℚ) ≤ x := Nat.floor_le x0
  have xr : x < (r : ℚ) + 1 := Nat.lt_floor_add_one x
  have gap : x - (r : ℚ) < min 1 (y - (r : ℚ)) := by
    exact lt_min (by linarith only [xr]) (sub_lt_sub_right xy _)
  obtain ⟨u, hu, hF⟩ := (Set.Ioo_infinite gap).exists_notMem_finset F
  obtain ⟨hu1, huy⟩ := lt_min_iff.mp hu.2
  have xu : x < (r : ℚ) + u := by linarith only [hu.1]
  have uy : (r : ℚ) + u < y := by linarith only [huy]
  refine ⟨r, u, rd, lt_of_le_of_lt (sub_nonneg.mpr rx) hu.1, hu1, hF, ?_, ?_⟩
  · intro a ha
    exact lt_of_le_of_lt (P.le_max' a (mem_insert_of_mem ha)) xu
  · intro a ha
    exact lt_of_lt_of_le uy (Q.min'_le a (mem_insert_of_mem ha))


lemma install {r : Fin n → ℕ} {u : Fin n → ℚ} (g : Good a b (pos a j) r u)
    {R : ℕ} {v : ℚ} (hr : R ≤ pos a j) (hv : 0 < v ∧ v < 1)
    (diff : ∀ i, pos a i < pos a j → u i ≠ v)
    (earlier : ∀ i, pos a i < pos a j → time r u i < (R:ℚ)+v)
    (close : ∀ i, pos a i < pos a j → near a b i j → (R:ℚ)+v < time r u i + 1)
    (far : ∀ i, pos a i < pos a j → ¬ near a b i j → time r u i + 1 < (R:ℚ)+v) :
    Good a b (pos a j + 1) (Function.update r j R) (Function.update u j v) := by
  have ne (k : Fin n) (hk : pos a k < pos a j) : k ≠ j :=
    fun h => hk.ne (congrArg (pos a) h)
  constructor
  · intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with h | h
    · have hij := UStair.inj h
      subst i
      simp only [Function.update_self]
      exact ⟨hr, hv⟩
    simpa only [Function.update_of_ne (ne i h)] using g.1 i h
  intro i k hik hk
  have hkj : pos a k ≤ pos a j := Nat.le_of_lt_succ hk
  have hi : pos a i < pos a j := hik.trans_le hkj
  rcases hkj.eq_or_lt with h | h
  · have eq := UStair.inj h
    subst k
    simp only [time, Function.update_of_ne (ne i hi), Function.update_self]
    exact ⟨diff i hi, earlier i hi, close i hi, far i hi⟩
  simpa only [time, Function.update_of_ne (ne i hi), Function.update_of_ne (ne k h)]
    using g.2 i k hik h

lemma shifted (h : ulam_lcs n a b ≤ 2) {r : Fin n → ℕ} {u : Fin n → ℚ}
    (g : Good a b n r u) (ij : pos a i < pos a j) :
    (pos b i < pos b j →
      time r u j + (step a b j : ℚ) < time r u i + (step a b i : ℚ)) ∧
    (pos b j < pos b i →
      time r u i + (step a b i : ℚ) < time r u j + (step a b j : ℚ)) := by
  obtain ⟨c, hc⟩ := UGap.ranks a b h
  have diff {x y : Fin n} (ax : pos a x < pos a y) (bx : pos b x < pos b y) :
      c x ≠ c y := fun e => bx.asymm (hc.2 x y e ax)
  have stop {x y : Fin n} (ax : pos a x < pos a y) (bx : pos b x < pos b y) :
      ¬ raise a b y := by
    rintro ⟨z, ay, byz⟩
    have hx := hc.1 x
    have hy := hc.1 y
    have hz := hc.1 z
    have xy := diff ax bx
    have yz := diff ay byz
    have xz := diff (ax.trans ay) (bx.trans byz)
    omega
  obtain ⟨_, earlier, close, far⟩ := g.2 i j ij (a.symm j).isLt
  constructor
  · intro up
    have ri : raise a b i := ⟨j, ij, up⟩
    simp only [step, if_pos ri, if_neg (stop ij up), Nat.cast_one, Nat.cast_zero, add_zero]
    exact close ⟨i, j, le_rfl, le_rfl, up⟩
  intro down
  by_cases ri : raise a b i
  · by_cases rj : raise a b j
    · simp only [step, if_pos ri, if_pos rj, Nat.cast_one]
      linarith only [earlier]
    have apart : ¬ near a b i j := by
      rintro ⟨x, y, hx, hy, xy⟩
      have left : pos b i ≤ pos b x := by
        refine le_of_not_gt fun bx => ?_
        have ax : pos a x < pos a i :=
          lt_of_le_of_ne hx (fun e => bx.ne (congrArg (pos b) (inj e)))
        exact stop ax bx ri
      have right : pos b y ≤ pos b j := by
        refine le_of_not_gt fun by' => ?_
        have ay : pos a j < pos a y :=
          lt_of_le_of_ne hy (fun e => by'.ne (congrArg (pos b) (inj e)))
        exact rj ⟨y, ay, by'⟩
      exact down.asymm (lt_of_le_of_lt left (xy.trans_le right))
    simp only [step, if_pos ri, if_neg rj, Nat.cast_one, Nat.cast_zero, add_zero]
    exact far apart
  rw [show step a b i = 0 from if_neg ri, Nat.cast_zero, add_zero]
  exact earlier.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg _))


lemma grow {r : Fin n → ℕ} {u : Fin n → ℚ} (g : Good a b (pos a j) r u) :
    ∃ r' u', Good a b (pos a j + 1) r' u' := by
  let I := univ.filter (fun i => pos a i < pos a j)
  let L := I.image (time r u) ∪ (I.filter (fun i => ¬ near a b i j)).image
    (fun i => time r u i + 1)
  let H := (I.filter (fun i => near a b i j)).image (fun i => time r u i + 1)
  have lim (i) (hi : i ∈ I) : 0 < time r u i ∧ time r u i < (pos a j:ℚ) := by
    obtain ⟨e,l,t⟩ := g.1 i (mem_filter.mp hi).2
    have rj : (r i:ℚ)+1 ≤ pos a j := by
      exact_mod_cast (show r i + 1 ≤ pos a j from Nat.lt_of_le_of_lt e (mem_filter.mp hi).2)
    unfold time
    exact ⟨by positivity,by linarith⟩
  have lo (x) (hx : x ∈ L) : x < (pos a j:ℚ)+1 := by
    rcases mem_union.mp hx with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      linarith only [(lim i hi).2]
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact add_lt_add_left (lim i (mem_filter.mp hi).1).2 _
  have up (y) (hy : y ∈ H) : 0 < y := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    linarith only [(lim i (mem_filter.mp hi).1).1]
  have order (x) (hx : x ∈ L) (y) (hy : y ∈ H) : x < y := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
    obtain ⟨km,⟨h,l,ah,al,bl⟩⟩ := mem_filter.mp hk
    have kj := (mem_filter.mp km).2
    rcases mem_union.mp hx with h'|h'
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h'
      rcases lt_trichotomy (pos a i) (pos a k) with ik|ik|ik
      · exact lt_trans (g.2 i k ik kj).2.1 (by linarith)
      · rw [inj ik]; linarith
      have ij := (mem_filter.mp hi).2
      exact (g.2 k i ik ij).2.2.1 ⟨h,l,ah,ij.le.trans al,bl⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h'
    have no := (mem_filter.mp hi).2
    have ik : pos a i < pos a k := by
      exact lt_of_not_ge fun ki => no ⟨h,l,ah.trans ki,al,bl⟩
    exact add_lt_add_left (g.2 i k ik kj).2.1 _
  obtain ⟨R,v,hr,hv,vt,diff,p,q⟩ := place (pos a j) L H (I.image u) lo up order
  refine ⟨_,_,install g hr ⟨hv,vt⟩ ?_ ?_ ?_ ?_⟩
  · intro i hi eq
    exact diff (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,eq⟩)
  · intro i hi
    exact p _ (mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hi⟩)))
  · intro i hi h
    exact q _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,h⟩))
  intro i hi h
  exact p _ (mem_union_right _ (mem_image_of_mem _
    (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,h⟩)))

lemma build (a b : Word n) (k : ℕ) (hk : k ≤ n) : ∃ r u, Good a b k r u := by
  induction k with
  | zero =>
    exact ⟨fun _ => 0,fun _ => 0,by simp [Good]⟩
  | succ k ih =>
    obtain ⟨r,u,h⟩ := ih (by omega)
    let j := a ⟨k,hk⟩
    have pj : pos a j = k := by simp [pos,j]
    rw [← pj] at h ⊢
    exact grow h

end
end UStair

theorem ulam_unit_shift_embedding {n : ℕ} (a b : UBound.Word n) (h : ulam_lcs n a b ≤ 2) :
    ∃ (r e : Fin n → ℕ) (u : Fin n → ℚ),
      (∀ i, r i ≤ UBound.pos a i ∧ e i ≤ 1 ∧ 0 < u i ∧ u i < 1) ∧
      Function.Injective u ∧
      (∀ i j, UBound.pos a i < UBound.pos a j ↔ (r i:ℚ)+u i < (r j:ℚ)+u j) ∧
      (∀ i j, UBound.pos b i < UBound.pos b j ↔
        ((r j + e j : ℕ):ℚ)+u j < ((r i + e i : ℕ):ℚ)+u i) := by
  obtain ⟨r,u,g⟩ := UStair.build a b n le_rfl
  let e := UStair.step a b
  have pn (i) : UBound.pos a i < n := (a.symm i).isLt
  have ma (i j) (ij : UBound.pos a i < UBound.pos a j) :
      (r i:ℚ)+u i < (r j:ℚ)+u j := (g.2 i j ij (pn j)).2.1
  have mb (i j) (ij : UBound.pos b i < UBound.pos b j) :
      ((r j + e j : ℕ):ℚ)+u j < ((r i + e i : ℕ):ℚ)+u i := by
    have z : UStair.time r u j + (e j:ℚ) < UStair.time r u i + (e i:ℚ) := by
      rcases lt_trichotomy (UBound.pos a i) (UBound.pos a j) with lt|eq|gt
      · exact (UStair.shifted h g lt).1 ij
      · exact False.elim (ij.ne (congrArg (UBound.pos b) (UStair.inj eq)))
      exact (UStair.shifted h g gt).2 ij
    push_cast
    unfold UStair.time at z
    linarith only [z]
  refine ⟨r,e,u,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨le,h1⟩ := g.1 i (pn i)
    refine ⟨le,?_,h1⟩
    unfold e UStair.step
    split <;> decide
  · intro i j eq
    rcases lt_trichotomy (UBound.pos a i) (UBound.pos a j) with lt|eq'|gt
    · exact False.elim ((g.2 i j lt (pn j)).1 eq)
    · exact UStair.inj eq'
    exact False.elim ((g.2 j i gt (pn i)).1 eq.symm)
  · intro i j
    refine ⟨ma i j,fun p => ?_⟩
    rcases lt_or_ge (UBound.pos a i) (UBound.pos a j) with lt|le
    · exact lt
    rcases le.eq_or_lt with eq|gt
    · obtain rfl := UStair.inj eq; exact False.elim (lt_irrefl _ p)
    exact False.elim (not_lt_of_ge (ma _ _ gt).le p)
  intro i j
  refine ⟨mb i j,fun p => ?_⟩
  rcases lt_or_ge (UBound.pos b i) (UBound.pos b j) with lt|le
  · exact lt
  rcases le.eq_or_lt with eq|gt
  · obtain rfl := UStair.inj eq; exact False.elim (lt_irrefl _ p)
  exact False.elim (not_lt_of_ge (mb _ _ gt).le p)
