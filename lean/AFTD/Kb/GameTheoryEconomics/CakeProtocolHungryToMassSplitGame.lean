import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.CakeHungryProfile
import AFTD.Kb.GameTheoryEconomics.CakeBudgetGuarantee
import AFTD.Kb.GameTheoryEconomics.CakeMassSplitGame
import AFTD.Kb.GameTheoryEconomics.CakeMassSplitGameClosed
import AFTD.Kb.GameTheoryEconomics.CakeMassSplitGameDropZero
import AFTD.Kb.GameTheoryEconomics.CakeHungryInterpolate
import AFTD.Kb.GameTheoryEconomics.CakeMassStopOfAlignedLeaf
import AFTD.Kb.GameTheoryEconomics.CakeFiniteQueryGameCriterion
import AFTD.Kb.GameTheoryEconomics.CakePieceValue
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.Tcs.Order
import AFTD.Kb.GameTheoryEconomics.CakeMassStop
import AFTD.Kb.GameTheoryEconomics.BoundedEnvyFreeTwoIntervalsThree

/-!
# cake_protocol_hungry_to_mass_split_game

Topic: fair_division   Node: ba41dd59e49a

Provenance: helper lemma. step towards cake_cut_precision_lower_bound

If there exists a deterministic Robertson-Webb cake protocol for n agents achieving additive envy at most ε and cap C using at most B Cut queries on all hungry cake profiles, then the player wins the discrete cake_mass_split_game with budget B starting from the all-ones column.
-/

namespace CakeLower
noncomputable section
abbrev Col (n : ℕ) := Fin n → ℝ
structure Grid (n : ℕ) where
  s : List (Col n)
  t : ℕ → ℝ
  f : ℕ → Col n
  t0 : t 0 = 0
  t1 : t s.length = 1
  f0 : ∀ i, f 0 i = 0
  f1 : ∀ i, f s.length i = 1
  mt : StrictMonoOn t (Set.Iic s.length)
  mf : ∀ i, StrictMonoOn (fun r => f r i) (Set.Iic s.length)
  diff : ∀ l : Fin s.length, ∀ i, f (l.val+1) i - f l.val i = s.get l i

variable {n : ℕ}
def Grid.Contains (G : Grid n) (x : ℝ) (v : Col n) :=
  ∃ r ≤ G.s.length, G.t r = x ∧ G.f r = v

def Grid.Extends (H G : Grid n) : Prop :=
  ∀ x v, G.Contains x v → H.Contains x v

end
end CakeLower

namespace CakeLower
noncomputable section
open MeasureTheory Set CakeGrid
variable {n B : ℕ} {ε : ℝ} {C : WithTop ℕ}

lemma gap {m : ℕ} (t : ℕ → ℝ) (h0 : t 0 = 0) (h1 : t m = 1)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (∃ r ≤ m, t r = x) ∨ ∃ j : Fin m, t j.val < x ∧ x < t (j.val + 1) := by
  classical
  have ex : ∃ r, x ≤ t r := ⟨m,hx'.trans_eq h1.symm⟩
  have bd : Nat.find ex ≤ m := Nat.find_min' ex (hx'.trans_eq h1.symm)
  have hi : x ≤ t (Nat.find ex) := Nat.find_spec ex
  rcases hi.eq_or_lt with eq | lt
  · exact Or.inl ⟨_,bd,eq.symm⟩
  have nz : Nat.find ex ≠ 0 := by
    intro e
    rw [e,h0] at lt
    exact (not_lt.mpr hx) lt
  refine Or.inr ⟨⟨Nat.find ex - 1,by omega⟩,lt_of_not_ge (Nat.find_min ex (Nat.sub_lt (Nat.pos_of_ne_zero nz) (by decide : 0 < 1))),?_⟩
  simpa only [Nat.sub_add_cancel (show 1 ≤ Nat.find ex by omega)] using lt

lemma Grid.pos (G : Grid n) (j : Fin G.s.length) (i : Fin n) :
    0 < G.s.get j i := by
  rw [← G.diff]
  exact sub_pos.mpr (G.mf i (show j.val ≤ G.s.length from j.isLt.le)
    (show j.val+1 ≤ G.s.length from j.isLt) (Nat.lt_succ_self _))

lemma Grid.nonneg (G : Grid n) : ∀ a ∈ G.s, ∀ i, 0 ≤ a i := by
  intro a ha i
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ha
  exact (G.pos j i).le

lemma Grid.bounds (G : Grid n) {r : ℕ} (hr : r ≤ G.s.length) :
    0 ≤ G.t r ∧ G.t r ≤ 1 := by
  have mono := G.mt.monotoneOn
  exact ⟨G.t0.symm.trans_le (mono (Nat.zero_le _) hr (Nat.zero_le _)),
    (mono hr (Set.mem_Iic.mpr le_rfl) hr).trans_eq G.t1⟩

lemma Grid.Extends.trans {G H J : Grid n} (jh : J.Extends H) (hg : H.Extends G) :
    J.Extends G := fun x v h => jh x v (hg x v h)

abbrev Measures (n : ℕ) := Fin n → Measure ℝ
def Grid.Fits (G : Grid n) (μ : Measures n) :=
  cake_hungry_profile μ ∧ ∀ x v, G.Contains x v → ∀ i, data μ i x = v i

lemma Grid.Fits.restrict {G H : Grid n} {μ : Measures n} (h : H.Fits μ) (ext : H.Extends G) :
    G.Fits μ := ⟨h.1,fun x v hx => h.2 x v (ext x v hx)⟩

lemma Grid.Fits.read {G : Grid n} {μ : Measures n} (h : G.Fits μ) (r : ℕ)
    (hr : r ≤ G.s.length) (i : Fin n) : data μ i (G.t r) = G.f r i :=
  h.2 _ _ ⟨r,hr,rfl,rfl⟩ i

lemma Grid.Fits.mass {G : Grid n} {μ : Measures n} (h : G.Fits μ)
    (l : Fin G.s.length) (i : Fin n) :
    (μ i).real (Icc (G.t l.val) (G.t (l.val + 1))) = G.s.get l i := by
  change TwoIntervals.val μ i (G.t l.val,G.t (l.val+1)) = _
  rw [real_val h.1.1,see,h.read _ l.isLt,h.read _ l.isLt.le,G.diff,max_eq_right (G.pos l i).le]

def Grid.Known (G : Grid n) (x : ℝ) := ∃ v, G.Contains x v
lemma Grid.known (G : Grid n) (r : ℕ) (hr : r ≤ G.s.length) :
    G.Known (G.t r) := ⟨_,r,hr,rfl,rfl⟩

lemma Grid.Known.mono {G H : Grid n} {x : ℝ} (h : G.Known x) (e : H.Extends G) :
    H.Known x := h.imp (fun v => e x v)

def Grid.Fixed (G : Grid n) (i : Fin n) (x : ℝ) (a : ℝ) :=
  ∀ μ, G.Fits μ → data μ i x = a

lemma Grid.fixed (G : Grid n) (i : Fin n) (x : ℝ)
    (hx : 0 ≤ x → x ≤ 1 → G.Known x) : ∃ a, G.Fixed i x a := by
  by_cases l : 0 ≤ x
  · by_cases u : x ≤ 1
    · obtain ⟨v,hv⟩ := hx l u
      exact ⟨v i,fun _ h => h.2 x v hv i⟩
    refine ⟨1,fun μ h => ?_⟩
    obtain ⟨_,_,_,one,m,b⟩ := bounded h.1.1 i
    exact le_antisymm (b _).2 (one.symm.trans_le (m (le_of_not_ge u)))
  refine ⟨0,fun μ h => ?_⟩
  obtain ⟨_,_,z,_,m,b⟩ := bounded h.1.1 i
  exact le_antisymm ((m (le_of_not_ge l)).trans_eq z) (b _).1

lemma Grid.realize (G : Grid n) : ∃ μ, G.Fits μ := by
  classical
  let S := (Finset.range (G.s.length+1)).image G.t
  have mem (x : ℝ) : x ∈ S ↔ ∃ r ≤ G.s.length, G.t r = x := by
    simp only [S,Finset.mem_image,Finset.mem_range,Nat.lt_succ_iff]
  let f (i : Fin n) (x : ℝ) := if h : x ∈ S then G.f ((mem x).mp h).choose i else 0
  have read (i : Fin n) (r : ℕ) (hr : r ≤ G.s.length) : f i (G.t r) = G.f r i := by
    have h := (mem _).mpr ⟨r,hr,rfl⟩
    simp only [f,dif_pos h]
    have e := ((mem _).mp h).choose_spec
    rw [G.mt.injOn e.1 hr e.2]
  have z : 0 ∈ S := (mem _).mpr ⟨0,Nat.zero_le _,G.t0⟩
  have o : 1 ∈ S := (mem _).mpr ⟨_,le_rfl,G.t1⟩
  have b : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := (mem _).mp hx
    exact G.bounds hr
  have m : ∀ i, StrictMonoOn (f i) (↑S : Set ℝ) := by
    intro i x hx y hy hxy
    obtain ⟨r,hr,rfl⟩ := (mem _).mp hx
    obtain ⟨s,hs,rfl⟩ := (mem _).mp hy
    rw [read _ _ hr,read _ _ hs]
    exact G.mf i hr hs ((G.mt.lt_iff_lt hr hs).mp hxy)
  obtain ⟨μ,hm,hm'⟩ := cake_hungry_interpolate S b z o f
    (fun i => by rw [← G.t0,read _ _ (Nat.zero_le _),G.f0,G.t0])
    (fun i => by rw [← G.t1,read _ _ le_rfl,G.f1,G.t1]) m
  refine ⟨μ,hm,?_⟩
  rintro _ _ ⟨r,hr,rfl,rfl⟩ i
  exact (hm' i _ ((mem _).mpr ⟨r,hr,rfl⟩)).trans (read i r hr)

def initial (n : ℕ) : Grid n where
  s := [fun _ => 1]
  t r := r
  f r _ := r
  t0 := by simp
  t1 := by simp
  f0 := by simp
  f1 := by simp
  mt := by intro a _ b _ h; exact Nat.cast_lt.mpr h
  mf := by intro i a _ b _ h; exact Nat.cast_lt.mpr h
  diff := by intro l i; fin_cases l; simp

end
end CakeLower

namespace CakeLower
noncomputable section
variable {n : ℕ}

def splice {α : Type} (f : ℕ → α) (j : ℕ) (x : α) (k : ℕ) : α :=
  if k ≤ j then f k else if k = j+1 then x else f (k-1)

lemma splice_left {α : Type} {f : ℕ → α} {x : α} {j k : ℕ} (h : k ≤ j) :
    splice f j x k = f k := if_pos h

lemma splice_mid {α : Type} {f : ℕ → α} {x : α} {j : ℕ} :
    splice f j x (j+1) = x := by simp [splice]

lemma splice_right {α : Type} {f : ℕ → α} {x : α} {j k : ℕ} (h : j < k) :
    splice f j x (k+1) = f k := by
  simp [splice,show ¬k+1 ≤ j by omega,h.ne']

lemma splice_mono {f : ℕ → ℝ} {j m : ℕ} {x : ℝ}
    (hj : j < m) (h : StrictMonoOn f (Set.Iic m)) (lo : f j < x) (hi : x < f (j+1)) :
    StrictMonoOn (splice f j x) (Set.Iic (m+1)) := by
  apply strictMonoOn_Iic_of_lt_succ
  intro k hk
  change splice f j x k < splice f j x (k+1)
  rcases lt_trichotomy k j with l | rfl | r
  · rw [splice_left l.le, splice_left (show k+1 ≤ j by omega)]
    exact h (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (by omega)
  · rw [splice_left le_rfl,splice_mid]
    exact lo
  rw [splice_right r]
  rcases (show j+1 ≤ k by omega).eq_or_lt with hk'|hk'
  · subst k
    rwa [splice_mid]
  · rw [splice, if_neg (by omega), if_neg (by omega)]
    exact h (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (by omega)

lemma splice_apply (f : ℕ → Col n) (x : Col n) (j : ℕ) (i : Fin n) :
    (fun r => splice f j x r i) = splice (fun r => f r i) j (x i) := by
  funext r
  unfold splice
  split_ifs <;> rfl

lemma Grid.spliceDiff (G : Grid n) (j : Fin G.s.length) (v : Col n)
    (k : ℕ) (hk : k < (G.s.take j.val ++ v :: (G.s.get j - v) :: G.s.drop (j.val+1)).length)
    (i : Fin n) :
    splice G.f j.val (G.f j.val + v) (k+1) i - splice G.f j.val (G.f j.val + v) k i =
      (G.s.take j.val ++ v :: (G.s.get j - v) :: G.s.drop (j.val+1))[k] i := by
  have hj : (G.s.take j.val).length = j.val := List.length_take_of_le j.isLt.le
  have hk' : k < G.s.length + 1 := by
    simp only [List.length_append, List.length_cons, hj,List.length_drop] at hk
    omega
  by_cases hkj : k < j.val
  · rw [splice_left (show k+1 ≤ j.val by omega), splice_left hkj.le,
        List.getElem_append_left (by omega), List.getElem_take]
    exact G.diff ⟨k,by omega⟩ i
  rw [List.getElem_append_right (by omega)]
  by_cases he : k = j.val
  · subst k
    rw [getElem_congr_idx (show j.val - (G.s.take j.val).length = 0 by omega)]
    simp only [splice_mid, splice_left le_rfl,
      List.getElem_cons_zero,Pi.add_apply,add_sub_cancel_left]
  rw [splice_right (by omega)]
  by_cases he' : k = j.val+1
  · subst k
    rw [getElem_congr_idx (show j.val+1 - (G.s.take j.val).length = 1 by omega)]
    simp only [splice_mid, List.getElem_cons_succ,
      List.getElem_cons_zero,Pi.add_apply,Pi.sub_apply]
    linarith [G.diff j i]
  let b := k - (j.val+2)
  have eq : k - (G.s.take j.val).length = b + 1 + 1 := by unfold b; omega
  rw [getElem_congr_idx eq, List.getElem_cons_succ, List.getElem_cons_succ, List.getElem_drop]
  rw [splice,if_neg (by omega),if_neg (by omega)]
  rw [getElem_congr_idx (show j.val+1+b = k-1 by unfold b; omega)]
  simpa only [
    show k-1+1 = k by omega,List.get_eq_getElem] using G.diff ⟨k-1,by omega⟩ i

lemma Grid.insert (G : Grid n) (j : Fin G.s.length) (x : ℝ) (v : Col n)
    (hx : G.t j.val < x) (hy : x < G.t (j.val+1))
    (hv : ∀ i, 0 < v i ∧ v i < G.s.get j i) :
    ∃ H : Grid n, H.Extends G ∧ H.Contains x (G.f j.val + v) ∧
      H.s = G.s.take j.val ++ v :: (G.s.get j - v) :: G.s.drop (j.val+1) := by
  let s := G.s.take j.val ++ v :: (G.s.get j - v) :: G.s.drop (j.val+1)
  have len : s.length = G.s.length + 1 := by
    simp only [s,List.length_append,List.length_take,List.length_cons,List.length_drop]
    omega
  let t := splice G.t j.val x
  let f := splice G.f j.val (G.f j.val + v)
  have mt : StrictMonoOn t (Set.Iic s.length) := by
    rw [len]
    exact splice_mono j.isLt G.mt hx hy
  have mf (i : Fin n) : StrictMonoOn (fun k => f k i) (Set.Iic s.length) := by
    unfold f
    rw [len, splice_apply,Pi.add_apply]
    apply splice_mono j.isLt (G.mf i)
    · exact lt_add_of_pos_right _ (hv i).1
    linarith [G.diff j i,(hv i).2]
  let H : Grid n := {
    s := s
    t := t
    f := f
    t0 := by rw [show t 0 = G.t 0 from splice_left (Nat.zero_le _), G.t0]
    f0 := fun i => by rw [show f 0 = G.f 0 from splice_left (Nat.zero_le _), G.f0]
    t1 := by unfold t; rw [len, splice_right j.isLt, G.t1]
    f1 := fun i => by unfold f; rw [len, splice_right j.isLt, G.f1]
    mt := mt
    mf := mf
    diff := fun k i => G.spliceDiff j v k.val k.isLt i }
  refine ⟨H,?_,⟨j.val+1, show j.val+1 ≤ s.length by omega, splice_mid, splice_mid⟩,rfl⟩
  rintro y u ⟨k,hk,rfl,rfl⟩
  rcases le_or_gt k j.val with h|h
  · exact ⟨k,show k ≤ s.length by omega,splice_left h,splice_left h⟩
  exact ⟨k+1,show k+1 ≤ s.length by omega,splice_right h,splice_right h⟩

end
end CakeLower

namespace CakeLower

open CakeClosure (Good atX)

lemma perturb {n : ℕ} {ε : ℝ} {C : WithTop ℕ} {B : ℕ} {L R : List (Fin n → ℝ)}
    {u v w : Fin n → ℝ}
    (hl : ∀ a ∈ L, ∀ i, 0 ≤ a i) (hr : ∀ a ∈ R, ∀ i, 0 ≤ a i)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ u i) (hw : ∀ i, 0 < w i ∧ w i < u i)
    (win : ∀ z : Fin n → ℝ, (∀ i, 0 < z i ∧ z i < u i) → (∀ i, v i = w i → z i = v i) →
      cake_mass_split_game ε C B (L ++ z :: (u-z) :: R)) :
    cake_mass_split_game ε C B (L ++ v :: (u-v) :: R) := by
  let t := fun r : ℝ => max 0 (min 1 r)
  have ct : Continuous t := continuous_const.max (continuous_const.min continuous_id)
  have h0 (r) : 0 ≤ t r := le_max_left _ _
  have h1 (r) : 0 ≤ 1 - t r := sub_nonneg.mpr (max_le zero_le_one (min_le_left _ _))
  let z := fun (r : ℝ) (i : Fin n) => (1 - t r) * v i + t r * w i
  have cz : Continuous z :=
    continuous_pi fun _ => ((continuous_const.sub ct).mul continuous_const).add
      (ct.mul continuous_const)
  have zul (r i) : u i - z r i = (1 - t r) * (u i - v i) + t r * (u i - w i) := by
    unfold z
    ring
  let f := fun (a : Fin n → ℝ) (_ : ℝ) => a
  let S := L.map f ++ z :: (f u - z) :: R.map f
  have hs : ∀ a ∈ S, Good a := by
    simp only [S,List.mem_append,List.mem_cons,List.mem_map]
    rintro _ (⟨a,ha,rfl⟩ | rfl | rfl | ⟨a,ha,rfl⟩)
    · exact ⟨continuous_const, fun _ => hl a ha⟩
    · exact ⟨cz, fun r i => add_nonneg (mul_nonneg (h1 r) (hv i).1)
        (mul_nonneg (h0 r) (hw i).1.le)⟩
    · refine ⟨continuous_const.sub cz, ?_⟩
      intro r i
      change 0 ≤ u i - z r i
      rw [zul]
      exact add_nonneg (mul_nonneg (h1 r) (sub_nonneg.mpr (hv i).2))
        (mul_nonneg (h0 r) (sub_nonneg.mpr (hw i).2.le))
    · exact ⟨continuous_const, fun _ => hr a ha⟩
  have hc : IsClosed {r : ℝ | cake_mass_split_game ε C B (L ++ z r :: (u - z r) :: R)} := by
    simpa [S,atX,List.map_map,Function.comp_def,f] using
      CakeClosure.closed C B (fun _ : ℝ => ε) continuous_const S hs
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ {r | cake_mass_split_game ε C B (L ++ z r :: (u - z r) :: R)} := by
    intro r hr'
    have pos : 0 < t r := lt_of_lt_of_le (lt_min zero_lt_one hr'.1) (le_max_right _ _)
    apply win (z r)
    · intro i
      refine ⟨add_pos_of_nonneg_of_pos (mul_nonneg (h1 r) (hv i).1)
        (mul_pos pos (hw i).1),sub_pos.mp ?_⟩
      rw [zul]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (h1 r) (sub_nonneg.mpr (hv i).2))
        (mul_pos pos (sub_pos.mpr (hw i).2))
    intro i hi
    unfold z
    rw [hi]
    ring
  have mem : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨le_rfl,zero_le_one⟩
  have eq : z 0 = v := by funext i; simp [z,t]
  have h := closure_minimal hsub hc mem
  change cake_mass_split_game ε C B (L ++ z 0 :: (u - z 0) :: R) at h
  rwa [eq] at h

end CakeLower

namespace CakeLower
noncomputable section
open Set CakeGrid
variable {n B : ℕ} {ε : ℝ} {C : WithTop ℕ}

lemma Grid.decomp (G : Grid n) (j : Fin G.s.length) :
    G.s = G.s.take j.val ++ G.s.get j :: G.s.drop (j.val+1) := by
  rw [List.get_eq_getElem, ← List.drop_eq_getElem_cons j.isLt, List.take_append_drop]

lemma Grid.liftSplit (G : Grid n) (j : Fin G.s.length) (v w : Col n)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ G.s.get j i)
    (hw : ∀ i, 0 < w i ∧ w i < G.s.get j i)
    (x : ℝ) (hx : G.t j.val < x) (hy : x < G.t (j.val+1))
    (h : ∀ H : Grid n, H.Extends G → ∀ u, H.Contains x u →
      (∀ i, v i = w i → u i = G.f j.val i + v i) → cake_mass_split_game ε C B H.s) :
    cake_mass_split_game ε C B
      (G.s.take j.val ++ v :: (G.s.get j-v) :: G.s.drop (j.val+1)) := by
  apply perturb (fun a ha => G.nonneg a (List.mem_of_mem_take ha))
    (fun a ha => G.nonneg a (List.mem_of_mem_drop ha)) hv hw
  intro z hz fix
  obtain ⟨H,e,c,s⟩ := G.insert j x z hx hy hz
  rw [← s]
  exact h H e _ c (fun i hi => by rw [Pi.add_apply,fix i hi])

lemma Grid.free (G : Grid n) (x : ℝ)
    (h : ∀ H : Grid n, H.Extends G → (0 ≤ x → x ≤ 1 → H.Known x) →
      cake_mass_split_game ε C B H.s) :
    cake_mass_split_game ε C B G.s := by
  by_cases b : 0 ≤ x ∧ x ≤ 1
  case neg => exact h G (fun _ _ h => h) (fun l r => (b ⟨l,r⟩).elim)
  rcases gap G.t G.t0 G.t1 x b.1 b.2 with ⟨r,hr,rfl⟩ | ⟨j,lo,hi⟩
  · exact h G (fun _ _ h => h) (fun _ _ => G.known r hr)
  let w : Col n := fun i => G.s.get j i / 2
  have hw : ∀ i, 0 < w i ∧ w i < G.s.get j i := fun i =>
    ⟨half_pos (G.pos j i), half_lt_self (G.pos j i)⟩
  have a := G.liftSplit j 0 w (fun i => ⟨le_rfl,(G.pos j i).le⟩) hw x lo hi
    (fun H e u c _ => h H e (fun _ _ => ⟨u,c⟩))
  rw [sub_zero] at a
  exact (G.decomp j).symm ▸ cake_mass_split_game_drop_zero B (G.s.take j.val)
    (G.s.get j :: G.s.drop (j.val+1)) a

lemma Grid.freeMany (G : Grid n) (u : ℕ → ℝ) (k : ℕ)
    (h : ∀ H : Grid n, H.Extends G →
      (∀ j < k, 0 ≤ u j → u j ≤ 1 → H.Known (u j)) →
      cake_mass_split_game ε C B H.s) :
    cake_mass_split_game ε C B G.s := by
  induction k generalizing G with
  | zero => exact h G (fun _ _ h => h) (fun _ hj => (Nat.not_lt_zero _ hj).elim)
  | succ k ih =>
    apply G.free (u k)
    intro J ej x
    apply ih J
    intro H eh y
    apply h H (eh.trans ej)
    intro j hj l r
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt | rfl
    · exact y j lt l r
    exact (x l r).mono eh

lemma Grid.force (G : Grid n) (i : Fin n) (d : ℝ) (lo : 0 ≤ d) (hi : d ≤ 1)
    (h : ∀ H : Grid n, H.Extends G → ∀ y v, H.Contains y v → v i = d →
      cake_mass_split_game ε C B H.s) :
    cake_mass_split_game ε C (B+1) G.s := by
  rcases gap (fun r => G.f r i) (G.f0 i) (G.f1 i) d lo hi with ⟨r,hr,eq⟩ | ⟨j,a,b⟩
  · exact CakeSkip.raise B (h G (fun _ _ h => h) _ _ ⟨r,hr,rfl,rfl⟩ eq)
  let x := d - G.f j.val i
  have hx : 0 < x ∧ x < G.s.get j i := by
    rw [← G.diff]
    exact ⟨sub_pos.mpr a,sub_lt_sub_right b _⟩
  refine Or.inr ⟨_,_,_,G.decomp j,i,x,hx.1.le,hx.2.le,?_⟩
  intro v hv bv
  let w : Col n := fun l => if l = i then x else G.s.get j l / 2
  have hw : ∀ l, 0 < w l ∧ w l < G.s.get j l := by
    intro l
    by_cases e : l = i
    · simpa [w,e] using hx
    simp only [w,if_neg e]
    exact ⟨half_pos (G.pos j l),half_lt_self (G.pos j l)⟩
  have tlt := G.mt (show j.val ≤ G.s.length from j.isLt.le)
    (show j.val+1 ≤ G.s.length from j.isLt) (Nat.lt_succ_self _)
  obtain ⟨y,hy,hy'⟩ := exists_between tlt
  apply G.liftSplit j v w bv hw y hy hy'
  intro H e u c f
  apply h H e y u c
  rw [f i (by simp [w,hv]),hv,show G.f j.val i + x = d by unfold x; ring]

end
end CakeLower

namespace CakeLower
noncomputable section
open Set CakeGrid
variable {n B : ℕ} {ε : ℝ} {C : WithTop ℕ}

lemma hasRun {μ : Measures n} (p : RwCakeProtocol n) (P : ℕ → ℕ → Prop)
    (h : cake_budget_guarantee ε C false μ p P) : ∃ q b, P q b := by
  induction p generalizing P with
  | leaf k u o => exact ⟨0,0,(cake_budget_guarantee.eq_1 .. ▸ h).1⟩
  | eval i x y next ih =>
    rw [cake_budget_guarantee] at h
    obtain ⟨q,b,hb⟩ := ih _ _ h
    exact ⟨q+1,b,hb⟩
  | cut i x a next ih =>
    rw [cake_budget_guarantee] at h
    by_cases ex : ∃ y, x ≤ y ∧ y ≤ 1 ∧ (μ i).real (Icc x y) = a
    · obtain ⟨y,l,r,v⟩ := ex
      obtain ⟨q,b,hb⟩ := ih _ _ (h.2.1 y l r v)
      exact ⟨q+1,b+1,hb⟩
    obtain ⟨q,b,hb⟩ := ih _ _ (h.2.2 (fun y l r v => ex ⟨y,l,r,v⟩))
    exact ⟨q+1,b+1,hb⟩

def Succeeds (ε : ℝ) (C : WithTop ℕ) (B : ℕ) (p : RwCakeProtocol n) (G : Grid n) :=
  ∀ μ, G.Fits μ → cake_budget_guarantee ε C false μ p (fun _ b => b ≤ B)

lemma terminal (G : Grid n) {k : ℕ} (u : ℕ → ℝ) (o : Fin k → Fin n)
    (h : Succeeds ε C B (.leaf k u o) G) : cake_mass_split_game ε C B G.s := by
  apply G.freeMany u (k+1)
  intro H e marks
  obtain ⟨μ,f⟩ := H.realize
  have a := h μ (f.restrict e)
  rw [cake_budget_guarantee] at a
  obtain ⟨_,z,w,m,c,p⟩ := a
  have mo : MonotoneOn u (Iic k) := by
    apply monotoneOn_of_le_succ ordConnected_Iic
    intro r _ _ lt
    exact m r lt
  have stop : cake_mass_stop ε C H.s := by
    apply cake_mass_stop_of_aligned_leaf μ f.1.1 H.s H.t H.t0 H.t1 H.mt f.mass u o z w m c p
    intro j hj
    obtain ⟨v,r,hr,t,_⟩ := marks j (Nat.lt_succ_of_le hj)
      (z.symm.trans_le (mo (Nat.zero_le _) hj (Nat.zero_le j)))
      ((mo hj (Nat.le_refl _) hj).trans_eq w)
    exact ⟨r,hr,t⟩
  cases B with
  | zero => exact stop
  | succ b => exact Or.inl stop

lemma cutting (G : Grid n) (i : Fin n) (x a : ℝ) (next : Option ℝ → RwCakeProtocol n)
    (ih : ∀ y H, Succeeds ε C B (next y) H → cake_mass_split_game ε C B H.s)
    (h : Succeeds ε C (B+1) (.cut i x a next) G) :
    cake_mass_split_game ε C (B+1) G.s := by
  apply G.free x
  intro H e hx
  obtain ⟨d,hd⟩ := H.fixed i x hx
  have ok (μ) (f : H.Fits μ) := h μ (f.restrict e)
  by_cases feasible : x ≤ 1 ∧ 0 ≤ a ∧ a ≤ 1 - d
  case neg =>
    apply CakeSkip.raise B
    apply ih none H
    intro μ f
    have q := ok μ f
    rw [cake_budget_guarantee] at q
    have fail := (no_answer f.1.1 i x a).mpr (by rw [hd μ f]; exact feasible)
    simpa only [Nat.add_le_add_iff_right] using q.2.2 fail
  obtain ⟨x1,a0,a1⟩ := feasible
  rcases a0.eq_or_lt with rfl | ap
  · apply CakeSkip.raise B
    apply ih (some x) H
    intro μ f
    have q := ok μ f
    rw [cake_budget_guarantee] at q
    have xx : TwoIntervals.val μ i (x,x) = 0 := by rw [real_val f.1.1,see,sub_self,max_self]
    simpa only [Nat.add_le_add_iff_right] using q.2.1 x le_rfl x1 xx
  have d0 : 0 ≤ d := by
    obtain ⟨μ,f⟩ := H.realize
    rw [← hd μ f]
    exact MeasureTheory.measureReal_nonneg
  apply H.force i (d+a) (add_nonneg d0 ap.le) (by linarith)
  intro J ej y v cy eq
  apply ih (some y) J
  intro μ f
  have g := f.restrict ej
  have q := ok μ g
  rw [cake_budget_guarantee] at q
  have read := (f.2 y v cy i).trans eq
  have val : TwoIntervals.val μ i (x,y) = a := by
    rw [real_val f.1.1,see,hd μ g,read,add_sub_cancel_left,max_eq_right ap.le]
  have xy : x ≤ y := by
    by_contra! hxy
    have le := (bounded f.1.1 i).2.2.2.2.1 hxy.le
    rw [hd μ g,read] at le
    linarith
  obtain ⟨r,hr,rfl,_⟩ := cy
  simpa only [Nat.add_le_add_iff_right] using q.2.1 _ xy (J.bounds hr).2 val

lemma extract (p : RwCakeProtocol n) (G : Grid n) (h : Succeeds ε C B p G) :
    cake_mass_split_game ε C B G.s := by
  induction p generalizing B G with
  | leaf k u o => exact terminal G u o h
  | eval i x y next ih =>
    apply G.free x
    intro H e hx
    apply H.free y
    intro J f hy
    obtain ⟨a,ha⟩ := H.fixed i x hx
    obtain ⟨b,hb⟩ := J.fixed i y hy
    apply ih (max 0 (b-a)) J
    intro μ u
    have v := u.restrict f
    have q := h μ (v.restrict e)
    rw [cake_budget_guarantee] at q
    have r : (μ i).real (Icc x y) = max 0 (b-a) :=
      (real_val u.1.1 i x y).trans (by rw [see,ha μ v,hb μ u])
    rw [r] at q
    exact q
  | cut i x a next ih =>
    cases B with
    | zero =>
      obtain ⟨μ,f⟩ := G.realize
      have q := h μ f
      rw [cake_budget_guarantee] at q
      by_cases ex : ∃ y, x ≤ y ∧ y ≤ 1 ∧ (μ i).real (Icc x y) = a
      · obtain ⟨y,l,r,v⟩ := ex
        obtain ⟨_,b,hb⟩ := hasRun _ _ (q.2.1 y l r v)
        exact (Nat.not_succ_le_zero b hb).elim
      obtain ⟨_,b,hb⟩ := hasRun _ _ (q.2.2 (fun y l r v => ex ⟨y,l,r,v⟩))
      exact (Nat.not_succ_le_zero b hb).elim
    | succ b => exact cutting G i x a next (fun y H q => ih y H q) h

end
end CakeLower

/-- A deterministic Robertson-Webb protocol on hungry profiles induces a winning strategy in the discrete mass split game. -/
theorem cake_protocol_hungry_to_mass_split_game (n B : ℕ) (C : WithTop ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∃ p : RwCakeProtocol n, ∀ μ, cake_hungry_profile μ →
      cake_budget_guarantee ε C false μ p (fun _ b => b ≤ B)) :
    cake_mass_split_game ε C B [fun _ : Fin n => (1 : ℝ)] := by
  obtain ⟨p,hp⟩ := h
  exact CakeLower.extract (ε := ε) (C := C) (B := B) p (CakeLower.initial n)
    (fun μ f => hp μ f.1)
