import AFTD.Prelude
import AFTD.Kb.Tcs.IntervalOrderCohenMacaulay
import AFTD.Kb.Tcs.SimplicialBoundary
import AFTD.Kb.Tcs.RipsSignedCutDetection
import AFTD.Kb.Tcs.RipsFacewiseSkewComparison
import AFTD.Kb.Tcs.SimplicialBoundaryBoundary
import AFTD.Kb.Tcs.HypercubeRipsTopBoundaryRestrict

/-!
# interval_order_cm_of_deletion_directions

Topic: combinatorics   Node: 263a1a8ef2f3

Provenance: helper lemma. Helper for OP-4707, arXiv:2612.45590 Question 7.2. Uses the chain deletion and cone constructions of rips_signed_cut_detection and rips_facewise_skew_comparison.

Let L be a finite lattice in Type graded by natural numbers. Suppose r is strictly monotone, equals the grade, and every interval of rank difference at least two admits a deletion direction as defined in SupportExtension.Direction. For any field K in Type and any injective labeling o into the natural numbers, the reduced interval homology condition interval_order_cohen_macaulay K o holds.
-/

open scoped Classical
namespace SupportExtension
open Finset RipsCompare RipsGate
noncomputable section

/-- First remove the exceptional vertices upwards, then the vertices outside
the principal filter of a downwards. Nonconical links are smaller intervals. -/
def Direction {L : Type} [Lattice L] (r : L → ℕ) (x y : L) : Prop :=
  ∃ (a : L) (bad : L → Prop), x < a ∧ a < y ∧ ¬ bad a ∧
    (∀ z w, x < z → z ≤ w → w < y → bad z → bad w) ∧
    (∀ z, x < z → z < y → bad z → r x + 1 < r z →
      ∃ w, x < w ∧ w < z ∧ ¬ bad w ∧ ∀ t, x < t → t < z → ¬ bad t → t ≤ w) ∧
    (∀ z, x < z → z < y → ¬ bad z → ¬ a ≤ z → r z + 1 < r y →
      z ⊔ a < y ∧ ¬ bad (z ⊔ a))

section
attribute [local instance 1150] LinearOrder.toDecidableEq
variable {V : Type} [Fintype V] {K : Type} [Field K] {k : ℕ}

def Filled (K : Type) [Field K] (o : LinearOrder V) (E : V → V → Prop)
    (U : Finset V) (k : ℕ) : Prop :=
  letI : LinearOrder V := o
  ∀ c : Finset V → K, su (indFlag E U) k c → simplicial_boundary c = 0 →
    ∃ b, su (indFlag E U) (k + 1) b ∧ simplicial_boundary b = c

def around (o : LinearOrder V) (E : V → V → Prop) (U : Finset V) (z : V) :=
  letI : LinearOrder V := o
  nb E U z

variable {o : LinearOrder V} {E : V → V → Prop} {U : Finset V} {z : V}

lemma around_mem {t : V} : t ∈ around o E U z ↔ (t ≠ z ∧ t ∈ U) ∧ E t z := by
  exact nb_mem

lemma fillConeFlag (hr : ∀ v, E v v) (hs : ∀ u v, E u v → E v u)
    (hz : z ∈ U) (hall : ∀ v ∈ U, E v z) : Filled K o E U k := by
  apply coneCycle K z
  intro s hf
  exact indFlag_ins hr hs hz hf (fun y hy => hall _ (hf.1 hy))

lemma fillZero (hr : ∀ v, E v v) (hs : ∀ u v, E u v → E v u)
    (hz : z ∈ U) : Filled K o E U 0 := by
  intro c h zc
  refine ⟨cone z c, ?_, fillCone _ _ zc⟩
  apply cone_supp (C := fun s => indFlag E U s ∧ s.card = 0)
    (fun s hn => ⟨h s hn, (h s hn).2⟩)
  rintro s ⟨hf,sz⟩
  apply indFlag_ins hr hs hz hf
  simp [card_eq_zero.mp sz]

lemma fillDel (hr : ∀ v, E v v) (hs : ∀ u v, E u v → E v u)
    (hz : z ∈ U) (hd : Filled K o E (U.erase z) (k+1))
    (hl : Filled K o E (around o E U z) k) : Filled K o E U (k+1) := by
  intro c hc h
  change ∀ w : Finset V → K, su (indFlag E (nb E U z)) k w → simplicial_boundary w = 0 →
    ∃ t, su (indFlag E (nb E U z)) (k+1) t ∧ simplicial_boundary t = w at hl
  rw [← indFlag_lk hr hs hz] at hl
  obtain ⟨b,hb,he⟩ := reduceAway z (indFlag_down E U) hl c hc (by rw [h]; simp)
  rw [indFlag_del] at he
  obtain ⟨g,hg,eq⟩ := hd _ he (by
    rw [bd_add,h,zero_add]
    exact funext (simplicial_boundary_boundary _))
  refine ⟨g-b, su_sub (su_flag_mono (erase_subset _ _) hg) hb, ?_⟩
  rw [minus,eq,add_sub_cancel_right]
end

section
variable {L : Type} [Fintype L] [Lattice L] {K : Type} [Field K]
  {o : L ↪ ℕ} {r : L → ℕ} {x y a : L} {k : ℕ}

def rel (u v : L) := u ≤ v ∨ v ≤ u
omit [Fintype L] in
lemma relSelf (u : L) : rel u u := .inl le_rfl
omit [Fintype L] in
lemma relFlip (u v : L) (h : rel u v) : rel v u := Or.symm h

def between (x y : L) : Finset L := univ.filter (fun z => x < z ∧ z < y)
lemma inBetween {z : L} : z ∈ between x y ↔ x < z ∧ z < y := by
  simp [between]

lemma fillGood (hr : StrictMono r)
    (ind : ∀ p q : L, p < q → r p + k + 1 < r q → Filled K (LinearOrder.lift' o o.injective) rel (between p q) k)
    (gap : r x + (k+1) + 1 < r y)
    {bad : L → Prop} (xa : x < a) (ay : a < y) (na : ¬bad a)
    (close : ∀ z, x < z → z < y → ¬ bad z → ¬ a ≤ z → r z + 1 < r y →
      z ⊔ a < y ∧ ¬ bad (z ⊔ a))
    (U : Finset L) (sub : ∀ z ∈ U, x < z ∧ z < y ∧ ¬bad z)
    (keep : ∀ z, a ≤ z → z < y → ¬bad z → z ∈ U)
    (down : ∀ z ∈ U, ¬a ≤ z → ∀ w, x < w → w < z → w ∈ U) :
    Filled K (LinearOrder.lift' o o.injective) rel U (k+1) := by
  letI : DecidableEq L := @LinearOrder.toDecidableEq L (LinearOrder.lift' o o.injective)
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases done : ∀ z ∈ U, a ≤ z
    · exact fillConeFlag relSelf relFlip (keep a le_rfl ay na) (fun z hz => .inr (done z hz))
    have ex : (U.filter (fun z => ¬a ≤ z)).Nonempty := by
      push Not at done
      obtain ⟨z,hz,nz⟩ := done
      exact ⟨z,mem_filter.mpr ⟨hz,nz⟩⟩
    obtain ⟨z,hz,best⟩ := exists_max_image _ r ex
    obtain ⟨zu,nz⟩ := mem_filter.mp hz
    obtain ⟨xz,zy,ng⟩ := sub z zu
    refine fillDel relSelf relFlip zu (ih _ (erase_ssubset zu) ?_ ?_ ?_) ?_
    · exact fun w hw => sub w (mem_erase.mp hw).2
    · intro w aw wy nw
      exact mem_erase.mpr ⟨fun h => nz (h ▸ aw),keep w aw wy nw⟩
    · intro w hw nw t xt tw
      have wu := (mem_erase.mp hw).2
      have tu := down w wu nw t xt tw
      exact mem_erase.mpr ⟨fun h => (hr (show z < w from h ▸ tw)).not_ge
        (best w (mem_filter.mpr ⟨wu,nw⟩)),tu⟩
    · by_cases more : r z + 1 < r y
      · obtain ⟨wy,nw⟩ := close z xz zy ng nz more
        have zw : z < z ⊔ a := lt_of_le_of_ne le_sup_left (fun h => nz (sup_eq_left.mp h.symm))
        refine fillConeFlag relSelf relFlip
          (around_mem.mpr ⟨⟨zw.ne',keep _ le_sup_right wy nw⟩,.inr zw.le⟩) ?_
        intro t ht
        obtain ⟨⟨ne,tu⟩,tz|zt⟩ := around_mem.mp ht
        · exact .inl (tz.trans zw.le)
        · have at' : a ≤ t := by
            by_contra nt
            exact (hr (lt_of_le_of_ne zt ne.symm)).not_ge (best t (mem_filter.mpr ⟨tu,nt⟩))
          exact .inr (sup_le zt at')
      · have eq : around (LinearOrder.lift' o o.injective) rel U z = between x z := by
          ext t
          rw [around_mem,inBetween]
          constructor
          · rintro ⟨⟨ne,tu⟩,tz|zt⟩
            · exact ⟨(sub t tu).1,lt_of_le_of_ne tz ne⟩
            · have := hr (lt_of_le_of_ne zt ne.symm)
              have := hr (sub t tu).2.1
              omega
          · rintro ⟨xt,tz⟩
            exact ⟨⟨tz.ne,down z zu nz t xt tz⟩,.inl tz.le⟩
        rw [eq]
        exact ind x z xz (by omega)

lemma fillWalk (hr : StrictMono r)
    (ind : ∀ p q : L, p < q → r p + k + 1 < r q → Filled K (LinearOrder.lift' o o.injective) rel (between p q) k)
    (gap : r x + (k+1) + 1 < r y)
    {bad : L → Prop} (xa : x < a) (ay : a < y) (na : ¬bad a)
    (up : ∀ z w, x < z → z ≤ w → w < y → bad z → bad w)
    (lower : ∀ z, x < z → z < y → bad z → r x + 1 < r z →
      ∃ w, x < w ∧ w < z ∧ ¬bad w ∧ ∀ t, x < t → t < z → ¬bad t → t ≤ w)
    (close : ∀ z, x < z → z < y → ¬bad z → ¬a ≤ z → r z + 1 < r y →
      z ⊔ a < y ∧ ¬bad (z ⊔ a))
    (U : Finset L) (sub : ∀ z ∈ U, x < z ∧ z < y)
    (keep : ∀ z, x < z → z < y → ¬bad z → z ∈ U)
    (above : ∀ z ∈ U, bad z → ∀ w, z < w → w < y → w ∈ U) :
    Filled K (LinearOrder.lift' o o.injective) rel U (k+1) := by
  letI : DecidableEq L := @LinearOrder.toDecidableEq L (LinearOrder.lift' o o.injective)
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases done : ∀ z ∈ U, ¬bad z
    · refine fillGood hr ind gap xa ay na close U
        (fun z hz => ⟨(sub z hz).1,(sub z hz).2,done z hz⟩)
        (fun z az zy nz => keep z (xa.trans_le az) zy nz) ?_
      intro z zu _ w xw wz
      exact keep w xw (wz.trans (sub z zu).2) (fun bw =>
        done z zu (up w z xw wz.le (sub z zu).2 bw))
    have ex : (U.filter bad).Nonempty := by
      push Not at done
      obtain ⟨z,hz,bz⟩ := done
      exact ⟨z,mem_filter.mpr ⟨hz,bz⟩⟩
    obtain ⟨z,hz,best⟩ := exists_min_image _ r ex
    obtain ⟨zu,bz⟩ := mem_filter.mp hz
    obtain ⟨xz,zy⟩ := sub z zu
    refine fillDel relSelf relFlip zu (ih _ (erase_ssubset zu) ?_ ?_ ?_) ?_
    · exact fun w hw => sub w (mem_erase.mp hw).2
    · intro w xw wy nw
      exact mem_erase.mpr ⟨fun h => nw (h.symm ▸ bz),keep w xw wy nw⟩
    · intro w hw bw t wt ty
      have wu := (mem_erase.mp hw).2
      exact mem_erase.mpr ⟨fun h => (hr (show w < z from h ▸ wt)).not_ge
        (best w (mem_filter.mpr ⟨wu,bw⟩)),above w wu bw t wt ty⟩
    · by_cases more : r x + 1 < r z
      · obtain ⟨w,xw,wz,nw,maxw⟩ := lower z xz zy bz more
        have wu := keep w xw (wz.trans zy) nw
        refine fillConeFlag relSelf relFlip
          (around_mem.mpr ⟨⟨wz.ne,wu⟩,.inl wz.le⟩) ?_
        intro t ht
        obtain ⟨⟨ne,tu⟩,tz|zt⟩ := around_mem.mp ht
        · have lt := lt_of_le_of_ne tz ne
          exact .inl (maxw t (sub t tu).1 lt (fun bt =>
            (hr lt).not_ge (best t (mem_filter.mpr ⟨tu,bt⟩))))
        · exact .inr (wz.le.trans zt)
      · have eq : around (LinearOrder.lift' o o.injective) rel U z = between z y := by
          ext t
          rw [around_mem,inBetween]
          constructor
          · rintro ⟨⟨ne,tu⟩,tz|zt⟩
            · have := hr (lt_of_le_of_ne tz ne)
              have := hr (sub t tu).1
              omega
            · exact ⟨lt_of_le_of_ne zt ne.symm,(sub t tu).2⟩
          · rintro ⟨zt,ty⟩
            exact ⟨⟨zt.ne',above z zu bz t zt ty⟩,.inr zt.le⟩
        rw [eq]
        exact ind z y zy (by omega)

lemma fillAll (hr : StrictMono r)
    (dir : ∀ x y, x < y → r x + 1 < r y → Direction r x y)
    (k : ℕ) (x y : L) (xy : x < y) (gap : r x + k + 1 < r y) :
    Filled K (LinearOrder.lift' o o.injective) rel (between x y) k := by
  induction k generalizing x y with
  | zero =>
    obtain ⟨a,_,xa,ay,_⟩ := dir x y xy (by omega)
    exact fillZero relSelf relFlip (inBetween.mpr ⟨xa,ay⟩)
  | succ k ih =>
    obtain ⟨a,bad,xa,ay,na,up,lower,close⟩ := dir x y xy (by omega)
    exact fillWalk hr ih gap xa ay na up lower close (between x y)
      (fun _ h => inBetween.mp h)
      (fun _ xz zy _ => inBetween.mpr ⟨xz,zy⟩)
      (fun _ h _ _ zw wy => inBetween.mpr ⟨(inBetween.mp h).1.trans zw,wy⟩)

lemma supported {c : Finset L → K} :
    su (indFlag rel (between x y)) k c ↔
      ∀ S, c S ≠ 0 → S.card = k ∧ (∀ z ∈ S, x < z ∧ z < y) ∧
        IsChain (· ≤ ·) (S : Set L) := by
  constructor
  · intro h S hn
    obtain ⟨⟨sub,order⟩,count⟩ := h S hn
    exact ⟨count,fun _ hz => inBetween.mp (sub hz),fun ⦃u⦄ hu ⦃v⦄ hv _ => order u hu v hv⟩
  · intro h S hn
    obtain ⟨count,sub,order⟩ := h S hn
    refine ⟨⟨fun _ hz => inBetween.mpr (sub _ hz),?_⟩,count⟩
    intro u hu v hv
    by_cases e : u = v
    · exact .inl e.le
    exact order hu hv e
end

end
end SupportExtension

theorem interval_order_cm_of_deletion_directions {L : Type} [Fintype L] [Lattice L] [GradeOrder ℕ L]
    (r : L → ℕ) (hr : StrictMono r) (gr : ∀ x, grade ℕ x = r x)
    (dir : ∀ x y, x < y → r x + 1 < r y → SupportExtension.Direction r x y)
    (K : Type) [Field K] (o : L ↪ ℕ) : interval_order_cohen_macaulay K o := by
  unfold interval_order_cohen_macaulay
  rw [Subsingleton.elim (Classical.typeDecidableEq L)
    (@LinearOrder.toDecidableEq L (LinearOrder.lift' o o.injective))]
  intro _ x y xy k gap _ c h bd
  rw [gr,gr] at gap
  obtain ⟨b,hb,eq⟩ := SupportExtension.fillAll (K := K) (o := o) hr dir k x y xy gap c (SupportExtension.supported.mpr h) bd
  exact ⟨b,SupportExtension.supported.mp hb,eq⟩
