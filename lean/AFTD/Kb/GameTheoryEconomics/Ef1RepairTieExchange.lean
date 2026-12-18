import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1RepairBundleAverage

/-!
# ef1_repair_tie_exchange

Topic: fair_division   Node: da3cec49b8a1

Provenance: helper lemma. OP-3600, arXiv:2612.18859 Section 3. Three candidate repairs, experiment 66417.

Resolve the tight case of the three-bundle repair. The low bundle has the old value of X, the two high bundles each have that value plus the global maximum. Assume G accepts high bundles, strict comparisons after deleting a good, and weak comparisons when the changed good moves. With the specified position of that good and the multiplicities and witnesses of the three candidates, there is a bundle accepted by G and the second agent within (m+16)/3 moves.
-/

namespace RepairTie
open Finset
variable {m : ℕ} {X S T U : Finset (Fin m)} {h e g : Fin m} {v : Fin m → ℝ}

private theorem bound_insert (X S : Finset (Fin m)) (x : Fin m) :
    (symmDiff X (insert x S)).card ≤ (symmDiff X S).card + 1 := by
  apply le_trans _ (card_insert_le x (symmDiff X S))
  apply card_le_card
  intro y
  simp only [mem_symmDiff,mem_insert]
  tauto

private theorem bound_erase (X S : Finset (Fin m)) (x : Fin m) :
    (symmDiff X (S.erase x)).card ≤ (symmDiff X S).card + 1 := by
  apply le_trans _ (card_insert_le x (symmDiff X S))
  apply card_le_card
  intro y
  simp only [mem_symmDiff,mem_erase,mem_insert]
  tauto

private theorem find_item (hv : ∀ x, 0 ≤ v x) (he : ∀ x, v x ≤ v e)
    (sc : e ∈ S ∨ h ∈ S) (gt : g ∉ T)
    (gs : g ∈ S) (gp : 0 < v g)
    (eq : ∑ x ∈ T, v x = (∑ x ∈ S, v x) + v e) :
    ∃ y ∈ T, y ∉ S ∧ 0 < v y ∧ y ≠ e ∧ y ≠ h := by
  by_contra! hno
  have sl : v g ≤ ∑ x ∈ S \ T, v x :=
    single_le_sum (f := v) (fun x _ => hv x) (mem_sdiff.mpr ⟨gs,gt⟩)
  have gt' : v e < ∑ x ∈ T \ S, v x := by
    linarith only [sl, gp, eq, sum_inter_add_sum_sdiff T S v, sum_inter_add_sum_sdiff S T v,
      show ∑ x ∈ T ∩ S, v x = ∑ x ∈ S ∩ T, v x by rw [inter_comm]]
  have z : ∃ a, ∀ x ∈ T \ S, x ≠ a → v x = 0 := by
    rcases sc with es | hs
    · refine ⟨h,fun x hx xn => ?_⟩
      obtain ⟨xt,xs⟩ := mem_sdiff.mp hx
      have ne : x ≠ e := by rintro rfl; contradiction
      exact le_antisymm (le_of_not_gt fun xp => xn (hno x xt xs xp ne)) (hv x)
    · refine ⟨e,fun x hx xn => ?_⟩
      obtain ⟨xt,xs⟩ := mem_sdiff.mp hx
      exact le_antisymm (le_of_not_gt fun xp => xs ((hno x xt xs xp xn).symm ▸ hs)) (hv x)
  obtain ⟨a,ha⟩ := z
  by_cases h' : a ∈ T \ S
  · rw [sum_eq_single_of_mem a h' ha] at gt'
    exact (he a).not_gt gt'
  · have t := sum_eq_zero (s:=T \ S) (f:=v)
      (fun x hx => ha x hx (by rintro rfl; contradiction))
    linarith [hv e]

private theorem moves {v : Fin m → ℝ} (hv : ∀ x, 0 ≤ v x)
    (he : ∀ x, v x ≤ v e)
    (sc : e ∈ S ∨ h ∈ S) (tc : e ∈ T ∨ h ∈ T)
    (eq : ∑ x ∈ T, v x = (∑ x ∈ S, v x) + v e)
    (gs : g ∈ S) (gt : g ∉ T) (gp : 0 < v g) (eg : g ≠ e) :
    ∃ y ∈ T, y ∉ S ∧ 0 < v y ∧
      ((v y < v e ∧ (e ∈ T.erase y ∨ h ∈ T.erase y)) ∨
        (v y = v e ∧ (e ∈ insert y (S.erase g) ∨ h ∈ insert y (S.erase g)) ∧
          (e ∈ insert g (T.erase y) ∨ h ∈ insert g (T.erase y)))) := by
  by_cases h' : g = h ∧ e ∉ S
  · obtain ⟨rfl,es⟩ := h'
    exact ⟨e,tc.resolve_right gt,es,lt_of_lt_of_le gp (he _),Or.inr
      ⟨rfl,Or.inl (mem_insert_self ..),Or.inr (mem_insert_self ..)⟩⟩
  obtain ⟨y,yt,ys,yp,ye,yh⟩ := find_item hv he sc gt gs gp eq
  have t' : e ∈ T.erase y ∨ h ∈ T.erase y :=
    tc.imp (fun ht => mem_erase.mpr ⟨Ne.symm ye,ht⟩) (fun ht => mem_erase.mpr ⟨Ne.symm yh,ht⟩)
  refine ⟨y,yt,ys,yp,?_⟩
  rcases (he y).lt_or_eq with yl|yl
  · exact Or.inl ⟨yl,t'⟩
  · right
    refine ⟨yl,?_,t'.imp (mem_insert_of_mem) (mem_insert_of_mem)⟩
    simp only [mem_insert,mem_erase]
    grind

end RepairTie

theorem ef1_repair_tie_exchange {m : ℕ} {X S T U : Finset (Fin m)} {e h g : Fin m}
    {v f : Fin m → ℝ} (hv : ∀ x, 0 ≤ v x) (he : ∀ x, v x ≤ v e) (hh : h ∈ X)
    (hx : 2 * (∑ x ∈ X, f x) ≤ (∑ x, f x) + f h)
    (eq : ∀ w : Fin m → ℝ, (∑ x ∈ S, w x) + (∑ x ∈ T, w x) + (∑ x ∈ U, w x) =
      (∑ x, w x) + (∑ x ∈ X, w x) + w e)
    (sc : e ∈ S ∨ h ∈ S) (tc : e ∈ T ∨ h ∈ T) (uc : e ∈ U ∨ h ∈ U)
    (sd : 3 * (symmDiff X S).card ≤ m + 10) (td : 3 * (symmDiff X T).card ≤ m + 10)
    (ud : 3 * (symmDiff X U).card ≤ m + 10)
    (sv : ∑ x ∈ S, v x = ∑ x ∈ X, v x)
    (tv : ∑ x ∈ T, v x = (∑ x ∈ X, v x) + v e)
    (uv : ∑ x ∈ U, v x = (∑ x ∈ X, v x) + v e)
    (hg : (g ∉ X ∧ g ∉ S ∧ g ∈ T ∧ v g < v e) ∨
       (g ∈ X ∧ g ∈ S ∧ 0 < v g ∧ ((g ≠ e ∧ g ∉ T) ∨ (g = e ∧ h ∈ U))))
    (G : Finset (Fin m) → Prop)
    (high : ∀ V, (∑ x ∈ X, v x) + v e = ∑ x ∈ V, v x → G V)
    (strict : ∀ V y, y ∉ V →
      2 * (∑ x ∈ X, v x) + v e < 2 * (∑ x ∈ V, v x) + v y → G V)
    (tie : ∀ V y, y ∉ V → (g ∈ V ↔ g ∉ X) →
      2 * (∑ x ∈ X, v x) + v e ≤ 2 * (∑ x ∈ V, v x) + v y → G V)
    (wit : ∃ y, y ∉ S ∧ v e ≤ v y) :
    ∃ V, G V ∧ 3 * (symmDiff X V).card ≤ m + 16 ∧
      ∃ z ∈ V, 2 * (∑ x ∈ V, f x) ≤ (∑ x, f x) + f z := by
  classical
  have win (A B : Finset (Fin m)) (a : Fin m)
      (bal : ∀ w : Fin m → ℝ, (∑ x ∈ A, w x) + (∑ x ∈ B, w x) + (∑ x ∈ U, w x) =
        (∑ x, w x) + (∑ x ∈ X, w x) + w a)
      (ac : a ∈ A ∨ h ∈ A) (bc : a ∈ B ∨ h ∈ B) (cc : a ∈ U ∨ h ∈ U)
      (ad : 3 * (symmDiff X A).card ≤ m + 16) (bd : 3 * (symmDiff X B).card ≤ m + 16)
      (ag : G A) (bg : G B) :
      ∃ V, G V ∧ 3 * (symmDiff X V).card ≤ m + 16 ∧
        ∃ z ∈ V, 2 * (∑ x ∈ V, f x) ≤ (∑ x, f x) + f z := by
    obtain ⟨V,hV,z⟩ := ef1_repair_bundle_average hh f hx bal ac bc cc
    simp only [Finset.mem_insert,Finset.mem_singleton] at hV
    rcases hV with rfl | rfl | rfl
    · exact ⟨_,ag,ad,z⟩
    · exact ⟨_,bg,bd,z⟩
    · exact ⟨_,high _ uv.symm,by omega,z⟩
  obtain ⟨z,zs,ze⟩ := wit
  have move (y : Fin m) (yt : y ∈ T) (ys : y ∉ S) (yl : v y < v e)
      (ct : e ∈ T.erase y ∨ h ∈ T.erase y)
      (how : 0 < v y ∨ (g = y ∧ g ∉ X)) :
      ∃ V, G V ∧ 3 * (symmDiff X V).card ≤ m + 16 ∧
        ∃ z ∈ V, 2 * (∑ x ∈ V, f x) ≤ (∑ x, f x) + f z := by
    refine win (insert y S) (T.erase y) e ?_ (sc.imp (Finset.mem_insert_of_mem)
      (Finset.mem_insert_of_mem)) ct uc ?_ ?_ ?_ ?_
    · intro w
      rw [Finset.sum_insert ys]
      linarith only [eq w,Finset.sum_erase_add T w yt]
    · have := RepairTie.bound_insert X S y
      omega
    · have := RepairTie.bound_erase X T y
      omega
    · have hn : z ∉ insert y S := by
        have : z ≠ y := by rintro rfl; linarith
        simp [this,zs]
      rcases how with yp | ⟨rfl,gx⟩
      · apply strict _ z hn
        rw [Finset.sum_insert ys]
        linarith
      · apply tie _ z hn (by simp [gx])
        rw [Finset.sum_insert ys]
        linarith [hv g]
    · apply strict _ y (by simp)
      linarith only [tv,yl,Finset.sum_erase_add T v yt]
  rcases hg with ⟨gx,gs,gt,gl⟩ | ⟨gx,gs,gp,hg'⟩
  · have ge : g ≠ e := by rintro rfl; exact lt_irrefl _ gl
    have gh : g ≠ h := by rintro rfl; contradiction
    exact move g gt gs gl
      (tc.imp (fun ht => Finset.mem_erase.mpr ⟨Ne.symm ge,ht⟩)
        (fun ht => Finset.mem_erase.mpr ⟨Ne.symm gh,ht⟩)) (Or.inr ⟨rfl,gx⟩)
  have sum : ∑ x ∈ T, v x = (∑ x ∈ S, v x) + v e := by rw [sv,tv]
  rcases hg' with ⟨ge,gt⟩ | ⟨rfl,hu⟩
  · obtain ⟨y,yt,ys,yp,alt⟩ := RepairTie.moves hv he sc tc sum gs gt gp ge
    rcases alt with ⟨yl,ct⟩ | ⟨yv,cs,ct⟩
    · exact move y yt ys yl ct (Or.inl yp)
    have gy : g ≠ y := by rintro rfl; contradiction
    have ys' : y ∉ S.erase g := fun hm => ys (Finset.mem_of_mem_erase hm)
    have gt' : g ∉ T.erase y := fun hm => gt (Finset.mem_of_mem_erase hm)
    refine win (insert y (S.erase g)) (insert g (T.erase y)) e ?_ cs ct uc ?_ ?_ ?_ ?_
    · intro w
      rw [Finset.sum_insert ys',Finset.sum_insert gt']
      linarith only [eq w,Finset.sum_erase_add S w gs,Finset.sum_erase_add T w yt]
    · have := RepairTie.bound_insert X (S.erase g) y
      have := RepairTie.bound_erase X S g
      omega
    · have := RepairTie.bound_insert X (T.erase y) g
      have := RepairTie.bound_erase X T y
      omega
    · apply tie _ g (by simp [gy]) (by simp [gx,gy])
      rw [Finset.sum_insert ys']
      linarith only [sv,yv,he g,Finset.sum_erase_add S v gs]
    · apply strict _ y (by simp [Ne.symm gy])
      rw [Finset.sum_insert gt']
      linarith only [tv,yv,gp,Finset.sum_erase_add T v yt]
  · have gt : g ∈ T := by
      have t := eq (fun x => if x = g then 1 else 0)
      simp only [Finset.sum_ite_eq',Finset.mem_univ,gs,gx,if_true] at t
      by_contra hn
      rw [if_neg hn] at t
      split_ifs at t <;> norm_num at t
    obtain ⟨y,yt,ys,yp⟩ : ∃ y ∈ T, y ∉ S ∧ 0 < v y := by
      by_contra! ht
      have tt : ∑ y ∈ T \ S, v y = 0 := Finset.sum_eq_zero fun y hy =>
        le_antisymm (ht y (Finset.mem_sdiff.mp hy).1 (Finset.mem_sdiff.mp hy).2) (hv _)
      have sl : (∑ y ∈ T ∩ S, v y) ≤ ∑ y ∈ S, v y :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun i _ _ => hv i)
      linarith only [sum,gp,tt,sl,Finset.sum_inter_add_sum_sdiff T S v]
    have gy : g ≠ y := by rintro rfl; contradiction
    rcases (he y).lt_or_eq with yl | yl
    · exact move y yt ys yl (Or.inl (Finset.mem_erase.mpr ⟨gy,gt⟩)) (Or.inl yp)
    have ys' : y ∉ S.erase g := fun hm => ys (Finset.mem_of_mem_erase hm)
    refine win (insert y (S.erase g)) T y ?_ (Or.inl (by simp))
      (Or.inl yt) (Or.inr hu) ?_ (by omega) ?_ (high _ tv.symm)
    · intro w
      rw [Finset.sum_insert ys']
      linarith only [eq w,Finset.sum_erase_add S w gs]
    · have := RepairTie.bound_insert X (S.erase g) y
      have := RepairTie.bound_erase X S g
      omega
    · apply tie _ g (by simp [gy]) (by simp [gx,gy])
      rw [Finset.sum_insert ys']
      linarith only [sv,yl,Finset.sum_erase_add S v gs]
