import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamFoldPair

/-!
# ulam_complete_support_core

Topic: combinatorics   Node: fc994fe0b671

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276, Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/folding-4048.md

For natural t and k let W have more than t+3k labels. Each word in a nonempty family has an assigned support of size at most t+k. Suppose any two words have an agreement on at least t labels in both supports, and every k-subset of W is contained in some assigned support. Then the supports contain a fixed set of t labels on which all members have a common order.
-/

set_option maxHeartbeats 1150000
open UBound Finset UFold
namespace UFold
variable {n k : ℕ}

-- The disjointness graph on k-sets is connected when the ground set has > 2k elements.
lemma same_value {α : Type} (V : Pool n) (room : 2*k+1 ≤ V.card)
    (f : Pool n → α) (across : ∀ X ⊆ V, X.card = k → ∀ Y ⊆ V, Y.card = k →
      Disjoint X Y → f X = f Y)
    (X : Pool n) (xv : X ⊆ V) (xc : X.card = k)
    (Y : Pool n) (yv : Y ⊆ V) (yc : Y.card = k) : f X = f Y := by
  classical
  suffices go : ∀ r : ℕ, ∀ Z ⊆ V, Z.card = k → (Z \ Y).card ≤ r → f Z = f Y from
    go _ X xv xc le_rfl
  intro r
  induction r with
  | zero =>
    intro Z _ zc endz
    have sub : Z ⊆ Y := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    rw [eq_of_subset_of_card_le sub (by omega)]
  | succ r ih =>
    intro Z zv zc left
    by_cases eq : Z = Y
    · rw [eq]
    have nz : ¬ Z ⊆ Y := fun h => eq (eq_of_subset_of_card_le h (by omega))
    have ny : ¬ Y ⊆ Z := fun h => eq (eq_of_subset_of_card_le h (by omega)).symm
    obtain ⟨i,iz,iy⟩ := not_subset.mp nz
    obtain ⟨j,jy,jz⟩ := not_subset.mp ny
    let T := insert j (Z.erase i)
    have tv : T ⊆ V := insert_subset (yv jy) ((erase_subset i Z).trans zv)
    have tc : T.card = k := by
      rw [card_insert_of_notMem (show j ∉ Z.erase i from fun h => jz (mem_of_mem_erase h)),
        card_erase_add_one iz,zc]
    have lt : (T \ Y).card < (Z \ Y).card := by
      apply card_lt_card
      refine ⟨?_,fun sub => ?_⟩
      · intro a ha
        obtain ⟨at',ay⟩ := mem_sdiff.mp ha
        rcases mem_insert.mp at' with rfl|az
        · contradiction
        exact mem_sdiff.mpr ⟨mem_of_mem_erase az,ay⟩
      have bad := (mem_sdiff.mp (sub (mem_sdiff.mpr ⟨iz,iy⟩))).1
      exact (mem_insert.mp bad).elim (fun e => jz (e ▸ iz)) (notMem_erase _ _)
    have large : k ≤ (V \ insert j Z).card := by
      rw [card_sdiff_of_subset (insert_subset (yv jy) zv),card_insert_of_notMem jz]
      omega
    obtain ⟨D,ds,dc⟩ := exists_subset_card_eq large
    have dv := ds.trans sdiff_subset
    have dd : Disjoint (insert j Z) D := disjoint_left.mpr fun _ h u => (mem_sdiff.mp (ds u)).2 h
    exact (across Z zv zc D dv dc (dd.mono_left (subset_insert _ _))).trans
      ((across T tv tc D dv dc (dd.mono_left (insert_subset_insert j (erase_subset i Z)))).symm.trans
        (ih T tv tc (by omega)))
end UFold

theorem ulam_complete_support_core {n k t : ℕ} (W : Pool n) (hw : t+3*k < W.card)
    (F : Fam n) (ne : F.Nonempty) (H : Word n → Pool n)
    (bound : ∀ a ∈ F, (H a).card ≤ t+k)
    (meet : ∀ a ∈ F, ∀ b ∈ F, ∃ U ⊆ H a ∩ H b, t ≤ U.card ∧ Same a b U)
    (cover : ∀ X ⊆ W, X.card = k → ∃ a ∈ F, X ⊆ H a) :
    ∃ R : Pool n, R.card = t ∧ ∃ p : Word n, ∀ a ∈ F, R ⊆ H a ∧ Same a p R := by
  classical
  obtain ⟨p,pf⟩ := ne
  let V := W \ H p
  have room : 2*k+1 ≤ V.card := by
    have e : V.card + (W ∩ H p).card = W.card := card_sdiff_add_card_inter _ _
    have u := (card_le_card (inter_subset_right (s₁:=W))).trans (bound p pf)
    omega
  have chooseSet (X : Pool n) (xv : X ⊆ V) (xc : X.card = k) : ∃ a ∈ F, X ⊆ H a :=
    cover X (xv.trans sdiff_subset) xc
  choose! f ff sub using chooseSet
  let R (X : Pool n) := H (f X) ∩ H p
  have data (X : Pool n) (xv : X ⊆ V) (xc : X.card = k) :
      (R X).card = t ∧ Same (f X) p (R X) ∧ H (f X) \ H p = X := by
    have hx := ff X xv xc
    obtain ⟨U,us,tu,eq⟩ := meet _ hx p pf
    have ux : U ⊆ R X := us
    have xs : X ⊆ H (f X) \ H p :=
      fun i hi => mem_sdiff.mpr ⟨sub _ xv xc hi,(mem_sdiff.mp (xv hi)).2⟩
    have cnt : (H (f X) \ H p).card + (R X).card = (H (f X)).card :=
      card_sdiff_add_card_inter _ _
    have uu := card_le_card ux
    have xl := card_le_card xs
    have le := bound _ hx
    exact ⟨by omega,eq.mono (eq_of_subset_of_card_le ux (by omega)).symm.subset,
      (eq_of_subset_of_card_le xs (by omega)).symm⟩
  have compare (X : Pool n) (xv : X ⊆ V) (xc : X.card = k)
      (b) (bf : b ∈ F) (ds : Disjoint X (H b \ H p)) :
      R X ⊆ H b ∩ H p ∧ Same b p (R X) := by
    obtain ⟨sz,fp,off⟩ := data X xv xc
    obtain ⟨U,us,tu,eq⟩ := meet _ (ff X xv xc) b bf
    have ux : U ⊆ R X := by
      intro i hi
      obtain ⟨ix,ib⟩ := mem_inter.mp (us hi)
      refine mem_inter.mpr ⟨ix,?_⟩
      by_contra ip
      have h : i ∈ X := off ▸ (mem_sdiff.mpr ⟨ix,ip⟩ : i ∈ H (f X) \ H p)
      exact disjoint_left.mp ds h (mem_sdiff.mpr ⟨ib,ip⟩)
    have rs := (eq_of_subset_of_card_le ux (by omega)).symm.subset
    exact ⟨subset_inter (rs.trans (us.trans inter_subset_right)) inter_subset_right,
      (eq.symm.mono rs).trans fp⟩
  have across (X : Pool n) (xv : X ⊆ V) (xc : X.card = k)
      (Y : Pool n) (yv : Y ⊆ V) (yc : Y.card = k) (d : Disjoint X Y) : R X = R Y := by
    have b := compare X xv xc _ (ff _ yv yc) (by rwa [(data Y yv yc).2.2])
    exact eq_of_subset_of_card_le b.1 ((data Y yv yc).1.trans (data X xv xc).1.symm).le
  obtain ⟨X,xv,xc⟩ := exists_subset_card_eq (show k ≤ V.card by omega)
  refine ⟨R X,(data X xv xc).1,p,?_⟩
  intro a af
  obtain ⟨U,us,tu,_⟩ := meet a af p pf
  have le := card_le_card us
  have cap := bound _ af
  have count := card_sdiff_add_card_inter (H a) (H p)
  have large : k ≤ (V \ (H a \ H p)).card := by
    have vb := card_sdiff_add_card_inter V (H a \ H p)
    have upper : (V ∩ (H a \ H p)).card ≤ (H a \ H p).card := card_le_card inter_subset_right
    omega
  obtain ⟨Y,ys,yc⟩ := exists_subset_card_eq large
  have yv := ys.trans sdiff_subset
  rw [same_value V room R across X xv xc Y yv yc]
  obtain ⟨h,eq⟩ := compare Y yv yc a af (disjoint_left.mpr fun _ hy =>
    (mem_sdiff.mp (ys hy)).2)
  exact ⟨h.trans inter_subset_left,eq⟩
