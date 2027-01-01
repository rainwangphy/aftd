import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFiveBlocks
import AFTD.Kb.Tcs.UlamThreeRigidityReduction
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamThreeMissingTraces
import AFTD.Kb.Tcs.UlamTransitiveChartCount

/-!
# ulam_three_anchored_expansion

Topic: combinatorics   Node: 82924e8e2b5d

Provenance: original. Related work: IN-3904, OP-4544. Related work arXiv:2403.02276 Conjecture 1, arXiv:2612.40620 section 6 Problem 2. See state/campaigns/ulam_three_anticode/anchored.md and prefixes.md. The unanchored estimate is ulam_riffle_expansion.

Fix k>0. There is a positive integer M independent of n such that for three distinct labels x,y,z and H containing fewer than a 1/M fraction of the permutations with x before y before z, all members of H being in this order, the following holds. Count ordered pairs of lists partitioning the labels with x in the first, y,z in that order in the second, and every interleaving with x before y before z in H. Then k times their count is at most (n+1) times the size of H.
-/

open Finset UBound UCutRank
open scoped Classical

namespace UFourGaps
noncomputable section
variable {n d : ℕ}

private structure EncLabels (n d : ℕ) where
  x : Fin n
  y : Fin n
  z : Fin n
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  g : Fin d → Fin n
  inj : Function.Injective g
  omitX : ∀ i, g i ≠ x
  omitY : ∀ i, g i ≠ y
  omitZ : ∀ i, g i ≠ z
  cover : ∀ a, a ≠ x → a ≠ y → a ≠ z → ∃ i, g i = a

-- Realize priorities and use the secondary scores to break ties. We only
-- need the converse comparison on pairs for which the scores separate ties.
private lemma enc_order (a p : Fin n → ℕ) :
    ∃ w : Word n,
      (∀ i j, a i < a j → pos w i < pos w j) ∧
      ∀ i j, a i = a j → (p i = p j → i = j) →
        (pos w i < pos w j ↔ p i < p j) := by
  let K := (∑ i, p i) + 1
  have small (i) : p i < K :=
    Nat.lt_succ_of_le (single_le_sum (f := p) (fun _ _ => Nat.zero_le _) (mem_univ i))
  obtain ⟨w, hw⟩ := UChart.realizing (fun i => a i*K + p i)
  have tie (i j) (eq : a i = a j) (lt : p i < p j) : pos w i < pos w j :=
    hw i j (by rw [eq]; exact Nat.add_lt_add_left lt _)
  refine ⟨w, ?_, ?_⟩
  · intro i j lt
    have h : (a i + 1)*K ≤ a j*K := Nat.mul_le_mul_right K lt
    rw [Nat.add_mul, one_mul] at h
    have b := small i
    exact hw i j (by omega)
  · intro i j eq inj
    refine ⟨fun h => ?_, tie i j eq⟩
    rcases lt_trichotomy (p i) (p j) with lt | e | gt
    · exact lt
    · exact (h.ne (congrArg (pos w) (inj e))).elim
    · exact (h.asymm (tie j i eq.symm gt)).elim

-- The anchors split the two lists into A x C and B y D z E.
-- Their five blocks have indices 0, 2 and 1, 3, 4, respectively.
private def encBlock (L : EncLabels n d) (S : Pool n) (w : Word n) (a : Fin n) : Fin 5 :=
  if a ∈ S then (if pos w a < pos w L.x then 0 else 2)
  else if pos w a < pos w L.y then 1 else if pos w a < pos w L.z then 3 else 4

private lemma enc_side (L : EncLabels n d) (S : Pool n) (w : Word n) (a : Fin n) :
    a ∈ S ↔ encBlock L S w a = 0 ∨ encBlock L S w a = 2 := by
  by_cases h : a ∈ S
  · simp only [encBlock, h, if_true]
    split_ifs <;> decide
  · simp only [encBlock, h, if_false]
    split_ifs <;> decide

private lemma enc_x (L : EncLabels n d) (S : Pool n) (w : Word n) (a : Fin n) (ha : a ∈ S) :
    pos w a < pos w L.x ↔ encBlock L S w a = 0 := by
  simp only [encBlock, if_pos ha]
  split <;> omega

private lemma enc_y (L : EncLabels n d) (S : Pool n) (w : Word n) (a : Fin n) (ha : a ∉ S) :
    pos w a < pos w L.y ↔ encBlock L S w a = 1 := by
  simp only [encBlock, if_neg ha]
  split_ifs <;> omega

private lemma enc_z (L : EncLabels n d) (S : Pool n) (w : Word n) (a : Fin n) (ha : a ∉ S)
    (yz : pos w L.y < pos w L.z) :
    pos w a < pos w L.z ↔ encBlock L S w a ≠ 4 := by
  simp only [encBlock, if_neg ha]
  split_ifs <;> omega

private def EncFits (L : EncLabels n d) (S : Pool n) (w : Word n) (r : Row d) : Prop :=
  Valid r ∧ (∀ i, r.1 i = encBlock L S w (L.g i)) ∧
  ∀ i j, r.1 i = r.1 j →
    (pos r.2 i < pos r.2 j ↔ pos w (L.g i) < pos w (L.g j))

private lemma enc_row (L : EncLabels n d) (S : Pool n) (w : Word n) :
    ∃ r, EncFits L S w r := by
  let c (i : Fin d) := encBlock L S w (L.g i)
  obtain ⟨v, inc, tie⟩ := enc_order (fun i => (c i).val) (fun i => pos w (L.g i))
  refine ⟨(c,v), ?_, fun _ => rfl, ?_⟩
  · exact fun i j h => inc i j h
  · intro i j eq
    exact tie i j (congrArg Fin.val eq) (fun h => L.inj (pos_inj w h))

-- If two labels reverse order while keeping their comparisons with an anchor,
-- neither is the anchor and they lie on the same side of it.
private lemma enc_flip {a b t : Fin n} {w v : Word n}
    (ab : pos w a < pos w b) (ba : pos v b < pos v a)
    (ca : pos w a < pos w t ↔ pos v a < pos v t)
    (cb : pos w b < pos w t ↔ pos v b < pos v t) :
    a ≠ t ∧ b ≠ t ∧ (pos w a < pos w t ↔ pos w b < pos w t) := by
  refine ⟨?_, ?_, ⟨fun h => cb.mpr (ba.trans (ca.mp h)), fun h => ab.trans h⟩⟩
  · intro e
    subst a
    exact ab.asymm (cb.mpr ba)
  · intro e
    subst b
    exact ba.asymm (ca.mp ab)

private lemma enc_same (L : EncLabels n d) {S : Pool n} {w v : Word n} {r : Row d}
    (xs : L.x ∈ S) (ys : L.y ∉ S) (zs : L.z ∉ S)
    (wy : pos w L.y < pos w L.z) (vy : pos v L.y < pos v L.z)
    (fw : EncFits L S w r) (fv : EncFits L S v r) :
    Same w v S ∧ Same w v (univ \ S) := by
  have colors (a : Fin n) : encBlock L S w a = encBlock L S v a := by
    by_cases ax : a = L.x
    · subst a
      simp [encBlock, xs]
    by_cases ay : a = L.y
    · subst a
      simp [encBlock, ys, wy, vy]
    by_cases az : a = L.z
    · subst a
      simp [encBlock, zs, wy.asymm, vy.asymm]
    obtain ⟨i,rfl⟩ := L.cover a ax ay az
    exact (fw.2.1 i).symm.trans (fv.2.1 i)
  have impossible (a b : Fin n) (side : a ∈ S ↔ b ∈ S)
      (ab : pos w a < pos w b) (ba : pos v b < pos v a) : False := by
    have solve (ax : a ≠ L.x) (ay : a ≠ L.y) (az : a ≠ L.z)
        (bx : b ≠ L.x) (by' : b ≠ L.y) (bz : b ≠ L.z)
        (eq : encBlock L S w a = encBlock L S w b) : False := by
      obtain ⟨i,rfl⟩ := L.cover a ax ay az
      obtain ⟨j,rfl⟩ := L.cover b bx by' bz
      have h : r.1 i = r.1 j := (fw.2.1 i).trans (eq.trans (fw.2.1 j).symm)
      exact ba.asymm ((fv.2.2 i j h).mp ((fw.2.2 i j h).mpr ab))
    by_cases sa : a ∈ S
    · have sb := side.mp sa
      have cut (i) (hi : i ∈ S) : pos w i < pos w L.x ↔ pos v i < pos v L.x := by
        rw [enc_x L S w i hi, enc_x L S v i hi, colors i]
      obtain ⟨ax,bx,same⟩ := enc_flip ab ba (cut a sa) (cut b sb)
      refine solve ax (fun h => ys (h ▸ sa)) (fun h => zs (h ▸ sa))
        bx (fun h => ys (h ▸ sb)) (fun h => zs (h ▸ sb)) ?_
      simp only [encBlock, if_pos sa, if_pos sb, same]
    have sb : b ∉ S := mt side.mpr sa
    have cutY (i) (hi : i ∉ S) : pos w i < pos w L.y ↔ pos v i < pos v L.y := by
      rw [enc_y L S w i hi, enc_y L S v i hi, colors i]
    have cutZ (i) (hi : i ∉ S) : pos w i < pos w L.z ↔ pos v i < pos v L.z := by
      rw [enc_z L S w i hi wy, enc_z L S v i hi vy, colors i]
    obtain ⟨ay,by',sy⟩ := enc_flip ab ba (cutY a sa) (cutY b sb)
    obtain ⟨az,bz,sz⟩ := enc_flip ab ba (cutZ a sa) (cutZ b sb)
    refine solve (fun h => sa (h.symm ▸ xs)) ay az (fun h => sb (h.symm ▸ xs)) by' bz ?_
    simp only [encBlock, if_neg sa, if_neg sb, sy, sz]
  have agree (a b : Fin n) (side : a ∈ S ↔ b ∈ S) :
      pos w a < pos w b ↔ pos v a < pos v b := by
    constructor
    · intro ab
      by_contra! ge
      exact impossible a b side ab (ge.lt_of_ne (fun e => ab.ne (congrArg (pos w) (pos_inj v e).symm)))
    · intro ab
      by_contra! ge
      exact impossible b a side.symm (ge.lt_of_ne
        (fun e => ab.ne (congrArg (pos v) (pos_inj w e).symm))) ab
  exact ⟨fun a ha b hb => agree a b (iff_of_true ha hb),
    fun a ha b hb => agree a b (iff_of_false (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).2)⟩

private lemma enc_unique (L : EncLabels n d) {H : Fam n}
    {t u : Pool n × Word n} {r : Row d}
    (ht : UAlts.Anchor H L.x L.y L.z t) (hu : UAlts.Anchor H L.x L.y L.z u)
    (ft : EncFits L t.1 t.2 r) (fu : EncFits L u.1 u.2 r) : t = u := by
  obtain ⟨S,w⟩ := t
  obtain ⟨T,v⟩ := u
  obtain ⟨lw,xs,ys,zs,wy,_⟩ := ht
  obtain ⟨lv,xt,yt,zt,vy,_⟩ := hu
  have eq : S = T := by
    ext a
    by_cases ax : a = L.x
    · subst a
      exact iff_of_true xs xt
    by_cases ay : a = L.y
    · subst a
      exact iff_of_false ys yt
    by_cases az : a = L.z
    · subst a
      exact iff_of_false zs zt
    obtain ⟨i,rfl⟩ := L.cover a ax ay az
    have h : encBlock L S w (L.g i) = encBlock L T v (L.g i) :=
      (ft.2.1 i).symm.trans (fu.2.1 i)
    rw [enc_side L S w, enc_side L T v, h]
  subst T
  obtain ⟨p,q⟩ := enc_same L xs ys zs wy vy ft fu
  have words : w = v := by
    refine fill w v ∅ ?_ (by simp)
    rw [sdiff_empty]
    intro a _ b _
    by_cases ha : a ∈ S
    · by_cases hb : b ∈ S
      · exact p a ha b hb
      exact iff_of_true (lw a ha b hb) (lv a ha b hb)
    by_cases hb : b ∈ S
    · exact iff_of_false (lw b hb a ha).asymm (lv b hb a ha).asymm
    exact q a (by simp [ha]) b (by simp [hb])
  rw [words]

private def encGap (L : EncLabels n d) (w : Word n) (i : Fin d) : Fin 4 :=
  if pos w (L.g i) < pos w L.x then 0
  else if pos w (L.g i) < pos w L.y then 1
  else if pos w (L.g i) < pos w L.z then 2 else 3

private def encShape (L : EncLabels n d) (w : Word n) : Shape d :=
  liftCode (encGap L w) (fun i => pos w (L.g i))

-- The anchors occupy the odd priorities. In each even priority we use the
-- prescribed order, which may interleave the two blocks joined by an edge.
private lemma enc_place (L : EncLabels n d) (k : Fin d → Fin 4) (p : Fin d → ℕ)
    (pinj : ∀ i j, k i = k j → p i = p j → i = j) :
    ∃ w : Word n, pos w L.x < pos w L.y ∧ pos w L.y < pos w L.z ∧
      (∀ i, (pos w (L.g i) < pos w L.x ↔ (k i).val < 1) ∧
        (pos w (L.g i) < pos w L.y ↔ (k i).val < 2) ∧
        (pos w (L.g i) < pos w L.z ↔ (k i).val < 3)) ∧
      ∀ i j, k i = k j → (pos w (L.g i) < pos w (L.g j) ↔ p i < p j) := by
  let anchor (a : Fin n) : ℕ := if a = L.x then 1 else if a = L.y then 3 else 5
  let stage := Function.extend L.g (fun i => 2*(k i).val) anchor
  let score := Function.extend L.g p (fun _ => 0)
  have sx : stage L.x = 1 := by
    have miss : ¬ ∃ i, L.g i = L.x := by rintro ⟨i,h⟩; exact L.omitX i h
    unfold stage
    rw [Function.extend_apply' _ _ _ miss]
    simp [anchor]
  have sy : stage L.y = 3 := by
    have miss : ¬ ∃ i, L.g i = L.y := by rintro ⟨i,h⟩; exact L.omitY i h
    unfold stage
    rw [Function.extend_apply' _ _ _ miss]
    simp [anchor, L.xy.symm]
  have sz : stage L.z = 5 := by
    have miss : ¬ ∃ i, L.g i = L.z := by rintro ⟨i,h⟩; exact L.omitZ i h
    unfold stage
    rw [Function.extend_apply' _ _ _ miss]
    simp [anchor, L.xz.symm, L.yz.symm]
  have sg (i) : stage (L.g i) = 2*(k i).val :=
    L.inj.extend_apply (fun j => 2*(k j).val) anchor i
  have pg (i) : score (L.g i) = p i := L.inj.extend_apply p (fun _ => 0) i
  obtain ⟨w, inc, tie⟩ := enc_order stage score
  have cut (i : Fin d) (a : Fin n) (j : ℕ) (ha : stage a = 2*j+1) :
      pos w (L.g i) < pos w a ↔ (k i).val < j+1 := by
    constructor
    · intro lt
      by_contra! h
      exact lt.asymm (inc a (L.g i) (by rw [ha, sg]; omega))
    · intro lt
      exact inc (L.g i) a (by rw [sg, ha]; omega)
  refine ⟨w, inc L.x L.y (by omega), inc L.y L.z (by omega),
    fun i => ⟨cut i L.x 0 sx, cut i L.y 1 sy, cut i L.z 2 sz⟩, ?_⟩
  intro i j h
  have eq : stage (L.g i) = stage (L.g j) := by rw [sg, sg, h]
  have inj : score (L.g i) = score (L.g j) → L.g i = L.g j := by
    rw [pg, pg]
    exact fun e => congrArg L.g (pinj i j h e)
  simpa only [pg] using tie (L.g i) (L.g j) eq inj

-- For each of the four merges, reading the two original lists from the
-- resulting gap puts every ordinary label back in its own block.
private lemma enc_table : ∀ e : Fin 4, ∀ a : Fin 5,
    (if a = 0 ∨ a = 2 then (if (merge e a).val < 1 then (0 : Fin 5) else 2)
     else if (merge e a).val < 2 then 1 else if (merge e a).val < 3 then 3 else 4) = a := by
  decide

private lemma enc_forced (L : EncLabels n d) {H : Fam n} {t : Pool n × Word n} {r : Row d}
    (ht : UAlts.Anchor H L.x L.y L.z t) (ft : EncFits L t.1 t.2 r) :
    Forced (H.image (encShape L)) r := by
  obtain ⟨S,v⟩ := t
  obtain ⟨_,xs,ys,zs,vy,force⟩ := ht
  intro e p base pinj
  obtain ⟨w, wx, wy, cuts, ord⟩ := enc_place L (merged e r) p pinj
  have fw : EncFits L S w r := by
    refine ⟨ft.1, ?_, ?_⟩
    · intro i
      have ci : r.1 i = encBlock L S v (L.g i) := ft.2.1 i
      have side : L.g i ∈ S ↔ r.1 i = 0 ∨ r.1 i = 2 := by
        rw [enc_side L S v, ci]
      obtain ⟨cx,cy,cz⟩ := cuts i
      simp only [encBlock, side, cx, cy, cz]
      exact (enc_table e (r.1 i)).symm
    · intro i j eq
      have me : merged e r i = merged e r j := congrArg (merge e) eq
      exact (base i j eq).symm.trans (ord i j me).symm
  obtain ⟨a,b⟩ := enc_same L xs ys zs wy vy fw ft
  have hw : w ∈ H := force w (mem_filter.mpr ⟨mem_univ _,wx,wy⟩) a b
  refine mem_image.mpr ⟨w, hw, ?_⟩
  have gaps : encGap L w = merged e r := by
    funext i
    obtain ⟨cx,cy,cz⟩ := cuts i
    simp only [encGap, cx, cy, cz]
    split_ifs <;> omega
  unfold encShape
  rw [gaps]
  unfold liftCode
  refine congrArg (Prod.mk (merged e r)) ?_
  funext i j
  exact propext (and_congr_right (fun h => ord i j h))

lemma encode {n : ℕ} (x y z : Fin n) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (H : Fam n) (T : Finset (Pool n × Word n)) (ok : ∀ u ∈ T, UAlts.Anchor H x y z u) :
    ∃ (A : Finset (Row (n-3))) (B : Finset (Shape (n-3))),
      A.card = T.card ∧ B.card ≤ H.card ∧ ∀ u ∈ A, Valid u ∧ Forced B u := by
  let D := (univ : Pool n) \ {x,y,z}
  have cardD : D.card = n-3 := by
    unfold D
    rw [card_sdiff_of_subset (subset_univ _)]
    simp [xy, xz, yz]
  let q := D.equivFinOfCardEq cardD
  let g (i : Fin (n-3)) := (q.symm i).val
  have gi : Function.Injective g := fun _ _ h => q.symm.injective (Subtype.ext h)
  have skip (i) : g i ≠ x ∧ g i ≠ y ∧ g i ≠ z := by
    have h : g i ∈ D := (q.symm i).property
    simpa only [mem_insert, mem_singleton, not_or] using (mem_sdiff.mp h).2
  have cover (a) (ax : a ≠ x) (ay : a ≠ y) (az : a ≠ z) : ∃ i, g i = a := by
    have h : a ∈ D := by simp [D, ax, ay, az]
    exact ⟨q ⟨a,h⟩, congrArg Subtype.val (q.symm_apply_apply ⟨a,h⟩)⟩
  let L : EncLabels n (n-3) := ⟨x,y,z,xy,xz,yz,g,gi,fun i => (skip i).1,
    fun i => (skip i).2.1,fun i => (skip i).2.2,cover⟩
  choose code fits using (fun t : Pool n × Word n => enc_row L t.1 t.2)
  have inj : Set.InjOn code (T : Set (Pool n × Word n)) := by
    intro t ht u hu eq
    have fu : EncFits L u.1 u.2 (code t) := by rw [eq]; exact fits u
    exact enc_unique L (ok t ht) (ok u hu) (fits t) fu
  refine ⟨T.image code, H.image (encShape L), card_image_of_injOn inj, card_image_le, ?_⟩
  intro r hr
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hr
  exact ⟨(fits t).1, enc_forced L (ok t ht) (fits t)⟩

end
end UFourGaps

open Finset UBound UCutRank UFourGaps
open scoped Classical

theorem ulam_three_anchored_expansion (k : ℕ) (hk : 0 < k) :
    ∃ M : ℕ, 0 < M ∧ UAlts.Expansion k M := by
  obtain ⟨M,mp,bound⟩ := ulam_five_blocks k hk
  refine ⟨M,mp,?_⟩
  intro n x y z xy xz yz H sub small T ok
  obtain ⟨A,B,a,b,h⟩ := encode x y z xy xz yz H T ok
  have hn : 3 ≤ n := by
    simpa [xy,xz,yz] using card_le_univ ({x,y,z} : Pool n)
  have limit : (UAlts.tri x y z).card ≤ n.factorial := by
    simpa only [Word,Fintype.card_perm,Fintype.card_fin] using card_le_univ (UAlts.tri x y z)
  have few : M*B.card < (n-3+3).factorial := by
    rw [Nat.sub_add_cancel hn]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ b) (small.trans_le limit)
  rw [← a]
  exact (bound A B few h).trans (Nat.mul_le_mul (by omega) b)
