import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamLayoutExpansionThin
import AFTD.Kb.Tcs.UlamTransitiveChartCount
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamLayoutProgram
import AFTD.Kb.Tcs.UlamLayoutRigidity
import AFTD.Kb.Tcs.UlamFullLayoutRigidity

/-!
# ulam_project_layout_link

Topic: combinatorics   Node: bc703349ff6e

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/powers-3959.md

For any injection e of n labels into N labels and a mark set S on the smaller alphabet, suppose the pair p,q of layouts is linked at S.image e. Then the induced words UGapRestrict.proj e p and UGapRestrict.proj e q are linked at S. Here linked means that coverings by fillings with a common subsequence of mark-set length must have identical mark order.
-/

namespace UGapRestrict
open Finset UBound UGapSpin
variable {n N : ℕ}

private lemma priority_inj (e : Fin n ↪ Fin N) (w : Word N) :
    Function.Injective (pos w ∘ e) :=
  fun _ _ h => e.injective (pos_inj w h)

noncomputable def proj (e : Fin n ↪ Fin N) (w : Word N) : Word n :=
  Classical.choose (UChart.order_of_positions (pos w ∘ e) (priority_inj e w))

lemma proj_lt (e : Fin n ↪ Fin N) (w : Word N) (i j : Fin n) :
    pos (proj e w) i < pos (proj e w) j ↔ pos w (e i) < pos w (e j) :=
  Classical.choose_spec (UChart.order_of_positions (pos w ∘ e) (priority_inj e w)) i j

lemma same (e : Fin n ↪ Fin N) (S : Pool n) (a b : Word N) :
    Same (proj e a) (proj e b) S ↔ Same a b (S.image e) := by
  constructor
  · intro h x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact (proj_lt e a i j).symm.trans ((h i hi j hj).trans (proj_lt e b i j))
  intro h i hi j hj
  exact (proj_lt e a i j).trans ((h _ (mem_image_of_mem e hi) _
    (mem_image_of_mem e hj)).trans (proj_lt e b i j).symm)

lemma proj_rank (e : Fin n ↪ Fin N) (S : Pool n) (w : Word N) (i : Fin n) :
    rk (proj e w) S i = rk w (S.image e) (e i) := by
  unfold rk
  rw [filter_image,card_image_of_injective _ e.injective]
  exact congrArg Finset.card (filter_congr fun j _ => proj_lt e w j i)

lemma agree (e : Fin n ↪ Fin N) (S : Pool n) {a b : Word N}
    (h : UGapSpin.Agree (S.image e) a b) :
    UGapSpin.Agree S (proj e a) (proj e b) := by
  have out (i : Fin n) (hi : i ∉ S) : e i ∉ S.image e := by
    intro he
    obtain ⟨j,hj,hji⟩ := mem_image.mp he
    exact hi (e.injective hji ▸ hj)
  intro x hx
  have split (w : Word n) : rk w S x + rk w (univ \ S) x = pos w x := by
    unfold rk
    rw [← card_union_of_disjoint, ← filter_union, show S ∪ (univ \ S) = univ by ext; simp,
      count_preceding]
    exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_sdiff
  rw [← split (proj e a), ← split (proj e b),proj_rank e S,proj_rank e S,
    UAllMarks.rank_layout h (e x) (out x hx)]
  apply congrArg (fun z => rk b (S.image e) (e x) + z)
  unfold rk
  apply congrArg Finset.card
  apply filter_congr
  intro y hy
  rw [proj_lt,proj_lt,h (e y) (out y (mem_sdiff.mp hy).2),h (e x) (out x hx)]

-- Choose the required order of the marks without disturbing any ordinary slot.
lemma extend (e : Fin n ↪ Fin N) (S : Pool n) (p : Word N) (a : Word n)
    (h : Agree S (proj e p) a) :
    ∃ w : Word N, Agree (S.image e) p w ∧ proj e w = a := by
  classical
  let f : Fin N → ℕ := Function.extend e (pos a) (fun _ => 0)
  have fe (i : Fin n) : f (e i) = pos a i := e.injective.extend_apply _ _ _
  obtain ⟨v,hv⟩ := UChart.realizing f
  have va : Same (proj e v) a S := by
    intro i _ j _
    rw [proj_lt]
    have lt (x y : Fin n) (xy : pos a x < pos a y) : pos v (e x) < pos v (e y) :=
      hv _ _ (by rwa [fe,fe])
    refine ⟨fun hij => ?_,lt i j⟩
    rcases lt_trichotomy (pos a i) (pos a j) with hlt|eq|hgt
    · exact hlt
    · exact (hij.ne (congrArg (fun z => pos v (e z)) (pos_inj a eq))).elim
    · exact (hij.asymm (lt j i hgt)).elim
  let T := S.image e
  let C := cylinder v (univ \ T)
  have order (w : Word N) (hw : w ∈ C) : Same w v T := by
    have h' := mem_cylinder.mp hw
    rwa [show univ \ (univ \ T) = T by ext; simp] at h'
  have full : ULay.Full C T := by
    refine (UAllMarks.cover T rfl C ?_).2 (card_cylinder v (univ \ T)).ge
    intro x hx y hy keep
    exact Agree.fill (S:=T) keep ((order x hx).trans (order y hy).symm)
  obtain ⟨w,hw,keep⟩ := full p
  refine ⟨w,keep,((agree e S keep).symm.trans h).fill ?_⟩
  exact ((same e S w v).mpr (order w hw)).trans va

lemma lift_lcs (e : Fin n ↪ Fin N) (a b : Word N) :
    ulam_lcs n (proj e a) (proj e b) ≤ ulam_lcs N a b := by
  obtain ⟨D,du,dc,co⟩ := deletion (proj e a) (proj e b) univ
  let L := (univ \ D).image e
  have matchL : Same a b L := (same e _ a b).mp co
  have bound : UBound.dist a b univ ≤ (univ \ L).card := by
    apply UBound.dist_le
    rwa [show univ \ (univ \ L) = L by ext; simp]
  have sz : L.card = n - D.card := by
    unfold L
    rw [card_image_of_injective _ e.injective,card_sdiff_of_subset du,card_univ,Fintype.card_fin]
  have cap : L.card ≤ N := by simpa using card_le_univ L
  have lim : ulam_lcs n (proj e a) (proj e b) ≤ n := by
    unfold ulam_lcs
    exact Finset.sup_le fun X _ => by simpa using card_le_univ X
  rw [dist_univ,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at bound
  rw [dist_univ] at dc
  omega

end UGapRestrict
open UBound Finset

theorem ulam_project_layout_link {n N : ℕ} (e : Fin n ↪ Fin N) (S : Pool n)
    {p q : Word N} (h : UGapNeighbors.Linked (S.image e) p q) :
    UGapNeighbors.Linked S (UGapRestrict.proj e p) (UGapRestrict.proj e q) := by
  intro a b pa qb common
  obtain ⟨u,pu,rfl⟩ := UGapRestrict.extend e S p a pa
  obtain ⟨v,qv,rfl⟩ := UGapRestrict.extend e S q b qb
  apply (UGapRestrict.same e S u v).mpr
  apply h u v pu qv
  rw [card_image_of_injective _ e.injective]
  exact common.trans (UGapRestrict.lift_lcs e u v)
