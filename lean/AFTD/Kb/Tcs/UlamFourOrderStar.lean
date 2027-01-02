import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_four_order_star

Topic: combinatorics   Node: e91cbfeb3c6e

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/orders-3959.md

Let Q be a pool of labels and T a finite family of at least four words, all on Fin n. Assume that any a,b in T satisfying UBound.Same a b Q are equal and that every a,b in T satisfy UBound.dist a b Q ≤ 1. Then there is an x in Q and three pairwise distinct words a,b,c in T with UBound.Same a b (Q.erase x) and UBound.Same a c (Q.erase x).
-/

open UBound Finset
namespace UGapClique
variable {n : ℕ} {Q : Pool n} {a b c : Word n} {x y z : Fin n}

lemma center (near : UBound.dist a b Q ≤ 1) (ne : ¬ Same a b Q) :
    ∃ x ∈ Q, Same a b (Q.erase x) := by
  obtain ⟨D,sub,dc,co⟩ := deletion a b Q
  have small : D.card ≤ 1 := dc.le.trans near
  have nonempty : D.Nonempty := by
    by_contra h
    exact ne (by simpa [not_nonempty_iff_eq_empty.mp h] using co)
  obtain ⟨x,hx⟩ := nonempty
  refine ⟨x,sub hx,co.mono ?_⟩
  intro y hy
  obtain ⟨diff,ym⟩ := mem_erase.mp hy
  exact mem_sdiff.mpr ⟨ym,fun hd => diff (card_le_one.mp small _ hd _ hx)⟩

private lemma reverse_cmp (h : pos a x < pos a y ↔ pos b x < pos b y) :
    pos a y < pos a x ↔ pos b y < pos b x := by
  by_cases xy : x = y
  · subst y
    simp
  have ea : pos a x ≠ pos a y := fun e => xy (a.symm.injective (Fin.ext e))
  have eb : pos b x ≠ pos b y := fun e => xy (b.symm.injective (Fin.ext e))
  omega

-- If x and y kept their relative order, every disagreement between a
-- and b would be covered by the deletion that aligns b with c.
lemma forced_flip (hx : x ∈ Q) (ab : Same a b (Q.erase x)) (ac : Same a c (Q.erase y))
    (bc : ∃ u ∈ Q, Same b c (Q.erase u))
    (no : ∀ u ∈ Q, Same a b (Q.erase u) → Same a c (Q.erase u) → False) :
    pos a x ≠ pos a y ∧ ¬ (pos a x < pos a y ↔ pos b x < pos b y) := by
  have xy : x ≠ y := by
    intro e
    subst y
    exact no x hx ab ac
  refine ⟨fun e => xy (a.symm.injective (Fin.ext e)),?_⟩
  intro keep
  obtain ⟨u,hu,bc⟩ := bc
  have common : Same a b (Q.erase u) := by
    intro p hp q hq
    have pm := (mem_erase.mp hp).2
    have qm := (mem_erase.mp hq).2
    by_cases px : p = x
    · subst p
      by_cases qy : q = y
      · subst q
        exact keep
      exact (ac x (mem_erase.mpr ⟨xy,pm⟩) q (mem_erase.mpr ⟨qy,qm⟩)).trans
        (bc x hp q hq).symm
    by_cases qx : q = x
    · subst q
      by_cases py : p = y
      · subst p
        exact reverse_cmp keep
      exact (ac p (mem_erase.mpr ⟨py,pm⟩) x (mem_erase.mpr ⟨xy,qm⟩)).trans
        (bc p hp x hq).symm
    exact ab p (mem_erase.mpr ⟨px,pm⟩) q (mem_erase.mpr ⟨qx,qm⟩)
  exact no u hu common (common.trans bc)

-- A label reversing its comparisons with two others cannot be the middle
-- of the three if the two others maintain their order.
lemma endpoint (hy : y ∈ Q) (hz : z ∈ Q) (ab : Same a b (Q.erase x))
    (fy : ¬ (pos a x < pos a y ↔ pos b x < pos b y))
    (fz : ¬ (pos a x < pos a z ↔ pos b x < pos b z)) :
    (pos a x < pos a y ↔ pos a x < pos a z) := by
  have yx : y ≠ x := by
    rintro rfl
    exact fy (by simp)
  have zx : z ≠ x := by
    rintro rfl
    exact fz (by simp)
  have yq : y ∈ Q.erase x := mem_erase.mpr ⟨yx,hy⟩
  have zq : z ∈ Q.erase x := mem_erase.mpr ⟨zx,hz⟩
  have yz := ab y yq z zq
  have zy := ab z zq y yq
  omega

end UGapClique

theorem ulam_four_order_star {n : ℕ} (Q : Pool n) (T : Fam n) (four : 4 ≤ T.card)
    (sep : ∀ a ∈ T, ∀ b ∈ T, Same a b Q → a = b)
    (close : ∀ a ∈ T, ∀ b ∈ T, UBound.dist a b Q ≤ 1) :
    ∃ x ∈ Q, ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      Same a b (Q.erase x) ∧ Same a c (Q.erase x) := by
  classical
  by_contra deny
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by omega)
  have ca := card_erase_of_mem ha
  obtain ⟨b,hb'⟩ := card_pos.mp (show 0 < (T.erase a).card by omega)
  have cb := card_erase_of_mem hb'
  obtain ⟨c,hc'⟩ := card_pos.mp (show 0 < ((T.erase a).erase b).card by omega)
  have cc := card_erase_of_mem hc'
  obtain ⟨d,hd'⟩ := card_pos.mp (show 0 < (((T.erase a).erase b).erase c).card by omega)
  obtain ⟨ba,hb⟩ := mem_erase.mp hb'
  obtain ⟨bc,hc''⟩ := mem_erase.mp hc'
  obtain ⟨ac,hc⟩ := mem_erase.mp hc''
  obtain ⟨dc,hd''⟩ := mem_erase.mp hd'
  obtain ⟨db,hd'''⟩ := mem_erase.mp hd''
  obtain ⟨da,hd⟩ := mem_erase.mp hd'''
  have cen {p q : Word n} (hp : p ∈ T) (hq : q ∈ T) (pq : p ≠ q) :
      ∃ x ∈ Q, Same p q (Q.erase x) :=
    UGapClique.center (close p hp q hq) (fun h => pq (sep p hp q hq h))
  obtain ⟨x,hx,hb0⟩ := cen ha hb ba.symm
  obtain ⟨y,hy,hc0⟩ := cen ha hc ac.symm
  obtain ⟨z,hz,hd0⟩ := cen ha hd da.symm
  have turns {p q : Word n} {u v : Fin n} (hp : p ∈ T) (hq : q ∈ T)
      (pa : p ≠ a) (qa : q ≠ a) (pq : p ≠ q) (hu : u ∈ Q)
      (ap : Same a p (Q.erase u)) (aq : Same a q (Q.erase v)) :
      pos a u ≠ pos a v ∧ ¬ (pos a u < pos a v ↔ pos p u < pos p v) :=
    UGapClique.forced_flip hu ap aq (cen hp hq pq) fun w hw h1 h2 =>
      deny ⟨w,hw,a,ha,p,hp,q,hq,pa.symm,qa.symm,pq,h1,h2⟩
  obtain ⟨nxy,fxy⟩ := turns hb hc ba ac bc.symm hx hb0 hc0
  obtain ⟨nxz,fxz⟩ := turns hb hd ba da db.symm hx hb0 hd0
  obtain ⟨nyz,fyz⟩ := turns hc hd ac da dc.symm hy hc0 hd0
  have fyx := (turns hc hb ac ba bc hy hc0 hb0).2
  have fzx := (turns hd hb da ba db hz hd0 hb0).2
  have fzy := (turns hd hc da ac dc hz hd0 hc0).2
  have ex := UGapClique.endpoint hy hz hb0 fxy fxz
  have ey := UGapClique.endpoint hx hz hc0 fyx fyz
  have ez := UGapClique.endpoint hx hy hd0 fzx fzy
  clear fxy fxz fyz fyx fzx fzy
  omega
