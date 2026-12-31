import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_party_reachable

Topic: social_choice   Node: 978787a260c0

Provenance: helper lemma. IN-3681, OP-22, arXiv:2007.01795 §7.1 Q2. AFTD ejr_reachable_pav_stuck excludes the harmonic score after requiring prior EJR prefixes. Compare arXiv:1407.8269 Theorem 10 for unconstrained harmonic maximization and arXiv:2302.01989 Proposition 8 for adjacent EJR committees. Here any common real-valued score is tested only over reachable prefixes.

Assign each voter by u and each candidate by v to a party in a finite type I. Voters approve exactly the candidates in their own party. With at least one voter, every EJR committee W of size k is reachable at k by a monotone family of EJR committees at all sizes from zero through k.
-/

namespace EJRReach
open Finset
variable {n m : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def reached (A : Fin n → Finset (Fin m)) (k : ℕ) (W : Finset (Fin m)) : Prop :=
  ∃ P : ℕ → Finset (Fin m), Monotone P ∧ P k = W ∧ ∀ r ≤ k, is_ejr_committee A r (P r)

def group (v : Fin m → I) (W : Finset (Fin m)) (i : I) := W.filter fun c => v c = i
def num (v : Fin m → I) (W : Finset (Fin m)) (i : I) := (group v W i).card
def size (v : Fin m → I) (i : I) := num v univ i
def votes (u : Fin n → I) (v : Fin m → I) (p : Fin n) := group v univ (u p)

lemma total (v : Fin m → I) (W : Finset (Fin m)) : (∑ i, num v W i) = W.card := by
  symm
  exact card_eq_sum_card_fiberwise (f:=v) (fun _ _ => mem_univ _)

lemma parts (v : Fin m → I) : (∑ i, size v i) = m := by
  simpa [size] using total v univ

omit [Fintype I] in
lemma hits (u : Fin n → I) (v : Fin m → I) (p : Fin n) (W : Finset (Fin m)) :
    (votes u v p ∩ W).card = num v W (u p) := by
  unfold votes num
  congr 1
  ext c
  simp [group,and_comm]

lemma pick (v : Fin m → I) (W : Finset (Fin m)) (x : I → ℕ)
    (bound : ∀ i, x i ≤ num v W i) :
    ∃ U ⊆ W, num v U = x ∧ U.card = ∑ i, x i := by
  classical
  choose T sub card using fun i => exists_subset_card_eq (show x i ≤ (group v W i).card from bound i)
  let U := univ.biUnion T
  have eq : num v U = x := by
    funext i
    have e : group v U i = T i := by
      ext c
      constructor
      · intro cc
        obtain ⟨m1,m2⟩ := mem_filter.mp cc
        obtain ⟨j,_,hit⟩ := mem_biUnion.mp m1
        have hh := (mem_filter.mp (sub j hit)).2
        rwa [← m2,hh]
      intro ct
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,ct⟩,(mem_filter.mp (sub i ct)).2⟩
    rw [num,e,card]
  refine ⟨U,?_,eq,by rw [← total v U,eq]⟩
  intro c hc
  obtain ⟨j,_,hit⟩ := mem_biUnion.mp hc
  exact (mem_filter.mp (sub j hit)).1

omit [Fintype I] in
lemma criterion (u : Fin n → I) (v : Fin m → I) (hn : 0 < n)
    (k : ℕ) (W : Finset (Fin m)) :
    is_ejr_committee (votes u v) k W ↔
      W.card = k ∧ ∀ i, min (size v i) (size u i*k/n) ≤ num v W i := by
  constructor
  · intro h
    refine ⟨h.1,fun i => ?_⟩
    let l := min (size v i) (size u i*k/n)
    by_cases hl : 1 ≤ l
    · have hg : is_ejr_cohesive_group (votes u v) k l (group u univ i) := by
        refine ⟨(Nat.le_div_iff_mul_le hn).mp (min_le_right _ _),(min_le_left _ _).trans ?_⟩
        unfold size num
        apply card_le_card
        intro c hc
        refine mem_filter.mpr ⟨mem_univ _,fun p hp => ?_⟩
        rwa [votes,(mem_filter.mp hp).2]
      obtain ⟨p,hp,b⟩ := h.2 l hl _ hg
      rw [hits,(mem_filter.mp hp).2] at b
      exact b
    change l ≤ _
    omega
  rintro ⟨card,h⟩
  refine ⟨card,fun l hl G hg => ?_⟩
  have gp : 0 < G.card := Nat.pos_of_mul_pos_right ((Nat.mul_pos hl hn).trans_le hg.1)
  obtain ⟨p,hp⟩ := card_pos.mp gp
  refine ⟨p,hp,?_⟩
  rw [hits]
  apply le_trans _ (h (u p))
  obtain ⟨c,hc⟩ := card_pos.mp (hl.trans hg.2)
  have cp := (mem_filter.mp hc).2
  apply le_min
  · apply hg.2.trans
    unfold size num
    apply card_le_card
    intro a ha
    exact (mem_filter.mp ha).2 p hp
  apply (Nat.le_div_iff_mul_le hn).mpr
  apply hg.1.trans
  apply Nat.mul_le_mul_right
  unfold size num
  apply card_le_card
  intro q hq
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (cp q hq)).2.symm.trans (mem_filter.mp (cp p hp)).2⟩
end EJRReach

open EJRReach Finset

theorem ejr_party_reachable {n m k : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (u : Fin n → I) (v : Fin m → I) (hn : 0 < n) (W : Finset (Fin m))
    (ok : is_ejr_committee (votes u v) k W) : reached (votes u v) k W := by
  classical
  induction k generalizing W with
  | zero =>
    exact ⟨fun _ => W,monotone_const,rfl,fun j a => (Nat.eq_zero_of_le_zero a).symm ▸ ok⟩
  | succ k ih =>
    let x := fun i => min (size v i) (size u i*k/n)
    have req := ((criterion u v hn _ _).mp ok).2
    have sub (i) : x i ≤ num v W i := by
      apply le_trans _ (req i)
      exact min_le_min le_rfl (Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_succ _)))
    have cost : ∑ i, x i ≤ k := by
      apply le_of_mul_le_mul_right _ hn
      calc
        (∑ i, x i)*n = ∑ i, x i*n := sum_mul _ _ _
        _ ≤ ∑ i, size u i*k := sum_le_sum fun i _ =>
          (Nat.le_div_iff_mul_le hn).mp (min_le_right _ _)
        _ = k*n := by rw [← sum_mul,parts,mul_comm]
    obtain ⟨U,uw,ux,sz⟩ := pick v W x sub
    obtain ⟨V,uv,vw,hv⟩ := exists_subsuperset_card_eq uw (sz.le.trans cost)
      (by rw [ok.1]; omega)
    have ev : is_ejr_committee (votes u v) k V := by
      apply (criterion u v hn _ _).mpr
      refine ⟨hv,fun i => ?_⟩
      change x i ≤ _
      rw [← ux]
      exact card_le_card (filter_subset_filter _ uv)
    obtain ⟨P,mon,pv,ej⟩ := ih V ev
    refine ⟨fun j => if j ≤ k then P j else W,?_,by simp,?_⟩
    · intro a b ab
      dsimp
      split_ifs with ha hb hb
      · exact mon ab
      · exact (mon ha).trans (pv.symm ▸ vw)
      · omega
      · exact Subset.rfl
    intro j hj
    dsimp only
    split
    next h => exact ej j h
    next h => rwa [show j=k+1 by omega]
