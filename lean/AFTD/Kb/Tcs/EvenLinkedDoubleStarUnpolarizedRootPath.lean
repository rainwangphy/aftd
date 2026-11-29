import AFTD.Prelude
import AFTD.Kb.Tcs.EvenLinkedDoubleStar
import AFTD.Kb.Tcs.EvenLinkedDoubleStarRootedCycleCover
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.F

/-!
# even_linked_double_star_unpolarized_root_path

Topic: combinatorics   Node: 832848ae8cf6

Provenance: helper lemma. https://arxiv.org/abs/2611.19632 Lemmas 21–25; conditional application of https://arxiv.org/abs/2603.18536 Theorem 2.

Let 3≤t<p and n≥p+3. In a finite graph take S⊆B with |S|≥t, |B|≥n+t−1 and |V outside B|+t+2≤n+2p. Each b in B has degree at least |B|−1 and at least 2p−t−2 neighbors outside B. Assume that if every simple cycle visits fewer than t vertices of B, the sum of degrees over B is at most (t−1)|V|. Then some simple path starting in S visits at least t vertices of B.
-/

open SimpleGraph Classical
open scoped BigOperators

private theorem ds1310_unpolarized_root_path_embed_fin {V : Type*} (S : Finset V) (k : ℕ) (h : k ≤ S.card) :
    ∃ f : Fin k ↪ V, ∀ i, f i ∈ S := by
  classical
  have he : Nonempty (Fin k ↪ ↥S) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  obtain ⟨e⟩ := he
  exact ⟨e.trans (Function.Embedding.subtype _),fun i => (e i).property⟩

private theorem ds1310_unpolarized_root_path_greedy {V : Type*} [DecidableEq V] {k : ℕ}
    (pool : Fin k → Finset V) (h : ∀ i, i.val < (pool i).card) :
    ∃ f : Fin k ↪ V, ∀ i, f i ∈ pool i := by
  induction k with
  | zero => exact ⟨Function.Embedding.ofIsEmpty, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨f,hf⟩ := ih (fun i => pool i.castSucc) (fun i => h i.castSucc)
    have hcard : (Finset.univ.map f).card < (pool (Fin.last k)).card := by
      simpa using h (Fin.last k)
    obtain ⟨z,hz,hnew⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hnot : z ∉ Set.range f := by
      rintro ⟨i,rfl⟩; exact hnew (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    refine ⟨⟨Fin.snoc f z,Fin.snoc_injective_of_injective f.injective hnot⟩,?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hz
    · simpa using hf j

private theorem ds1310_unpolarized_root_path_alt_path {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (B S D : Finset V)
    (t : ℕ) (ht : 2 ≤ t) (X : Fin t ↪ V) (hX : ∀ i, X i ∈ S) (hSB : S ⊆ B)
    (hdis : ∀ i, X i ∉ D)
    (hpair : ∀ i j, t-1 ≤ ((D.filter (G.Adj (X i))) ∩ (D.filter (G.Adj (X j)))).card) :
    ∃ s ∈ S, ∃ z, ∃ P : G.Walk s z, P.IsPath ∧ t ≤ (P.support.toFinset∩B).card := by
  classical
  let E (i : Fin (t-1)) := (D.filter (G.Adj (X ⟨i.val,by omega⟩))) ∩
    (D.filter (G.Adj (X ⟨i.val+1,by omega⟩)))
  obtain ⟨Y,hY⟩ := ds1310_unpolarized_root_path_greedy E (fun i => lt_of_lt_of_le i.isLt (hpair _ _))
  have hn (i j) : X i ≠ Y j := fun he => hdis i (he ▸ (Finset.mem_filter.mp (Finset.mem_inter.mp (hY j)).1).1)
  let F (i : Fin (2*t-1)) := if h : i.val%2=0 then X ⟨i.val/2,by omega⟩ else Y ⟨i.val/2,by omega⟩
  have hf : Function.Injective F := by
    intro i j he; unfold F at he; split at he <;> split at he
    · have h := congrArg Fin.val (X.injective he); apply Fin.ext; dsimp at h; omega
    · exact (hn _ _ he).elim
    · exact (hn _ _ he.symm).elim
    · have h := congrArg Fin.val (Y.injective he); apply Fin.ext; dsimp at h; omega
  let L := List.ofFn F
  have hl : L ≠ [] := by intro h; have hh := congrArg List.length h; simp [L] at hh; omega
  have had : L.IsChain G.Adj := by
    apply List.isChain_ofFn.mpr
    intro i hi
    dsimp [F]
    split <;> split
    · omega
    · have hei : (i+1)/2=i/2 := by omega
      rw [show (⟨(i+1)/2,by omega⟩ : Fin (t-1)) = ⟨i/2,by omega⟩ from Fin.ext hei]
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp (hY ⟨i/2,by omega⟩)).1).2
    · have hei : (i+1)/2=i/2+1 := by omega
      rw [show (⟨(i+1)/2,by omega⟩ : Fin t) = ⟨i/2+1,by omega⟩ from Fin.ext hei]
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp (hY ⟨i/2,by omega⟩)).2).2.symm
    · omega
  let P := Walk.ofSupport L hl had
  have hsup : P.support=L := Walk.support_ofSupport hl had
  have hf0 : L.head hl = X ⟨0,by omega⟩ := by
    rw [List.head_eq_getElem]; simp [L,F]
  have hsub : Finset.univ.map X ⊆ P.support.toFinset∩B := by
    intro v hv; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
    refine Finset.mem_inter.mpr ⟨?_,hSB (hX i)⟩
    rw [hsup,List.mem_toFinset]
    apply List.mem_ofFn.mpr
    exact ⟨⟨2*i.val,by omega⟩,by simp [F,Nat.mul_comm]⟩
  refine ⟨_,hf0 ▸ hX _,_,P,Walk.IsPath.mk' (by rw [hsup]; exact List.nodup_ofFn_ofInjective hf),?_⟩
  simpa using Finset.card_le_card hsub

theorem even_linked_double_star_unpolarized_root_path {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B S : Finset V) (p n t : ℕ)
    (hn : p+3 ≤ n) (ht : 3 ≤ t) (htp : t < p) (hSB : S ⊆ B) (hSc : t ≤ S.card)
    (hBsize : n+t-1 ≤ B.card) (hAsize : Bᶜ.card+t+2 ≤ n+2*p)
    (hdeg : ∀ b ∈ B, B.card-1 ≤ G.degree b)
    (hcross : ∀ b ∈ B, 2*p-t-2 ≤ (Bᶜ.filter (G.Adj b)).card)
    (hweight : (∀ v, ∀ c : G.Walk v v, c.IsCycle → (c.support.toFinset∩B).card < t) →
      (∑ b ∈ B, G.degree b) ≤ (t-1)*Fintype.card V) :
    ∃ s ∈ S, ∃ z, ∃ P : G.Walk s z, P.IsPath ∧ t ≤ (P.support.toFinset∩B).card := by
  classical
  by_contra! hav
  let C := Finset.univ.filter (fun v => ∃ s ∈ S, G.Reachable s v)
  have hSC : S ⊆ C := fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,hs,Reachable.refl _⟩
  have hclosed (v w : V) (hv : v ∈ C) (h : G.Adj v w) : w ∈ C := by
    obtain ⟨s,hs,hsv⟩ := (Finset.mem_filter.mp hv).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,hs,hsv.trans h.reachable⟩
  obtain ⟨X,hX⟩ := ds1310_unpolarized_root_path_embed_fin S t hSc
  let T := Finset.univ.map X
  have hT (i) : X i ∈ T := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hTc : T.card=t := by simp [T]
  have hTC : T ⊆ C := by intro v hv; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv; exact hSC (hX i)
  have hBC : B ⊆ C := by
    intro w hwb
    by_contra hwc
    have hOut : G.neighborFinset w ⊆ Cᶜ.erase w := by
      intro v hv
      have ha := (G.mem_neighborFinset w v).mp hv
      exact Finset.mem_erase.mpr ⟨ha.ne.symm,Finset.mem_compl.mpr (fun h => hwc (hclosed _ _ h ha.symm))⟩
    have hcc := Finset.card_le_card hOut
    rw [G.card_neighborFinset_eq_degree,Finset.card_erase_of_mem (Finset.mem_compl.mpr hwc)] at hcc
    have hd := hdeg w hwb
    have hcW := Finset.card_compl_add_card C
    have hbW := Finset.card_compl_add_card B
    have hcw : C.card+t+2 ≤ n+2*p := by omega
    by_cases hsmall : C.card+3 ≤ 2*n
    · obtain ⟨s,hs,z,P,hP,hcnt⟩ := ds1310_unpolarized_root_path_alt_path G B S (C \ T) t (by omega) X hX hSB
        (fun i h => (Finset.mem_sdiff.mp h).2 (hT i)) (by
          intro i j
          have hbd (q) : B.card-1 ≤ ((C \ T).filter (G.Adj (X q))).card+t := by
            have hs' : G.neighborFinset (X q) ⊆ (C \ T).filter (G.Adj (X q)) ∪ T := by
              intro v hv; have ha := (G.mem_neighborFinset _ _).mp hv
              by_cases hvt : v ∈ T
              · exact Finset.mem_union_right _ hvt
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hclosed _ _ (hSC (hX q)) ha,hvt⟩,ha⟩)
            have h1 := Finset.card_le_card hs'
            rw [G.card_neighborFinset_eq_degree] at h1
            have h2 := Finset.card_union_le ((C \ T).filter (G.Adj (X q))) T
            have h3 := hdeg _ (hSB (hX q)); omega
          have h1 := hbd i; have h2 := hbd j
          have h3 := Finset.card_sdiff_of_subset hTC
          have hh := Finset.card_inter_add_card_union ((C \ T).filter (G.Adj (X i))) ((C \ T).filter (G.Adj (X j)))
          have hsub := Finset.card_le_card (Finset.union_subset (Finset.filter_subset (G.Adj (X i)) (C \ T)) (Finset.filter_subset (G.Adj (X j)) (C \ T)))
          omega)
      exact (not_lt_of_ge hcnt) (hav s hs z P hP)
    · let A := C ∩ Bᶜ
      have hAw : Bᶜ.filter (G.Adj w) ⊆ Bᶜ \ A := by
        intro v hv; obtain ⟨hb,ha⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_sdiff.mpr ⟨hb,fun h => hwc (hclosed _ _ (Finset.mem_inter.mp h).1 ha.symm)⟩
      have haC : A.card ≤ n := by
        have h1 := Finset.card_le_card hAw
        have h2 := Finset.card_sdiff_of_subset (show A ⊆ Bᶜ from Finset.inter_subset_right)
        have h3 := hcross w hwb
        omega
      have hrow (i) : 2*p-t-2 ≤ (A.filter (G.Adj (X i))).card := by
        have he : A.filter (G.Adj (X i)) = Bᶜ.filter (G.Adj (X i)) := by
          ext v; simp only [A,Finset.mem_filter,Finset.mem_inter]
          exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨hclosed _ _ (hSC (hX i)) h.2,h.1⟩,h.2⟩⟩
        rw [he]; exact hcross _ (hSB (hX i))
      obtain ⟨s,hs,z,P,hP,hcnt⟩ := ds1310_unpolarized_root_path_alt_path G B S A t (by omega) X hX hSB
        (fun i h => Finset.mem_compl.mp (Finset.mem_inter.mp h).2 (hSB (hX i))) (by
          intro i j
          have h1 := hrow i; have h2 := hrow j
          have hh := Finset.card_inter_add_card_union (A.filter (G.Adj (X i))) (A.filter (G.Adj (X j)))
          have hsub := Finset.card_le_card (Finset.union_subset (Finset.filter_subset (G.Adj (X i)) A) (Finset.filter_subset (G.Adj (X j)) A))
          omega)
      exact (not_lt_of_ge hcnt) (hav s hs z P hP)
  have hcirc : ∀ v, ∀ c : G.Walk v v, c.IsCycle → (c.support.toFinset∩B).card < t := by
    intro v c hc
    by_cases hz : (c.support.toFinset∩B).Nonempty
    · obtain ⟨y,hy⟩ := hz
      obtain ⟨hyc,hyB⟩ := Finset.mem_inter.mp hy
      have hy' := List.mem_toFinset.mp hyc
      obtain ⟨s,hs,hsy⟩ := (Finset.mem_filter.mp (hBC hyB)).2
      obtain ⟨z,P,hP,hsup⟩ := even_linked_double_star_rooted_cycle_cover hsy (c.rotate y hy') (hc.rotate hy')
      have hsub : c.support.toFinset∩B ⊆ P.support.toFinset∩B := by
        intro w hw; obtain ⟨hsw,hwB⟩ := Finset.mem_inter.mp hw
        exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (hsup ((c.mem_support_rotate_iff _ _).mpr (List.mem_toFinset.mp hsw))),hwB⟩
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (hav s hs z P hP)
    · have he := Finset.not_nonempty_iff_eq_empty.mp hz
      rw [he,Finset.card_empty]; omega
  have hbound := hweight hcirc
  have hlow : B.card*(B.card-1) ≤ ∑ b ∈ B, G.degree b := by
    simpa using Finset.sum_le_sum (s := B) (f := fun _ => B.card-1) hdeg
  have hW := Finset.card_compl_add_card B
  have hp' : 1 ≤ B.card := by omega
  have ht' : 1 ≤ t := by omega
  have hnt' : 1 ≤ n+t := by omega
  zify [hp',ht',hnt'] at hbound hlow hW hn ht htp hBsize hAsize
  let b : ℤ := B.card
  let a : ℤ := Bᶜ.card
  have hb : (n:ℤ)+t-1 ≤ b := hBsize
  have ha : a+t+2 ≤ n+2*(p:ℤ) := hAsize
  have mul1 := mul_nonneg (show 0 ≤ b-((n:ℤ)+t-1) by omega) (show 0 ≤ b+n-1 by omega)
  have mul2 := mul_nonneg (show 0 ≤ (t:ℤ)-1 by omega) (show 0 ≤ (n:ℤ)+2*p-t-2-a by omega)
  have mul3 := mul_nonneg (show 0 ≤ (n:ℤ)-p by omega) (show 0 ≤ (n:ℤ)+p-1 by omega)
  have sq := sq_nonneg ((p:ℤ)-t)
  dsimp [b,a] at *
  nlinarith only [hbound,hlow,hW,mul1,mul2,mul3,sq,hn,ht,htp,
    congrArg (fun v : ℤ => ((t:ℤ)-1)*v) hW]
