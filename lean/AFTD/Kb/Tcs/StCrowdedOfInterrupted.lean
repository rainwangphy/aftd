import AFTD.Prelude
import AFTD.Kb.Tcs.StClearPair
import AFTD.Kb.Tcs.StFlexibleSlot
import AFTD.Kb.Tcs.StCrowdedOfChoice
import AFTD.Kb.Tcs.StOrderedCutGain

/-!
# st_crowded_of_interrupted

Topic: graphs   Node: 0ac3f4a98df6

Provenance: helper lemma. IN-4065, OP-3769, Conjecture 4 of arXiv:2612.21926. Reduction for st_crowded_triples in state/campaigns/revised_st_conjecture/ordered-cuts-4065.md. The fixed-end construction reuses the method in state/techniques/2026-12-29-op-4398-5.md.

STSplice.Hard implies the ordered assertion STJoin.CrowdedChoice for the crowded triple problem.
-/

open STJoin STSplice
open scoped Classical

theorem st_two_flexible_slots {N x y : ℕ} {α β : Type} {D : ℕ → ℕ → Prop}
    {f : ℕ → β} {g : ℕ → α} {a b c : α}
    (ok : Good N D f) (sep : x+3 ≤ y) (bound : y+2 ≤ N)
    (fx : ∀ u, Hit D u → u < x ∨ x+2 < u)
    (fy : ∀ u, Hit D u → u < y ∨ y+2 < u)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (fresh : ∀ u, Hit D u → g u ≠ c)
    (eqv : ∀ u v, Hit D u → Hit D v → (f u = f v ↔ g u = g v ∨
      (g u = a ∧ g v = b) ∨ (g u = b ∧ g v = a))) :
    ∃ (E : ℕ → ℕ → Prop) (h : ℕ → α), Good N E h ∧ ∀ u, E u (u+1) →
      (D u (u+1) ∧ h u = g u ∧ h (u+1) = g (u+1)) ∨
      (u = x ∧ h u = a ∧ h (u+1) = c) ∨ (u = x+1 ∧ h u = c ∧ h (u+1) = a) ∨
      (u = y ∧ h u = b ∧ h (u+1) = c) ∨ (u = y+1 ∧ h u = c ∧ h (u+1) = b) := by
  let d u := if g u = b then c else g u
  have first (u v) (hu : Hit D u) (hv : Hit D v) : f u = f v ↔ d u = d v ∨
      (d u = a ∧ d v = c) ∨ (d u = c ∧ d v = a) := by
    rw [eqv u v hu hv]
    have l := fresh u hu
    have r := fresh v hv
    unfold d
    split_ifs <;> grind
  obtain ⟨F,j,good,which⟩ := st_flexible_slot ok (by omega : x+2 ≤ N) fx ac first
  have info (u) (hu : Hit F u) :
      (u < y ∨ y+2 < u) ∧ (j u = d u ∨ j u = a ∨ j u = c) := by
    obtain ⟨t,ht,et⟩ := STFlex.incident good hu
    rcases which t ht with ⟨h,l,r⟩|⟨e,l,r⟩|⟨e,l,r⟩
    · have h1 := fy t ⟨_,h⟩
      have h2 := fy (t+1) ⟨_,ok.sym h⟩
      refine ⟨by omega,.inl ?_⟩
      rcases et with rfl|rfl <;> assumption
    · refine ⟨by omega,.inr ?_⟩
      rcases et with rfl|rfl
      · exact .inl l
      · exact .inr r
    · refine ⟨by omega,.inr ?_⟩
      rcases et with rfl|rfl
      · exact .inr l
      · exact .inl r
  let h u := if Hit D u then g u else j u
  have lift (u) (hu : Hit F u) : j u = if h u = b then c else h u := by
    by_cases hit : Hit D u
    · obtain ⟨t,ht,et⟩ := STFlex.incident good hu
      have := fx u hit
      simp only [h,if_pos hit]
      change j u = d u
      rcases which t ht with ⟨_,l,r⟩|⟨e,_,_⟩|⟨e,_,_⟩
      · rcases et with rfl|rfl <;> assumption
      · omega
      · omega
    · have ne : j u ≠ b := by
        rcases (info _ hu).2 with e|e|e
        · rw [e]; unfold d; split <;> grind
        · exact e.symm ▸ ab
        · exact e.symm ▸ bc.symm
      simp [h,hit,ne]
  have second (u v) (hu : Hit F u) (hv : Hit F v) : j u = j v ↔ h u = h v ∨
      (h u = b ∧ h v = c) ∨ (h u = c ∧ h v = b) := by
    rw [lift u hu,lift v hv]
    split_ifs <;> grind
  obtain ⟨E,r,fin,w⟩ := st_flexible_slot good bound (fun u hu => (info u hu).1) bc second
  refine ⟨E,r,fin,?_⟩
  intro u e
  rcases w u e with ⟨hu,l,t⟩|new
  · rw [l,t]
    rcases which u hu with ⟨d',_,_⟩|⟨ex,p,q⟩|⟨ex,p,q⟩
    · exact .inl ⟨d',if_pos (show Hit D u from ⟨_,d'⟩),if_pos (show Hit D (u+1) from ⟨_,ok.sym d'⟩)⟩
    · have n1 : ¬Hit D u := fun hu => by have := fx _ hu; omega
      have n2 : ¬Hit D (u+1) := fun hu => by have := fx _ hu; omega
      exact .inr (.inl ⟨ex,by simp [h,n1,p],by simp [h,n2,q]⟩)
    · have n1 : ¬Hit D u := fun hu => by have := fx _ hu; omega
      have n2 : ¬Hit D (u+1) := fun hu => by have := fx _ hu; omega
      exact .inr (.inr (.inl ⟨ex,by simp [h,n1,p],by simp [h,n2,q]⟩))
  · exact .inr (.inr (.inr new))

open STJoin STSplice
open scoped Classical

theorem st_flexible_delete {I A : Type} {N : ℕ} {S : Finset I} {p : I → Fin 3 → ℕ}
    {a b : I → Fin 3 → A} {i : I} {j k : Fin 3}
    (sp : Spacing N p) (hi : i ∈ S) (before : p i j < p i k)
    (first : a i j = b i j) (last : a i k = b i k) (dif : a i j ≠ a i k)
    (smaller : Wins N (S.erase i) p (fun r s => merge (a i j) (a i k) (a r s))
      (fun r s => merge (a i j) (a i k) (b r s))) :
    Wins N S p a b := by
  let x := p i j - 1
  let y := p i k - 1
  have pos := sp.1 i j
  have pos' := sp.1 i k
  have sep := sp.2 i j i k (Or.inr (by rintro rfl; omega))
  have bound : y+2 ≤ N := by unfold y; omega
  have gap : x+3 ≤ y := by unfold x y; omega
  obtain ⟨D,f,ok,legal⟩ := smaller
  let q := merge (a i j) (a i k)
  obtain ⟨g,fg,old⟩ := st_restore_cuts (S := S.erase i) (p := p) (a := a) (b := b) q ok legal
  have info (u) (hit : Hit D u) :
      (u < x ∨ x+2 < u) ∧ (u < y ∨ y+2 < u) ∧ g u ≠ Sum.inl i := by
    obtain ⟨t,d,e⟩ := STFlex.incident ok hit
    obtain ⟨r,hr,s,h⟩ := old _ d
    have ne := (Finset.mem_erase.mp hr).1
    have lo := sp.2 r s i j (Or.inl ne)
    have hi' := sp.2 r s i k (Or.inl ne)
    unfold x y
    rcases h with ⟨e',l,r'⟩|⟨e',l,r'⟩ <;>
      refine ⟨by omega,by omega,?_⟩ <;> rcases e with rfl|rfl <;> simp [l,r',ne]
  have equ (u v) (hu : Hit D u) (hv : Hit D v) : f u = f v ↔ g u = g v ∨
      (g u = Sum.inr (a i j) ∧ g v = Sum.inr (a i k)) ∨
      (g u = Sum.inr (a i k) ∧ g v = Sum.inr (a i j)) := by
    rw [fg u hu,fg v hv]
    exact merge_eq _ _ _ _
  obtain ⟨E,h,good,avail⟩ := st_two_flexible_slots (c := Sum.inl i) ok gap bound
    (fun z hz => (info z hz).1) (fun z hz => (info z hz).2.1)
    (show (Sum.inr (a i j) : I ⊕ A) ≠ Sum.inr (a i k) from fun e => dif (Sum.inr.inj e))
    (by simp) (by simp) (fun z hz => (info z hz).2.2) equ
  refine ⟨E,h,good,?_⟩
  intro u d
  rcases avail u d with ⟨d',l,r⟩|⟨e,l,r⟩|⟨e,l,r⟩|⟨e,l,r⟩|⟨e,l,r⟩
  · obtain ⟨t,ht,w,c⟩ := old _ d'
    rw [l,r]
    exact ⟨t,(Finset.mem_erase.mp ht).2,w,c⟩
  · exact ⟨i,hi,j,Or.inl ⟨by unfold x at e; omega,l,r⟩⟩
  · exact ⟨i,hi,j,Or.inr ⟨by unfold x at e; omega,l,by rw [r,first]⟩⟩
  · exact ⟨i,hi,k,Or.inl ⟨by unfold y at e; omega,l,r⟩⟩
  · exact ⟨i,hi,k,Or.inr ⟨by unfold y at e; omega,l,by rw [r,last]⟩⟩

open STJoin STSplice
open scoped Classical

theorem st_interrupted_reduction (hard : STSplice.Hard) {I A : Type} {N : ℕ}
    {p : I → Fin 3 → ℕ} (sp : Spacing N p) (m : ℕ) :
    ∀ (S : Finset I) (T : Finset A) (a b : I → Fin 3 → A), S.card ≤ m →
      S.Nonempty → T.card ≤ S.card → Covers S T a b → Wins N S p a b := by
  induction m with
  | zero =>
    intro S T a b size ne
    have := Finset.card_pos.mpr ne
    omega
  | succ m ih =>
    intro S T a b size ne cnt cov
    by_contra bad
    have inj := st_slots_injective sp bad
    have minimal : ∀ U : Finset I, U.Nonempty → U ⊂ S →
        ∀ W : Finset A, Covers U W a b → U.card < W.card := by
      intro U un prop W covers
      by_contra! small
      have := Finset.card_lt_card prop
      obtain ⟨D,f,ok,slots⟩ := ih U W a b (by omega) un small covers
      apply bad
      refine ⟨D,f,ok,?_⟩
      intro u d
      obtain ⟨i,h,j,c⟩ := slots u d
      exact ⟨i,prop.1 h,j,c⟩
    obtain ⟨w,hw⟩ := ne
    have many : 1 < T.card := Finset.one_lt_card.mpr
      ⟨a w 0,(cov w hw 0).1,a w 1,(cov w hw 1).1,
       fun e => (by decide : (0 : Fin 3) ≠ 1) ((inj w hw).1 e)⟩
    have nonempty (i) (hi : i ∈ S) : (S.erase i).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hi]
      omega
    have equal : T.card = S.card := by
      have h := minimal _ (nonempty w hw) (Finset.erase_ssubset hw) T
        (fun i hi => cov i (Finset.mem_erase.mp hi).2)
      rw [Finset.card_erase_of_mem hw] at h
      omega
    have rigid : ∀ i ∈ S, ∀ j k, p i j < p i k → a i j = b i j → a i k ≠ b i k := by
      intro i hi j k before e e'
      have dif : a i j ≠ a i k := fun t => by have := (inj i hi).1 t; subst k; omega
      apply bad
      apply st_flexible_delete sp hi before e e' dif
      have drop : a i j ∈ T := (cov i hi j).1
      have c1 := Finset.card_erase_of_mem hi
      have c2 := Finset.card_erase_of_mem drop
      refine ih _ (T.erase (a i j)) _ _ (by omega) (nonempty i hi) (by omega) ?_
      have mem {v} (hv : v ∈ T) : merge (a i j) (a i k) v ∈ T.erase (a i j) := by
        apply Finset.mem_erase.mpr
        unfold merge
        split
        · exact ⟨dif.symm,(cov i hi k).1⟩
        · exact ⟨by assumption,hv⟩
      intro r hr t
      have h := cov r (Finset.mem_erase.mp hr).2 t
      exact ⟨mem h.1,mem h.2⟩
    apply bad
    apply hard N S T p a b ⟨w,hw⟩ equal cov sp inj minimal rigid
    intro i hi j k before dif U un sub out W covers slim drop keep
    by_contra clear
    apply bad
    apply st_clear_pair sp hi before dif sub out clear
    let q := merge (b i j) (a i k)
    have mem {v} (hv : v ∈ W) : q v ∈ W.erase (b i j) := by
      apply Finset.mem_erase.mpr
      unfold q merge
      split
      · exact ⟨dif.symm,keep⟩
      · exact ⟨by assumption,hv⟩
    have c1 := Finset.card_lt_card (show U ⊂ S from ⟨sub, fun h => out (h hi)⟩)
    have c2 := Finset.card_erase_of_mem drop
    refine ih _ (W.erase (b i j)) _ _ (by omega) un (by omega) ?_
    intro r hr t
    have h := covers r hr t
    exact ⟨mem h.1,mem h.2⟩

open STJoin STSplice
open scoped Classical

theorem st_crowded_of_interrupted (hard : STSplice.Hard) : STJoin.CrowdedChoice := by
  intro N m n h p a b _ _ pos sep
  let S : Finset (Fin m) := Finset.univ
  let T : Finset (Fin n) := Finset.univ
  have ne : S.Nonempty := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  have cnt : T.card ≤ S.card := by simpa [S,T] using h.le
  obtain ⟨D,f,ok,legal⟩ := st_interrupted_reduction hard (p := p) (N := N) ⟨pos,sep⟩ m S T a b
    (by simp [S]) ne cnt (by intro i _ j; simp [T])
  refine ⟨D,f,ok,?_⟩
  intro u d
  obtain ⟨i,_,j,c⟩ := legal u d
  exact ⟨i,j,c⟩
