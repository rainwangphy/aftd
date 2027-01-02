import AFTD.Prelude
import AFTD.Kb.Tcs.StInterruptedOfTightInterlace
import AFTD.Kb.Tcs.StClearPair

/-!
# st_tight_of_core

Topic: graphs   Node: f6548cf2e15b

Provenance: helper lemma. IN-4065, OP-3769, Conjecture 4 of arXiv:2612.21926. Reduction for st_crowded_triples in state/campaigns/revised_st_conjecture/ordered-cuts-4065.md. The fixed-end construction reuses the method in state/techniques/2026-12-29-op-4398-5.md. Experiments 104779 and 104781.

Consider the ordered cut problem with internal triple rows separated by at least three. Assume (i) whenever two rows on at most four donors fail to give a gain they do not interlace and the inward donors in each of the two successive gaps of either row are distinct, and (ii) at least three rows on at most two extra donors always give a gain if every same-row interval with distinct inward donors contains a slot of another row. Then the tight mixed interlacing assertion holds.
-/

open STSplice
open scoped Classical

namespace STLeaf

variable {I A : Type} {N : ℕ} {S T : Finset I} {p : I → Fin 3 → ℕ}
    {a b : I → Fin 3 → A} {i r : I}

def Holds (p : I → Fin 3 → ℕ) (i r : I) : Prop :=
  ∀ j k s, p i j < p r s → p r s < p i k → ∀ t, p i j < p r t ∧ p r t < p i k

def Flat (S : Finset I) (p : I → Fin 3 → ℕ) : Prop :=
  ∀ i ∈ S, ∀ r ∈ S, i ≠ r → Holds p i r

def Inward (p : I → Fin 3 → ℕ) (a b : I → Fin 3 → A) (i : I) : Prop :=
  ∀ j k l, p i j < p i k → p i k < p i l → b i j ≠ a i k ∧ b i k ≠ a i l

def Clear (S : Finset I) (p : I → Fin 3 → ℕ) (a b : I → Fin 3 → A) (i : I) : Prop :=
  ∃ j k, p i j < p i k ∧ b i j ≠ a i k ∧
    ¬∃ r ∈ S.erase i, ∃ s, p i j < p r s ∧ p r s < p i k

def Regular (S : Finset I) (p : I → Fin 3 → ℕ) (a b : I → Fin 3 → A) : Prop :=
  Flat S p ∧ ∀ i ∈ S, Inward p a b i

def PairRegular : Prop :=
  ∀ {I A : Type} (N : ℕ) (S : Finset I) (T : Finset A) (p : I → Fin 3 → ℕ)
    (a b : I → Fin 3 → A), S.card = 2 → T.card ≤ 4 → Covers S T a b →
    Spacing N p → ¬ Wins N S p a b → Regular S p a b

def NoClearGain : Prop :=
  ∀ {I A : Type} (N : ℕ) (S : Finset I) (T : Finset A) (p : I → Fin 3 → ℕ)
    (a b : I → Fin 3 → A), 3 ≤ S.card → T.card ≤ S.card + 2 → Covers S T a b →
    Spacing N p → (∀ i ∈ S, ¬ Clear S p a b i) → Wins N S p a b

def Core : Prop :=
  ∀ {I A : Type} (N : ℕ) (S : Finset I) (T : Finset A) (p : I → Fin 3 → ℕ)
    (a b : I → Fin 3 → A), 2 ≤ S.card → T.card ≤ S.card + 2 → Covers S T a b →
    Spacing N p → (S.card = 2 ∨ ∀ i ∈ S, ¬ Clear S p a b i) →
    ¬ Wins N S p a b → Regular S p a b

lemma leaf (sp : Spacing N p) (ne : T.Nonempty) (flat : Flat T p) :
    ∃ i ∈ T, ∃ j k l, p i j < p i k ∧ p i k < p i l ∧
      ∀ r ∈ T, r ≠ i → ∀ s, ¬(p i j < p r s ∧ p r s < p i l) := by
  let low (u : I) := min (p u 0) (min (p u 1) (p u 2))
  let high (u : I) := max (p u 0) (max (p u 1) (p u 2))
  obtain ⟨i,hi,mn⟩ := Finset.exists_min_image T (fun r => high r - low r) ne
  have sep (u v : Fin 3) (n : u ≠ v) : p i u ≠ p i v := by
    have := sp.2 i u i v (.inr n)
    omega
  have s₁ := sep 0 1 (by decide)
  have s₂ := sep 0 2 (by decide)
  have s₃ := sep 1 2 (by decide)
  obtain ⟨j,k,l,h₁,h₂⟩ : ∃ j k l, p i j < p i k ∧ p i k < p i l := by
    rcases lt_or_gt_of_ne s₁ with h|h
    · by_cases m : p i 0 < p i 2
      · rcases lt_or_gt_of_ne s₃ with e|e
        · exact ⟨0,1,2,h,e⟩
        · exact ⟨0,2,1,m,e⟩
      · exact ⟨2,0,1,by omega,h⟩
    · by_cases m : p i 1 < p i 2
      · rcases lt_or_gt_of_ne s₂ with e|e
        · exact ⟨1,0,2,h,e⟩
        · exact ⟨1,2,0,m,e⟩
      · exact ⟨2,1,0,by omega,h⟩
  refine ⟨i,hi,j,k,l,h₁,h₂,?_⟩
  rintro r rs ri s ⟨l₁,l₂⟩
  have all := flat i hi r rs ri.symm j l s l₁ l₂
  have u₀ := all 0
  have u₁ := all 1
  have u₂ := all 2
  have sm := mn r rs
  have low' (t : Fin 3) : low i ≤ p i t := by
    unfold low; rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with e|e|e <;> subst t <;> omega
  have high' (t : Fin 3) : p i t ≤ high i := by
    unfold high; rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with e|e|e <;> subst t <;> omega
  have lo := low' j
  have up := high' l
  unfold high low at sm
  unfold low at lo
  unfold high at up
  omega

lemma blocked {j k : Fin 3} (flow : p i j < p i k) (dif : b i j ≠ a i k)
    (no : ¬ Clear S p a b i) (empty : ∀ r ∈ T, r ≠ i → ∀ s, ¬(p i j < p r s ∧ p r s < p i k)) :
    ∃ r ∈ S, r ∉ T ∧ r ≠ i ∧ ∃ s, p i j < p r s ∧ p r s < p i k := by
  by_contra! h
  apply no
  refine ⟨j,k,flow,dif,?_⟩
  rintro ⟨r,hr,s,u,v⟩
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hr
  by_cases t : r ∈ T
  · exact empty r t ne s ⟨u,v⟩
  · exact (Nat.not_le_of_lt v) (h r mem t ne s u)

lemma blocks (sp : Spacing N p) (ne : T.Nonempty) (flat : Flat T p)
    (inw : ∀ i ∈ T, Inward p a b i) (no : ∀ i ∈ T, ¬ Clear S p a b i) :
    ∃ i ∈ T, ∃ j k l, p i j < p i k ∧ p i k < p i l ∧
      (∀ r ∈ T, r ≠ i → ∀ s, ¬(p i j < p r s ∧ p r s < p i l)) ∧
      (∃ r ∈ S, r ∉ T ∧ r ≠ i ∧ ∃ s, p i j < p r s ∧ p r s < p i k) ∧
      (∃ r ∈ S, r ∉ T ∧ r ≠ i ∧ ∃ s, p i k < p r s ∧ p r s < p i l) := by
  obtain ⟨i,hi,j,k,l,h₁,h₂,e⟩ := leaf sp ne flat
  have d := inw i hi j k l h₁ h₂
  refine ⟨i,hi,j,k,l,h₁,h₂,e,blocked (T := T) h₁ d.1 (no i hi) ?_,
    blocked (T := T) h₂ d.2 (no i hi) ?_⟩
  · exact fun r hr ri s h => e r hr ri s ⟨h.1,h.2.trans h₂⟩
  · exact fun r hr ri s h => e r hr ri s ⟨h₁.trans h.1,h.2⟩

lemma spread {j k l s t : Fin 3} (sp : Spacing N p) (hi : i ∈ S) (ir : i ≠ r)
    (cl : Clear S p a b r)
    (h₁ : p i j < p r s) (h₂ : p r s < p i k) (h₃ : p i k < p r t) (h₄ : p r t < p i l) :
    ∀ u, p i j < p r u ∧ p r u < p i l := by
  obtain ⟨x,y,xy,_,e⟩ := cl
  have avoid (v) : ¬ (p r x < p i v ∧ p i v < p r y) :=
    fun h => e ⟨i,Finset.mem_erase.mpr ⟨ir,hi⟩,v,h⟩
  have j' := avoid j
  have k' := avoid k
  have l' := avoid l
  intro u
  by_contra bad
  have low := sp.2 i j r u (.inl ir)
  have up := sp.2 i l r u (.inl ir)
  have st : s ≠ t := fun e => by subst t; omega
  have su : s ≠ u := fun e => by subst u; omega
  have tu : t ≠ u := fun e => by subst u; omega
  have all (v : Fin 3) : v = s ∨ v = t ∨ v = u := by omega
  rcases all x with h|h|h <;> subst x <;> rcases all y with h|h|h <;> subst y <;> omega

lemma second (sp : Spacing N p) (many : 3 ≤ S.card)
    (hr : r ∈ S) (cl : Clear S p a b r)
    (reg : Regular (S.erase r) p a b) :
    ∃ i ∈ S.erase r, Clear S p a b i := by
  by_contra! no
  have size := Finset.card_erase_of_mem hr
  obtain ⟨i,hi,j,k,l,h₁,h₂,empty,⟨u,hu,u',ui,s,a₁,a₂⟩,v,hv,v',vi,t,b₁,b₂⟩ :=
    blocks sp (Finset.card_pos.mp (by omega)) reg.1 reg.2 no
  have ur : u = r := by simpa [hu] using u'
  have vr : v = r := by simpa [hv] using v'
  subst u v
  have cover := spread sp (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1 cl a₁ a₂ b₁ b₂
  let U := (S.erase r).erase i
  have sub : U ⊆ S.erase r := Finset.erase_subset _ _
  have us : U.Nonempty := by
    have := Finset.card_erase_of_mem hi
    apply Finset.card_pos.mp
    unfold U
    omega
  obtain ⟨z,hz,x,y,w,g₁,g₂,_,⟨c,hc,nc,_,s',c₁,c₂⟩,d,hd,nd,_,t',d₁,d₂⟩ :=
    blocks sp us (fun x hx y hy => reg.1 x (sub hx) y (sub hy))
      (fun x hx => reg.2 x (sub hx)) (fun x hx => no x (sub hx))
  have zi := (Finset.mem_erase.mp hz).1
  have full (m n o : Fin 3) (e) (he : e ∈ S) (out : e ∉ U)
      (h : p z m < p e o) (h' : p e o < p z n) :
      ∀ q, p z m < p i q ∧ p i q < p z n := by
    apply reg.1 z (sub hz) i hi zi m n
      (if e = i then o else j)
    all_goals
      by_cases ei : e = i
      · subst e; simp; assumption
      · have er : e = r := by
          by_contra er
          exact out (Finset.mem_erase.mpr ⟨ei,Finset.mem_erase.mpr ⟨er,he⟩⟩)
        subst e
        rw [if_neg ei]
        have m' := empty z (sub hz) zi m
        have n' := empty z (sub hz) zi n
        have f := cover o
        have d := sp.2 z m i j (.inl zi)
        omega
  have p₁ := full x y s' c hc nc c₁ c₂ j
  have p₂ := full y w t' d hd nd d₁ d₂ j
  omega

end STLeaf

open STSplice
open scoped Classical

namespace STLeaf

variable {I A : Type} {N : ℕ} {S : Finset I} {p : I → Fin 3 → ℕ}
    {a b : I → Fin 3 → A} {i r : I}

lemma unblock (sp : Spacing N p) (many : 3 ≤ S.card)
    (hi : i ∈ S) (hr : r ∈ S) (ir : i ≠ r)
    (left : Regular (S.erase i) p a b) (right : Regular (S.erase r) p a b)
    (rest : ∀ z ∈ S, z ≠ i → z ≠ r → ¬Clear S p a b z) :
    Holds p i r := by
  let U := (S.erase i).erase r
  have sub : U ⊆ S.erase i := Finset.erase_subset _ _
  have sub' : U ⊆ S.erase r := by
    unfold U
    rw [Finset.erase_right_comm]
    exact Finset.erase_subset _ _
  have uni : U.Nonempty := by
    have h := Finset.card_erase_of_mem hi
    have t := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ir.symm,hr⟩)
    apply Finset.card_pos.mp
    unfold U
    omega
  obtain ⟨q,hq,x,y,z,h₁,h₂,_,⟨u,hu,nu,uq,s,u₁,u₂⟩,v,hv,nv,vq,t,v₁,v₂⟩ :=
    blocks sp uni (fun x hx y hy => left.1 x (sub hx) y (sub hy))
      (fun x hx => left.2 x (sub hx))
      (fun x hx => rest x (Finset.mem_erase.mp (sub hx)).2
        (Finset.mem_erase.mp (sub hx)).1 (Finset.mem_erase.mp hx).1)
  have into (w) (hw : w ∈ S) (qw : q ≠ w) : Holds p q w := by
    by_cases wi : w = i
    · subst w; exact right.1 q (sub' hq) i (Finset.mem_erase.mpr ⟨ir,hi⟩) qw
    · exact left.1 q (sub hq) w (Finset.mem_erase.mpr ⟨wi,hw⟩) qw
  have lu := into u hu uq.symm x y s u₁ u₂
  have lv := into v hv vq.symm y z t v₁ v₂
  have uv : u ≠ v := by
    intro e; subst v; have := lu t; omega
  have alt (w) (hw : w ∈ S) (out : w ∉ U) : w = i ∨ w = r := by
    by_contra! h
    exact out (Finset.mem_erase.mpr ⟨h.2,Finset.mem_erase.mpr ⟨h.1,hw⟩⟩)
  intro j k o l₁ l₂
  rcases alt u hu nu with e|e <;> subst u <;> rcases alt v hv nv with e|e <;> subst v
  · exact (uv rfl).elim
  · have := lu k; have := lv o; omega
  · have := lu o; have := lv j; omega
  · exact (uv rfl).elim

lemma assemble (sp : Spacing N p) (many : 3 ≤ S.card)
    (hi : i ∈ S) (cl : Clear S p a b i)
    (sub : ∀ r ∈ S, Clear S p a b r → Regular (S.erase r) p a b) :
    Regular S p a b := by
  have l := sub i hi cl
  obtain ⟨r,hr,cr⟩ := second sp many hi cl l
  obtain ⟨ri,rs⟩ := Finset.mem_erase.mp hr
  have w := sub r rs cr
  constructor
  · intro x hx y hy xy
    by_contra cross
    have cover (z) (hz : z ∈ S) (cz : Clear S p a b z) : z = x ∨ z = y := by
      by_contra! h
      exact cross ((sub z hz cz).1 x (Finset.mem_erase.mpr ⟨h.1.symm,hx⟩)
        y (Finset.mem_erase.mpr ⟨h.2.symm,hy⟩) xy)
    have other (z) (hz : z ∈ S) (zx : z ≠ x) (zy : z ≠ y) : ¬Clear S p a b z :=
      fun h => (cover z hz h).elim zx zy
    rcases cover i hi cl with e|e <;> subst i <;> rcases cover r rs cr with e|e <;> subst r
    · exact ri rfl
    · exact cross (unblock sp many hx hy xy l w other)
    · exact cross (unblock sp many hx hy xy w l other)
    · exact ri rfl
  · intro x hx
    by_cases xi : x = i
    · subst x; exact w.2 i (Finset.mem_erase.mpr ⟨ri.symm,hi⟩)
    · exact l.2 x (Finset.mem_erase.mpr ⟨xi,hx⟩)

end STLeaf

open STSplice STLeaf
open scoped Classical

theorem st_regular_of_core (core : Core) {I A : Type} {N : ℕ} {p : I → Fin 3 → ℕ}
    (sp : Spacing N p) (m : ℕ) :
    ∀ (S : Finset I) (T : Finset A) (a b : I → Fin 3 → A),
    S.card ≤ m → 2 ≤ S.card → T.card ≤ S.card + 2 → Covers S T a b →
    ¬ Wins N S p a b → Regular S p a b := by
  induction m with
  | zero => intros; omega
  | succ m ih =>
    intro S T a b size many cnt cov bad
    by_cases small : S.card = 2
    · exact core N S T p a b many cnt cov sp (.inl small) bad
    by_cases exists' : ∃ i ∈ S, Clear S p a b i
    · obtain ⟨i,hi,cl⟩ := exists'
      refine assemble sp (by omega) hi cl ?_
      rintro r hr ⟨j,k,before,dif,empty⟩
      let x := b r j
      let y := a r k
      have hx : x ∈ T := (cov r hr j).2
      have hy : y ∈ T := (cov r hr k).1
      have d : x ≠ y := dif
      have c₁ := Finset.card_erase_of_mem hr
      have c₂ := Finset.card_erase_of_mem hx
      have sub := Finset.erase_subset r S
      have mem {z} (hz : z ∈ T) : merge x y z ∈ T.erase x := by
        apply Finset.mem_erase.mpr
        unfold merge
        split
        · exact ⟨d.symm,hy⟩
        · exact ⟨by assumption,hz⟩
      have cover : Covers (S.erase r) (T.erase x) (fun u t => merge x y (a u t))
          (fun u t => merge x y (b u t)) := by
        intro u hu t
        exact ⟨mem (cov u (sub hu) t).1,mem (cov u (sub hu) t).2⟩
      have reg := ih _ _ _ _ (by omega : (S.erase r).card ≤ m) (by omega)
        (by omega : (T.erase x).card ≤ (S.erase r).card + 2) cover
        (fun w => bad (st_clear_pair sp hr before dif sub (Finset.notMem_erase r S) empty w))
      refine ⟨reg.1,?_⟩
      intro z hz u v w uv vw
      have z' := reg.2 z hz u v w uv vw
      exact ⟨fun e => z'.1 (congrArg (merge x y) e),fun e => z'.2 (congrArg (merge x y) e)⟩
    · exact core N S T p a b many cnt cov sp (.inr (fun i hi c => exists' ⟨i,hi,c⟩)) bad

theorem st_tight_of_core (base : PairRegular) (step : NoClearGain) : TightInterlace := by
  have core : Core := by
    intro I A N S T p a b two cnt cov sp simple bad
    by_cases eq : S.card = 2
    · exact base N S T p a b eq (by omega) cov sp bad
    · exact (bad (step N S T p a b (by omega) cnt cov sp (simple.resolve_left eq))).elim
  intro I A N S T p a b cnt cov sp _ _ _ mix
  obtain ⟨i,hi,r,hr,ir,_,j,k,s,t,h₁,h₂,out⟩ := mix
  have two : 2 ≤ S.card := by
    have sub : ({i,r} : Finset I) ⊆ S := by
      intro q hq
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl <;> assumption
    simpa [Finset.card_pair ir] using Finset.card_le_card sub
  by_contra bad
  have h := st_regular_of_core core sp S.card S T a b le_rfl two cnt.le cov bad
  exact out (h.1 i hi r hr ir j k s h₁ h₂ t)
