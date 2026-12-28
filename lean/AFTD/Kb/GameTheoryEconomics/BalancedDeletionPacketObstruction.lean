import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BundleOfPermuteAgents
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneBinary
import AFTD.Kb.GameTheoryEconomics.FiniteEnvyCycleImprovement
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# balanced_deletion_packet_obstruction

Topic: fair_division   Node: 680f8e9c8486

Provenance: helper lemma. IN-3145, OP-3985, Balanced Fair Division, arXiv:2612.29275, Theorems 2 and 3, §7, Appendix B. The paper gives balanced EF[1,1] for identical valuations and for prime-power populations. This tests matching leftover items to cores, as detailed in the campaign note packets.md.

Use complete balanced allocations with one core per slot obtained by at most one deletion, capping retained sizes by k. A slot is acceptable if every observer can reduce it by at most one deletion to an allowed set no better than its own core. Suppose some such allocation exists but none makes every slot acceptable. At an optimum maximizing first the number of acceptable slots and then the total own core value there are an unacceptable slot u and a family F of same-size packets (deleted parts) including its own. Every packet in F can be sent to u by permuting just F and keeping previously acceptable slots acceptable at the original scores. All slots of this size outside F were acceptable. For the same-size slots T outside F or originally unacceptable, every completion by a packet of F is strictly preferred to some observer’s own core after every allowed deletion. For one slot of T the observers witnessing this can always be chosen outside T. No same-size unacceptable owner can improve its score using any such packet and a new deletion.
-/

open Finset BDel
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
namespace Port3145
variable {n m : ℕ}

abbrev Profile (n m : ℕ) := Fin n → Finset (Fin m) → ℝ
abbrev Frame (n m : ℕ) := (Fin m → Fin n) × (Fin n → Finset (Fin m))

def ok (k : ℕ) (a : Frame n m) : Prop :=
  balanced a.1 ∧ ∀ i, near (bundle_of a.1 i) (a.2 i) ∧ (a.2 i).card ≤ k

def accept (k : ℕ) (v : Profile n m) (a : Frame n m) (B : Finset (Fin m)) : Prop :=
  ∀ t, ∃ C, near B C ∧ C.card ≤ k ∧ v t C ≤ v t (a.2 t)

noncomputable def kept (k : ℕ) (v : Profile n m) (a : Frame n m) : Finset (Fin n) := by
  classical
  exact univ.filter fun i => accept k v a (bundle_of a.1 i)

lemma keeps {k : ℕ} {v : Profile n m} {a : Frame n m} {i : Fin n} :
    i ∈ kept k v a ↔ accept k v a (bundle_of a.1 i) := by
  classical
  simp [kept]

def best (k : ℕ) (v : Profile n m) (a : Frame n m) : Prop :=
  ok k a ∧ ∀ b, ok k b → (kept k v a).card ≤ (kept k v b).card →
  (kept k v a).card = (kept k v b).card ∧ (∑ i, v i (b.2 i)) ≤ ∑ i, v i (a.2 i)

lemma optimum (k : ℕ) (v : Profile n m) (init : ∃ a : Frame n m, ok k a) :
    ∃ a, best k v a := by
  classical
  let T := (univ : Finset (Frame n m)).filter (ok k)
  obtain ⟨c,hc⟩ := init
  obtain ⟨x,hx,mx⟩ := exists_max_image T (fun a => (kept k v a).card)
    ⟨c,mem_filter.mpr ⟨mem_univ _,hc⟩⟩
  let S := T.filter fun a => (kept k v a).card = (kept k v x).card
  obtain ⟨y,hy,my⟩ := exists_max_image S (fun a => ∑ i, v i (a.2 i))
    ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  obtain ⟨hyT,ey⟩ := mem_filter.mp hy
  refine ⟨y,(mem_filter.mp hyT).2,fun b hb le => ?_⟩
  have hbT : b ∈ T := mem_filter.mpr ⟨mem_univ _,hb⟩
  have he := le_antisymm (mx b hbT) (ey.ge.trans le)
  exact ⟨ey.trans he.symm, my b (mem_filter.mpr ⟨hbT,he⟩)⟩

variable {k : ℕ} {v : Profile n m} {a : Frame n m}

lemma improve (ha : best k v a) (b : Frame n m) (hb : ok k b)
    (le : ∀ i, v i (a.2 i) ≤ v i (b.2 i))
    (cnt : (kept k v a).card ≤ (kept k v b).card) :
    ∀ i, v i (b.2 i) ≤ v i (a.2 i) := by
  intro i
  by_contra! hi
  exact (not_lt_of_ge (ha.2 b hb cnt).2)
    (sum_lt_sum (fun j _ => le j) ⟨i,mem_univ _,hi⟩)

lemma raise (b c : Frame n m) (k : ℕ) (v : Profile n m)
    (le : ∀ i, v i (b.2 i) ≤ v i (c.2 i)) {B : Finset (Fin m)}
    (h : accept k v b B) : accept k v c B := by
  intro t
  obtain ⟨D,hD,sz,hd⟩ := h t
  exact ⟨D,hD,sz,hd.trans (le t)⟩

lemma source (ha : best k v a) (S : Finset (Fin n)) (ne : S.Nonempty) :
    ∃ j ∈ S, ∀ i ∈ S, v i (a.2 j) ≤ v i (a.2 i) := by
  classical
  by_contra! bad
  have : Nonempty ↥S := nonempty_coe_sort.mpr ne
  obtain ⟨p,le,u,lt⟩ := finite_envy_cycle_improvement
    (fun i j : ↥S => v i (a.2 j)) (by
      intro j
      obtain ⟨i,hi,h⟩ := bad j j.property
      exact ⟨⟨i,hi⟩,h⟩)
  let e : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype p
  have ep (i : ↥S) : e i = (p i : Fin n) := Equiv.Perm.ofSubtype_apply_of_mem p i.property
  let b : Frame n m := (fun g => e.symm (a.1 g),fun i => a.2 (e i))
  have cells (i) : bundle_of b.1 i = bundle_of a.1 (e i) := bundle_of_permute_agents a.1 e i
  have hb : ok k b := by
    constructor
    · intro i j
      rw [cells,cells]
      exact ha.1.1 _ _
    · intro i
      rw [cells]
      exact ha.1.2 _
  have grows (i) : v i (a.2 i) ≤ v i (b.2 i) := by
    change v i (a.2 i) ≤ v i (a.2 (e i))
    by_cases h : i ∈ S
    · have h' : e i = (p ⟨i,h⟩ : Fin n) := ep ⟨i,h⟩
      rw [h']
      exact le ⟨i,h⟩
    have h' : e i = i := Equiv.Perm.ofSubtype_apply_of_not_mem p h
    rw [h']
  have sub : (kept k v a).image e.symm ⊆ kept k v b := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [keeps,cells,e.apply_symm_apply]
    exact raise a b k v grows (keeps.mp hj)
  have cnt := card_le_card sub
  rw [card_image_of_injective _ e.symm.injective] at cnt
  have h := improve ha b hb grows cnt u
  change v u (a.2 (e u)) ≤ _ at h
  rw [ep] at h
  exact (not_lt_of_ge h) lt

def extra (a : Frame n m) (i : Fin n) := bundle_of a.1 i \ a.2 i
def slot (a : Frame n m) (i d : Fin n) := a.2 i ∪ extra a d

lemma self (ha : ok k a) (i) : slot a i i = bundle_of a.1 i :=
  union_sdiff_of_subset (ha.2 i).1.1

lemma separate (ha : ok k a) (i d) : Disjoint (a.2 i) (extra a d) := by
  refine disjoint_left.mpr fun g h hg => ?_
  obtain ⟨hd,nd⟩ := mem_sdiff.mp hg
  have eq := (bmem.mp ((ha.2 i).1.1 h)).symm.trans (bmem.mp hd)
  exact nd (eq ▸ h)

lemma own (ha : ok k a) (i d) : near (slot a i d) (a.2 i) := by
  refine ⟨subset_union_left, le_trans (card_le_card ?_) (ha.2 d).1.2⟩
  intro g hg
  obtain ⟨h,ng⟩ := mem_sdiff.mp hg
  exact (mem_union.mp h).resolve_left ng

lemma move (ha : ok k a) (p : Equiv.Perm (Fin n))
    (sz : ∀ i, (extra a (p i)).card = (extra a i).card) :
    ∃ b : Frame n m, ok k b ∧ b.2 = a.2 ∧ ∀ i, bundle_of b.1 i = slot a i (p i) := by
  let σ := fun g => if g ∈ a.2 (a.1 g) then a.1 g else p.symm (a.1 g)
  have cells (i) : bundle_of σ i = slot a i (p i) := by
    ext g
    simp only [bmem,slot,mem_union,extra,mem_sdiff,σ]
    have eq : g ∈ a.2 i → a.1 g = i := fun h => bmem.mp ((ha.2 i).1.1 h)
    split_ifs <;> grind
  have size (i) : (bundle_of σ i).card = (bundle_of a.1 i).card := by
    rw [cells,← self ha i]
    unfold slot
    rw [card_union_of_disjoint (separate ha _ _),card_union_of_disjoint (separate ha _ _),sz]
  refine ⟨(σ,a.2),⟨?_,?_⟩,rfl,cells⟩
  · intro i j
    change (bundle_of σ i).card ≤ (bundle_of σ j).card + 1
    rw [size,size]
    exact ha.1 _ _
  · intro i
    change near (bundle_of σ i) (a.2 i) ∧ _
    rw [cells]
    exact ⟨own ha _ _,(ha.2 i).2⟩

def allowed (k : ℕ) (v : Profile n m) (a : Frame n m) (p : Equiv.Perm (Fin n)) : Prop :=
  (∀ i, (extra a (p i)).card = (extra a i).card) ∧
  ∀ i ∈ kept k v a, accept k v a (slot a i (p i))

lemma stable (ha : best k v a) {p : Equiv.Perm (Fin n)} (hp : allowed k v a p) :
    (∀ i, accept k v a (slot a i (p i)) → i ∈ kept k v a) ∧
    ∀ i C, near (slot a i (p i)) C → C.card ≤ k → v i C ≤ v i (a.2 i) := by
  classical
  obtain ⟨b,hb,e,cells⟩ := move ha.1 p hp.1
  have sub : kept k v a ⊆ kept k v b := by
    intro i hi
    rw [keeps,cells]
    exact raise a b k v (by simp [e]) (hp.2 i hi)
  have eq := eq_of_subset_of_card_le sub (ha.2 b hb (card_le_card sub)).1.ge
  constructor
  · intro i h
    rw [eq,keeps,cells]
    exact raise a b k v (by simp [e]) h
  intro i C hC sz
  by_contra! lt
  let c : Frame n m := (b.1,Function.update b.2 i C)
  have hc : ok k c := by
    refine ⟨hb.1,fun j => ?_⟩
    by_cases ji : j = i
    · subst j
      simpa only [c,Function.update_self,cells] using And.intro hC sz
    simpa only [c,Function.update_of_ne ji] using hb.2 j
  have le (j) : v j (a.2 j) ≤ v j (c.2 j) := by
    by_cases ji : j = i
    · subst j
      simpa only [c,Function.update_self] using lt.le
    simp [c,Function.update_of_ne ji,e]
  have sub' : kept k v a ⊆ kept k v c := by
    intro j hj
    rw [keeps]
    change accept k v c (bundle_of b.1 j)
    rw [cells]
    exact raise a c k v le (hp.2 j hj)
  have bound := improve ha c hc le (card_le_card sub') i
  simp only [c,Function.update_self] at bound
  exact lt.not_ge bound

lemma unchanged (ha : best k v a) : allowed k v a (Equiv.refl _) := by
  exact ⟨fun _ => rfl, fun i hi => by simpa only [Equiv.refl_apply,self ha.1] using keeps.mp hi⟩

lemma switch {p : Equiv.Perm (Fin n)} (hp : allowed k v a p)
    {u i : Fin n} (hu : u ∉ kept k v a) (size : (extra a i).card = (extra a u).card)
    (hi : i ∈ kept k v a → accept k v a (slot a i (p u))) :
    allowed k v a ((Equiv.swap u i).trans p) := by
  simp only [allowed, Equiv.trans_apply]
  constructor
  · intro j
    rw [hp.1]
    by_cases ju : j = u
    · rw [ju,Equiv.swap_apply_left]
      exact size
    by_cases ji : j = i
    · rw [ji,Equiv.swap_apply_right]
      exact size.symm
    rw [Equiv.swap_apply_of_ne_of_ne ju ji]
  intro j hj
  by_cases ji : j = i
  · subst j
    rw [Equiv.swap_apply_right]
    exact hi hj
  have ju : j ≠ u := by rintro rfl; contradiction
  rw [Equiv.swap_apply_of_ne_of_ne ju ji]
  exact hp.2 j hj

def reach (k : ℕ) (v : Profile n m) (a : Frame n m) (u : Fin n) (F : Finset (Fin n)) : Prop :=
  u ∈ F ∧ (∀ i ∈ F, (extra a i).card = (extra a u).card) ∧
  ∀ d ∈ F, ∃ p : Equiv.Perm (Fin n), allowed k v a p ∧ p u = d ∧ ∀ i ∉ F, p i = i

lemma front (ha : best k v a) {u : Fin n} (hu : u ∉ kept k v a) :
    ∃ F, reach k v a u F ∧
    ∀ i, (extra a i).card = (extra a u).card → i ∉ F →
      i ∈ kept k v a ∧ ∀ d ∈ F, ¬accept k v a (slot a i d) := by
  classical
  have init : reach k v a u {u} := by
    refine ⟨mem_singleton_self _,?_,?_⟩
    · intro i hi
      rw [mem_singleton.mp hi]
    · intro i hi
      exact ⟨Equiv.refl _,unchanged ha,(mem_singleton.mp hi).symm,fun _ _ => rfl⟩
  obtain ⟨F,hf,mx⟩ := exists_max_image (univ.filter (reach k v a u)) card
    ⟨{u},mem_filter.mpr ⟨mem_univ _,init⟩⟩
  have hf := (mem_filter.mp hf).2
  refine ⟨F,hf,fun i sz hi => ?_⟩
  have bad (d) (hd : d ∈ F) (ok : i ∈ kept k v a → accept k v a (slot a i d)) : False := by
    obtain ⟨p,hp,pd,fix⟩ := hf.2.2 d hd
    have aux : reach k v a u (insert i F) := by
      refine ⟨mem_insert_of_mem hf.1,?_,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · exact sz
        exact hf.2.1 j hj
      intro r hr
      rcases mem_insert.mp hr with er|hr
      · subst r
        refine ⟨(Equiv.swap u i).trans p,switch hp hu sz (by rw [pd]; exact ok),?_,?_⟩
        · rw [Equiv.trans_apply,Equiv.swap_apply_left,fix _ hi]
        intro j hj
        have jr : j ≠ i := fun e => hj (mem_insert.mpr (.inl e))
        have nj : j ∉ F := fun h => hj (mem_insert_of_mem h)
        have ju : j ≠ u := fun e => nj (e.symm ▸ hf.1)
        rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne ju jr,fix j nj]
      obtain ⟨q,hq,qr,qfix⟩ := hf.2.2 r hr
      exact ⟨q,hq,qr,fun j hj => qfix j (fun h => hj (mem_insert_of_mem h))⟩
    have high := mx _ (mem_filter.mpr ⟨mem_univ _,aux⟩)
    rw [card_insert_of_notMem hi] at high
    omega
  exact ⟨by by_contra h; exact bad u hf.1 (fun b => False.elim (h b)),
    fun d hd h => bad d hd (fun _ => h)⟩

noncomputable def targets (k : ℕ) (v : Profile n m) (a : Frame n m) (u : Fin n)
    (F : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => (extra a i).card = (extra a u).card ∧ ¬(i ∈ F ∧ i ∈ kept k v a)

lemma targets_mem {i u : Fin n} {F : Finset (Fin n)} :
    i ∈ targets k v a u F ↔
    (extra a i).card = (extra a u).card ∧ ¬(i ∈ F ∧ i ∈ kept k v a) := by
  simp only [targets,mem_filter,mem_univ,true_and]

def blocks (k : ℕ) (v : Profile n m) (a : Frame n m) (i d t : Fin n) : Prop :=
  ∀ C, near (slot a i d) C → C.card ≤ k → v t (a.2 t) < v t C
end Port3145
open Port3145

theorem balanced_deletion_packet_obstruction {n m k : ℕ} (v : Profile n m)
    (init : ∃ a : Frame n m, ok k a)
    (bad : ¬∃ a : Frame n m, ok k a ∧ ∀ i, i ∈ kept k v a) :
    ∃ (a : Frame n m) (u : Fin n) (F : Finset (Fin n)),
      best k v a ∧ u ∉ kept k v a ∧ reach k v a u F ∧
      (∀ i, (extra a i).card = (extra a u).card → i ∉ F → i ∈ kept k v a) ∧
      (∀ i ∈ targets k v a u F, ∀ d ∈ F, ∃ t, blocks k v a i d t) ∧
      (∃ j ∈ targets k v a u F, ∀ d ∈ F, ∃ t ∉ targets k v a u F, blocks k v a j d t) ∧
      ∀ i, (extra a i).card = (extra a u).card → i ∉ kept k v a →
        ∀ d ∈ F, ∀ C, near (slot a i d) C → C.card ≤ k → v i C ≤ v i (a.2 i) := by
  classical
  obtain ⟨a,ha⟩ := optimum k v init
  have miss : ¬∀ i, i ∈ kept k v a := fun h => bad ⟨a,ha.1,h⟩
  obtain ⟨u,hu⟩ := not_forall.mp miss
  obtain ⟨F,hF,fr⟩ := front ha hu
  have place (i) (sz : (extra a i).card = (extra a u).card) (hi : i ∉ kept k v a)
      (d) (hd : d ∈ F) : ∃ p : Equiv.Perm (Fin n), allowed k v a p ∧ p i = d := by
    obtain ⟨p,hp,eq,_⟩ := hF.2.2 d hd
    refine ⟨(Equiv.swap u i).trans p,switch hp hu sz (fun h => False.elim (hi h)),?_⟩
    rw [Equiv.trans_apply,Equiv.swap_apply_right,eq]
  have deny (i) (hi : i ∈ targets k v a u F) (d) (hd : d ∈ F) : ∃ t, blocks k v a i d t := by
    obtain ⟨sz,no⟩ := targets_mem.mp hi
    have h : ¬accept k v a (slot a i d) := by
      by_cases h : i ∈ kept k v a
      · exact (fr i sz (fun e => no ⟨e,h⟩)).2 d hd
      obtain ⟨p,hp,rfl⟩ := place i sz h d hd
      exact fun ac => h ((stable ha hp).1 i ac)
    unfold Port3145.accept at h
    push Not at h
    exact h
  have hne : (targets k v a u F).Nonempty :=
    ⟨u,targets_mem.mpr ⟨rfl,fun h => hu h.2⟩⟩
  obtain ⟨j,hj,low⟩ := source ha _ hne
  refine ⟨a,u,F,ha,hu,hF,fun i h hi => (fr i h hi).1,deny,⟨j,hj,?_⟩,?_⟩
  · intro d hd
    obtain ⟨t,ht⟩ := deny j hj d hd
    exact ⟨t,fun h => (ht _ (own ha.1 _ _) (ha.1.2 j).2).not_ge (low t h),ht⟩
  intro i sz hi d hd
  obtain ⟨p,hp,rfl⟩ := place i sz hi d hd
  exact (stable ha hp).2 i
