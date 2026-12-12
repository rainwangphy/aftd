import AFTD.Prelude
import AFTD.Kb.Tcs.Support

/-!
# two_disjoint_paths_of_avoids_one

Topic: graphs   Node: 16dc00d4b56b

Provenance: helper lemma. Two-path separation step for arXiv:2612.14683, Section 2, extended to an arbitrary finite interior set for OP-3440.

In a simple graph on a nonempty vertex type let A and B be terminal sets and I a finite set. Suppose that for each vertex z some walk from A to B avoids z and all vertices of the walk other than its endpoints lie in I. Then there are two vertex-disjoint paths from A to B, each with all vertices other than its endpoints in I.
-/

namespace OP3440
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V} {a b c d x y : V}
  {A B : Set V} {I : Finset V}

def Inside (I : Finset V) (p : G.Walk a b) : Prop :=
  ∀ v ∈ p.support, v = a ∨ v = b ∨ v ∈ I

def Link (G : SimpleGraph V) (A B : Set V) (I : Finset V) (z : V) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b, Inside I p ∧ z ∉ p.support

def Two (G : SimpleGraph V) (A B : Set V) (I : Finset V) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ A, ∃ d ∈ B,
    ∃ (p : G.Walk a b) (q : G.Walk c d), Inside I p ∧ Inside I q ∧ p.support.Disjoint q.support

lemma Inside.rev {p : G.Walk a b} (h : Inside I p) : Inside I p.reverse := by
  intro v hv
  rw [support_reverse, List.mem_reverse] at hv
  rcases h v hv with h|h|h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr h)

lemma Link.rev {z : V} (h : Link G A B I z) : Link G B A I z := by
  obtain ⟨a,ha,b,hb,p,hp,hz⟩ := h
  exact ⟨b,hb,a,ha,p.reverse,hp.rev,by simpa using hz⟩

lemma prefix_hit {p : G.Walk a b} (T : Set V) (h : ∃ v ∈ p.support, v ∈ T) :
    ∃ v ∈ T, ∃ (q : G.Walk a v) (r : G.Walk v b), p = q.append r ∧
      ∀ u ∈ q.support, u ∈ T → u = v := by
  induction p with
  | @nil a =>
    have ht : a ∈ T := by simpa using h
    exact ⟨a,ht,.nil,.nil,rfl,by simp⟩
  | @cons a b c e p ih =>
    by_cases ha : a ∈ T
    · exact ⟨a,ha,.nil,.cons e p,rfl,by simp⟩
    obtain ⟨v,hv,q,r,rfl,hu⟩ := ih (by simpa [ha] using h)
    refine ⟨v,hv,.cons e q,r,rfl,?_⟩
    intro z hz ht
    rcases List.mem_cons.mp hz with rfl|hz
    · exact (ha ht).elim
    · exact hu _ hz ht

lemma link_side [DecidableEq V] (h : ∀ z, Link G A B I z)
    (cut : ∀ a ∈ A, ∀ b ∈ B, ∀ p : G.Walk a b, Inside I p → x ∈ p.support ∨ y ∈ p.support)
    (z : V) : Link G A {x,y} ((I.erase x).erase y) z := by
  obtain ⟨a,ha,b,hb,P,hP,hz⟩ := h z
  let p := P.bypass
  have hs : p.support ⊆ P.support := P.support_bypass_subset_support
  have hp : Inside I p := fun v hv => hP _ (hs hv)
  have hx : ∃ v ∈ p.support, v ∈ ({x,y} : Set V) := by
    rcases cut _ ha _ hb p hp with h|h
    · exact ⟨_,h,by simp⟩
    · exact ⟨_,h,by simp⟩
  obtain ⟨v,hv,q,r,heq,hu⟩ := prefix_hit _ hx
  have hq : q.support ⊆ p.support := heq.symm ▸ support_subset_support_append_left q r
  refine ⟨a,ha,v,hv,q,?_,fun he => hz (hs (hq he))⟩
  intro u h
  by_cases huv : u = v
  · exact .inr (.inl huv)
  have hnot : u ∉ ({x,y} : Set V) := fun ht => huv (hu _ h ht)
  have hne : u ≠ x ∧ u ≠ y := by simpa using hnot
  rcases hp _ (hq h) with he|he|he
  · exact .inl he
  · subst u
    have hpb : p.IsPath := P.bypass_isPath
    rw [heq] at hpb
    exact False.elim (hpb.ne_of_mem_support_of_append huv h r.end_mem_support rfl)
  · exact .inr (.inr (by simp [hne.1,hne.2,he]))

lemma two_ordered (h : Two G A {x,y} I) :
    ∃ a ∈ A, ∃ c ∈ A, ∃ (p : G.Walk a x) (q : G.Walk c y),
      p.IsPath ∧ q.IsPath ∧ Inside I p ∧ Inside I q ∧ p.support.Disjoint q.support := by
  classical
  obtain ⟨a,ha,b,hb,c,hc,d,hd,p,q,hp,hq,hh⟩ := h
  have hne : b ≠ d := by
    intro he
    exact hh p.end_mem_support (he.symm ▸ q.end_mem_support)
  have h1 : Inside I p.bypass := fun _ h => hp _ (p.support_bypass_subset_support h)
  have h2 : Inside I q.bypass := fun _ h => hq _ (q.support_bypass_subset_support h)
  have h3 : p.bypass.support.Disjoint q.bypass.support :=
    fun _ h k => hh (p.support_bypass_subset_support h) (q.support_bypass_subset_support k)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb hd
  rcases hb with rfl | rfl <;> rcases hd with rfl | rfl
  · exact (hne rfl).elim
  · exact ⟨a,ha,c,hc,_,_,p.bypass_isPath,q.bypass_isPath,h1,h2,h3⟩
  · exact ⟨c,hc,a,ha,_,_,q.bypass_isPath,p.bypass_isPath,h2,h1,h3.symm⟩
  · exact (hne rfl).elim

lemma no_cross {p : G.Walk a x} {q : G.Walk b y} [DecidableEq V]
    (ha : a ∈ A) (hb : b ∈ B)
    (h : ∀ a ∈ A, ∀ b ∈ B, ∀ p : G.Walk a b, Inside I p → x ∈ p.support ∨ y ∈ p.support)
    (hp : p.IsPath) (hq : q.IsPath)
    (hi : Inside ((I.erase x).erase y) p) (hj : Inside ((I.erase x).erase y) q)
    (hy : y ∉ p.support) (hx : x ∉ q.support) : p.support.Disjoint q.support := by
  intro v hv hw
  have hvx : x ≠ v := by rintro rfl; exact hx hw
  have hvy : y ≠ v := by rintro rfl; exact hy hv
  obtain ⟨p₁,p₂,_,_,rfl⟩ := hp.mem_support_iff_exists_append.mp hv
  obtain ⟨q₁,q₂,_,_,rfl⟩ := hq.mem_support_iff_exists_append.mp hw
  have hxp : x ∉ p₁.support :=
    fun he => hp.ne_of_mem_support_of_append hvx he p₂.end_mem_support rfl
  have hyq : y ∉ q₁.support :=
    fun he => hq.ne_of_mem_support_of_append hvy he q₂.end_mem_support rfl
  have hxp' : x ∉ q₁.support := fun he => hx (support_subset_support_append_left _ _ he)
  have hyq' : y ∉ p₁.support := fun he => hy (support_subset_support_append_left _ _ he)
  have hh : Inside I (p₁.append q₁.reverse) := by
    intro z hz
    rw [mem_support_append_iff,support_reverse,List.mem_reverse] at hz
    rcases hz with hh|hh
    · have he := hi z (support_subset_support_append_left _ _ hh)
      simp only [Finset.mem_erase] at he
      grind
    · have he := hj z (support_subset_support_append_left _ _ hh)
      simp only [Finset.mem_erase] at he
      grind
  have he := h _ ha _ hb _ hh
  simp [mem_support_append_iff,hxp,hyq,hxp',hyq'] at he

lemma ordered_short (h : Two G A {x,y} I) :
    ∃ a ∈ A, ∃ c ∈ A, ∃ (p : G.Walk a x) (q : G.Walk c y),
      p.IsPath ∧ q.IsPath ∧ Inside I p ∧ Inside I q ∧ p.support.Disjoint q.support ∧
      (y ∈ A → y = c) := by
  obtain ⟨a,ha,c,hc,p,q,hp,hq,hi,hj,hd⟩ := two_ordered h
  by_cases hy : y ∈ A
  · refine ⟨a,ha,y,hy,p,.nil,hp,IsPath.nil,hi,by simp [Inside],?_,fun _ => rfl⟩
    intro v hv hh
    rw [mem_support_nil_iff] at hh
    subst v
    exact hd hv q.end_mem_support
  · exact ⟨a,ha,c,hc,p,q,hp,hq,hi,hj,hd,fun h => (hy h).elim⟩

lemma two_of_cut [DecidableEq V] (xx : x ∈ I) (yy0 : y ∈ I ∨ y ∈ A ∨ y ∈ B)
    (cut : ∀ a ∈ A, ∀ b ∈ B, ∀ p : G.Walk a b, Inside I p → x ∈ p.support ∨ y ∈ p.support)
    (h₁ : Two G A {x,y} ((I.erase x).erase y))
    (h₂ : Two G B {x,y} ((I.erase x).erase y)) : Two G A B I := by
  obtain ⟨a,ha,c,hc,p,q,hp,hq,hi,hj,hd,hyc⟩ := ordered_short h₁
  obtain ⟨b,hb,d,hd',r,s,hr,hs,hk,hl,he,hyd⟩ := ordered_short h₂
  have hps := no_cross ha hd' cut hp hs hi hl (fun h => hd h q.end_mem_support)
    (he r.end_mem_support)
  have hj' : Inside ((I.erase y).erase x) q := by rwa [Finset.erase_right_comm]
  have hk' : Inside ((I.erase y).erase x) r := by rwa [Finset.erase_right_comm]
  have hqr := no_cross hc hb (fun a h b k p u => (cut a h b k p u).symm)
    hq hr hj' hk' (hd p.end_mem_support) (fun h => he h s.end_mem_support)
  have yy : y ∈ I ∨ y = c ∨ y = d := by
    exact yy0.imp_right (Or.imp hyc hyd)
  refine ⟨a,ha,b,hb,c,hc,d,hd',p.append r.reverse,q.append s.reverse,?_,?_,?_⟩
  · intro v hv
    simp only [mem_support_append_iff,support_reverse,List.mem_reverse] at hv
    rcases hv with h|h
    · have := hi v h
      simp only [Finset.mem_erase] at this
      grind
    · have := hk v h
      simp only [Finset.mem_erase] at this
      grind
  · intro v hv
    simp only [mem_support_append_iff,support_reverse,List.mem_reverse] at hv
    rcases hv with h|h
    · have := hj v h
      simp only [Finset.mem_erase] at this
      grind
    · have := hl v h
      simp only [Finset.mem_erase] at this
      grind
  · intro v hv hw
    simp only [mem_support_append_iff,support_reverse,List.mem_reverse] at hv hw
    rcases hv with h|h <;> rcases hw with k|k
    · exact hd h k
    · exact hps h k
    · exact hqr k h
    · exact he h k



lemma two_base [Nonempty V] (h : ∀ z, Link G A B ∅ z) : Two G A B ∅ := by
  obtain ⟨z⟩ := ‹Nonempty V›
  obtain ⟨a,ha,b,hb,p,hp,-⟩ := h z
  by_cases hi : ∃ v, v ∈ A ∧ v ∈ B
  · obtain ⟨v,hv,hw⟩ := hi
    obtain ⟨c,hc,d,hd,q,hq,hn⟩ := h v
    exact ⟨v,hv,v,hw,c,hc,d,hd,.nil,q,by simp [Inside],hq,by simpa using hn⟩
  have dis : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := by
    rintro u hu _ hv rfl
    exact hi ⟨_,hu,hv⟩
  have done : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ A, ∀ d ∈ B,
      ∀ (p : G.Walk a b) (q : G.Walk c d), Inside ∅ p → Inside ∅ q →
        a ≠ c → b ≠ d → Two G A B ∅ := by
    intro a ha b hb c hc d hd p q hp hq hac hbd
    refine ⟨a,ha,b,hb,c,hc,d,hd,p,q,hp,hq,?_⟩
    intro v hv hw
    have h₁ := hp _ hv
    have h₂ := hq _ hw
    have := dis _ ha _ hd
    have := dis _ hc _ hb
    simp only [Finset.notMem_empty,or_false] at h₁ h₂
    grind
  obtain ⟨c,hc,d,hd,q,hq,hn⟩ := h a
  obtain ⟨e,he,f,hf,r,hr,hm⟩ := h b
  have hac : a ≠ c := by rintro rfl; exact hn q.start_mem_support
  have hbf : b ≠ f := by rintro rfl; exact hm r.end_mem_support
  by_cases hbd : b = d
  · subst d
    by_cases hae : a = e
    · subst e
      exact done _ hc _ hb _ ha _ hf q r hq hr hac.symm hbf
    · exact done _ ha _ hb _ he _ hf p r hp hr hae hbf
  · exact done _ ha _ hb _ hc _ hd p q hp hq hac hbd

lemma two_induction [Nonempty V] (h : ∀ z, Link G A B I z) : Two G A B I := by
  classical
  induction I using Finset.strongInductionOn generalizing A B with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact two_base h
    by_cases h0 : ∀ z, Link G A B (I.erase x) z
    · obtain ⟨a,ha,b,hb,c,hc,d,hd,p,q,hp,hq,hh⟩ := ih _ (Finset.erase_ssubset hx) h0
      exact ⟨a,ha,b,hb,c,hc,d,hd,p,q,fun v hv =>
        (hp _ hv).imp_right (Or.imp_right (Finset.mem_of_mem_erase)),
        fun v hv => (hq _ hv).imp_right (Or.imp_right (Finset.mem_of_mem_erase)),hh⟩
    push Not at h0
    obtain ⟨y,hy⟩ := h0
    have cut : ∀ a ∈ A, ∀ b ∈ B, ∀ p : G.Walk a b, Inside I p → x ∈ p.support ∨ y ∈ p.support := by
      intro a ha b hb p hp
      by_contra! hn
      refine hy ⟨a,ha,b,hb,p,?_,hn.2⟩
      intro v hv
      exact (hp _ hv).imp_right (Or.imp_right (fun h => Finset.mem_erase.mpr
        ⟨by rintro rfl; exact hn.1 hv,h⟩))
    have ym : y ∈ I ∨ y ∈ A ∨ y ∈ B := by
      obtain ⟨a,ha,b,hb,p,hp,hn⟩ := h x
      rcases hp y ((cut a ha b hb p hp).resolve_left hn) with rfl|rfl|hm
      · exact .inr (.inl ha)
      · exact .inr (.inr hb)
      · exact .inl hm
    have hlt : (I.erase x).erase y ⊂ I :=
      lt_of_le_of_lt (Finset.erase_subset _ _) (Finset.erase_ssubset hx)
    apply two_of_cut hx ym cut (ih _ hlt (link_side h cut))
    apply ih _ hlt
    apply link_side (fun z => (h z).rev)
    intro b hb a ha p hp
    simpa using cut a ha b hb p.reverse hp.rev

end OP3440

theorem two_disjoint_paths_of_avoids_one {V : Type*} [Nonempty V] (G : SimpleGraph V)
    (A B : Set V) (I : Finset V)
    (h : ∀ z : V, ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b,
      (∀ v ∈ p.support, v = a ∨ v = b ∨ v ∈ I) ∧ z ∉ p.support) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ A, ∃ d ∈ B,
      ∃ (p : G.Walk a b) (q : G.Walk c d), p.IsPath ∧ q.IsPath ∧
        (∀ v ∈ p.support, v = a ∨ v = b ∨ v ∈ I) ∧
        (∀ v ∈ q.support, v = c ∨ v = d ∨ v ∈ I) ∧ p.support.Disjoint q.support := by
  classical
  obtain ⟨a,ha,b,hb,c,hc,d,hd,p,q,hp,hq,hh⟩ :=
    OP3440.two_induction (G := G) (A := A) (B := B) (I := I) h
  exact ⟨a,ha,b,hb,c,hc,d,hd,p.bypass,q.bypass,p.bypass_isPath,q.bypass_isPath,
    fun v h => hp v (p.support_bypass_subset_support h),
    fun v h => hq v (q.support_bypass_subset_support h),
    fun _ h k => hh (p.support_bypass_subset_support h) (q.support_bypass_subset_support k)⟩
