import AFTD.Prelude
import AFTD.Kb.Tcs.AdditiveLayeredCycleLengths

/-!
# common_complement_layered_tours

Topic: graphs   Node: 7309bbb63347

Provenance: helper lemma. OP-4398, extension-field lift of a directed tour. Uses additive_layered_cycle_lengths.

In a finite abelian group killed by a prime p, let m positive layers carry subgroups H_i of V that generate V. Use D inside V, surjective onto each V/H_i and intersecting H_0 trivially. For each link i to i+1 prescribe offsets u_i and v_i in V. Then for any p^j at most |D|, one can traverse the layers cyclically p^j times without repeating a layer and D-coordinate pair. On each step the two offsets can be translated by a common element of V to agree with the two D-coordinates modulo their respective subgroups.
-/

namespace WGLift
variable {W : Type*} [AddCommGroup W]

lemma offsets (m : ℕ) (a : ℕ → W) (A : ℕ → AddSubgroup W)
    (gen : ∀ H : AddSubgroup W, (∀ i < m, A i ≤ H) → H = ⊤) :
    ∃ b : ℕ → W, (∑ i ∈ Finset.range m, b i) = 0 ∧ ∀ i < m, a i - b i ∈ A i := by
  let T : AddSubgroup W :=
    { carrier := {w | ∃ f : ℕ → W, (∀ i < m, f i ∈ A i) ∧ ∑ i ∈ Finset.range m, f i = w}
      zero_mem' := ⟨0,fun i _ => (A i).zero_mem,by simp⟩
      add_mem' := by
        rintro x y ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
        exact ⟨f+g,fun i hi => (A i).add_mem (hf i hi) (hg i hi),by simp [Finset.sum_add_distrib]⟩
      neg_mem' := by
        rintro x ⟨f,hf,rfl⟩
        exact ⟨-f,fun i hi => (A i).neg_mem (hf i hi),by simp [Finset.sum_neg_distrib]⟩ }
  have top : T = ⊤ := by
    apply gen
    intro i hi w hw
    refine ⟨fun j => if i=j then w else 0,?_,by simp [hi]⟩
    intro j _
    dsimp only
    split
    · subst j
      exact hw
    · exact (A j).zero_mem
  have hit : (∑ i ∈ Finset.range m, a i) ∈ T := by rw [top]; exact AddSubgroup.mem_top _
  obtain ⟨f,hf,he⟩ := hit
  exact ⟨fun i => a i - f i,by rw [Finset.sum_sub_distrib,he,sub_self],
    fun i hi => by simpa using hf i hi⟩

lemma generates (m : ℕ) (_hm : 0 < m) (D V : AddSubgroup W) (hd : D ≤ V)
    (H : ℕ → AddSubgroup W) (inside : ∀ i < m, H i ≤ V)
    (gen : ∀ U : AddSubgroup W, (∀ i < m, H i ≤ U) → V ≤ U)
    (splitV : ∀ i < m, ∀ v ∈ V, ∃ d : D, d.val - v ∈ H i)
    (dis : ∀ d : D, d.val ∈ H 0 → d=0)
    (T : AddSubgroup D)
    (incl : ∀ i < m, (H i ⊔ H ((i+1)%m)).comap D.subtype ≤ T) : T=⊤ := by
  let U := T.map D.subtype ⊔ H 0
  have all : V ≤ U := by
    apply gen
    intro i hi
    induction i with
    | zero => exact le_sup_right
    | succ i ih =>
      intro v hv
      have lt : i < m := by omega
      obtain ⟨d,he⟩ := splitV i lt v (inside _ hi hv)
      have td : d ∈ T := by
        apply incl i lt
        change d.val ∈ H i ⊔ H ((i+1)%m)
        rw [Nat.mod_eq_of_lt hi]
        exact AddSubgroup.mem_sup.mpr ⟨d.val-v,he,v,hv,sub_add_cancel _ _⟩
      have du : d.val ∈ U := AddSubgroup.mem_sup_left (AddSubgroup.mem_map.mpr ⟨d,td,rfl⟩)
      simpa using U.sub_mem du (ih lt he)
  refine eq_top_iff.mpr ?_
  intro d _
  obtain ⟨u,hu,v,hv,eq⟩ := AddSubgroup.mem_sup.mp (all (hd d.property))
  obtain ⟨e,he,rfl⟩ := AddSubgroup.mem_map.mp hu
  have h : d-e=0 := by
    apply dis
    change d.val - e.val ∈ H 0
    change e.val + v=d.val at eq
    rw [← eq,add_sub_cancel_left]
    exact hv
  rwa [sub_eq_zero.mp h]

end WGLift

theorem common_complement_layered_tours {W : Type*} [AddCommGroup W] [Finite W]
    (p m : ℕ) [Fact p.Prime] (hm : 0 < m) (ht : ∀ v : W, p • v = 0)
    (D V : AddSubgroup W) (hd : D ≤ V) (H : ℕ → AddSubgroup W) (inside : ∀ i < m, H i ≤ V)
    (gen : ∀ U : AddSubgroup W, (∀ i < m, H i ≤ U) → V ≤ U)
    (splitV : ∀ i < m, ∀ v ∈ V, ∃ d : D, d.val - v ∈ H i)
    (dis : ∀ d : D, d.val ∈ H 0 → d=0)
    (u v : ℕ → W) (hu : ∀ i < m, u i ∈ V) (hv : ∀ i < m, v i ∈ V)
    (j : ℕ) (hc : p^j ≤ Nat.card D) :
    ∃ x : ℕ → D, x (m*p^j) = x 0 ∧ Set.InjOn (fun i => (i%m,x i)) (Set.Iio (m*p^j)) ∧
      ∀ t < m*p^j, ∃ z ∈ V, z+u (t%m)-(x t).val ∈ H (t%m) ∧
        z+v (t%m)-(x (t+1)).val ∈ H ((t+1)%m) := by
  let A (i : ℕ) := (H i ⊔ H ((i+1)%m)).comap D.subtype
  have span := WGLift.generates m hm D V hd H inside gen splitV dis
  have pick (i : ℕ) : ∃ a : D, i < m → a.val - (v i - u i) ∈ H i := by
    by_cases hi : i < m
    · obtain ⟨a,ha⟩ := splitV i hi _ (V.sub_mem (hv i hi) (hu i hi))
      exact ⟨a,fun _ => ha⟩
    exact ⟨0,fun h => (hi h).elim⟩
  choose a ha using pick
  obtain ⟨b,hb,mem⟩ := WGLift.offsets m a A span
  have tors (d : D) : p • d = 0 := Subtype.ext (ht _)
  obtain ⟨x,cl,mv,inj⟩ := additive_layered_cycle_lengths p m hm tors b A span j hc (.inr hb)
  refine ⟨x,cl,inj,?_⟩
  intro t lt
  let i := t%m
  have hi : i < m := Nat.mod_lt _ hm
  let B := H i ⊔ H ((i+1)%m)
  have key : (x (t+1)).val - (x t).val - (v i - u i) ∈ B := by
    have h : (x (t+1)).val - (x t).val - (a i).val ∈ B := by
      have e := (A i).sub_mem (mv t lt) (mem i hi)
      rw [sub_sub_sub_cancel_right] at e
      exact e
    simpa only [sub_add_sub_cancel] using B.add_mem h (AddSubgroup.mem_sup_left (ha i hi) :
      (a i).val - (v i - u i) ∈ B)
  obtain ⟨r,hr,s,hs,eq⟩ := AddSubgroup.mem_sup.mp key
  refine ⟨(x t).val-u i+r,V.add_mem (V.sub_mem (hd (x t).property) (hu i hi))
    (inside i hi hr),?_,?_⟩
  · change (x t).val-u i+r+u i-(x t).val ∈ H i
    rwa [show (x t).val-u i+r+u i-(x t).val = r by abel]
  · have em : (i+1)%m=(t+1)%m := Nat.mod_add_mod _ _ _
    rw [← em]
    change (x t).val-u i+r+v i-(x (t+1)).val ∈ H ((i+1)%m)
    have e : (x t).val-u i+r+v i-(x (t+1)).val = -s := by
      calc
        _ = r - ((x (t+1)).val - (x t).val - (v i - u i)) := by abel
        _ = -s := by rw [← eq]; abel
    rw [e]
    exact (H _).neg_mem hs
