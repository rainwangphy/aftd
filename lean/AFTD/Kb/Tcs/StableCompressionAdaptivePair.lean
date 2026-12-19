import AFTD.Prelude
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.G

/-!
# stable_compression_adaptive_pair

Topic: learning   Node: 5e934aa9bc7d

Provenance: helper lemma. OP-3800. Adaptive pair reduction for stable_compression_of_adaptive_pair_plan, building on stable_compression_of_domain_card_le_two_mul.

Let H be a binary class on a finite domain, x and y different coordinates, U their complement, and k a natural number. Suppose H projected onto U admits stable compression of size k+1. Suppose also that for either z in {x,y} and either Boolean value v, restricting H to h with h(z)=v and then projecting onto U admits stable compression of size k. Then H admits stable compression of size k+1. A stable learner of size k assigns one total Boolean prediction to each finite labeled sample. On every sample S realizable by the class it agrees with S, and some C ⊆ S of size at most k keeps the entire prediction fixed on every intermediate sample R with C ⊆ R ⊆ S. Predictions need not belong to the class.
-/

open Finset
set_option maxHeartbeats 3100000
set_option maxRecDepth 3000
namespace StableBranch
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] (H : Set (X → Bool))
abbrev Samp (X : Type*) := Finset (X × Bool)


variable (x y : X)

def wins (S : Samp X) (a : X × Bool) :=
  a∈S ∧ ((a.1=x ∧ (y,!a.2)∉S) ∨ (a.1=y ∧ (x,a.2)∉S))

def key (S : Samp X) : Option (X × Bool) :=
  if h : ∃ a,wins x y S a then some h.choose else none

def mark : Option (X × Bool) → Samp X
  | none => ∅
  | some a => {a}

def front (a : Option (X × Bool)) (z : X) :=
  match a with
  | none => false
  | some e => if e.1=x ∨ z=y then e.2 else !e.2

lemma has_key {S : Samp X} (e : X × Bool) (w : wins x y S e)
    (h : X → Bool) (c : ∀ a∈S,h a.1=a.2) : key x y S = some e := by
  have he : ∃ a,wins x y S a := ⟨e,w⟩
  rw [key,dif_pos he]
  congr 1
  have u := he.choose_spec
  generalize he.choose = a at u ⊢
  rcases e with ⟨i,v⟩
  rcases a with ⟨j,b⟩
  have d : h j=b := c _ u.1
  have f : h i=v := c _ w.1
  simp only [wins] at u w
  rcases w with ⟨m,(⟨rfl,t⟩|⟨rfl,t⟩)⟩ <;>
    rcases u with ⟨n,(⟨rfl,q⟩|⟨rfl,q⟩)⟩ <;>
    cases b <;> cases v <;> simp_all

lemma touched {S : Samp X} (v : Bool) (h : X → Bool) (c : ∀ a∈S,h a.1=a.2)
    (u : (x,v)∈S ∨ (y,v)∈S) : ∃ a,wins x y S a := by
  rcases u with a|a
  · by_cases b : (y,!v)∈S
    · refine ⟨(y,!v),b,Or.inr ⟨rfl,fun g => ?_⟩⟩
      have z : v=(!v) := (c _ a).symm.trans (c _ g)
      cases v <;> contradiction
    exact ⟨(x,v),a,Or.inl ⟨rfl,b⟩⟩
  · by_cases b : (x,v)∈S
    · refine ⟨(x,v),b,Or.inl ⟨rfl,fun g => ?_⟩⟩
      have z : v=(!v) := (c _ a).symm.trans (c _ g)
      cases v <;> contradiction
    exact ⟨(y,v),a,Or.inr ⟨rfl,b⟩⟩

lemma key_ok (d : x≠y) (S : Samp X) (h : X → Bool) (c : ∀ a∈S,h a.1=a.2) :
    mark (key x y S) ⊆ S ∧
    (∀ R,mark (key x y S) ⊆ R → R ⊆ S → key x y R=key x y S) ∧
    (∀ e∈S,e.1=x ∨ e.1=y → front x y (key x y S) e.1=e.2) ∧
    (∀ e,key x y S=some e → (e.1=x ∨ e.1=y) ∧ h e.1=e.2) := by
  by_cases w : ∃ e,wins x y S e
  · obtain ⟨e,u⟩ := w
    rw [has_key x y e u h c]
    refine ⟨singleton_subset_iff.mpr u.1,fun R r s => ?_,?_,?_⟩
    · refine has_key x y e ⟨singleton_subset_iff.mp r,?_⟩ h (fun a b => c a (s b))
      exact u.2.imp (fun a => ⟨a.1,fun m => a.2 (s m)⟩) (fun a => ⟨a.1,fun m => a.2 (s m)⟩)
    · rintro ⟨z,b⟩ m (rfl|rfl) <;> rcases e with ⟨i,v⟩ <;>
        rcases u with ⟨n,(⟨rfl,q⟩|⟨rfl,q⟩)⟩ <;>
        have cm := c _ m <;> have cn := c _ n <;>
        cases b <;> cases v <;> simp_all [front] <;> exact Ne.symm d
    · intro a ha
      cases ha
      exact ⟨u.2.imp And.left And.left,c _ u.1⟩
  have miss (R : Samp X) (s : R ⊆ S) : key x y R = none := by
    rw [key,dif_neg]
    rintro ⟨⟨i,v⟩,m,(⟨rfl,_⟩|⟨rfl,_⟩)⟩
    · exact w (touched i y v h c (Or.inl (s m)))
    · exact w (touched x i v h c (Or.inr (s m)))
  rw [miss S Subset.rfl]
  refine ⟨empty_subset _,fun R _ s => miss R s,?_,by simp⟩
  rintro ⟨z,b⟩ m (rfl|rfl)
  · exact (w (touched z y b h c (Or.inl m))).elim
  · exact (w (touched x z b h c (Or.inr m))).elim


def lift (U : Finset X) (e : (↥U × Bool)) : X × Bool := (e.1.val,e.2)
def project (U : Finset X) (S : Samp X) := univ.filter fun e => lift U e ∈ S

lemma glue {I : Type*} (U : Finset X) (k : ℕ) (a : Samp X → I)
    (c : I → Samp X) (f : I → X → Bool) (K : I → Set (↥U → Bool)) (b : I → ℕ)
    (tail : ∀ i, has_stable_sample_compression (K i) (b i))
    (head : ∀ S : Samp X, ∀ h∈H,(∀ e∈S,h e.1=e.2) →
      c (a S) ⊆ S ∧ (∀ R,c (a S) ⊆ R → R ⊆ S → a R=a S) ∧
      (∀ e∈S,e.1 ∉ U → f (a S) e.1=e.2) ∧ U.restrict h ∈ K (a S) ∧
      (c (a S)).card + b (a S) ≤ k) :
    has_stable_sample_compression H k := by
  choose A hA using tail
  let out (i : I) (T : Samp U) (z : X) := if hz : z∈U then A i T ⟨z,hz⟩ else f i z
  refine ⟨fun S => out (a S) (project U S),?_⟩
  rintro S ⟨h,hh,y⟩
  obtain ⟨p,q,r,s,t⟩ := head S h hh y
  have mem (R : Samp X) (e) : e ∈ project U R ↔ lift U e∈R := by simp [project]
  have e : is_realizable_sample (K (a S)) (project U S) :=
    ⟨_,s,fun z hz => y _ ((mem _ _).mp hz)⟩
  obtain ⟨m,C,hC,hk,w⟩ := hA _ _ e
  refine ⟨?_, c (a S) ∪ C.image (lift U), union_subset p ?_, ?_, ?_⟩
  · rintro ⟨i,v⟩ h
    by_cases hi : i∈U
    · exact (dif_pos hi).trans (m (⟨i,hi⟩,v) ((mem _ _).mpr h))
    exact (dif_neg hi).trans (r _ h hi)
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (mem _ _).mp (hC hj)
  · exact (card_union_le _ _).trans ((Nat.add_le_add_left (card_image_le.trans hk) _).trans t)
  · intro R u v
    obtain ⟨l,j⟩ := union_subset_iff.mp u
    have h : C ⊆ project U R := fun z hz => (mem _ _).mpr (j (mem_image_of_mem _ hz))
    have g : project U R ⊆ project U S := fun z hz => (mem _ _).mpr (v ((mem _ _).mp hz))
    dsimp only
    rw [q R l v]
    funext z
    unfold out
    rw [w _ h g]

end
end StableBranch

open StableBranch in
open scoped Classical in
theorem stable_compression_adaptive_pair {X : Type*} [Fintype X] (H : Set (X → Bool))
    (x y : X) (d : x≠y) (U : Finset X) (rest : ∀ z,z ∈ U ↔ z ≠ x ∧ z ≠ y) (k : ℕ)
    (empty : has_stable_sample_compression (U.restrict '' H) (k+1))
    (step : ∀ z, z=x ∨ z=y → ∀ v : Bool,
      has_stable_sample_compression (U.restrict '' {h ∈ H | h z=v}) k) :
    has_stable_sample_compression H (k+1) := by
  let K : Option (X × Bool) → Set (↥U → Bool) := fun i => match i with
    | none => U.restrict '' H
    | some (z,v) => if z=x ∨ z=y then U.restrict '' {h ∈ H | h z=v} else ∅
  let b : Option (X × Bool) → ℕ := fun i => if i=none then k+1 else k
  apply glue H U (k+1) (key x y) mark (front x y) K b
  · rintro (_ | ⟨z,v⟩)
    · exact empty
    by_cases hz : z=x ∨ z=y
    · simpa [K,b,hz] using step z hz v
    simp only [K,b,hz,if_false,reduceCtorEq]
    exact ⟨fun _ _ => false,fun S h => by obtain ⟨g,hg,_⟩ := h; contradiction⟩
  intro S h hh m
  obtain ⟨u,w,l,e⟩ := key_ok x y d S h m
  refine ⟨u,w,fun a ha n => l a ha (by rw [rest] at n; tauto),?_⟩
  cases j : key x y S with
  | none => exact ⟨⟨h,hh,rfl⟩,by simp [mark,b]⟩
  | some a =>
    have t := e a j
    refine ⟨?_,by simp [b,mark,add_comm]⟩
    simp only [K,if_pos t.1]
    exact ⟨h,⟨hh,t.2⟩,rfl⟩
