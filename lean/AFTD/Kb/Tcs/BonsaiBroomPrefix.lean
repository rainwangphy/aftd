import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiBroomFactor
import AFTD.Kb.Tcs.G

/-!
# bonsai_broom_prefix

Topic: combinatorics   Node: 7e4640c033b7

Provenance: helper lemma. OP-3598, obstruction to recovering the side branches from boundedly many large components, arXiv:2612.18870 Corollary 7.7. Normalized antichain factors. Experiments 65695, 65697, 65702.

For every natural k there is a finite list of triples (j,i,h) with the sum of the h entries one more than the sum of the i entries. In every commutative ring and for any x,y with x^k=y^k=0, the factor 1+(x−y)+x²y−x(x−y) times the product of the broom factors at (i,j) equals the factor 1+xy²−y(x−y) times the product of the broom factors at (h,j). The same list works for all these substitutions.
-/

namespace BonsaiBroom

open MvPolynomial
private abbrev P := MvPolynomial Bool ℤ
private noncomputable abbrev t : P := X true
private noncomputable abbrev w : P := X false
private abbrev Row := ℕ × ℕ × ℕ

private noncomputable def app {R : Type} [CommRing R] (x y : R) : P →+* R :=
  eval₂Hom (Int.castRingHom R) (fun i => if i then x else y)

private theorem app_t {R : Type} [CommRing R] (x y : R) : app x y t = x := by
  simp [app,t,eval₂Hom_X']

private theorem app_w {R : Type} [CommRing R] (x y : R) : app x y w = y := by
  simp [app,w,eval₂Hom_X']

private theorem app_broom {R : Type} [CommRing R] (x y : R) (i j : ℕ) :
    app x y (bonsai_broom_factor t w i j) = bonsai_broom_factor x y i j := by
  simp [bonsai_broom_factor,map_sum,app_t,app_w]

private def links (k : ℕ) (a b : P) : Prop :=
  ∃ ps : List Row, ∀ (R : Type) [CommRing R] (x y : R), x^k = 0 → y^k = 0 →
    app x y a * (ps.map (fun p => bonsai_broom_factor x y p.2.1 p.1)).prod =
    app x y b * (ps.map (fun p => bonsai_broom_factor x y p.2.2 p.1)).prod

variable {k i j : ℕ} {a b c : P}

private theorem refl (k : ℕ) (a : P) : links k a a := by
  refine ⟨[],?_⟩
  intros; rfl

private theorem sym (h : links k a b) : links k b a := by
  obtain ⟨ps,hp⟩ := h
  refine ⟨ps.map (fun p => (p.1,p.2.2,p.2.1)),?_⟩
  intro R _ x y hx hy
  simpa [List.map_map,Function.comp_def] using (hp R x y hx hy).symm

private theorem trans (h : links k a b) (h' : links k b c) : links k a c := by
  obtain ⟨ps,hp⟩ := h
  obtain ⟨qs,hq⟩ := h'
  refine ⟨ps++qs,?_⟩
  intro R _ x y hx hy
  simp only [List.map_append,List.prod_append]
  rw [← mul_assoc,hp R x y hx hy,mul_right_comm,hq R x y hx hy]
  ac_rfl

private theorem wrap (i j : ℕ)
    (h : links k (a * bonsai_broom_factor t w i j)
      (b * bonsai_broom_factor t w (i+1) j)) : links k a b := by
  obtain ⟨ps,hp⟩ := h
  refine ⟨(j,i,i+1)::ps,?_⟩
  intro R _ x y hx hy
  simpa only [List.map_cons,List.prod_cons,map_mul,app_broom,mul_assoc] using hp R x y hx hy

private def regular (a : P) := ∃ r s : P, a = 1 + t*r + w*s

private theorem regular_mul (ha : regular a) (hb : regular b) : regular (a*b) := by
  obtain ⟨f,g,h⟩ := ha
  obtain ⟨u,v,h'⟩ := hb
  refine ⟨f+a*u,g+a*v,?_⟩
  rw [h,h']
  ring

private theorem regular_factor (i j : ℕ) : regular (bonsai_broom_factor t w i j) := by
  let u := w^j * ∑ h ∈ Finset.range i, t^h
  exact ⟨u,-u,by unfold bonsai_broom_factor u; ring⟩

private theorem expand (f : P) : ∃ z : ℤ, ∃ g h : P, f = C z + t*g + w*h := by
  induction f using MvPolynomial.induction_on with
  | C z => exact ⟨z,0,0,by simp⟩
  | add p q h₁ h₂ =>
    obtain ⟨c,a,b,h⟩ := h₁
    obtain ⟨d,f,g,h'⟩ := h₂
    exact ⟨c+d,a+f,b+g,by rw [h,h',map_add]; ring⟩
  | mul_X p n _ =>
    cases n
    · exact ⟨0,0,p,by simp [w,mul_comm]⟩
    · exact ⟨0,p,0,by simp [t,mul_comm]⟩

private noncomputable def atom (i j : ℕ) := (t-w)*t^i*w^j

private theorem add_regular {f : P} (hb : regular b) (i j : ℕ) : regular (b + atom i j * f) := by
  obtain ⟨a,c,e⟩ := hb
  refine ⟨a+t^i*w^j*f,c-t^i*w^j*f,?_⟩
  rw [e]
  unfold atom
  ring

private def step (k i j : ℕ) : Prop :=
  ∀ b : P, regular b → ∀ f : P, links k (b + atom i j * f) b

private theorem deeper (ht : step k (i+1) j) (hw : step k i (j+1))
    (hb : regular b) (u v : P) : links k (b + atom i j * (t*u + w*v)) b := by
  have he : b + atom i j * (t*u + w*v) = b + atom i (j+1) * v + atom (i+1) j * u := by
    unfold atom
    ring
  rw [he]
  exact trans (ht _ (add_regular hb _ _) u) (hw _ hb v)

private theorem single (ht : step k (i+1) j) (hw : step k i (j+1))
    (hb : regular b) : links k (b + atom i j) b := by
  apply wrap i j
  have eq : bonsai_broom_factor t w (i+1) j =
      bonsai_broom_factor t w i j + atom i j := by
    unfold bonsai_broom_factor atom
    rw [Finset.sum_range_succ]
    ring
  obtain ⟨r,s,hs⟩ := regular_factor i j
  obtain ⟨u,v,hu⟩ := hb
  have hreg : regular (b * bonsai_broom_factor t w (i+1) j) :=
    regular_mul ⟨u,v,hu⟩ (regular_factor _ _)
  have he : (b + atom i j) * bonsai_broom_factor t w i j =
      b * bonsai_broom_factor t w (i+1) j + atom i j * (t*(r-u) + w*(s-v)) := by
    rw [eq,hs,hu]
    ring
  rw [he]
  exact deeper ht hw hreg _ _

private theorem integer (ht : step k (i+1) j) (hw : step k i (j+1))
    (hb : regular b) (z : ℤ) : links k (b + atom i j * C z) b := by
  have hn (a : P) (ha : regular a) (n : ℕ) :
      links k (a + atom i j * C (n:ℤ)) a := by
    induction n with
    | zero => simpa using refl k a
    | succ n ih =>
      have h := single ht hw (add_regular (f:=C (n:ℤ)) ha i j)
      rw [Nat.cast_succ,map_add,map_one,mul_add,mul_one,← add_assoc]
      exact trans h ih
  cases z with
  | ofNat n => exact hn _ hb n
  | negSucc n =>
    have h := hn _ (add_regular (f:=C (Int.negSucc n)) hb i j) (n+1)
    have he : b + atom i j * C (Int.negSucc n) + atom i j * C ((n+1:ℕ):ℤ) = b := by
      rw [add_assoc,← mul_add,← map_add,show Int.negSucc n + ((n+1:ℕ):ℤ) = 0 by omega]
      simp
    rw [he] at h
    exact sym h

private theorem recurse (ht : step k (i+1) j) (hw : step k i (j+1)) : step k i j := by
  intro b hb f
  obtain ⟨z,u,v,e⟩ := expand f
  have eq : b + atom i j * f = b + atom i j * C z + atom i j * (t*u + w*v) := by
    rw [e]; ring
  rw [eq]
  exact trans (deeper ht hw (add_regular hb _ _) _ _) (integer ht hw hb z)

private theorem high (h : k ≤ i ∨ k ≤ j) : step k i j := by
  intro b hb f
  refine ⟨[],?_⟩
  intro R _ x y hx hy
  have hz : x^i = 0 ∨ y^j = 0 := by
    rcases h with h|h
    · left
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [pow_add,hx,zero_mul]
    · right
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [pow_add,hy,zero_mul]
  rcases hz with h|h <;> simp [atom,app_t,app_w,h]

private theorem all_steps (k n : ℕ) : ∀ i j : ℕ, 2*k ≤ n+i+j → step k i j := by
  induction n with
  | zero => intro i j h; exact high (by omega)
  | succ n ih =>
    intro i j h
    exact recurse (ih (i+1) j (by omega)) (ih i (j+1) (by omega))

private theorem side (k : ℕ) : links k
    (1+(t-w)+t^2*w-t*(t-w)) (1+t*w^2-w*(t-w)) := by
  have hb : regular (1+t*w^2-w*(t-w)) := ⟨w^2,-(t-w),by ring⟩
  have h := all_steps k (2*k) 0 0 (by omega) _ hb (1 + t*w - (t-w))
  have eq : 1+t*w^2-w*(t-w) + atom 0 0 * (1 + t*w - (t-w)) =
      1+(t-w)+t^2*w-t*(t-w) := by unfold atom; ring
  rw [eq] at h
  exact h

private theorem tail {R : Type} [CommRing R] (x y : R) (hx : x^k=0) (n : ℕ) :
    bonsai_broom_factor x y (k+n) 0 = bonsai_broom_factor x y k 0 := by
  unfold bonsai_broom_factor
  rw [Finset.sum_range_add]
  simp [pow_add,hx]

end BonsaiBroom

theorem bonsai_broom_prefix (k : ℕ) :
    ∃ ps : List (ℕ × ℕ × ℕ),
      (ps.map (fun p => p.2.1)).sum + 1 = (ps.map (fun p => p.2.2)).sum ∧
      ∀ (R : Type) [CommRing R] (x y : R), x^k = 0 → y^k = 0 →
        (1+(x-y)+x^2*y-x*(x-y)) * (ps.map (fun p => bonsai_broom_factor x y p.2.1 p.1)).prod =
        (1+x*y^2-y*(x-y)) * (ps.map (fun p => bonsai_broom_factor x y p.2.2 p.1)).prod := by
  obtain ⟨ps,h⟩ := BonsaiBroom.side k
  let i := (ps.map (fun p => p.2.1)).sum
  let j := (ps.map (fun p => p.2.2)).sum
  refine ⟨(0,k+j,k+(i+1))::ps,?_,?_⟩
  · change (k+j+i)+1 = k+(i+1)+j
    omega
  · intro R _ x y hx hy
    have e := h R x y hx hy
    simp only [map_add,map_sub,map_mul,map_one,map_pow,BonsaiBroom.app_t,BonsaiBroom.app_w] at e
    simp only [List.map_cons,List.prod_cons,BonsaiBroom.tail x y hx]
    rw [← mul_assoc,mul_right_comm,e]
    ac_rfl
