import AFTD.Prelude
import AFTD.Kb.Tcs.BernoulliJobExpectation
import AFTD.Kb.Tcs.BernoulliMeanWeightListCost
import AFTD.Kb.Tcs.ParallelListNextStart
import AFTD.Kb.Tcs.Bit

/-!
# bernoulli_mean_weight_list_cost_realized_wait_identity

Topic: approximation   Node: ee0f78e8fbc6

Provenance: helper lemma. AFTD construction for OP-3182, using the water-filling energy and stochastic LP (8) of arXiv:2611.30731. This auxiliary claim is used in the lower construction for Theorem 3.

For m at least one, any real length vector b on n jobs and any real q, twice the mean-weight list cost equals the finite Bernoulli expectation of the sum over j of twice the realized length times its start in index order plus twice q times the squared realized length. The identity is algebraic even outside the probability range.
-/

namespace BatchSharp
noncomputable section
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {m n : ℕ}

abbrev Ω (n : ℕ) := Finset (Fin n)
def mass (q : ℝ) (S : Ω n) := q^S.card*(1-q)^(n-S.card)
def avg (q : ℝ) (f : Ω n → ℝ) := ∑ S,mass q S*f S
def bit (i : Fin n) (S : Ω n) : ℝ := if i∈S then 1 else 0
def trial (b : Fin n → ℝ) (S : Ω n) : Fin n → ℝ := fun i=>if i∈S then b i else 0

variable {q : ℝ}
theorem mass_one (q : ℝ) : ∑ S : Ω n,mass q S=1:=by
  have h:=Fintype.prod_add (fun _ : Fin n=>q) (fun _=>1-q)
  simpa [prod_const,Finset.card_compl,mass,show q+(1-q)=1 by ring] using h.symm

theorem mp (hq : q∈Set.Icc (0:ℝ) 1) (S : Ω n) : 0≤ mass q S:=
  mul_nonneg (pow_nonneg hq.1 _) (pow_nonneg (sub_nonneg.mpr hq.2) _)

theorem avg_const (q c : ℝ) : avg q (fun _ : Ω n=>c)=c:=by
  rw [avg,←sum_mul,mass_one,one_mul]

theorem cmp (hq : q∈Set.Icc (0:ℝ) 1) {f g : Ω n → ℝ} (h : ∀ S,f S≤ g S) :
    avg q f≤ avg q g:=sum_le_sum (fun S _=>mul_le_mul_of_nonneg_left (h S) (mp hq S))

theorem plus (q : ℝ) (f g : Ω n → ℝ) : avg q (fun S=>f S+g S)=avg q f+avg q g:=by
  simp only [avg,mul_add,sum_add_distrib]
theorem minus (q : ℝ) (f g : Ω n → ℝ) : avg q (fun S=>f S-g S)=avg q f-avg q g:=by
  simp only [avg,mul_sub,sum_sub_distrib]
theorem factor (q a : ℝ) (f : Ω n → ℝ) : avg q (fun S=>a*f S)=a*avg q f:=by
  simp only [avg,mul_sum,mul_left_comm a]
theorem swap {ι : Type} (q : ℝ) (s : Finset ι) (f : Ω n → ι → ℝ) :
    avg q (fun S=>∑ i∈s,f S i)=∑ i∈s,avg q (fun S=>f S i):=by
  simp only [avg,mul_sum];rw [sum_comm]

private def toss (i : Fin n) (S : Ω n) := if i∈S then S.erase i else insert i S
private theorem twice (i : Fin n) : Function.Involutive (toss i):=by
  intro S
  by_cases h : i∈S
  · simp [toss,h,insert_erase h]
  simp [toss,h,erase_insert h]

private theorem cancel (q : ℝ) (i : Fin n) (S : Ω n) :
    mass q (toss i S)*(bit i (toss i S)-q) = -(mass q S*(bit i S-q)):=by
  by_cases h : i∈S
  · have a:=card_pos.mpr (show S.Nonempty from ⟨i,h⟩)
    have b : S.card≤ n:=by simpa using card_le_univ S
    simp only [mass,toss,bit,if_pos h,notMem_erase,↓reduceIte,card_erase_of_mem h]
    rw [show n-(S.card-1)=n-S.card+1 by omega,pow_succ,show q^S.card=q^(S.card-1)*q by
      rw [←pow_succ,Nat.sub_add_cancel a]]
    ring
  have b : (insert i S).card≤ n:=by simpa using card_le_univ (insert i S)
  rw [card_insert_of_notMem h] at b
  simp only [mass,toss,bit,if_neg h,mem_insert_self,↓reduceIte,card_insert_of_notMem h]
  rw [pow_succ,show (1-q)^(n-S.card)=(1-q)^(n-(S.card+1))*(1-q) by
    rw [←pow_succ,show n-(S.card+1)+1=n-S.card by omega]]
  ring

theorem fresh (q : ℝ) (i : Fin n) (f : Ω n → ℝ)
    (ind : ∀ S T : Ω n,(∀ j, j≠i → (j∈S ↔ j∈T)) → f S=f T) :
    avg q (fun S=>bit i S*f S)=q*avg q f:=by
  let g (S : Ω n):=mass q S*(bit i S-q)*f S
  have neg (S) : g (toss i S)= -g S:=by
    unfold g;rw [cancel,neg_mul,ind (toss i S) S (by
      intro j h;unfold toss;split <;>simp [h])]
  have t:=Equiv.sum_comp (twice i).toPerm g
  change ∑ S,g (toss i S)=∑ S,g S at t
  simp only [neg,sum_neg_distrib] at t
  have z : ∑ S,g S=avg q (fun S=>bit i S*f S)-q*avg q f:=by
    rw [avg,avg,mul_sum,←sum_sub_distrib];exact sum_congr rfl (by intros;unfold g;ring)
  linarith only [t,z]

end
end BatchSharp

namespace BatchSharp
noncomputable section
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {m n : ℕ}

abbrev Row := List ℝ
def put (l : Row) (x : ℝ) : Row :=
  match l with
  | []=>[]
  | a::r=>((a+x)::r).mergeSort (· ≤  ·)
def loads (m : ℕ) (p : Row) : Row:=p.foldl put (List.replicate m 0)
def top (m : ℕ) (p : Row):=parallel_list_next_start m p
def J (p : Row):=(p.map (fun x=>x^2)).sum
def energy (m : ℕ) (p : Row):=J (loads m p)
def actual (m : ℕ) (q : ℝ) (p : Row):=energy m p+(2*q-1)*J p
def Pos (p : Row):=∀ x∈p,0≤ x

variable {p : Row} {x : ℝ}
theorem put_last (m : ℕ) (p : Row) (x : ℝ) : loads m (p++[x])=put (loads m p) x:=by
  simp [loads]
theorem size (m : ℕ) (p : Row) : (loads m p).length=m:=by
  induction p using List.reverseRecOn with
  | nil=>simp [loads]
  | append_singleton p x ih=>
    rw [put_last]
    cases e:loads m p <;> simp [put] <;>simpa [e] using ih

theorem entry (hm : 1≤ m) (p : Row) : ∃ r,loads m p=top m p::r ∧ ∀ a∈r,top m p≤ a:=by
  have s : (loads m p).Pairwise (· ≤  ·):=by
    induction p using List.reverseRecOn with
    | nil=>simp [loads,List.pairwise_replicate]
    | append_singleton p x ih=>
      rw [put_last]
      cases loads m p with
      | nil=>simp [put]
      | cons a r=>exact List.pairwise_mergeSort' (· ≤  ·) _
  change ∃ r,loads m p=(loads m p).headD 0::r ∧ ∀ a∈r,(loads m p).headD 0≤ a
  have h:=size m p
  generalize loads m p = l at s h ⊢
  cases l with
  | nil=>simp at h;omega
  | cons a r=>exact ⟨r,rfl,(List.pairwise_cons.mp s).1⟩

theorem update (hm : 1≤ m) (p : Row) (x : ℝ) (f : ℝ → ℝ) :
    ((loads m (p++[x])).map f).sum =
      ((loads m p).map f).sum+f (top m p+x)-f (top m p):=by
  obtain ⟨r,e,_⟩:=entry hm p
  rw [put_last,e,put,((List.mergeSort_perm _ _).map f).sum_eq]
  simp; ring

theorem total (hm : 1≤ m) (p : Row) : (loads m p).sum=p.sum:=by
  induction p using List.reverseRecOn with
  | nil=>simp [loads]
  | append_singleton p x ih=>
    have u:=update hm p x id
    simp [ih] at u ⊢;linarith

theorem base (hm : 1≤ m) (p : Row) : top m p∈loads m p ∧ ∀ a∈loads m p,top m p≤ a:=by
  obtain ⟨r,e,b⟩:=entry hm p
  rw [e];simp;exact b

theorem next (hm : 1≤ m) (p : Row) (x : ℝ) {a : ℝ} (ha : a∈loads m (p++[x])) :
    a=top m p+x ∨ (a∈loads m p ∧ top m p≤ a):=by
  obtain ⟨r,e,k⟩:=entry hm p
  rw [put_last,e,put,(List.mergeSort_perm _ _).mem_iff,List.mem_cons] at ha
  rw [e]; exact ha.imp_right (fun t=>⟨List.mem_cons_of_mem _ t,k a t⟩)

theorem top_mono (hm : 1≤ m) (p : Row) (hx : 0≤ x) : top m p≤ top m (p++[x]):=by
  rcases next hm p x (base hm _).1 with e|⟨_,h⟩
  · rw [e];exact le_add_of_nonneg_right hx
  exact h

theorem tpos (hm : 1≤ m) (h : Pos p) : 0≤ top m p:=by
  induction p using List.reverseRecOn with
  | nil=>have a:=(base hm []).1
         have z : top m []=0:=(List.mem_replicate.mp a).2
         exact z.ge
  | append_singleton p x ih=>
    apply le_trans (ih (fun a ha=>h _ (List.mem_append_left _ ha))) (top_mono hm _ (h x (by simp)))
end
end BatchSharp

namespace BatchSharp
noncomputable section
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {m n : ℕ}

theorem J_cat (p r : Row): J (p++r)=J p+J r:=by simp [J]
theorem step (hm : 1≤ m) (p : Row) (x q : ℝ) :
    actual m q (p++[x])-actual m q p=2*x*top m p+2*q*x^2:=by
  have h:=update hm p x (fun z=>z^2)
  change energy m (p++[x])=energy m p+_-_ at h
  rw [actual,actual,h,J_cat,show J [x]=x^2 by simp [J]]; ring

theorem actsum (hm : 1≤ m) (p : Fin n → ℝ) (q : ℝ) :
    actual m q (List.ofFn p)=∑ j, (2*p j*top m ((List.ofFn p).take j.val)+2*q*(p j)^2):=by
  let f (i : ℕ):=actual m q ((List.ofFn p).take i)
  have k : ∑ i∈range n,(f (i+1)-f i)=actual m q (List.ofFn p):=by
    rw [sum_range_sub]
    simp [f,show (List.ofFn p).take n=List.ofFn p by simp,show actual m q []=0 by simp [actual,energy,J,loads]]
  rw [←k,sum_fin_eq_sum_range]
  apply sum_congr rfl
  intro i hi
  have h:=mem_range.mp hi
  have e : i<(List.ofFn p).length:=by simpa using h
  unfold f
  rw [dif_pos h,List.take_succ_eq_append_getElem e,step hm,List.getElem_ofFn]

theorem cost_avg (hm : 1≤ m) (b : Fin n → ℝ) (q : ℝ) :
    2*bernoulli_mean_weight_list_cost m n q b=
      avg q (fun S=>actual m q (List.ofFn (trial b S))):=by
  change 2*avg q (fun S=>∑ j,q*b j*(trial b S j+top m ((List.ofFn (trial b S)).take j.val)))=_
  simp only [actsum hm]
  rw [swap,swap,mul_sum]
  apply sum_congr rfl
  intro i _
  let p (S : Ω n):=top m ((List.ofFn (trial b S)).take i.val)
  have e:=fresh q i p (by
    intro S T h
    apply congrArg (top m)
    apply List.ext_getElem (by simp)
    intro j a _
    simp only [List.length_take,List.length_ofFn] at a
    rw [List.getElem_take,List.getElem_take,List.getElem_ofFn,List.getElem_ofFn]
    have t : j< i.val:=lt_of_lt_of_le a (min_le_left ..)
    have e:=h ⟨j,t.trans i.isLt⟩ (fun eq=>t.ne (congrArg Fin.val eq))
    unfold trial;split <;>split <;>first | rfl | tauto)
  have fp (S : Ω n) : 2*trial b S i*p S+2*q*(trial b S i)^2 =
      2*b i*(bit i S*p S)+2*q*b i*trial b S i:=by
    unfold trial bit;split <;>ring
  change 2*avg q (fun S=>q*b i*(trial b S i+p S))=
    avg q (fun S=>2*trial b S i*p S+2*q*(trial b S i)^2)
  simp only [fp]
  rw [factor,plus,plus,factor q (2*b i),factor q (2*q*b i),e];ring

theorem actpos (hm : 1≤ m) {q : ℝ} (qp : 0≤ q) (p : Row) (h : Pos p) :
    0≤ actual m q p:=by
  induction p using List.reverseRecOn with
  | nil=>simp [actual,energy,loads,J]
  | append_singleton p x ih=>
    have a : Pos p:=fun y hy=>h _ (List.mem_append_left _ hy)
    have b:=h x (by simp)
    have c:=tpos hm a
    have t:=step hm p x q
    exact (ih a).trans (sub_nonneg.mp (t.symm ▸ (show 0≤ 2*x*top m p+2*q*x^2 by positivity)))
end
end BatchSharp

theorem bernoulli_mean_weight_list_cost_realized_wait_identity {m n : ℕ}
    (hm : 1 ≤ m) (b : Fin n → ℝ) (q : ℝ) :
    2*bernoulli_mean_weight_list_cost m n q b =
      bernoulli_job_expectation q b (fun p =>
        ∑ j : Fin n, (2*p j*parallel_list_next_start m ((List.ofFn p).take j.val)+2*q*(p j)^2)) := by
  rw [BatchSharp.cost_avg hm]
  simp only [BatchSharp.actsum hm]
  rfl
