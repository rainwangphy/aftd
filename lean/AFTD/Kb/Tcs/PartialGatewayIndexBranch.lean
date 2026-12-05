import AFTD.Prelude

/-!
# partial_gateway_index_branch

Topic: graphs   Node: 3212eb748b59

Provenance: helper lemma. Fixed-size path-complete structures, https://arxiv.org/html/2411.13439v1, section 4, studied here for the different hitting-time index in arXiv:2611.34295, section 3.

One rational branch of the partial-gateway hitting-time index, choosing the direction independently for the two gateway–clique pair classes.
-/

noncomputable def partial_gateway_index_branch (p t k : ℚ) (u v : Bool) : ℚ :=
  let e := p*(p-1)/2+k
  let m := e+t
  let A := 1+p*(p-1)/k
  let B := A+(p-1)/k
  let a := 2*m*(p+k)/(k*(p+1))-A
  let b := 2*m*(p+k+1)/(k*p)-B
  let ab := 2*m*(k+1)/(k*p)-(p-1)/k
  k*(if u then a else A)+(p-k)*(if v then b else B)+
    k*(k-1)*m/(p+1)+(p-k)*(p-k-1)*m/p+k*(p-k)*ab+
    (p+1)*(e*t*(t+1)+t*(t+1)*(2*t+1)/6)+t*(k*A+(p-k)*B)+
    t*(t-1)*(t+1)*(2*e+t+1)/6
