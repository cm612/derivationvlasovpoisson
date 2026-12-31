# Lemma `lem:sign`: abstract accounting (jobs E-3 and E-4 replaced)

Written by the chief orchestrator. It replaces the enumeration of graphs and the regularised inverse. The abstract part (Q1–Q7) is being written by the chief's own writers with the prefix `Sgq`; Team E supplies the analytic inputs.

## Idea
1. Truncate first: multiply the integrand by a smooth cut-off ψ of the varied marks, equal to 1 on the good set 𝒢 ∩ {|z_l| ≤ N} and supported in the neighbourhood of radius δ (scaled coordinates (X, hV)/b') on which the bounds (ii) hold, with compact support and derivatives bounded independently of N (mollify the indicator of the δ/2-neighbourhood at the scaled radius). The part with 1-ψ is negligible: probability O(N^-D), polynomial bounds. Then every calculation is inside the open set U where A₀ is invertible: no regularised inverse.
2. In the marks j_e, D_e = ∑_c (A₀⁻¹)_{ce} ∂_c satisfies D_e(g∘Y) = (∂_e g)∘Y, so r integrations by parts give E ∏ q(Y_e)·Δ_e = ± E ∏ V(Y_e) φ, φ = D_r* … D_1*(ψ ∏ Δ_e) (Q7). On 𝒢, ψ = 1 near the point, so φ is computed without ψ; elsewhere φ is bounded (Q5) and the probability is negligible.
3. No graphs in the accounting: `W E` is the weight of the connected graphs joining the blocks E; the only properties used are W{e} = 1, W(E₁)W(E₂) ≤ C W(E₁∪E₂) if E₁ ∩ E₂ ≠ ∅, and monotonicity. A function is *attached to E* if each derivative in a mark of block k attaches k (`SgqCl`). Products of functions attached to intersecting sets are attached to the union. The successive adjoints are sums over partitions of the blocks: an isolated block has paid β = b'/h, the others carry W(E), |E| ≥ 2 (Q4, `sgqPrice`).

## What Team E supplies for `cut_raw D` (every `CutTrial`), uniformly in N, s, the frozen marks and the offsets
- (E-1) `SgqData`: the differential A of the endpoint map in the marks j_e: entries attached to {row block, column block}, all derivatives; invertible diagonal blocks with bounded inverse; ∂ log det of a diagonal block attached to {e} with the scale β (volume preservation, N^-1000); log-density: ∂_c log F attached with the scale β.
- (E-2) `SgqFactor`: the symbol difference Δ_e at the endpoint, divided by its N^η-bound: attached to {e}, and derivatives in its own mark have the scale β. Both follow from: ‖∂_A Ẑ_p‖ ≤ C · (weight of the graphs joining p to the blocks of A) for the predicted paths, by induction on the updates (`G1GraphMajorant`, `G1StepBound`). Multiply every edge weight by a small power N^κ', so that the off-diagonal entries are ≤ N^-κ' W; the margin in `signG4_counting` pays for it.
- (E-5) With W = sgqHull w₀, w₀(F) := ∑ over trees on the blocks F and at most m intermediate labels (sum over the labels, product of the edge weights H + H'/D + D H; an edge at a block is summed over its marks): the integral over 𝒢 of ∏ |V(Y_e)| · ∏ |Θ_e| · ∏_{E ∈ Q} W E is ≤ C N^η M^{r'} R_*^{(2+d) r} ∏_{E ∈ Q, |E| ≥ 2} β^{|E|}, for each partition Q of the blocks: Team C's `Cut/ForestMarked` and `signG4_counting`; coincidences of intermediate labels with each other and with marks of blocks by a spanning tree.
- the cut-off ψ and the passage from product law to Lebesgue measure in the marks j_e.

## Definitions and statements of the abstract part
Only M derivatives are controlled (first argument of `SgqData`, `SgqFactor`): the number of intermediate labels depends on the order. The concrete weight is `sgqHull w₀`, where the elementary weight w₀(F) (≤ 1; F a set of at least two blocks; 1 otherwise) is the sum over trees on the blocks F with at most m intermediate labels, m fixed from M and n. `sgq_hull` (Q8) then gives the three properties of the weight for **every** w₀ with values in [0,1]: nothing about unions of trees is to be proved.

```lean
variable {ι κ P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Partial derivative in the coordinate `c = (block, component)`. -/
noncomputable def sgqPd (c : ι × κ) (g : (ι × κ → ℝ) → ℝ) : (ι × κ → ℝ) → ℝ :=
  fun x => fderiv ℝ g x (Pi.single c 1)

/-- The abstract properties of the graph weights. -/
structure SgqWeight (U : P → Set (ι × κ → ℝ)) (W : P → Finset ι → (ι × κ → ℝ) → ℝ) : Prop where
  isOpen : ∀ p, IsOpen (U p)
  nonneg : ∀ p E x, 0 ≤ W p E x
  one : ∀ p e x, x ∈ U p → W p {e} x = 1
  mul : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ∀ x ∈ U p, ∀ E₁ E₂ : Finset ι, (E₁ ∩ E₂).Nonempty →
    W p E₁ x * W p E₂ x ≤ C * W p (E₁ ∪ E₂) x
  mono : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ∀ x ∈ U p, ∀ E₁ E₂ : Finset ι, E₁.Nonempty → E₁ ⊆ E₂ →
    W p E₂ x ≤ C * W p E₁ x

/-- Smooth functions attached to the blocks `E`, with a scale `b` and `m` derivatives. -/
def SgqCl (U : P → Set (ι × κ → ℝ)) (W : P → Finset ι → (ι × κ → ℝ) → ℝ) (b : P → ℝ) :
    ℕ → Finset ι → (P → (ι × κ → ℝ) → ℝ) → Prop
  | 0, E, g => (∀ p, ContDiffOn ℝ (⊤ : ℕ∞) (g p) (U p)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ∀ x ∈ U p, |g p x| ≤ C * b p * W p E x
  | m + 1, E, g => ((∀ p, ContDiffOn ℝ (⊤ : ℕ∞) (g p) (U p)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ∀ x ∈ U p, |g p x| ≤ C * b p * W p E x) ∧
      ∀ c : ι × κ, SgqCl U W b m (insert c.1 E) (fun p => sgqPd c (g p))

/-- The adjoint, for the density `exp ℓ`, of the field `∑ c, (A⁻¹) c e ∂_c`. -/
noncomputable def sgqAdj (A : (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ)
    (l : (ι × κ → ℝ) → ℝ) (e : ι × κ) (φ : (ι × κ → ℝ) → ℝ) : (ι × κ → ℝ) → ℝ :=
  fun x => -(∑ c, sgqPd c (fun y => (A y)⁻¹ c e * φ y) x)
    - φ x * ∑ c, (A x)⁻¹ c e * sgqPd c l x

/-- Successive adjoints, the head of the list first. -/
noncomputable def sgqAdjs (A : (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ)
    (l : (ι × κ → ℝ) → ℝ) : List (ι × κ) → ((ι × κ → ℝ) → ℝ) → (ι × κ → ℝ) → ℝ
  | [], φ => φ
  | e :: es, φ => sgqAdjs A l es (sgqAdj A l e φ)

/-- The diagonal block of a matrix. -/
def sgqDiag (A : Matrix (ι × κ) (ι × κ) ℝ) (e : ι) : Matrix κ κ ℝ :=
  A.submatrix (fun a => (e, a)) (fun a => (e, a))

/-- Bounds on the differential `A` of the endpoint map and on the logarithm `l`
of the density. `β` is the gain `b'/h`. Only `M` derivatives are controlled. -/
structure SgqData (M : ℕ) (U : P → Set (ι × κ → ℝ)) (W : P → Finset ι → (ι × κ → ℝ) → ℝ)
    (β : P → ℝ) (A : P → (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ)
    (l : P → (ι × κ → ℝ) → ℝ) : Prop where
  beta : ∀ p, 0 ≤ β p ∧ β p ≤ 1
  smooth_l : ∀ p, ContDiffOn ℝ (⊤ : ℕ∞) (l p) (U p)
  entry : ∀ m ≤ M, ∀ i j, SgqCl U W (fun _ => 1) m {i.1, j.1} (fun p x => A p x i j)
  symm : ∀ p, ∀ x ∈ U p, ∀ i j c,
    sgqPd c (fun y => A p y i j) x = sgqPd j (fun y => A p y i c) x
  det : ∀ p, ∀ x ∈ U p, IsUnit (A p x).det
  inv : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ∀ x ∈ U p, ∀ i j,
    |(A p x)⁻¹ i j| ≤ C * W p {i.1, j.1} x
  det_diag : ∀ p, ∀ x ∈ U p, ∀ e, IsUnit (sgqDiag (A p x) e).det
  inv_diag : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ∀ x ∈ U p, ∀ e a a',
    |(sgqDiag (A p x) e)⁻¹ a a'| ≤ C
  volume : ∀ m ≤ M, ∀ e a, SgqCl U W β m {e} (fun p x =>
    ∑ b, ∑ b', (sgqDiag (A p x) e)⁻¹ b b' * sgqPd (e, a) (fun y => A p y (e, b') (e, b)) x)
  density : ∀ m ≤ M, ∀ c, SgqCl U W β m {c.1} (fun p => sgqPd c (l p))

/-- The factors of the blocks (score differences): a derivative in the mark of the
same block gains `β`. -/
structure SgqFactor (M : ℕ) (U : P → Set (ι × κ → ℝ)) (W : P → Finset ι → (ι × κ → ℝ) → ℝ)
    (β : P → ℝ) (Δ : ι → P → (ι × κ → ℝ) → ℝ) : Prop where
  cls : ∀ m ≤ M, ∀ e, SgqCl U W (fun _ => 1) m {e} (Δ e)
  gain : ∀ m ≤ M, ∀ e a, SgqCl U W β m {e} (fun p => sgqPd (e, a) (Δ e p))

/-- Sum over the partitions of the blocks: an isolated block pays `β`, the others
are joined by graphs. -/
noncomputable def sgqPrice (W : Finset ι → ℝ) (β : ℝ) : ℝ :=
  ∑ Q : Finpartition (Finset.univ : Finset ι), ∏ E ∈ Q.parts, if E.card = 1 then β else W E

/-- A family of sets of blocks is connected. -/
def SgqConn (𝓕 : Finset (Finset ι)) : Prop :=
  ∀ 𝓖 ⊆ 𝓕, 𝓖.Nonempty → 𝓖 ≠ 𝓕 → ((𝓖.sup id) ∩ ((𝓕 \ 𝓖).sup id)).Nonempty

open scoped Classical in
/-- The weight generated by elementary weights `w₀ ≤ 1`: sum over the connected
families of sets which cover `E`. -/
noncomputable def sgqHull (w₀ : Finset ι → ℝ) (E : Finset ι) : ℝ :=
  if E.card ≤ 1 then 1 else
    ∑ 𝓕 : Finset (Finset ι), if SgqConn 𝓕 ∧ E ⊆ 𝓕.sup id then ∏ F ∈ 𝓕, w₀ F else 0

end RieszChaos.ProofsB

variable {M : ℕ} {U : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ} {β : P → ℝ}
  {A : P → (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ} {l : P → (ι × κ → ℝ) → ℝ}

/-- Q1. Products of attached functions. -/
theorem sgq_mul (w : SgqWeight U W) {b₁ b₂ : P → ℝ} (h₁ : ∀ p, 0 ≤ b₁ p) (h₂ : ∀ p, 0 ≤ b₂ p)
    {m : ℕ} {E₁ E₂ : Finset ι} (hE : (E₁ ∩ E₂).Nonempty) {g₁ g₂ : P → (ι × κ → ℝ) → ℝ}
    (hg₁ : SgqCl U W b₁ m E₁ g₁) (hg₂ : SgqCl U W b₂ m E₂ g₂) :
    SgqCl U W (fun p => b₁ p * b₂ p) m (E₁ ∪ E₂) (fun p x => g₁ p x * g₂ p x) := by
  sorry

/-- Q2. Entries of the inverse, with all derivatives. -/
theorem sgq_inv (w : SgqWeight U W) (d : SgqData M U W β A l) (m : ℕ) (hm : m ≤ M) (i j : ι × κ) :
    SgqCl U W (fun _ => 1) m {i.1, j.1} (fun p x => (A p x)⁻¹ i j) := by
  sorry

/-- Q3. The zero-order term of the adjoint: the own block pays `β`, the rest is joined
to another block. -/
theorem sgq_coeff (w : SgqWeight U W) (d : SgqData M U W β A l) (m : ℕ) (hm : m + 1 ≤ M) (e : ι × κ) :
    ∃ (c₀ : P → (ι × κ → ℝ) → ℝ) (c₁ : ι → P → (ι × κ → ℝ) → ℝ),
      SgqCl U W β m {e.1} c₀ ∧ (∀ k, k ≠ e.1 → SgqCl U W (fun _ => 1) m {e.1, k} (c₁ k)) ∧
      ∀ p, ∀ x ∈ U p, (∑ c, sgqPd c (fun y => (A p y)⁻¹ c e) x)
          + ∑ c, (A p x)⁻¹ c e * sgqPd c (l p) x
        = c₀ p x + ∑ k ∈ Finset.univ.erase e.1, c₁ k p x := by
  sorry

/-- Q4. The accounting. -/
theorem sgq_account (w : SgqWeight U W) (d : SgqData M U W β A l)
    {Δ : ι → P → (ι × κ → ℝ) → ℝ} (hΔ : SgqFactor M U W β Δ)
    (es : List (ι × κ)) (hnd : (es.map Prod.fst).Nodup) (hall : ∀ e, e ∈ es.map Prod.fst)
    (hM : es.length + 2 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ∀ x ∈ U p,
      |sgqAdjs (A p) (l p) es (fun y => ∏ e, Δ e p y) x|
        ≤ C * sgqPrice (fun E => W p E x) (β p) := by
  sorry

/-- Q5. Crude bound for any bounded smooth amplitude, e.g. with a cut-off. -/
theorem sgq_crude (w : SgqWeight U W) (d : SgqData M U W β A l) (es : List (ι × κ))
    (hM : es.length + 2 ≤ M) {φ : P → (ι × κ → ℝ) → ℝ}
    (hφ : SgqCl U (fun _ _ _ => 1) (fun _ => 1) es.length Finset.univ φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ∀ x ∈ U p, |sgqAdjs (A p) (l p) es (φ p) x| ≤ C := by
  sorry

/-- Q6. The inverse of a perturbation of a block diagonal matrix. -/
theorem sgq_inverse_bound (K : ℝ) (hK : 0 ≤ K) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (v : Finset ι → ℝ) (A : Matrix (ι × κ) (ι × κ) ℝ),
      (∀ E, 0 ≤ v E) → (∀ e, v {e} = 1) → (∀ k k', 0 < v {k, k'}) →
      (∀ k m k', v {k, m} * v {m, k'} ≤ K * v {k, k'}) →
      (∀ e, IsUnit (sgqDiag A e).det) → (∀ e a a', |(sgqDiag A e)⁻¹ a a'| ≤ K) →
      (∀ i j : ι × κ, i.1 ≠ j.1 → |A i j| ≤ ε * v {i.1, j.1}) →
      IsUnit A.det ∧ ∀ i j, |A⁻¹ i j| ≤ C * v {i.1, j.1} := by
  sorry

/-- Q7. Successive integrations by parts on the support of the amplitude. -/
theorem sgq_ibp {U : Set (ι × κ → ℝ)} (hU : IsOpen U) {Y : (ι × κ → ℝ) → (ι × κ → ℝ)}
    (hY : ContDiffOn ℝ (⊤ : ℕ∞) Y U) {A : (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ}
    (hA : ∀ x ∈ U, ∀ i j, A x i j = sgqPd j (fun y => Y y i) x)
    (hdet : ∀ x ∈ U, IsUnit (A x).det) {l : (ι × κ → ℝ) → ℝ}
    (hl : ContDiffOn ℝ (⊤ : ℕ∞) l U) (es : List (ι × κ))
    {g : (ι × κ → ℝ) → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {φ : (ι × κ → ℝ) → ℝ} (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    (∫ x, (es.foldr sgqPd g) (Y x) * φ x * Real.exp (l x)) =
      ∫ x, g (Y x) * sgqAdjs A l es φ x * Real.exp (l x) := by
  sorry

/-- Q8. The generated weights have the three properties. -/
theorem sgq_hull {U : P → Set (ι × κ → ℝ)} (hU : ∀ p, IsOpen (U p))
    {w₀ : P → Finset ι → (ι × κ → ℝ) → ℝ}
    (h₀ : ∀ p E x, 0 ≤ w₀ p E x) (h₁ : ∀ p, ∀ x ∈ U p, ∀ E, w₀ p E x ≤ 1) :
    SgqWeight U (fun p E x => sgqHull (fun F => w₀ p F x) E) := by
  sorry

end RieszChaos.ProofsB
```

## The concrete weight: connected sets of edges (prefix `Sgw`)
Vertices: V = ι ⊕ L, the blocks and all the other labels. ω(e) ∈ [0,1] is the weight of an edge (N^κ' × symmetrised `linkWeight`; at a block: the sum over its marks), with row sums ≤ ρ = N^-c. `sgwAn ω m A` is the sum over the connected **sets of edges** G, |G| ≤ m, which touch all points of A. Coincidences of intermediate labels do not exist here: a union of edge sets is already the graph of the image. The elementary weight of `sgqHull` is w₀ = `sgwBlock ω m`. The chief's writers prove G1–G6 now; the analytic teams use them:

- the derivative of the predicted path of label p in marks of the labels A is ≤ C · `sgwAn ω m (insert p A)` (S-2), with G3 for products and G4 for the sum over the partner in one update;
- the integral over the good set (E-5) has to be done only for a single forest `SgwForest Q K T` (G5, then G6): acyclic, distinct labels, |T| ≤ K.

```lean
open scoped Classical in
/-- The end points of the edges of `G`. -/
noncomputable def sgwVerts {V : Type*} [Fintype V] (G : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter fun v => ∃ e ∈ G, v ∈ e

/-- Two vertices are joined by edges of `G`. -/
def SgwJoin {V : Type*} (G : Finset (Sym2 V)) (a b : V) : Prop :=
  (SimpleGraph.fromEdgeSet (G : Set (Sym2 V))).Reachable a b

/-- A connected set of edges without loops. -/
def SgwConn {V : Type*} [Fintype V] (G : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ G, ¬ e.IsDiag) ∧ ∀ a ∈ sgwVerts G, ∀ b ∈ sgwVerts G, SgwJoin G a b

open scoped Classical in
/-- Sum over the connected sets of at most `m` edges which touch all the points of `A`. -/
noncomputable def sgwAn {V : Type*} [Fintype V] (ω : Sym2 V → ℝ) (m : ℕ) (A : Finset V) : ℝ :=
  if A.card ≤ 1 then 1 else
    ∑ G : Finset (Sym2 V), if G.card ≤ m ∧ SgwConn G ∧ A ⊆ sgwVerts G then ∏ e ∈ G, ω e else 0

/-- Edge weights: between 0 and 1, with row sums at most `ρ`. -/
structure SgwEdge {V : Type*} [Fintype V] [DecidableEq V] (ω : Sym2 V → ℝ) (ρ : ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ ω e
  le_one : ∀ e, ω e ≤ 1
  row : ∀ p, ∑ q ∈ Finset.univ.erase p, ω s(p, q) ≤ ρ

/-- The weight of a set of blocks; the vertices are the blocks and the other labels. -/
noncomputable def sgwBlock {ι L : Type*} [Fintype ι] [Fintype L] (ω : Sym2 (ι ⊕ L) → ℝ)
    (m : ℕ) (E : Finset ι) : ℝ := sgwAn ω m (E.map Function.Embedding.inl)

/-- Forests with at most `K` edges which join the blocks of each part of `Q` with at least two
elements; every tree touches such a part. -/
def SgwForest {ι L : Type*} [Fintype ι] [DecidableEq ι] [Fintype L]
    (Q : Finpartition (Finset.univ : Finset ι)) (K : ℕ) (T : Finset (Sym2 (ι ⊕ L))) : Prop :=
  T.card ≤ K ∧ (∀ e ∈ T, ¬ e.IsDiag) ∧
    (SimpleGraph.fromEdgeSet (T : Set (Sym2 (ι ⊕ L)))).IsAcyclic ∧
    (∀ E ∈ Q.parts, 2 ≤ E.card → ∀ a ∈ E, ∀ b ∈ E, SgwJoin T (.inl a) (.inl b)) ∧
    ∀ v ∈ sgwVerts T, ∃ E ∈ Q.parts, 2 ≤ E.card ∧ ∃ a ∈ E, SgwJoin T v (.inl a)

/-- G1. Rooted connected sets of edges: each edge costs a row sum. -/
theorem sgw_small (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
    {ω : Sym2 V → ℝ} {ρ : ℝ}, SgwEdge ω ρ → ρ ≤ 1 → ∀ A : Finset V, 2 ≤ A.card →
      sgwAn ω m A ≤ C * ρ := by
  sorry

/-- G2. Monotonicity in the number of edges and in the set of points. -/
theorem sgw_mono {V : Type} [Fintype V] {ω : Sym2 V → ℝ} (h0 : ∀ e, 0 ≤ ω e) {m n : ℕ}
    (hmn : m ≤ n) {A B : Finset V} (hAB : A ⊆ B) (h1 : sgwAn ω m B ≤ 1) :
    0 ≤ sgwAn ω m B ∧ sgwAn ω m B ≤ sgwAn ω n A := by
  sorry

/-- G3. Products of weights of sets which meet. -/
theorem sgw_mul (m n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
    {ω : Sym2 V → ℝ}, (∀ e, 0 ≤ ω e ∧ ω e ≤ 1) → ∀ A B : Finset V, (A ∩ B).Nonempty →
      sgwAn ω m A * sgwAn ω n B ≤ C * sgwAn ω (m + n) (A ∪ B) := by
  sorry

/-- G4. Summation over a neighbour. -/
theorem sgw_step (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
    {ω : Sym2 V → ℝ} {ρ : ℝ}, SgwEdge ω ρ → ρ ≤ 1 → (∀ A, sgwAn ω m A ≤ 1) →
      ∀ (p : V) (A : Finset V), ∑ q ∈ Finset.univ.erase p, ω s(p, q) * sgwAn ω m (insert q A)
        ≤ C * sgwAn ω (m + 1) (insert p A) := by
  sorry

/-- G5. The generated weight of the abstract accounting is of the same form. -/
theorem sgw_hull (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) : ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ {L : Type} [Fintype L] {ω : Sym2 (ι ⊕ L) → ℝ}, (∀ e, 0 ≤ ω e ∧ ω e ≤ 1) →
      ∀ E : Finset ι, sgqHull (sgwBlock ω m) E ≤ C * sgwBlock ω K E := by
  sorry

open scoped Classical in
/-- G6. The product over the parts of a partition is bounded by a sum over forests. -/
theorem sgw_forest (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) : ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ {L : Type} [Fintype L] {ω : Sym2 (ι ⊕ L) → ℝ}, (∀ e, 0 ≤ ω e ∧ ω e ≤ 1) →
      ∀ Q : Finpartition (Finset.univ : Finset ι),
        ∏ E ∈ Q.parts, sgwBlock ω m E ≤
          C * ∑ T : Finset (Sym2 (ι ⊕ L)), if SgwForest Q K T then ∏ e ∈ T, ω e else 0 := by
  sorry
```

## State on 31 December: what is proved, what is assembled

Proved and on main (`ProofsB/SignCore/`): the abstract accounting (`sgq_master`: signed cancellation with the price of the partitions; `sgq_cutoff`), the weights G1–G7 (`sgw_small` … `sgw_price`), the rooted forests (`sgt_root`, `sgt_edges`), the joint chart for positions at the initial time, along predicted paths and along independent paths (`sgt_chart`). `SgmDefs` contains the local coordinates, `SgmInputs` the four analytic inputs which are still asked from the teams, `SgmCDefs` the functions of the configuration which dominate the local integrals.

In work by the chief's writers: `sgt_forest` (integral over the good set of a forest with visits, potentials and links), the change of variables in the varied marks, the smooth potential and the product formula, the domination of the local integral, the assembly `cut_signed_at D` from `sgm_nbhd`, `sgm_data`, `sgm_factor`, `sgm_bad`.
