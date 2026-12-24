module

public import RieszChaos.Infra.Schatten

/-!
# Hilbert–Schmidt operators as vectors of `ℓ²`

For a complete real inner product space `E` and a Hilbert basis `e : HilbertBasis ι ℝ E`,
`hlJ e X` is the element of `H2 := lp (fun _ : ι => E) 2` with coordinates `X (e i)`,
whenever `∑ ‖X (e i)‖²` is summable, and `0` otherwise. For Hilbert–Schmidt `X` the
summability holds for every Hilbert basis (`hl_summable`), and conversely summability along
one basis gives Hilbert–Schmidt (`hl_isHilbertSchmidt_of_summable`).

We prove coordinate formulas, additivity, the inner product formula and its basis
independence, compatibility with adjoints, and the two-sided ideal properties of
Hilbert–Schmidt operators under bounded operators.
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace

set_option linter.unusedSectionVars false

namespace RieszChaos.Proofs

universe u

section HSell

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### Summability along arbitrary Hilbert bases -/

theorem hl_summable_adjoint_sq {ι : Type*} (b : HilbertBasis ι ℝ E) (A : E →L[ℝ] E)
    (hb : Summable fun i => ‖A (b i)‖ ^ 2) :
    Summable fun i => ‖(A†) (b i)‖ ^ 2 := by
  let f : ι × ι → ℝ := fun p => ‖⟪b p.2, A (b p.1)⟫_ℝ‖ ^ 2
  have hf_slice : ∀ i, Summable fun j => f (i, j) := by
    intro i
    simpa only [f] using b.summable_norm_inner_sq (A (b i))
  have hf_outer : Summable fun i => ∑' j, f (i, j) := by
    simpa only [f, b.tsum_norm_inner_sq] using hb
  have hf : Summable f :=
    (summable_prod_of_nonneg (f := f) (fun _ => sq_nonneg _)).2 ⟨hf_slice, hf_outer⟩
  have hf_swap : Summable fun j => ∑' i, f (i, j) := hf.prod_symm.prod
  have h_eq : ∀ j, (∑' i, f (i, j)) = ‖(A†) (b j)‖ ^ 2 := by
    intro j
    calc
      ∑' i, f (i, j) = ∑' i, ‖⟪b i, (A†) (b j)⟫_ℝ‖ ^ 2 := by
        apply tsum_congr
        intro i
        simp only [f]
        rw [← ContinuousLinearMap.adjoint_inner_left A (b i) (b j), real_inner_comm]
      _ = ‖(A†) (b j)‖ ^ 2 := b.tsum_norm_inner_sq ((A†) (b j))
  have hfun : (fun j => ∑' i, f (i, j)) = fun j => ‖(A†) (b j)‖ ^ 2 := funext h_eq
  rwa [hfun] at hf_swap

theorem hl_tsum_adjoint_sq_eq {ι : Type*} (b : HilbertBasis ι ℝ E) (A : E →L[ℝ] E)
    (hb : Summable fun i => ‖A (b i)‖ ^ 2) :
    ∑' i, ‖(A†) (b i)‖ ^ 2 = ∑' i, ‖A (b i)‖ ^ 2 := by
  let f : ι → ι → ℝ := fun i j => ‖⟪b j, A (b i)⟫_ℝ‖ ^ 2
  have hf_slice : ∀ i, Summable (f i) := by
    intro i
    exact b.summable_norm_inner_sq (A (b i))
  have hf_outer : Summable fun i => ∑' j, f i j := by
    simpa only [f, b.tsum_norm_inner_sq] using hb
  have hf_prod : Summable (fun p : ι × ι => f p.1 p.2) :=
    (summable_prod_of_nonneg (f := fun p : ι × ι => f p.1 p.2)
      (fun _ => sq_nonneg _)).2 ⟨hf_slice, hf_outer⟩
  have hf_uncurry : Summable (Function.uncurry f) := hf_prod
  calc
    ∑' i, ‖(A†) (b i)‖ ^ 2 = ∑' j, ∑' i, f i j := by
      apply tsum_congr
      intro j
      calc
        ‖(A†) (b j)‖ ^ 2 = ∑' i, ‖⟪b i, (A†) (b j)⟫_ℝ‖ ^ 2 :=
          (b.tsum_norm_inner_sq ((A†) (b j))).symm
        _ = ∑' i, f i j := by
          apply tsum_congr
          intro i
          simp only [f]
          rw [← ContinuousLinearMap.adjoint_inner_left A (b i) (b j), real_inner_comm]
    _ = ∑' i, ∑' j, f i j := Summable.tsum_comm hf_uncurry
    _ = ∑' i, ‖A (b i)‖ ^ 2 := by
      apply tsum_congr
      intro i
      exact b.tsum_norm_inner_sq (A (b i))

/-- Summability of the squared norms along one Hilbert basis implies summability along
any other Hilbert basis (double Parseval expansion). -/
theorem hl_summable_of_basis {ι κ : Type*} (b : HilbertBasis κ ℝ E) (e : HilbertBasis ι ℝ E)
    (X : E →L[ℝ] E) (hb : Summable fun j => ‖X (b j)‖ ^ 2) :
    Summable fun i => ‖X (e i)‖ ^ 2 := by
  let G : κ × ι → ℝ := fun q => ‖⟪b q.1, X (e q.2)⟫_ℝ‖ ^ 2
  have key : ∀ j i, ⟪b j, X (e i)⟫_ℝ = ⟪(X†) (b j), e i⟫_ℝ := fun j i =>
    (ContinuousLinearMap.adjoint_inner_left X (e i) (b j)).symm
  have hG_slice : ∀ j, Summable fun i => G (j, i) := by
    intro j
    refine (e.summable_norm_inner_sq ((X†) (b j))).congr fun i => ?_
    simp only [G]
    rw [key j i, real_inner_comm (e i) ((X†) (b j))]
  have hG_outer : Summable fun j => ∑' i, G (j, i) := by
    have h : ∀ j, ∑' i, G (j, i) = ‖(X†) (b j)‖ ^ 2 := by
      intro j
      rw [← e.tsum_norm_inner_sq ((X†) (b j))]
      refine tsum_congr fun i => ?_
      simp only [G]
      rw [key j i, real_inner_comm (e i) ((X†) (b j))]
    simpa only [h] using hl_summable_adjoint_sq b X hb
  have hG : Summable G :=
    (summable_prod_of_nonneg (f := G) (fun _ => sq_nonneg _)).2 ⟨hG_slice, hG_outer⟩
  have hF := (summable_prod_of_nonneg (f := fun p : ι × κ => G p.swap)
    (fun _ => sq_nonneg _)).1 hG.prod_symm
  refine hF.2.congr fun i => ?_
  exact b.tsum_norm_inner_sq (X (e i))

/-- Hilbert–Schmidt operators have summable squared norms along every Hilbert basis. -/
theorem hl_summable {ι : Type*} {X : E →L[ℝ] E} (hX : IsHilbertSchmidt X)
    (e : HilbertBasis ι ℝ E) : Summable fun i => ‖X (e i)‖ ^ 2 := by
  obtain ⟨_, b, hb⟩ := hX
  exact hl_summable_of_basis b e X hb

/-- Summability along one Hilbert basis (indexed by any type) gives Hilbert–Schmidt. -/
theorem hl_isHilbertSchmidt_of_summable {ι : Type*} {X : E →L[ℝ] E} (e : HilbertBasis ι ℝ E)
    (h : Summable fun i => ‖X (e i)‖ ^ 2) : IsHilbertSchmidt X := by
  have hinj : Function.Injective e := e.orthonormal.linearIndependent.injective
  refine ⟨Set.range e, e.reindex (Equiv.ofInjective e hinj), ?_⟩
  refine ((Equiv.summable_iff (Equiv.ofInjective e hinj).symm).2 h).congr fun i' => ?_
  simp [HilbertBasis.reindex_apply]

/-- Hilbert–Schmidt operators are closed under the adjoint. -/
theorem hl_isHilbertSchmidt_adjoint {X : E →L[ℝ] E} (hX : IsHilbertSchmidt X) :
    IsHilbertSchmidt (X†) := by
  obtain ⟨w, b, hb⟩ := hX
  exact ⟨w, b, hl_summable_adjoint_sq b X hb⟩

/-! ### The Hilbert–Schmidt ideal -/

theorem hl_add_apply (X Y : E →L[ℝ] E) (v : E) : (X + Y) v = X v + Y v := by simp

theorem hl_sq_add_le (x y : E) : ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h1 : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
  have h2 : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

theorem hl_sq_sub_le (x y : E) : ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h1 : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
  have h2 : ‖x - y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

theorem hl_isHilbertSchmidt_add {X Y : E →L[ℝ] E} (hX : IsHilbertSchmidt X)
    (hY : IsHilbertSchmidt Y) : IsHilbertSchmidt (X + Y) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  apply hl_isHilbertSchmidt_of_summable b
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_)
    (((hl_summable hX b).add (hl_summable hY b)).mul_left 2)
  simpa using hl_sq_add_le (X (b i)) (Y (b i))

theorem hl_isHilbertSchmidt_sub {X Y : E →L[ℝ] E} (hX : IsHilbertSchmidt X)
    (hY : IsHilbertSchmidt Y) : IsHilbertSchmidt (X - Y) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  apply hl_isHilbertSchmidt_of_summable b
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_)
    (((hl_summable hX b).add (hl_summable hY b)).mul_left 2)
  simpa using hl_sq_sub_le (X (b i)) (Y (b i))

theorem hl_isHilbertSchmidt_smul {X : E →L[ℝ] E} (hX : IsHilbertSchmidt X) (c : ℝ) :
    IsHilbertSchmidt (c • X) :=
  isHilbertSchmidt_smul X hX c

theorem hl_isHilbertSchmidt_neg {X : E →L[ℝ] E} (hX : IsHilbertSchmidt X) :
    IsHilbertSchmidt (-X) := by
  simpa using hl_isHilbertSchmidt_smul hX (-1)

/-- Left composition by a bounded operator preserves Hilbert–Schmidt. -/
theorem hl_isHilbertSchmidt_comp_left (C : E →L[ℝ] E) {X : E →L[ℝ] E}
    (hX : IsHilbertSchmidt X) : IsHilbertSchmidt (C ∘L X) := by
  obtain ⟨w, b, hb⟩ := hX
  refine ⟨w, b, ?_⟩
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) (hb.mul_left (‖C‖ ^ 2))
  have h := C.le_opNorm (X (b i))
  have h0 : 0 ≤ ‖C (X (b i))‖ := norm_nonneg _
  calc ‖(C ∘L X) (b i)‖ ^ 2 = ‖C (X (b i))‖ * ‖C (X (b i))‖ := by
        simp only [ContinuousLinearMap.comp_apply]; ring
    _ ≤ (‖C‖ * ‖X (b i)‖) * (‖C‖ * ‖X (b i)‖) := mul_le_mul h h h0 (by positivity)
    _ = ‖C‖ ^ 2 * ‖X (b i)‖ ^ 2 := by ring

/-- Right composition by a bounded operator preserves Hilbert–Schmidt. -/
theorem hl_isHilbertSchmidt_comp_right {X : E →L[ℝ] E} (hX : IsHilbertSchmidt X)
    (C : E →L[ℝ] E) : IsHilbertSchmidt (X ∘L C) := by
  have h2 := hl_isHilbertSchmidt_adjoint (hl_isHilbertSchmidt_comp_left (C†)
    (hl_isHilbertSchmidt_adjoint hX))
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] at h2
  exact h2

/-! ### The vector `hlJ e X ∈ ℓ²` -/

open Classical in
/-- The Hilbert–Schmidt operator `X` as a vector of `ℓ²(ι, E)` in the Hilbert basis `e`:
the coordinates are `X (e i)` when `∑ ‖X (e i)‖²` is summable, and `0` otherwise. -/
noncomputable def hlJ {ι : Type*} (e : HilbertBasis ι ℝ E) (X : E →L[ℝ] E) :
    lp (fun _ : ι => E) 2 :=
  if h : Summable (fun i => ‖X (e i)‖ ^ 2) then
    ⟨fun i => X (e i), memℓp_gen (by simpa using h)⟩
  else 0

theorem hl_coe_of_summable {ι : Type*} {X : E →L[ℝ] E} (e : HilbertBasis ι ℝ E)
    (h : Summable fun i => ‖X (e i)‖ ^ 2) (i : ι) : hlJ e X i = X (e i) := by
  unfold hlJ
  rw [dif_pos h]
  rfl

theorem hl_coe {ι : Type*} {X : E →L[ℝ] E} (hX : IsHilbertSchmidt X)
    (e : HilbertBasis ι ℝ E) (i : ι) : hlJ e X i = X (e i) :=
  hl_coe_of_summable e (hl_summable hX e) i

theorem hl_add {ι : Type*} {X Y : E →L[ℝ] E} (hX : IsHilbertSchmidt X)
    (hY : IsHilbertSchmidt Y) (e : HilbertBasis ι ℝ E) :
    hlJ e (X + Y) = hlJ e X + hlJ e Y := by
  apply lp.ext
  funext i
  simp [hl_coe (hl_isHilbertSchmidt_add hX hY) e, hl_coe hX e, hl_coe hY e]

theorem hl_sub {ι : Type*} {X Y : E →L[ℝ] E} (hX : IsHilbertSchmidt X)
    (hY : IsHilbertSchmidt Y) (e : HilbertBasis ι ℝ E) :
    hlJ e (X - Y) = hlJ e X - hlJ e Y := by
  apply lp.ext
  funext i
  simp [hl_coe (hl_isHilbertSchmidt_sub hX hY) e, hl_coe hX e, hl_coe hY e]

theorem hl_smul {ι : Type*} {X : E →L[ℝ] E} (hX : IsHilbertSchmidt X) (c : ℝ)
    (e : HilbertBasis ι ℝ E) : hlJ e (c • X) = c • hlJ e X := by
  apply lp.ext
  funext i
  simp [hl_coe (hl_isHilbertSchmidt_smul hX c) e, hl_coe hX e]

theorem hl_neg {ι : Type*} {X : E →L[ℝ] E} (hX : IsHilbertSchmidt X)
    (e : HilbertBasis ι ℝ E) : hlJ e (-X) = -hlJ e X := by
  apply lp.ext
  funext i
  simp [hl_coe (hl_isHilbertSchmidt_neg hX) e, hl_coe hX e]

/-! ### Inner products and norms -/

theorem hl_inner_eq_tsum {ι : Type*} {X Y : E →L[ℝ] E} (hX : IsHilbertSchmidt X)
    (hY : IsHilbertSchmidt Y) (e : HilbertBasis ι ℝ E) :
    ⟪hlJ e X, hlJ e Y⟫_ℝ = ∑' i, ⟪X (e i), Y (e i)⟫_ℝ := by
  rw [lp.inner_eq_tsum]
  exact tsum_congr fun i => by rw [hl_coe hX e, hl_coe hY e]

theorem hl_inner_hasSum {ι : Type*} {X Y : E →L[ℝ] E} (hX : IsHilbertSchmidt X)
    (hY : IsHilbertSchmidt Y) (e : HilbertBasis ι ℝ E) :
    HasSum (fun i => ⟪X (e i), Y (e i)⟫_ℝ) ⟪hlJ e X, hlJ e Y⟫_ℝ := by
  have h : HasSum (fun i => ⟪hlJ e X i, hlJ e Y i⟫_ℝ) ⟪hlJ e X, hlJ e Y⟫_ℝ :=
    lp.hasSum_inner (hlJ e X) (hlJ e Y)
  simpa only [hl_coe hX e, hl_coe hY e] using h

theorem hl_norm_sq {ι : Type*} {X : E →L[ℝ] E} (hX : IsHilbertSchmidt X)
    (e : HilbertBasis ι ℝ E) : ‖hlJ e X‖ ^ 2 = ∑' i, ‖X (e i)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hl_inner_eq_tsum hX hX e]
  exact tsum_congr fun i => real_inner_self_eq_norm_sq _

/-- The pointwise polarisation formula summed over a basis, in terms of the basis sums of
`‖(X + Y) (e i)‖²`, `‖X (e i)‖²`, `‖Y (e i)‖²`. -/
theorem hl_inner_formula {ι : Type*} {X Y : E →L[ℝ] E} (hX : IsHilbertSchmidt X)
    (hY : IsHilbertSchmidt Y) (e : HilbertBasis ι ℝ E) :
    ∑' i, ⟪X (e i), Y (e i)⟫_ℝ =
      ((∑' i, ‖(X + Y) (e i)‖ ^ 2) - (∑' i, ‖X (e i)‖ ^ 2) - ∑' i, ‖Y (e i)‖ ^ 2) / 2 := by
  have hpt : ∀ i, ⟪X (e i), Y (e i)⟫_ℝ =
      (‖(X + Y) (e i)‖ ^ 2 - ‖X (e i)‖ ^ 2 - ‖Y (e i)‖ ^ 2) / 2 := by
    intro i
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      hl_add_apply, sq, sq, sq]
  have hA := hl_summable (hl_isHilbertSchmidt_add hX hY) e
  have hB := hl_summable hX e
  have hC := hl_summable hY e
  rw [tsum_congr hpt, tsum_div_const, Summable.tsum_sub (hA.sub hB) hC,
    Summable.tsum_sub hA hB]

theorem hl_inner_basis {ι ι' : Type*} {X Y : E →L[ℝ] E} (hX : IsHilbertSchmidt X)
    (hY : IsHilbertSchmidt Y) (e : HilbertBasis ι ℝ E) (e' : HilbertBasis ι' ℝ E) :
    ⟪hlJ e X, hlJ e Y⟫_ℝ = ⟪hlJ e' X, hlJ e' Y⟫_ℝ := by
  have hXY := hl_isHilbertSchmidt_add hX hY
  rw [hl_inner_eq_tsum hX hY e, hl_inner_eq_tsum hX hY e', hl_inner_formula hX hY e,
    hl_inner_formula hX hY e']
  have h1 := hsNormSqAlong_eq_of_basis e e' (X + Y) (hl_summable hXY e) (hl_summable hXY e')
  have h2 := hsNormSqAlong_eq_of_basis e e' X (hl_summable hX e) (hl_summable hX e')
  have h3 := hsNormSqAlong_eq_of_basis e e' Y (hl_summable hY e) (hl_summable hY e')
  unfold hsNormSqAlong at h1 h2 h3
  rw [h1, h2, h3]

theorem hl_norm_sq_basis {ι ι' : Type*} {X : E →L[ℝ] E} (hX : IsHilbertSchmidt X)
    (e : HilbertBasis ι ℝ E) (e' : HilbertBasis ι' ℝ E) :
    ‖hlJ e X‖ ^ 2 = ‖hlJ e' X‖ ^ 2 := by
  rw [hl_norm_sq hX e, hl_norm_sq hX e']
  exact hsNormSqAlong_eq_of_basis e e' X (hl_summable hX e) (hl_summable hX e')

/-! ### Adjoints -/

theorem hl_tsum_adjoint_eq {ι : Type*} {X : E →L[ℝ] E} (hX : IsHilbertSchmidt X)
    (e : HilbertBasis ι ℝ E) :
    ∑' i, ‖(X†) (e i)‖ ^ 2 = ∑' i, ‖X (e i)‖ ^ 2 := by
  have hXa := hl_isHilbertSchmidt_adjoint hX
  obtain ⟨w, b, hb⟩ := hX
  have hA : Summable fun j => ‖(X†) (b j)‖ ^ 2 := hl_summable_adjoint_sq b X hb
  calc ∑' i, ‖(X†) (e i)‖ ^ 2 = ∑' j, ‖(X†) (b j)‖ ^ 2 :=
        hsNormSqAlong_eq_of_basis e b (X†) (hl_summable hXa e) hA
    _ = ∑' j, ‖X (b j)‖ ^ 2 := hl_tsum_adjoint_sq_eq b X hb
    _ = ∑' i, ‖X (e i)‖ ^ 2 :=
        (hsNormSqAlong_eq_of_basis b e X hb (hl_summable_of_basis b e X hb))

theorem hl_norm_sq_adjoint {ι : Type*} {X : E →L[ℝ] E} (hX : IsHilbertSchmidt X)
    (e : HilbertBasis ι ℝ E) : ‖hlJ e (X†)‖ ^ 2 = ‖hlJ e X‖ ^ 2 := by
  rw [hl_norm_sq (hl_isHilbertSchmidt_adjoint hX) e, hl_norm_sq hX e,
    hl_tsum_adjoint_eq hX e]

theorem hl_inner_adjoint {ι : Type*} {X Y : E →L[ℝ] E} (hX : IsHilbertSchmidt X)
    (hY : IsHilbertSchmidt Y) (e : HilbertBasis ι ℝ E) :
    ⟪hlJ e (X†), hlJ e (Y†)⟫_ℝ = ⟪hlJ e X, hlJ e Y⟫_ℝ := by
  have hXa := hl_isHilbertSchmidt_adjoint hX
  have hYa := hl_isHilbertSchmidt_adjoint hY
  have hsum : X† + Y† = (X + Y)† := by simp
  rw [hl_inner_eq_tsum hXa hYa e, hl_inner_eq_tsum hX hY e, hl_inner_formula hXa hYa e,
    hl_inner_formula hX hY e, hsum, hl_tsum_adjoint_eq (hl_isHilbertSchmidt_add hX hY) e,
    hl_tsum_adjoint_eq hX e, hl_tsum_adjoint_eq hY e]

theorem hl_inner_adjoint_right {ι : Type*} {X Y : E →L[ℝ] E} (hX : IsHilbertSchmidt X)
    (hY : IsHilbertSchmidt Y) (e : HilbertBasis ι ℝ E) :
    ⟪hlJ e (X†), hlJ e Y⟫_ℝ = ⟪hlJ e X, hlJ e (Y†)⟫_ℝ := by
  have h := hl_inner_adjoint hX (hl_isHilbertSchmidt_adjoint hY) e
  rwa [ContinuousLinearMap.adjoint_adjoint] at h

/-! ### Ideal properties -/

theorem hl_le_of_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (pow_le_pow_iff_left₀ ha hb two_ne_zero).1 h

theorem hl_norm_comp_left {ι : Type*} (C : E →L[ℝ] E) {X : E →L[ℝ] E}
    (hX : IsHilbertSchmidt X) (e : HilbertBasis ι ℝ E) :
    ‖hlJ e (C ∘L X)‖ ≤ ‖C‖ * ‖hlJ e X‖ := by
  have hCX := hl_isHilbertSchmidt_comp_left C hX
  apply hl_le_of_sq_le (norm_nonneg _) (by positivity)
  rw [mul_pow, hl_norm_sq hCX e, hl_norm_sq hX e, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun i => ?_) (hl_summable hCX e)
    ((hl_summable hX e).mul_left _)
  have h := C.le_opNorm (X (e i))
  have h0 : 0 ≤ ‖C (X (e i))‖ := norm_nonneg _
  calc ‖(C ∘L X) (e i)‖ ^ 2 = ‖C (X (e i))‖ * ‖C (X (e i))‖ := by
        simp only [ContinuousLinearMap.comp_apply]; ring
    _ ≤ (‖C‖ * ‖X (e i)‖) * (‖C‖ * ‖X (e i)‖) := mul_le_mul h h h0 (by positivity)
    _ = ‖C‖ ^ 2 * ‖X (e i)‖ ^ 2 := by ring

theorem hl_norm_comp_right {ι : Type*} {X : E →L[ℝ] E} (hX : IsHilbertSchmidt X)
    (C : E →L[ℝ] E) (e : HilbertBasis ι ℝ E) :
    ‖hlJ e (X ∘L C)‖ ≤ ‖hlJ e X‖ * ‖C‖ := by
  have hXC := hl_isHilbertSchmidt_comp_right hX C
  have hXa := hl_isHilbertSchmidt_adjoint hX
  have hadj : (X ∘L C)† = C† ∘L X† := ContinuousLinearMap.adjoint_comp X C
  have hnorm : ‖C†‖ = ‖C‖ := by simp
  have h1 : ‖hlJ e (C† ∘L X†)‖ ≤ ‖C‖ * ‖hlJ e (X†)‖ := by
    have := hl_norm_comp_left (C†) hXa e
    rwa [hnorm] at this
  have hsq0 : ‖hlJ e (X ∘L C)‖ ^ 2 = ‖hlJ e (C† ∘L X†)‖ ^ 2 := by
    rw [← hl_norm_sq_adjoint hXC e, hadj]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  apply hl_le_of_sq_le (norm_nonneg _) (by positivity)
  calc ‖hlJ e (X ∘L C)‖ ^ 2 = ‖hlJ e (C† ∘L X†)‖ ^ 2 := hsq0
    _ ≤ (‖C‖ * ‖hlJ e (X†)‖) ^ 2 := h2
    _ = (‖hlJ e X‖ * ‖C‖) ^ 2 := by
        rw [mul_pow, hl_norm_sq_adjoint hX e]; ring

theorem hl_inner_comp_left {ι : Type*} (C : E →L[ℝ] E) {X Y : E →L[ℝ] E}
    (hX : IsHilbertSchmidt X) (hY : IsHilbertSchmidt Y) (e : HilbertBasis ι ℝ E) :
    ⟪hlJ e (C ∘L X), hlJ e Y⟫_ℝ = ⟪hlJ e X, hlJ e (C† ∘L Y)⟫_ℝ := by
  rw [hl_inner_eq_tsum (hl_isHilbertSchmidt_comp_left C hX) hY e,
    hl_inner_eq_tsum hX (hl_isHilbertSchmidt_comp_left (C†) hY) e]
  refine tsum_congr fun i => ?_
  simp only [ContinuousLinearMap.comp_apply]
  exact (ContinuousLinearMap.adjoint_inner_right C _ _).symm

theorem hl_inner_comp_right {ι : Type*} {X Y : E →L[ℝ] E} (C : E →L[ℝ] E)
    (hX : IsHilbertSchmidt X) (hY : IsHilbertSchmidt Y) (e : HilbertBasis ι ℝ E) :
    ⟪hlJ e (X ∘L C), hlJ e Y⟫_ℝ = ⟪hlJ e X, hlJ e (Y ∘L C†)⟫_ℝ := by
  have hXC := hl_isHilbertSchmidt_comp_right hX C
  have hXa := hl_isHilbertSchmidt_adjoint hX
  have hYa := hl_isHilbertSchmidt_adjoint hY
  have hadj : (X ∘L C)† = C† ∘L X† := ContinuousLinearMap.adjoint_comp X C
  have hCY : (C ∘L Y†)† = Y ∘L C† := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  rw [← hl_inner_adjoint hXC hY e, hadj,
    hl_inner_comp_left (C†) hXa hYa e, ContinuousLinearMap.adjoint_adjoint,
    hl_inner_adjoint_right hX (hl_isHilbertSchmidt_comp_left C hYa) e, hCY]

end HSell

end RieszChaos.Proofs
