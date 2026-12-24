module

public import RieszChaos.Infra.TraceLog

/-!
# Klein-type convexity inequality for the spectral mass (JOB 1)

For `g(x) = ½ (x - log (1 + x))` with derivative `g'(x) = ½ x/(1+x)`, and
spectral resolutions `resA`, `resB` of bounded operators `A`, `B` on a real
Hilbert space, we prove

  `m A + ∑ i, g'(α i) (⟪a i, B (a i)⟫ - α i) ≤ m B`

together with summability of the linear term (`α i`, `a i` the eigenvalues and
eigenbasis of `A`).

The proof uses only the spectral data of `B` (no Hilbert–Schmidt hypothesis on
`B` is needed): with `c i j = ⟪a i, b j⟫²` one has `∑ j c i j = 1`,
`∑ j c i j β j = ⟪a i, B a i⟫`, and the pointwise convexity inequality
`g(β) ≥ g(α) + g'(α)(β - α)` for `α, β > -1`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.Proofs

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The scalar spectral energy `g(x) = ½ (x - log (1 + x))`. -/
noncomputable def km_g (x : ℝ) : ℝ := (1 / 2) * (x - Real.log (1 + x))

/-- The derivative `g'(x) = ½ x / (1 + x)`. -/
noncomputable def km_dg (x : ℝ) : ℝ := (1 / 2) * (x / (1 + x))

lemma km_g_nonneg {x : ℝ} (hx : -1 < x) : 0 ≤ km_g x := by
  unfold km_g
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + x by linarith)
  have h' : 0 ≤ x - Real.log (1 + x) := by linarith
  exact mul_nonneg (by norm_num) h'

/-- Convexity of `g` in the form of a tangent-line inequality. -/
lemma km_convex {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    km_g α + km_dg α * (β - α) ≤ km_g β := by
  have h1 : (0 : ℝ) < 1 + α := by linarith
  have h2 : (0 : ℝ) < 1 + β := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos h2 h1)
  rw [Real.log_div h2.ne' h1.ne'] at hlog
  have e1 : (1 + β) / (1 + α) - 1 = (β - α) / (1 + α) := by
    field_simp
    ring
  have e2 : (β - α) / (1 + α) = (β - α) - α / (1 + α) * (β - α) := by
    field_simp
    ring
  rw [e1, e2] at hlog
  unfold km_g km_dg
  nlinarith [hlog]

/-- Pointwise bound `c * g(β) ≥ c * (g(α) + g'(α)(β - α))` for `c ≥ 0`. -/
lemma km_convex_mul {α β c : ℝ} (hα : -1 < α) (hβ : -1 < β) (hc : 0 ≤ c) :
    c * (km_g α + km_dg α * (β - α)) ≤ c * km_g β :=
  mul_le_mul_of_nonneg_left (km_convex hα hβ) hc

/-- The Parseval row sums: for a fixed `a i`, `∑ j ⟪a i, b j⟫² = 1`. -/
lemma km_hasSum_fix_left {ι κ : Type*} (a : HilbertBasis ι ℝ E) (b : HilbertBasis κ ℝ E)
    (i : ι) : HasSum (fun j => ⟪a i, b j⟫_ℝ ^ 2) 1 := by
  have h := b.hasSum_inner_mul_inner (a i) (a i)
  have hn : ⟪a i, a i⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, a.orthonormal.1 i]
    norm_num
  rw [hn] at h
  convert h using 1
  funext j
  rw [real_inner_comm (a i) (b j)]
  ring

/-- The Parseval column sums: for a fixed `b j`, `∑ i ⟪a i, b j⟫² = 1`. -/
lemma km_hasSum_fix_right {ι κ : Type*} (a : HilbertBasis ι ℝ E) (b : HilbertBasis κ ℝ E)
    (j : κ) : HasSum (fun i => ⟪a i, b j⟫_ℝ ^ 2) 1 := by
  have h := a.hasSum_inner_mul_inner (b j) (b j)
  have hn : ⟪b j, b j⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j]
    norm_num
  rw [hn] at h
  convert h using 1
  funext i
  rw [real_inner_comm (a i) (b j)]
  ring

/-- Double-sum exchange for nonnegative weights `⟪a i, b j⟫²` times a summable
nonnegative `f j`. -/
lemma km_exchange {ι κ : Type*} (a : HilbertBasis ι ℝ E) (b : HilbertBasis κ ℝ E)
    (f : κ → ℝ) (hf0 : ∀ j, 0 ≤ f j) (hf : Summable f) :
    Summable (fun p : ι × κ => ⟪a p.1, b p.2⟫_ℝ ^ 2 * f p.2) ∧
    Summable (fun i => ∑' j, ⟪a i, b j⟫_ℝ ^ 2 * f j) ∧
    ∑' i, ∑' j, ⟪a i, b j⟫_ℝ ^ 2 * f j = ∑' j, f j := by
  have hslice : ∀ j, HasSum (fun i => ⟪a i, b j⟫_ℝ ^ 2 * f j) (f j) := by
    intro j
    have h := (km_hasSum_fix_right a b j).mul_right (f j)
    simpa using h
  have hprod : Summable (fun q : κ × ι => ⟪a q.2, b q.1⟫_ℝ ^ 2 * f q.1) := by
    refine (summable_prod_of_nonneg (f := fun q : κ × ι => ⟪a q.2, b q.1⟫_ℝ ^ 2 * f q.1)
      (fun q => mul_nonneg (sq_nonneg _) (hf0 _))).2 ⟨fun j => (hslice j).summable, ?_⟩
    have e : (fun j : κ => ∑' i, ⟪a i, b j⟫_ℝ ^ 2 * f j) = f :=
      funext fun j => (hslice j).tsum_eq
    simp only [e]
    exact hf
  have hprod' : Summable (fun p : ι × κ => ⟪a p.1, b p.2⟫_ℝ ^ 2 * f p.2) := hprod.prod_symm
  refine ⟨hprod', ?_, ?_⟩
  · exact (summable_prod_of_nonneg (f := fun p : ι × κ => ⟪a p.1, b p.2⟫_ℝ ^ 2 * f p.2)
      (fun p => mul_nonneg (sq_nonneg _) (hf0 _))).1 hprod' |>.2
  · calc ∑' i, ∑' j, ⟪a i, b j⟫_ℝ ^ 2 * f j
        = ∑' j, ∑' i, ⟪a i, b j⟫_ℝ ^ 2 * f j := (Summable.tsum_comm hprod').symm
      _ = ∑' j, f j := tsum_congr fun j => (hslice j).tsum_eq

/-- For `B` with eigenbasis `b` and eigenvalues `β`, the adjoint acts diagonally:
`B† (b j) = β j • b j`. -/
lemma km_adj_eigen {κ : Type*} (B : E →L[ℝ] E) [CompleteSpace E]
    (b : HilbertBasis κ ℝ E) (β : κ → ℝ) (heig : ∀ j, B (b j) = β j • b j) (j : κ) :
    (ContinuousLinearMap.adjoint B) (b j) = β j • b j := by
  have hz : ∀ k, ⟪b k, (ContinuousLinearMap.adjoint B) (b j) - β j • b j⟫_ℝ = 0 := by
    intro k
    rw [inner_sub_right, real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right, heig k, real_inner_smul_left]
    by_cases hkj : k = j
    · subst hkj
      ring
    · rw [b.orthonormal.2 hkj]
      ring
  have hnorm : ‖(ContinuousLinearMap.adjoint B) (b j) - β j • b j‖ ^ 2 = 0 := by
    have h := b.hasSum_norm_inner_sq ((ContinuousLinearMap.adjoint B) (b j) - β j • b j)
    have h0 : (fun k => ‖⟪b k, (ContinuousLinearMap.adjoint B) (b j) - β j • b j⟫_ℝ‖ ^ 2)
        = fun _ => (0 : ℝ) := by
      funext k
      rw [hz k]
      simp
    rw [h0] at h
    exact (hasSum_zero.unique h).symm
  have : (ContinuousLinearMap.adjoint B) (b j) - β j • b j = 0 := by
    simpa using hnorm
  exact sub_eq_zero.mp this

/-- `⟪b j, B a⟫ = β j ⟪b j, a⟫` for an eigenbasis `b` of `B`. -/
lemma km_inner_apply {κ : Type*} (B : E →L[ℝ] E) [CompleteSpace E]
    (b : HilbertBasis κ ℝ E) (β : κ → ℝ) (heig : ∀ j, B (b j) = β j • b j) (j : κ)
    (a : E) : ⟪b j, B a⟫_ℝ = β j * ⟪b j, a⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_left B a (b j),
    km_adj_eigen B b β heig j, real_inner_smul_left]

/-- The row `∑ j c_j β_j = ⟪x, B x⟫` for a unit vector `x`, with `c_j = ⟪x, b j⟫²`. -/
lemma km_hasSum_row_B {κ : Type*} (B : E →L[ℝ] E) [CompleteSpace E]
    (b : HilbertBasis κ ℝ E) (β : κ → ℝ) (heig : ∀ j, B (b j) = β j • b j) (x : E) :
    HasSum (fun j => ⟪x, b j⟫_ℝ ^ 2 * β j) ⟪x, B x⟫_ℝ := by
  convert b.hasSum_inner_mul_inner x (B x) using 1
  funext j
  rw [km_inner_apply B b β heig j x, real_inner_comm x (b j)]
  ring

/-- Quadratic bound: `⟪x, B x⟫² ≤ ∑ j ⟪x, b j⟫² β j²` for a unit vector `x`. -/
lemma km_sq_le_row {κ : Type*} (B : E →L[ℝ] E) [CompleteSpace E]
    (b : HilbertBasis κ ℝ E) (β : κ → ℝ) (heig : ∀ j, B (b j) = β j • b j) (x : E)
    (hx : ‖x‖ = 1) :
    ⟪x, B x⟫_ℝ ^ 2 ≤ ∑' j, ⟪x, b j⟫_ℝ ^ 2 * β j ^ 2 := by
  have h1 : ‖B x‖ ^ 2 = ∑' j, ⟪x, b j⟫_ℝ ^ 2 * β j ^ 2 := by
    rw [← b.tsum_norm_inner_sq (B x)]
    refine tsum_congr fun j => ?_
    rw [km_inner_apply B b β heig j x, Real.norm_eq_abs, sq_abs, real_inner_comm x (b j)]
    ring
  have h2 := abs_real_inner_le_norm x (B x)
  calc ⟪x, B x⟫_ℝ ^ 2 = |⟪x, B x⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ (‖x‖ * ‖B x‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    _ = ‖B x‖ ^ 2 := by rw [hx]; ring
    _ = _ := h1

/-- The row inequality of the convexity argument, for a unit vector `x` and a
tangent point `t > -1`. -/
lemma km_row {κ : Type*} (B : E →L[ℝ] E) [CompleteSpace E]
    (b : HilbertBasis κ ℝ E) (β : κ → ℝ) (heig : ∀ j, B (b j) = β j • b j)
    (hβ1 : ∀ j, -1 < β j) (hgβ : Summable fun j => km_g (β j))
    (x : E) (hx : ‖x‖ = 1) (t : ℝ) (ht : -1 < t) :
    km_g t + km_dg t * (⟪x, B x⟫_ℝ - t) ≤ ∑' j, ⟪x, b j⟫_ℝ ^ 2 * km_g (β j) := by
  have e1 : HasSum (fun j => ⟪x, b j⟫_ℝ ^ 2) 1 := by
    have h := b.hasSum_inner_mul_inner x x
    have hn : ⟪x, x⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hx]
      norm_num
    rw [hn] at h
    convert h using 1
    funext j
    rw [real_inner_comm x (b j)]
    ring
  have e2 := km_hasSum_row_B B b β heig x
  have hS : HasSum (fun j => ⟪x, b j⟫_ℝ ^ 2 * (km_g t + km_dg t * (β j - t)))
      (km_g t + km_dg t * (⟪x, B x⟫_ℝ - t)) := by
    have h := (e1.mul_left (km_g t)).add (((e2.sub (e1.mul_right t))).mul_left (km_dg t))
    convert h using 1
    · funext j
      ring
    · ring
  have hc_le : ∀ j, ⟪x, b j⟫_ℝ ^ 2 ≤ 1 := fun j => le_hasSum e1 j (fun k _ => sq_nonneg _)
  have hsumRHS : Summable (fun j => ⟪x, b j⟫_ℝ ^ 2 * km_g (β j)) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (sq_nonneg _) (km_g_nonneg (hβ1 j)))
      (fun j => mul_le_of_le_one_left (km_g_nonneg (hβ1 j)) (hc_le j)) hgβ
  calc km_g t + km_dg t * (⟪x, B x⟫_ℝ - t)
      = ∑' j, ⟪x, b j⟫_ℝ ^ 2 * (km_g t + km_dg t * (β j - t)) := hS.tsum_eq.symm
    _ ≤ ∑' j, ⟪x, b j⟫_ℝ ^ 2 * km_g (β j) :=
        Summable.tsum_le_tsum (fun j => km_convex_mul ht (hβ1 j) (sq_nonneg _))
          hS.summable hsumRHS

/-- Summability of the linear term `g'(α i) (⟪a i, B a i⟫ - α i)` for an orthonormal
family `a` with square-summable `α` and an eigenbasis `b` of `B` with square-summable `β`. -/
lemma km_lin_summable {κ : Type*} {ι : Type*} (B : E →L[ℝ] E) [CompleteSpace E]
    (a : HilbertBasis ι ℝ E) (α : ι → ℝ) (hα2 : Summable fun i => α i ^ 2)
    (b : HilbertBasis κ ℝ E) (β : κ → ℝ) (heig : ∀ j, B (b j) = β j • b j)
    (hβ2 : Summable fun j => β j ^ 2) :
    Summable (fun i => km_dg (α i) * (⟪a i, B (a i)⟫_ℝ - α i)) := by
  have hq := (km_exchange a b (fun j => β j ^ 2) (fun j => sq_nonneg _) hβ2).2.1
  have hbound : Summable (fun i => (3 / 2) * α i ^ 2 +
      (1 / 2) * ∑' j, ⟪a i, b j⟫_ℝ ^ 2 * β j ^ 2) :=
    (hα2.mul_left (3 / 2)).add (hq.mul_left (1 / 2))
  refine Summable.of_norm_bounded_eventually hbound ?_
  have hev : ∀ᶠ i in cofinite, α i ^ 2 < 1 / 4 :=
    hα2.tendsto_cofinite_zero.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hev] with i hi
  have hαabs : |α i| < 1 / 2 := by nlinarith [sq_abs (α i), abs_nonneg (α i)]
  have hα_gt : 1 / 2 < 1 + α i := by linarith [neg_abs_le (α i)]
  have hd : |km_dg (α i)| ≤ |α i| := by
    unfold km_dg
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_div,
      abs_of_pos (by linarith : (0 : ℝ) < 1 + α i)]
    have h2 : |α i| / (1 + α i) ≤ 2 * |α i| := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [abs_nonneg (α i)]
    linarith
  have hw : |⟪a i, B (a i)⟫_ℝ - α i| ≤ |⟪a i, B (a i)⟫_ℝ| + |α i| := abs_sub _ _
  have hsq := km_sq_le_row B b β heig (a i) (a.orthonormal.1 i)
  have hprod : |α i| * |⟪a i, B (a i)⟫_ℝ| ≤ (α i ^ 2 + ⟪a i, B (a i)⟫_ℝ ^ 2) / 2 := by
    nlinarith [sq_nonneg (|α i| - |⟪a i, B (a i)⟫_ℝ|), sq_abs (α i),
      sq_abs (⟪a i, B (a i)⟫_ℝ)]
  have hsa : |α i| * |α i| = α i ^ 2 := by rw [← sq, sq_abs]
  calc ‖km_dg (α i) * (⟪a i, B (a i)⟫_ℝ - α i)‖
      = |km_dg (α i)| * |⟪a i, B (a i)⟫_ℝ - α i| := by rw [Real.norm_eq_abs, abs_mul]
    _ ≤ |α i| * (|⟪a i, B (a i)⟫_ℝ| + |α i|) :=
        mul_le_mul hd hw (abs_nonneg _) (abs_nonneg _)
    _ ≤ (3 / 2) * α i ^ 2 + (1 / 2) * ∑' j, ⟪a i, b j⟫_ℝ ^ 2 * β j ^ 2 := by
        nlinarith [hprod, hsq, hsa]

/-- **Klein-type convexity inequality.** For bounded `A`, `B` with spectral resolutions
`resA`, `resB`, the linear term `∑ i g'(α i) (⟪a i, B a i⟫ - α i)` is summable and
`m A + ∑ i g'(α i) (⟪a i, B a i⟫ - α i) ≤ m B`. (TeX 189–192.) -/
theorem km_klein_mass [CompleteSpace E] (A B : E →L[ℝ] E)
    (resA : HasSpectralResolution A) (resB : HasSpectralResolution B) :
    Summable (fun i => km_dg (resA.lam i) * (⟪resA.b i, B (resA.b i)⟫_ℝ - resA.lam i)) ∧
    RieszChaos.m A + ∑' i, km_dg (resA.lam i) * (⟪resA.b i, B (resA.b i)⟫_ℝ - resA.lam i) ≤
      RieszChaos.m B := by
  have hβ1 : ∀ j, -1 < resB.lam j := fun j => by linarith [resB.one_add_pos j]
  have hα1 : ∀ i, -1 < resA.lam i := fun i => by linarith [resA.one_add_pos i]
  have hgB : Summable fun j => km_g (resB.lam j) := resB.summable_logTerm.mul_left (1 / 2)
  have hgA : Summable fun i => km_g (resA.lam i) := resA.summable_logTerm.mul_left (1 / 2)
  have hL := km_lin_summable B resA.b resA.lam resA.summable_sq resB.b resB.lam
    resB.eigen resB.summable_sq
  have hU := km_exchange resA.b resB.b (fun j => km_g (resB.lam j))
    (fun j => km_g_nonneg (hβ1 j)) hgB
  have hrow : ∀ i, km_g (resA.lam i) + km_dg (resA.lam i) *
      (⟪resA.b i, B (resA.b i)⟫_ℝ - resA.lam i) ≤
      ∑' j, ⟪resA.b i, resB.b j⟫_ℝ ^ 2 * km_g (resB.lam j) := fun i =>
    km_row B resB.b resB.lam resB.eigen hβ1 hgB (resA.b i) (resA.b.orthonormal.1 i)
      (resA.lam i) (hα1 i)
  have hmA : RieszChaos.m A = ∑' i, km_g (resA.lam i) := by
    rw [RieszChaos.m_eq_spectralLogMass resA, RieszChaos.spectralLogMass]
    unfold km_g
    rw [tsum_mul_left]
  have hmB : RieszChaos.m B = ∑' j, km_g (resB.lam j) := by
    rw [RieszChaos.m_eq_spectralLogMass resB, RieszChaos.spectralLogMass]
    unfold km_g
    rw [tsum_mul_left]
  refine ⟨hL, ?_⟩
  rw [hmA, hmB]
  calc ∑' i, km_g (resA.lam i) +
        ∑' i, km_dg (resA.lam i) * (⟪resA.b i, B (resA.b i)⟫_ℝ - resA.lam i)
      = ∑' i, (km_g (resA.lam i) + km_dg (resA.lam i) *
          (⟪resA.b i, B (resA.b i)⟫_ℝ - resA.lam i)) :=
        (Summable.tsum_add hgA hL).symm
    _ ≤ ∑' i, ∑' j, ⟪resA.b i, resB.b j⟫_ℝ ^ 2 * km_g (resB.lam j) :=
        Summable.tsum_le_tsum hrow (hgA.add hL) hU.2.1
    _ = ∑' j, km_g (resB.lam j) := hU.2.2

end RieszChaos.Proofs
