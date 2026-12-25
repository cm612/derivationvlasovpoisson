module

public import RieszChaos.Infra.TraceLog
public import RieszChaos.Proofs.KleinMass
public import RieszChaos.ProofsB.LimitHS
public import RieszChaos.ProofsB.SchattenDuhamel

/-!
# Perturbation bound for the trace-log functional `m`

Abstract Hilbert-space estimates relating `m A` and `m B` to the
Hilbert–Schmidt norm of `B - A`, under a uniform spectral gap
`1 + λ ≥ c > 0` for both operators.

The proof uses the Klein-type convexity inequality `km_klein_mass` of
`RieszChaos/Proofs/KleinMass.lean` in both directions and the elementary
diagonal estimate `∑ i, ⟪e_i, C e_i⟫² ≤ ‖C‖_HS²` along any Hilbert basis.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos.I1

open RieszChaos
open RieszChaos.Proofs
open RieszChaos.ProofsB

universe u

section AbstractPerturb

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A bounded operator admitting a spectral resolution is Hilbert–Schmidt. -/
theorem traceLog_isHilbertSchmidt_of_resolution {A : E →L[ℝ] E}
    (res : HasSpectralResolution A) : IsHilbertSchmidt A := by
  classical
  obtain ⟨w, b₀, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  refine ⟨w, b₀, ?_⟩
  have hsum : Summable fun i => ‖A (res.b i)‖ ^ 2 := by
    have hfun : (fun i => ‖A (res.b i)‖ ^ 2) = fun i => (res.lam i) ^ 2 := by
      funext i
      rw [res.eigen i, norm_smul, res.b.orthonormal.1 i, mul_one, Real.norm_eq_abs, sq_abs]
    rw [hfun]
    exact res.summable_sq
  exact ps_summable_along_of_summable res.b b₀ A hsum

omit [CompleteSpace E] in
/-- The Hilbert–Schmidt norm computed on a spectral resolution is the square
root of the eigenvalue square sum. -/
theorem hsNorm_eq_sqrt_tsum_lam {A : E →L[ℝ] E}
    (res : HasSpectralResolution A) (hA : IsHilbertSchmidt A) :
    hsNorm A hA = Real.sqrt (∑' i, (res.lam i) ^ 2) := by
  have hsum : Summable fun i => ‖A (res.b i)‖ ^ 2 := by
    have hfun : (fun i => ‖A (res.b i)‖ ^ 2) = fun i => (res.lam i) ^ 2 := by
      funext i
      rw [res.eigen i, norm_smul, res.b.orthonormal.1 i, mul_one, Real.norm_eq_abs, sq_abs]
    rw [hfun]
    exact res.summable_sq
  rw [hsNorm_eq_sqrt_tsum_along res.b A hA hsum]
  congr 1
  apply tsum_congr
  intro i
  rw [res.eigen i, norm_smul, res.b.orthonormal.1 i, mul_one, Real.norm_eq_abs, sq_abs]

/-- Operator norm is bounded by the Hilbert–Schmidt norm. -/
theorem opNorm_le_hsNorm {A : E →L[ℝ] E} (hA : IsHilbertSchmidt A) :
    ‖A‖ ≤ hsNorm A hA := by
  classical
  -- Reindex along an arbitrary Hilbert basis and use Parseval twice.
  obtain ⟨w, b, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  have hsumA : Summable fun i : w => ‖A (b i)‖ ^ 2 :=
    ps_IsHilbertSchmidt_summable_along hA b
  have hAadj : IsHilbertSchmidt (A†) := ps_isHilbertSchmidt_adjoint A hA
  have hsumAdj : Summable fun i : w => ‖(A†) (b i)‖ ^ 2 :=
    ps_IsHilbertSchmidt_summable_along hAadj b
  -- the two squared sums agree (adjoint invariance)
  have hsq_eq : (∑' i : w, ‖(A†) (b i)‖ ^ 2) = ∑' i : w, ‖A (b i)‖ ^ 2 := by
    let f : w → w → ℝ := fun i j => ‖⟪b j, A (b i)⟫_ℝ‖ ^ 2
    have hf_slice : ∀ i, Summable (f i) := fun i => b.summable_norm_inner_sq (A (b i))
    have hf_outer : Summable fun i => ∑' j, f i j := by
      simpa only [f, b.tsum_norm_inner_sq] using hsumA
    have hf_prod : Summable (fun p : w × w => f p.1 p.2) :=
      (summable_prod_of_nonneg (f := fun p : w × w => f p.1 p.2)
        (fun _ => sq_nonneg _)).2 ⟨hf_slice, hf_outer⟩
    calc ∑' i : w, ‖(A†) (b i)‖ ^ 2
        = ∑' j : w, ∑' i : w, f i j := by
          apply tsum_congr
          intro j
          calc ‖(A†) (b j)‖ ^ 2 = ∑' i : w, ‖⟪b i, (A†) (b j)⟫_ℝ‖ ^ 2 :=
                (b.tsum_norm_inner_sq ((A†) (b j))).symm
            _ = ∑' i : w, f i j := by
                apply tsum_congr
                intro i
                simp only [f]
                rw [← ContinuousLinearMap.adjoint_inner_left A (b i) (b j), real_inner_comm]
      _ = ∑' i : w, ∑' j : w, f i j := Summable.tsum_comm hf_prod
      _ = ∑' i : w, ‖A (b i)‖ ^ 2 := by
          apply tsum_congr
          intro i
          exact b.tsum_norm_inner_sq (A (b i))
  have hbound : ∀ x : E, ‖A x‖ ≤ hsNorm A hA * ‖x‖ := by
    intro x
    have hparse : ‖A x‖ ^ 2 = ∑' i : w, ‖⟪(A†) (b i), x⟫_ℝ‖ ^ 2 := by
      rw [← b.tsum_norm_inner_sq (A x)]
      apply tsum_congr
      intro i
      rw [ContinuousLinearMap.adjoint_inner_left A x (b i)]
    have hterm : ∀ i : w, ‖⟪(A†) (b i), x⟫_ℝ‖ ^ 2 ≤ ‖(A†) (b i)‖ ^ 2 * ‖x‖ ^ 2 := by
      intro i
      calc ‖⟪(A†) (b i), x⟫_ℝ‖ ^ 2 = |⟪(A†) (b i), x⟫_ℝ| ^ 2 := by rw [Real.norm_eq_abs]
        _ ≤ (‖(A†) (b i)‖ * ‖x‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
        _ = ‖(A†) (b i)‖ ^ 2 * ‖x‖ ^ 2 := by ring
    have hsum_le : (∑' i : w, ‖⟪(A†) (b i), x⟫_ℝ‖ ^ 2)
        ≤ (∑' i : w, ‖(A†) (b i)‖ ^ 2) * ‖x‖ ^ 2 := by
      rw [← tsum_mul_right]
      exact Summable.tsum_le_tsum (fun i => hterm i) (Summable.of_nonneg_of_le
        (fun i => sq_nonneg _) (fun i => hterm i) (hsumAdj.mul_right _)) (hsumAdj.mul_right _)
    have hsq : ‖A x‖ ^ 2 ≤ hsNorm A hA ^ 2 * ‖x‖ ^ 2 := by
      calc ‖A x‖ ^ 2 = ∑' i : w, ‖⟪(A†) (b i), x⟫_ℝ‖ ^ 2 := hparse
        _ ≤ (∑' i : w, ‖(A†) (b i)‖ ^ 2) * ‖x‖ ^ 2 := hsum_le
        _ = (∑' i : w, ‖A (b i)‖ ^ 2) * ‖x‖ ^ 2 := by rw [hsq_eq]
        _ = hsNorm A hA ^ 2 * ‖x‖ ^ 2 := by
            rw [hsNorm_eq_sqrt_tsum_along b A hA hsumA, Real.sq_sqrt
              (tsum_nonneg fun i => sq_nonneg _)]
    have hnorm := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (hsNorm_nonneg A hA), Real.sqrt_sq (norm_nonneg x)] at hnorm
    simpa [mul_comm] using hnorm
  exact ContinuousLinearMap.opNorm_le_bound A (hsNorm_nonneg A hA) hbound

/-- Elementary bound on the derivative `g'(x) = x / (2(1+x))` under the gap
`c ≤ 1 + x`. -/
theorem abs_km_dg_le {c x : ℝ} (hc : 0 < c) (hx : c ≤ 1 + x) :
    |km_dg x| ≤ |x| / (2 * c) := by
  unfold km_dg
  have hpos : 0 < 1 + x := lt_of_lt_of_le hc hx
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_div, abs_of_pos hpos]
  have hdiv : |x| / (1 + x) ≤ |x| / c :=
    div_le_div_of_nonneg_left (abs_nonneg x) hc hx
  calc (1 / 2 : ℝ) * (|x| / (1 + x)) = (|x| / (1 + x)) / 2 := by ring
    _ ≤ (|x| / c) / 2 := by gcongr
    _ = |x| / (2 * c) := by ring


/-- The Hilbert–Schmidt norm is invariant under negation. -/
theorem traceLog_hsNorm_neg_eq (C : E →L[ℝ] E) (hC : IsHilbertSchmidt C) :
    hsNorm (-C) (ps_isHilbertSchmidt_neg C hC) = hsNorm C hC := by
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  have h1 : Summable fun i : w => ‖(-C) (b i)‖ ^ 2 :=
    ps_IsHilbertSchmidt_summable_along (ps_isHilbertSchmidt_neg C hC) b
  have h2 : Summable fun i : w => ‖C (b i)‖ ^ 2 :=
    ps_IsHilbertSchmidt_summable_along hC b
  rw [hsNorm_eq_sqrt_tsum_along b (-C) _ h1, hsNorm_eq_sqrt_tsum_along b C hC h2]
  congr 1
  apply tsum_congr
  intro i
  simp

/-- Diagonal squared sum bound for a Hilbert–Schmidt operator along an
arbitrary Hilbert basis. -/
theorem diag_sq_tsum_le_hsNormSq {C : E →L[ℝ] E} (hC : IsHilbertSchmidt C)
    {ι : Type*} (b : HilbertBasis ι ℝ E) :
    Summable (fun i => (⟪b i, C (b i)⟫_ℝ) ^ 2) ∧
      (∑' i, (⟪b i, C (b i)⟫_ℝ) ^ 2) ≤ hsNorm C hC ^ 2 := by
  have hsumB : Summable fun i => ‖C (b i)‖ ^ 2 :=
    ps_IsHilbertSchmidt_summable_along hC b
  have hterm : ∀ i, (⟪b i, C (b i)⟫_ℝ) ^ 2 ≤ ‖C (b i)‖ ^ 2 := by
    intro i
    have h : |⟪b i, C (b i)⟫_ℝ| ≤ ‖C (b i)‖ := by
      have hb : ‖b i‖ = 1 := b.orthonormal.1 i
      have h1 := abs_real_inner_le_norm (b i) (C (b i))
      simpa [hb] using h1
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hsum : Summable fun i => (⟪b i, C (b i)⟫_ℝ) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hterm hsumB
  refine ⟨hsum, ?_⟩
  calc (∑' i, (⟪b i, C (b i)⟫_ℝ) ^ 2)
      ≤ ∑' i, ‖C (b i)‖ ^ 2 :=
        Summable.tsum_le_tsum hterm hsum hsumB
    _ = hsNormSqAlong b C := rfl
    _ = hsNormSq C hC := hsNormSqAlong_eq_of_basis b (hsBasis C hC) C hsumB
          (hsBasis_summable C hC)
    _ = hsNorm C hC ^ 2 := (hsNorm_sq C hC).symm

/-- Cauchy–Schwarz for absolutely summable products of `ℓ²` sequences. -/
theorem abs_tsum_mul_le {ι : Type*} {a b : ι → ℝ}
    (ha : Summable fun i => a i ^ 2) (hb : Summable fun i => b i ^ 2) :
    |∑' i, a i * b i| ≤ Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, b i ^ 2) := by
  have hab_abs : Summable fun i => |a i * b i| := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => ?_)
      ((ha.add hb).mul_left (1 / 2))
    have h1 : |a i * b i| = |a i| * |b i| := abs_mul _ _
    have h2 : |a i| * |b i| ≤ (a i ^ 2 + b i ^ 2) / 2 := by
      nlinarith [sq_nonneg (|a i| - |b i|), sq_abs (a i), sq_abs (b i)]
    rw [h1]
    calc |a i| * |b i| ≤ (a i ^ 2 + b i ^ 2) / 2 := h2
      _ = (1 / 2) * (a i ^ 2 + b i ^ 2) := by ring
  have hbound : ∀ s : Finset ι, ∑ i ∈ s, |a i * b i| ≤
      Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, b i ^ 2) := by
    intro s
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => |a i|) (fun i => |b i|)
    have h1 : ∑ i ∈ s, |a i * b i| = ∑ i ∈ s, |a i| * |b i| := by
      simp [abs_mul]
    rw [h1]
    refine hcs.trans ?_
    have ha_le : Real.sqrt (∑ i ∈ s, |a i| ^ 2) ≤ Real.sqrt (∑' i, a i ^ 2) := by
      apply Real.sqrt_le_sqrt
      simpa [sq_abs] using ha.sum_le_tsum s (fun i _ => sq_nonneg (a i))
    have hb_le : Real.sqrt (∑ i ∈ s, |b i| ^ 2) ≤ Real.sqrt (∑' i, b i ^ 2) := by
      apply Real.sqrt_le_sqrt
      simpa [sq_abs] using hb.sum_le_tsum s (fun i _ => sq_nonneg (b i))
    exact mul_le_mul ha_le hb_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hle : ∑' i, |a i * b i| ≤
      Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, b i ^ 2) := by
    have htend : Tendsto (fun s : Finset ι => ∑ i ∈ s, |a i * b i|) atTop
        (𝓝 (∑' i, |a i * b i|)) := hab_abs.hasSum
    have hmem : ∀ᶠ s : Finset ι in atTop, ∑ i ∈ s, |a i * b i| ∈
        Set.Icc (0 : ℝ) (Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, b i ^ 2)) :=
      Eventually.of_forall fun s =>
        ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _,
          hbound s⟩
    have hclosed := isClosed_Icc.mem_of_tendsto htend hmem
    exact hclosed.2
  have hnorm_sum : Summable fun i => ‖a i * b i‖ := by
    simpa [Real.norm_eq_abs] using hab_abs
  calc |∑' i, a i * b i| = ‖∑' i, a i * b i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' i, ‖a i * b i‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ = ∑' i, |a i * b i| := by simp [Real.norm_eq_abs]
    _ ≤ _ := hle


/-- Weighted `ℓ²` bound for the tangent derivative `km_dg` under the gap
`c ≤ 1 + λ`. -/
theorem sqrt_tsum_km_dg_sq_le {ι : Type*} {lam : ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hgap : ∀ i, c ≤ 1 + lam i) (hsum : Summable fun i => lam i ^ 2) :
    Summable (fun i => (km_dg (lam i)) ^ 2) ∧
      Real.sqrt (∑' i, (km_dg (lam i)) ^ 2) ≤
        (1 / (2 * c)) * Real.sqrt (∑' i, lam i ^ 2) := by
  have hterm : ∀ i, (km_dg (lam i)) ^ 2 ≤ (1 / (4 * c ^ 2)) * lam i ^ 2 := by
    intro i
    have h := abs_km_dg_le hc (hgap i)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
    have h1 : (|lam i| / (2 * c)) ^ 2 = (1 / (4 * c ^ 2)) * lam i ^ 2 := by
      rw [div_pow, sq_abs]
      field_simp
      ring
    calc (km_dg (lam i)) ^ 2 = |km_dg (lam i)| ^ 2 := (sq_abs _).symm
      _ ≤ (|lam i| / (2 * c)) ^ 2 := hsq
      _ = (1 / (4 * c ^ 2)) * lam i ^ 2 := h1
  have hsum_dg : Summable fun i => (km_dg (lam i)) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hterm (hsum.mul_left _)
  refine ⟨hsum_dg, ?_⟩
  have hle : (∑' i, (km_dg (lam i)) ^ 2) ≤ (1 / (4 * c ^ 2)) * (∑' i, lam i ^ 2) := by
    calc (∑' i, (km_dg (lam i)) ^ 2)
        ≤ ∑' i, (1 / (4 * c ^ 2)) * lam i ^ 2 :=
          Summable.tsum_le_tsum hterm hsum_dg (hsum.mul_left _)
      _ = (1 / (4 * c ^ 2)) * (∑' i, lam i ^ 2) := tsum_mul_left
  calc Real.sqrt (∑' i, (km_dg (lam i)) ^ 2)
      ≤ Real.sqrt ((1 / (4 * c ^ 2)) * (∑' i, lam i ^ 2)) := Real.sqrt_le_sqrt hle
    _ = Real.sqrt (1 / (4 * c ^ 2)) * Real.sqrt (∑' i, lam i ^ 2) :=
        Real.sqrt_mul (by positivity) _
    _ = (1 / (2 * c)) * Real.sqrt (∑' i, lam i ^ 2) := by
        congr 1
        rw [Real.sqrt_div (by positivity), Real.sqrt_one]
        have h4 : Real.sqrt (4 * c ^ 2) = 2 * c := by
          rw [show (4 : ℝ) * c ^ 2 = (2 * c) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
        rw [h4]

/-- **Trace-log perturbation bound.** For two bounded operators `A`, `B` with
spectral resolutions, a uniform spectral gap `c ≤ 1 + λ`, and `B - A`
Hilbert–Schmidt, `m` is locally Lipschitz in the Hilbert–Schmidt norm:
`|m A - m B| ≤ (2c)⁻¹ (‖A‖_HS + ‖B‖_HS) ‖B - A‖_HS`. -/
theorem abs_m_sub_le_hsNorm {A B : E →L[ℝ] E}
    (resA : HasSpectralResolution A) (resB : HasSpectralResolution B)
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B)
    (hAB : IsHilbertSchmidt (B - A))
    {c : ℝ} (hc : 0 < c)
    (hgapA : ∀ i, c ≤ 1 + resA.lam i) (hgapB : ∀ j, c ≤ 1 + resB.lam j) :
    |RieszChaos.m A - RieszChaos.m B| ≤
      (1 / (2 * c)) * (hsNorm A hA + hsNorm B hB) * hsNorm (B - A) hAB := by
  classical
  -- Klein tangent inequalities in both directions.
  have hKA := km_klein_mass A B resA resB
  have hKB := km_klein_mass B A resB resA
  set LA : ℝ := ∑' i, km_dg (resA.lam i) * (⟪resA.b i, B (resA.b i)⟫_ℝ - resA.lam i)
  set LB : ℝ := ∑' j, km_dg (resB.lam j) * (⟪resB.b j, A (resB.b j)⟫_ℝ - resB.lam j)
  -- rewrite the tangent terms with `B - A` and `A - B`
  have hLA_eq : LA = ∑' i, km_dg (resA.lam i) *
      ⟪resA.b i, (B - A) (resA.b i)⟫_ℝ := by
    apply tsum_congr
    intro i
    congr 1
    have hAeig : A (resA.b i) = resA.lam i • resA.b i := resA.eigen i
    have hin : ⟪resA.b i, A (resA.b i)⟫_ℝ = resA.lam i := by
      rw [hAeig, inner_smul_right, real_inner_self_eq_norm_sq, resA.b.orthonormal.1 i]
      norm_num
    have hsub : ⟪resA.b i, (B - A) (resA.b i)⟫_ℝ =
        ⟪resA.b i, B (resA.b i)⟫_ℝ - ⟪resA.b i, A (resA.b i)⟫_ℝ := by
      simp [inner_sub_right]
    rw [hsub, hin]
  have hLB_eq : LB = ∑' j, km_dg (resB.lam j) *
      ⟪resB.b j, (A - B) (resB.b j)⟫_ℝ := by
    apply tsum_congr
    intro j
    congr 1
    have hBeig : B (resB.b j) = resB.lam j • resB.b j := resB.eigen j
    have hin : ⟪resB.b j, B (resB.b j)⟫_ℝ = resB.lam j := by
      rw [hBeig, inner_smul_right, real_inner_self_eq_norm_sq, resB.b.orthonormal.1 j]
      norm_num
    have hsub : ⟪resB.b j, (A - B) (resB.b j)⟫_ℝ =
        ⟪resB.b j, A (resB.b j)⟫_ℝ - ⟪resB.b j, B (resB.b j)⟫_ℝ := by
      simp [inner_sub_right]
    rw [hsub, hin]
  -- summability of the tangent weights
  have hsumA_dg : Summable fun i => (km_dg (resA.lam i)) ^ 2 :=
    (sqrt_tsum_km_dg_sq_le hc hgapA resA.summable_sq).1
  have hsumB_dg : Summable fun j => (km_dg (resB.lam j)) ^ 2 :=
    (sqrt_tsum_km_dg_sq_le hc hgapB resB.summable_sq).1
  -- diagonal sums for `B - A` along the basis of `A` and for `A - B` along `B`
  have hdiagA := diag_sq_tsum_le_hsNormSq hAB resA.b
  have hAB' : IsHilbertSchmidt (A - B) := ps_isHilbertSchmidt_sub A B hA hB
  have hdiagB := diag_sq_tsum_le_hsNormSq hAB' resB.b
  -- bound `|LA|`
  have hLA_bound : |LA| ≤ (1 / (2 * c)) * hsNorm A hA * hsNorm (B - A) hAB := by
    rw [hLA_eq]
    have hcs := abs_tsum_mul_le (a := fun i => km_dg (resA.lam i))
      (b := fun i => ⟪resA.b i, (B - A) (resA.b i)⟫_ℝ) hsumA_dg hdiagA.1
    refine hcs.trans ?_
    have h1 : Real.sqrt (∑' i, (km_dg (resA.lam i)) ^ 2) ≤
        (1 / (2 * c)) * hsNorm A hA := by
      have hbase := (sqrt_tsum_km_dg_sq_le hc hgapA resA.summable_sq).2
      rw [hsNorm_eq_sqrt_tsum_lam resA hA]
      exact hbase
    have h2 : Real.sqrt (∑' i, (⟪resA.b i, (B - A) (resA.b i)⟫_ℝ) ^ 2) ≤
        hsNorm (B - A) hAB := by
      have := Real.sqrt_le_sqrt hdiagA.2
      rwa [Real.sqrt_sq (hsNorm_nonneg (B - A) hAB)] at this
    calc Real.sqrt (∑' i, (km_dg (resA.lam i)) ^ 2) *
          Real.sqrt (∑' i, (⟪resA.b i, (B - A) (resA.b i)⟫_ℝ) ^ 2)
        ≤ ((1 / (2 * c)) * hsNorm A hA) * hsNorm (B - A) hAB :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (hsNorm_nonneg A hA))
      _ = (1 / (2 * c)) * hsNorm A hA * hsNorm (B - A) hAB := by ring
  -- bound `|LB|` (same argument, with `A - B` and the basis of `B`)
  have hLB_bound : |LB| ≤ (1 / (2 * c)) * hsNorm B hB * hsNorm (B - A) hAB := by
    rw [hLB_eq]
    have hcs := abs_tsum_mul_le (a := fun j => km_dg (resB.lam j))
      (b := fun j => ⟪resB.b j, (A - B) (resB.b j)⟫_ℝ) hsumB_dg hdiagB.1
    have hnorm_eq : hsNorm (A - B) hAB' = hsNorm (B - A) hAB := by
      have hneg_eq : A - B = -(B - A) := by abel
      calc hsNorm (A - B) hAB'
          = hsNorm (-(B - A)) (ps_isHilbertSchmidt_neg (B - A) hAB) :=
            sd_hsNorm_congr_op hneg_eq hAB' (ps_isHilbertSchmidt_neg (B - A) hAB)
        _ = hsNorm (B - A) hAB := traceLog_hsNorm_neg_eq (B - A) hAB
    refine hcs.trans ?_
    have h1 : Real.sqrt (∑' j, (km_dg (resB.lam j)) ^ 2) ≤
        (1 / (2 * c)) * hsNorm B hB := by
      have hbase := (sqrt_tsum_km_dg_sq_le hc hgapB resB.summable_sq).2
      rw [hsNorm_eq_sqrt_tsum_lam resB hB]
      exact hbase
    have h2 : Real.sqrt (∑' j, (⟪resB.b j, (A - B) (resB.b j)⟫_ℝ) ^ 2) ≤
        hsNorm (B - A) hAB := by
      have hle := Real.sqrt_le_sqrt hdiagB.2
      rw [Real.sqrt_sq (hsNorm_nonneg (A - B) hAB'), hnorm_eq] at hle
      exact hle
    calc Real.sqrt (∑' j, (km_dg (resB.lam j)) ^ 2) *
          Real.sqrt (∑' j, (⟪resB.b j, (A - B) (resB.b j)⟫_ℝ) ^ 2)
        ≤ ((1 / (2 * c)) * hsNorm B hB) * hsNorm (B - A) hAB :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (hsNorm_nonneg B hB))
      _ = (1 / (2 * c)) * hsNorm B hB * hsNorm (B - A) hAB := by ring
  -- combine: `m A + LA ≤ m B` and `m B + LB ≤ m A`
  have hle1 : RieszChaos.m A + LA ≤ RieszChaos.m B := hKA.2
  have hle2 : RieszChaos.m B + LB ≤ RieszChaos.m A := hKB.2
  have hd_low : LB ≤ RieszChaos.m A - RieszChaos.m B := by linarith
  have hd_high : RieszChaos.m A - RieszChaos.m B ≤ -LA := by linarith
  have hboundA : 0 ≤ (1 / (2 * c)) * hsNorm A hA * hsNorm (B - A) hAB :=
    mul_nonneg (mul_nonneg (by positivity) (hsNorm_nonneg A hA)) (hsNorm_nonneg (B - A) hAB)
  have hboundB : 0 ≤ (1 / (2 * c)) * hsNorm B hB * hsNorm (B - A) hAB :=
    mul_nonneg (mul_nonneg (by positivity) (hsNorm_nonneg B hB)) (hsNorm_nonneg (B - A) hAB)
  have hmax : |RieszChaos.m A - RieszChaos.m B| ≤
      max ((1 / (2 * c)) * hsNorm A hA * hsNorm (B - A) hAB)
          ((1 / (2 * c)) * hsNorm B hB * hsNorm (B - A) hAB) := by
    rw [abs_le]
    constructor
    · have h1 : |LB| ≤
          max ((1 / (2 * c)) * hsNorm A hA * hsNorm (B - A) hAB)
              ((1 / (2 * c)) * hsNorm B hB * hsNorm (B - A) hAB) :=
        hLB_bound.trans (le_max_right ((1 / (2 * c)) * hsNorm A hA * hsNorm (B - A) hAB)
          ((1 / (2 * c)) * hsNorm B hB * hsNorm (B - A) hAB))
      have h2 : -(max ((1 / (2 * c)) * hsNorm A hA * hsNorm (B - A) hAB)
              ((1 / (2 * c)) * hsNorm B hB * hsNorm (B - A) hAB)) ≤ -|LB| := by linarith
      have h3 : -|LB| ≤ LB := neg_abs_le LB
      linarith
    · have h1 : |LA| ≤
          max ((1 / (2 * c)) * hsNorm A hA * hsNorm (B - A) hAB)
              ((1 / (2 * c)) * hsNorm B hB * hsNorm (B - A) hAB) :=
        hLA_bound.trans (le_max_left ((1 / (2 * c)) * hsNorm A hA * hsNorm (B - A) hAB)
          ((1 / (2 * c)) * hsNorm B hB * hsNorm (B - A) hAB))
      have h2 : -LA ≤ |LA| := neg_le_abs LA
      linarith
  refine hmax.trans ?_
  have hsummax : max ((1 / (2 * c)) * hsNorm A hA * hsNorm (B - A) hAB)
      ((1 / (2 * c)) * hsNorm B hB * hsNorm (B - A) hAB) ≤
      (1 / (2 * c)) * (hsNorm A hA + hsNorm B hB) * hsNorm (B - A) hAB := by
    apply max_le
    · have hle : hsNorm A hA ≤ hsNorm A hA + hsNorm B hB := by
        linarith [hsNorm_nonneg B hB]
      calc (1 / (2 * c)) * hsNorm A hA * hsNorm (B - A) hAB
          = (1 / (2 * c)) * (hsNorm A hA * hsNorm (B - A) hAB) := by ring
        _ ≤ (1 / (2 * c)) * ((hsNorm A hA + hsNorm B hB) * hsNorm (B - A) hAB) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hle (hsNorm_nonneg (B - A) hAB))
              (by positivity)
        _ = (1 / (2 * c)) * (hsNorm A hA + hsNorm B hB) * hsNorm (B - A) hAB := by ring
    · have hle : hsNorm B hB ≤ hsNorm A hA + hsNorm B hB := by
        linarith [hsNorm_nonneg A hA]
      calc (1 / (2 * c)) * hsNorm B hB * hsNorm (B - A) hAB
          = (1 / (2 * c)) * (hsNorm B hB * hsNorm (B - A) hAB) := by ring
        _ ≤ (1 / (2 * c)) * ((hsNorm A hA + hsNorm B hB) * hsNorm (B - A) hAB) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hle (hsNorm_nonneg (B - A) hAB))
              (by positivity)
        _ = (1 / (2 * c)) * (hsNorm A hA + hsNorm B hB) * hsNorm (B - A) hAB := by ring
  exact hsummax

end AbstractPerturb

end RieszChaos.I1
