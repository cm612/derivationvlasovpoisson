module

public import RieszChaos.ProofsB.VarSup.GaussianField

@[expose] public section

open MeasureTheory
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}

/-- The rotated terminal observations under the starting tilt have the
coordinate covariance of the shifted propagator mixed with the identity. -/
theorem varSup_gaussian_shift_law (P : VarSupExperiment hf) (h : P.Joint)
    (s t : processTimeInterval T) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    letI := P.W.mΩ
    letI := P.D.finiteMeasure
    ∀ (B : CountableCentredBasis (vlasovMeasure f 0))
      (A : centredL2 (vlasovMeasure f 0) →L[ℝ] centredL2 (vlasovMeasure f 0)),
      (∀ x : centredL2 (vlasovMeasure f 0),
        (A x : Lp ℝ 2 (vlasovMeasure f 0)) = (P.D.Ufam t s * (P.D.Ufam t s)†) x) →
      ∀ {ν : Measure (ℕ → ℝ)}, GaussianCoordinateLaw B.b (1 + p • (A - 1)) ν →
        ((P.tilt s).prod P.W.μ).map (fun z i => P.prodField t (varSupObserved p (B.b i)) z) = ν := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  let _ := P.D.finiteMeasure
  let _ := (varSup_cylinder_tilt P s).2.2.2
  intro B A hA ν hν
  let μ := vlasovMeasure f 0
  let E := Lp ℝ 2 μ
  let K := centredL2 μ
  let U := P.D.Ufam t s
  have hs := mem_profileTimeInterval_of_mem_processTimeInterval s.2
  have ht := mem_profileTimeInterval_of_mem_processTimeInterval t.2
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hcomp : U ∘L P.D.Ufam s 0 = P.D.Ufam t 0 :=
    P.D.propagator.composition t ht s hs 0 h0
  have hfix : FixesConstants U := by
    intro c
    have he := congrArg (fun L : E →L[ℝ] E => L (Lp.const 2 μ c)) hcomp
    simpa only [μ, ContinuousLinearMap.comp_apply, P.D.fixesConstants s hs c,
      P.D.fixesConstants t ht c] using he
  let y (i : ℕ) : K := ⟨(U†) (B.b i), by
    change integralCLM₂ μ ((U†) (B.b i)) = 0
    exact (adjoint_preservesAverage_of_fixesConstants hfix (B.b i)).trans (B.b i).property⟩
  let q (i : ℕ) : WithLp 2 (K × K) :=
    WithLp.toLp 2 (Real.sqrt p • y i, Real.sqrt (1 - p) • B.b i)
  have hadj : (P.D.Ufam t 0)† = (P.D.Ufam s 0)† ∘L U† := by
    rw [← hcomp, ContinuousLinearMap.adjoint_comp]
  have hfields : (fun z i => P.prodField t (varSupObserved p (B.b i)) z) =
      fun z i => P.prodField s (q i) z := by
    funext z i
    change P.W.W (((P.D.Ufam t 0)†) (Real.sqrt p • (B.b i : E))) z.1 +
        P.W.W (Real.sqrt (1 - p) • (B.b i : E)) z.2 =
      P.W.W (((P.D.Ufam s 0)†) (Real.sqrt p • ((U†) (B.b i : E)))) z.1 +
        P.W.W (Real.sqrt (1 - p) • (B.b i : E)) z.2
    rw [hadj, ContinuousLinearMap.comp_apply, map_smul (U†)]
  have hgram (i j : ℕ) : ⟪q i, q j⟫_ℝ = ⟪(1 + p • (A - 1)) (B.b i), B.b j⟫_ℝ := by
    have hinn : ⟪y i, y j⟫_ℝ = ⟪A (B.b i), B.b j⟫_ℝ := by
      change ⟪(U†) (B.b i : E), (U†) (B.b j : E)⟫_ℝ =
        ⟪(A (B.b i) : E), (B.b j : E)⟫_ℝ
      rw [ContinuousLinearMap.adjoint_inner_right, hA]
      rfl
    change ⟪q i, q j⟫_ℝ = ⟪B.b i + p • (A (B.b i) - B.b i), B.b j⟫_ℝ
    simp only [q, WithLp.prod_inner_apply, real_inner_smul_left, real_inner_smul_right,
      inner_add_left, inner_sub_left, hinn]
    calc
      _ = (Real.sqrt p)^2 * ⟪A (B.b i), B.b j⟫_ℝ +
          (Real.sqrt (1 - p))^2 * ⟪B.b i, B.b j⟫_ℝ := by ring
      _ = _ := by rw [Real.sq_sqrt hp.1, Real.sq_sqrt (sub_nonneg.mpr hp.2)]; ring
  have hlaw : ((P.tilt s).prod P.W.μ).map (fun z i => P.prodField s (q i) z) = ν :=
    varSup_gaussian_sequence (varSup_prod_field P h s) q B.b (1 + p • (A - 1)) hν hgram
  exact (congrArg (fun F => ((P.tilt s).prod P.W.μ).map F) hfields).trans hlaw

end RieszChaos.ProofsB
