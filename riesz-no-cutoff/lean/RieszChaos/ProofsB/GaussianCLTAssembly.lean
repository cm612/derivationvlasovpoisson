module

public import RieszChaos.ProofsB.GaussianStability
public import RieszChaos.ProofsB.QuadraticReplacementTransfer

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Matrix Real Complex
open scoped InnerProductSpace RealInnerProductSpace NNReal Topology

namespace RieszChaos.PathLossMixture

noncomputable section

open RieszChaos.ProofsB

variable {l : ℕ}

lemma euclidQuad_eq_matQuad_sub_trace {l : ℕ} (B : Matrix (Fin l) (Fin l) ℝ)
    (y : EuclideanSpace ℝ (Fin l)) :
    euclidQuad B y = matQuad B y - B.trace := by
  rfl

lemma hGauss_std
    (l : ℕ → ℕ) (B : ∀ n : ℕ, Matrix (Fin (l n)) (Fin (l n)) ℝ)
    (hB : ∀ n : ℕ, (B n).IsHermitian)
    (d : ℕ → ℝ) (hd : ∀ᶠ n : ℕ in atTop, 0 < d n)
    (hsum : Tendsto (fun n : ℕ =>
      (∑ i : Fin (l n), ((hB n).eigenvalues i) ^ 2) / (d n) ^ 2) atTop (𝓝 (1 / 2)))
    (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ i : Fin (l n), |(hB n).eigenvalues i| ≤ ε * d n) (t : ℝ) :
    Tendsto (fun n : ℕ =>
      charFun ((Measure.pi (fun _ : Fin (n + 1) =>
        stdGaussian (EuclideanSpace ℝ (Fin (l n))))).map
        (fun X : Fin (n + 1) → EuclideanSpace ℝ (Fin (l n)) =>
          quadU (B n) ((B n).trace) (d n)
            (sumNorm_v3 n (empiricalScale n) X))) t)
      atTop (𝓝 (cexp (-((t : ℂ) ^ 2) * (1 / 2 : ℂ)))) := by
  classical
  have hst := stdGaussian_quadratic_charFun_gen l B hB d hd hsum hmax t
  have hmap : ∀ n : ℕ,
      (Measure.pi (fun _ : Fin (n + 1) =>
        stdGaussian (EuclideanSpace ℝ (Fin (l n))))).map
        (fun X : Fin (n + 1) → EuclideanSpace ℝ (Fin (l n)) =>
          quadU (B n) ((B n).trace) (d n)
            (sumNorm_v3 n (empiricalScale n) X)) =
      (stdGaussian (EuclideanSpace ℝ (Fin (l n)))).map
        (fun y : EuclideanSpace ℝ (Fin (l n)) => euclidQuad (B n) y / d n) := by
    intro n
    let gU : EuclideanSpace ℝ (Fin (l n)) → ℝ :=
      fun y => quadU (B n) ((B n).trace) (d n) y
    let sm : (Fin (n + 1) → EuclideanSpace ℝ (Fin (l n))) →
        EuclideanSpace ℝ (Fin (l n)) :=
      fun X => sumNorm_v3 n (empiricalScale n) X
    have hgU : Measurable gU := by
      have hc : Continuous gU := by
        unfold gU quadU matQuad
        fun_prop
      exact hc.measurable
    have hsm : Measurable sm := by
      have hc : Continuous sm := by
        unfold sm sumNorm_v3
        fun_prop
      exact hc.measurable
    change (Measure.pi (fun _ : Fin (n + 1) =>
        stdGaussian (EuclideanSpace ℝ (Fin (l n))))).map (gU ∘ sm) = _
    rw [← Measure.map_map hgU hsm]
    change Measure.map gU (Measure.map
      (fun X : Fin (n + 1) → EuclideanSpace ℝ (Fin (l n)) =>
        empiricalScale n • ∑ i, X i)
      (Measure.pi (fun _ : Fin (n + 1) =>
        stdGaussian (EuclideanSpace ℝ (Fin (l n)))))) = _
    rw [sumNorm_pi_stdGaussian n (empiricalScale n) (empiricalScale_nonneg n)
        (empiricalScale_sq n)]
    rw [show gU = (fun y : EuclideanSpace ℝ (Fin (l n)) => euclidQuad (B n) y / d n) from by
      funext y
      rw [euclidQuad_eq_matQuad_sub_trace]
      simp [gU, quadU, matQuad]]
  have hfun : (fun n : ℕ =>
      charFun ((Measure.pi (fun _ : Fin (n + 1) =>
        stdGaussian (EuclideanSpace ℝ (Fin (l n))))).map
        (fun X : Fin (n + 1) → EuclideanSpace ℝ (Fin (l n)) =>
          quadU (B n) ((B n).trace) (d n)
            (sumNorm_v3 n (empiricalScale n) X))) t) =
      fun n : ℕ =>
      charFun ((stdGaussian (EuclideanSpace ℝ (Fin (l n)))).map
        (fun y : EuclideanSpace ℝ (Fin (l n)) => euclidQuad (B n) y / d n)) t := by
    funext n
    rw [hmap n]
  rw [hfun]
  exact hst

lemma hGauss_eigen
    (l : ℕ → ℕ) (B : ∀ n : ℕ, Matrix (Fin (l n)) (Fin (l n)) ℝ)
    (hB : ∀ n : ℕ, (B n).IsHermitian)
    (hpos : ∀ n : ℕ, ∀ i : Fin (l n), 0 ≤ 1 + (hB n).eigenvalues i)
    (d : ℕ → ℝ) (hd : ∀ᶠ n : ℕ in atTop, 0 < d n)
    (hsum : Tendsto (fun n : ℕ =>
      (∑ i : Fin (l n),
        ((hB n).eigenvalues i * (1 + (hB n).eigenvalues i)) ^ 2) / (d n) ^ 2)
        atTop (𝓝 (1 / 2)))
    (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ i : Fin (l n),
        |(hB n).eigenvalues i * (1 + (hB n).eigenvalues i)| ≤ ε * d n) (t : ℝ) :
    Tendsto (fun n : ℕ =>
      charFun ((Measure.pi (fun _ : Fin (n + 1) =>
        eigenGaussianLaw (B n) (hB n))).map
        (fun X : Fin (n + 1) → EuclideanSpace ℝ (Fin (l n)) =>
          quadU (B n) ((B n).trace + ∑ i : Fin (l n), ((hB n).eigenvalues i) ^ 2)
            (d n) (sumNorm_v3 n (empiricalScale n) X))) t)
      atTop (𝓝 (cexp (-((t : ℂ) ^ 2) * (1 / 2 : ℂ)))) := by
  classical
  have hst := eigenGaussian_quadratic_charFun_gen l B hB hpos d hd hsum hmax t
  have hmap : ∀ n : ℕ,
      (Measure.pi (fun _ : Fin (n + 1) =>
        eigenGaussianLaw (B n) (hB n))).map
        (fun X : Fin (n + 1) → EuclideanSpace ℝ (Fin (l n)) =>
          quadU (B n) ((B n).trace + ∑ i : Fin (l n), ((hB n).eigenvalues i) ^ 2)
            (d n) (sumNorm_v3 n (empiricalScale n) X)) =
      (eigenGaussianLaw (B n) (hB n)).map
        (fun y : EuclideanSpace ℝ (Fin (l n)) =>
          (euclidQuad (B n) y - ∑ i : Fin (l n), ((hB n).eigenvalues i) ^ 2) / d n) := by
    intro n
    let gU : EuclideanSpace ℝ (Fin (l n)) → ℝ :=
      fun y => quadU (B n) ((B n).trace + ∑ i : Fin (l n), ((hB n).eigenvalues i) ^ 2) (d n) y
    let sm : (Fin (n + 1) → EuclideanSpace ℝ (Fin (l n))) →
        EuclideanSpace ℝ (Fin (l n)) :=
      fun X => sumNorm_v3 n (empiricalScale n) X
    have hgU : Measurable gU := by
      have hc : Continuous gU := by
        unfold gU quadU matQuad
        fun_prop
      exact hc.measurable
    have hsm : Measurable sm := by
      have hc : Continuous sm := by
        unfold sm sumNorm_v3
        fun_prop
      exact hc.measurable
    change (Measure.pi (fun _ : Fin (n + 1) =>
        eigenGaussianLaw (B n) (hB n))).map (gU ∘ sm) = _
    rw [← Measure.map_map hgU hsm]
    change Measure.map gU (Measure.map
      (fun X : Fin (n + 1) → EuclideanSpace ℝ (Fin (l n)) =>
        empiricalScale n • ∑ i, X i)
      (Measure.pi (fun _ : Fin (n + 1) =>
        eigenGaussianLaw (B n) (hB n)))) = _
    rw [sumNorm_pi_eigenGaussianLaw n (empiricalScale n) (empiricalScale_nonneg n)
        (empiricalScale_sq n) (B n) (hB n)]
    rw [show gU = (fun y : EuclideanSpace ℝ (Fin (l n)) =>
        (euclidQuad (B n) y - ∑ i : Fin (l n), ((hB n).eigenvalues i) ^ 2) / d n) from by
      funext y
      rw [euclidQuad_eq_matQuad_sub_trace]
      simp [gU, quadU, matQuad]
      ring]
  have hfun : (fun n : ℕ =>
      charFun ((Measure.pi (fun _ : Fin (n + 1) =>
        eigenGaussianLaw (B n) (hB n))).map
        (fun X : Fin (n + 1) → EuclideanSpace ℝ (Fin (l n)) =>
          quadU (B n) ((B n).trace + ∑ i : Fin (l n), ((hB n).eigenvalues i) ^ 2)
            (d n) (sumNorm_v3 n (empiricalScale n) X))) t) =
      fun n : ℕ =>
      charFun ((eigenGaussianLaw (B n) (hB n)).map
        (fun y : EuclideanSpace ℝ (Fin (l n)) =>
          (euclidQuad (B n) y - ∑ i : Fin (l n), ((hB n).eigenvalues i) ^ 2) / d n)) t := by
    funext n
    rw [hmap n]
  rw [hfun]
  exact hst

end
end RieszChaos.PathLossMixture
