module

public import VPFPChaos.Hierarchy.EnergyStatic
public import VPFPChaos.Tracking.H1Sharp.PerDir

/-!
# H1Sharp: static energy inequality with the sharp weight error

The static energy inequality `energy_static`, with the bracket `σ Δ_v w / w + (p/2)|∇ log w|²` replaced by
`σ (|∇ log w|²/p - ((p-2)/p) Δ_v log w) + |∇ log w|²/(2p)`.
-/

@[expose] public section

open CoulombCutoff MeasureTheory Set Function
open scoped NNReal ENNReal
open VPFPChaos.Hierarchy

namespace VPFPChaos.Tracking.H1Sharp

variable {k : ℕ}

/-- Static energy inequality, sharp weight error. -/
theorem trkH1s_energy_static (σ : ℝ) (hσ : 0 < σ) (p : ℕ) (hp : 3 ≤ p) {Lb : ℝ≥0}
    (b : (Fin k → Phase) → Fin k → Pos) (hb : LipschitzWith Lb b)
    (hbx : ∀ z z' : Fin k → Phase, (∀ i, (z i).1 = (z' i).1) → b z = b z')
    (G : (Fin k → Phase) → ℝ) (hG : ContDiff ℝ 2 G) (hGs : HasCompactSupport G)
    (hG0 : ∀ z, 0 ≤ G z)
    (𝒥 : Fin k → (Fin k → Phase) → Pos) (h𝒥 : ∀ i, ContDiff ℝ 1 (𝒥 i))
    (w : (Fin k → Phase) → ℝ) (hw : ContDiff ℝ 2 w) (hw0 : ∀ z, 0 < w z) :
    (∫ z, (p : ℝ) * G z ^ (p - 1) * w z *
        (σ * (∑ i, Laplacian.laplacian (fun v => G (update z i ((z i).1, v))) (z i).2)
          - (∑ i, (inner ℝ (z i).2 (gradient (fun x => G (update z i (x, (z i).2))) (z i).1)
              + inner ℝ (b z i) (gradient (fun v => G (update z i ((z i).1, v))) (z i).2)))
          - (∑ i, ∑ j : Fin 3, fderiv ℝ (fun y => inner ℝ (𝒥 i y) (EuclideanSpace.basisFun (Fin 3) ℝ j))
              z (Pi.single i (0, EuclideanSpace.basisFun (Fin 3) ℝ j)))))
      ≤ (∫ z, G z ^ p * w z *
          ((∑ i, (inner ℝ (z i).2 (gradient (fun x => w (update z i (x, (z i).2))) (z i).1)
              + inner ℝ (b z i) (gradient (fun v => w (update z i ((z i).1, v))) (z i).2))) / w z
            + σ * (∑ i, (‖gradient (fun v => Real.log (w (update z i ((z i).1, v)))) (z i).2‖ ^ 2 / (p : ℝ)
              - ((p : ℝ) - 2) / (p : ℝ) * Laplacian.laplacian (fun v => Real.log (w (update z i ((z i).1, v)))) (z i).2))
            + (1 / (2 * (p : ℝ))) * ∑ i, ‖gradient (fun v => Real.log (w (update z i ((z i).1, v)))) (z i).2‖ ^ 2))
        + ((p : ℝ) * ((p : ℝ) - 1) / (2 * σ) + p / 2) * ∑ i, ∫ z, G z ^ (p - 2) * ‖𝒥 i z‖ ^ 2 * w z := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
  have hm : 0 < m := by omega
  have hC1 : ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  have hC2 : ((m + 2 : ℕ) : ℝ) - 2 = (m : ℝ) := by push_cast; ring
  simp only [show m + 2 - 1 = m + 1 from by omega, show m + 2 - 2 = m from by omega, hC1, hC2]
  have hGd : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hwd : Differentiable ℝ w := hw.differentiable (by norm_num)
  have hGc : Continuous G := hG.continuous
  have hwc : Continuous w := hw.continuous
  have hΦs : HasCompactSupport (fun z => ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z) := by
    have h1 : HasCompactSupport (fun z => ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1)) :=
      (hasCompactSupport_pow hGs (m + 1) (by omega)).mul_left (f := fun _ => ((m + 2 : ℕ) : ℝ))
    exact h1.mul_right (f' := w)
  have hΦc : Continuous (fun z => ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z) :=
    (continuous_const.mul (hGc.pow _)).mul hwc
  have hJ : ∀ i j, ContDiff ℝ 1 (fun y => inner ℝ (𝒥 i y) (EuclideanSpace.basisFun (Fin 3) ℝ j)) :=
    fun i j => ContDiff.inner ℝ (h𝒥 i) contDiff_const
  have hTc : Continuous (fun z : Fin k → Phase => (fun i => ((z i).2, b z i))) :=
    continuous_pi fun i => Continuous.prodMk (continuous_snd.comp (continuous_apply i))
      ((continuous_apply i).comp hb.continuous)
  have hfwT : Continuous (fun z => fderiv ℝ w z (fun i => ((z i).2, b z i))) :=
    (hw.continuous_fderiv (by norm_num)).clm_apply hTc
  have hfGT : Continuous (fun z => fderiv ℝ G z (fun i => ((z i).2, b z i))) :=
    (hG.continuous_fderiv (by norm_num)).clm_apply hTc
  have hD2c : ∀ i j, Continuous (fun z => fderiv ℝ (fun y => fderiv ℝ G y
      (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) z (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) :=
    fun i j => ((contDiff_fderiv_apply_const hG _).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDJc : ∀ i j, Continuous (fun z => fderiv ℝ (fun y => inner ℝ (𝒥 i y)
      (EuclideanSpace.basisFun (Fin 3) ℝ j)) z (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) :=
    fun i j => ((hJ i j).continuous_fderiv (by norm_num)).clm_apply continuous_const
  -- the integrable pieces on the left
  have hI_q : ∀ i j, Integrable (fun z => ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z *
      (σ * fderiv ℝ (fun y => fderiv ℝ G y (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) z
          (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))
        - fderiv ℝ (fun y => inner ℝ (𝒥 i y) (EuclideanSpace.basisFun (Fin 3) ℝ j)) z
          (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)))) :=
    fun i j => integrable_mul_cs_cont hΦs hΦc ((continuous_const.mul (hD2c i j)).sub (hDJc i j))
  have hI_fG : Integrable (fun z => ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z *
      fderiv ℝ G z (fun i => ((z i).2, b z i))) :=
    integrable_mul_cs_cont hΦs hΦc hfGT
  -- pointwise left-hand side
  have hL : ∀ z, ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z *
      (σ * (∑ i, Laplacian.laplacian (fun v => G (update z i ((z i).1, v))) (z i).2)
        - (∑ i, (inner ℝ (z i).2 (gradient (fun x => G (update z i (x, (z i).2))) (z i).1)
            + inner ℝ (b z i) (gradient (fun v => G (update z i ((z i).1, v))) (z i).2)))
        - (∑ i, ∑ j : Fin 3, fderiv ℝ (fun y => inner ℝ (𝒥 i y) (EuclideanSpace.basisFun (Fin 3) ℝ j))
            z (Pi.single i (0, EuclideanSpace.basisFun (Fin 3) ℝ j))))
      = (∑ i, ∑ j : Fin 3, ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z *
            (σ * fderiv ℝ (fun y => fderiv ℝ G y (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) z
                (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))
              - fderiv ℝ (fun y => inner ℝ (𝒥 i y) (EuclideanSpace.basisFun (Fin 3) ℝ j)) z
                (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))))
        - ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z * fderiv ℝ G z (fun i => ((z i).2, b z i)) := by
    intro z
    simp only [laplacian_slice_eq G hG, ← linV_apply]
    rw [sum_grad_eq_fderiv_field G hGd b z]
    simp only [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    ring
  -- integrability of the right-hand side pieces
  have hwd : Differentiable ℝ w := hw.differentiable (by norm_num)
  have hGc : Continuous G := hG.continuous
  have hwc : Continuous w := hw.continuous
  have hlogC : ContDiff ℝ 2 (fun y => Real.log (w y)) := hw.log (fun y => (hw0 y).ne')
  have I_A : Integrable (fun z => G z ^ (m + 2) * fderiv ℝ w z (fun i => ((z i).2, b z i))) :=
    integrable_mul_cs_cont (Φ := fun z => G z ^ (m + 2)) (hasCompactSupport_pow hGs (m + 2) (by omega))
      (hGc.pow _) hfwT
  have hTg : ∀ i j, Integrable (fun z => G z ^ (m + 2) * w z * (σ * ((((w z)⁻¹ * fderiv ℝ w z
        (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) ^ 2) / ((m + 2 : ℕ) : ℝ)
          - (m : ℝ) / ((m + 2 : ℕ) : ℝ)
            * fderiv ℝ (fun y => fderiv ℝ (fun y' => Real.log (w y')) y
                (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) z (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)))
        + ((w z)⁻¹ * fderiv ℝ w z (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) ^ 2
          / (2 * ((m + 2 : ℕ) : ℝ)))) :=
    fun i j => trkH1s_tgt_int hG hGs hw hw0 _
  have hlap : ∀ z i, Laplacian.laplacian (fun v => Real.log (w (update z i ((z i).1, v)))) (z i).2
      = ∑ j : Fin 3, fderiv ℝ (fun y => fderiv ℝ (fun y' => Real.log (w y')) y
          (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) z (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)) :=
    fun z i => laplacian_slice_eq (fun y => Real.log (w y)) hlogC z i
  have hnorm : ∀ z i, ‖gradient (fun v => Real.log (w (update z i ((z i).1, v)))) (z i).2‖ ^ 2
      = ∑ j : Fin 3, ((w z)⁻¹ * fderiv ℝ w z (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) ^ 2 :=
    fun z i => norm_sq_grad_log_slice hw hw0 z i
  -- pointwise identity for the right-hand side
  have hR : ∀ z, G z ^ (m + 2) * w z * ((∑ i, (inner ℝ (z i).2 (gradient (fun x => w (update z i (x, (z i).2))) (z i).1)
              + inner ℝ (b z i) (gradient (fun v => w (update z i ((z i).1, v))) (z i).2))) / w z
            + σ * (∑ i, (‖gradient (fun v => Real.log (w (update z i ((z i).1, v)))) (z i).2‖ ^ 2 / (((m + 2 : ℕ) : ℝ))
              - (m : ℝ) / ((m + 2 : ℕ) : ℝ) * Laplacian.laplacian (fun v => Real.log (w (update z i ((z i).1, v)))) (z i).2))
            + (1 / (2 * ((m + 2 : ℕ) : ℝ))) * ∑ i, ‖gradient (fun v => Real.log (w (update z i ((z i).1, v)))) (z i).2‖ ^ 2)
      = G z ^ (m + 2) * fderiv ℝ w z (fun i => ((z i).2, b z i))
        + ∑ i, ∑ j : Fin 3, G z ^ (m + 2) * w z * (σ * ((((w z)⁻¹ * fderiv ℝ w z
            (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) ^ 2) / ((m + 2 : ℕ) : ℝ)
          - (m : ℝ) / ((m + 2 : ℕ) : ℝ) * fderiv ℝ (fun y => fderiv ℝ (fun y' => Real.log (w y')) y
              (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) z (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)))
          + ((w z)⁻¹ * fderiv ℝ w z (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) ^ 2
            / (2 * ((m + 2 : ℕ) : ℝ))) := by
    intro z
    have hwz : w z ≠ 0 := (hw0 z).ne'
    rw [sum_grad_eq_fderiv_field w hwd b z]
    simp only [hlap, hnorm]
    simp only [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub,
      Finset.sum_div]
    have hX : ∀ X : ℝ, G z ^ (m + 2) * w z * (X / w z) = G z ^ (m + 2) * X :=
      fun X => by field_simp
    rw [hX]
    simp only [one_div_mul_eq_div]
    ring
  have hGJ : ∀ i j, Integrable (fun z => G z ^ m * w z * (inner ℝ (𝒥 i z) (EuclideanSpace.basisFun (Fin 3) ℝ j)) ^ 2) :=
    fun i j => integrable_GJ hG hGs hw (hJ i j) m hm
  have hCi : ∀ i, ∫ z, G z ^ m * ‖𝒥 i z‖ ^ 2 * w z
      = ∑ j, ∫ z, G z ^ m * w z * (inner ℝ (𝒥 i z) (EuclideanSpace.basisFun (Fin 3) ℝ j)) ^ 2 := by
    intro i
    rw [← integral_finsetSum _ (fun j _ => hGJ i j)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show G z ^ m * ‖𝒥 i z‖ ^ 2 * w z = ∑ j, G z ^ m * w z * (inner ℝ (𝒥 i z) (EuclideanSpace.basisFun (Fin 3) ℝ j)) ^ 2
    rw [norm_sq_eq_sum_basis' (𝒥 i z), Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  -- the (i,j)-bounds
  have hper : ∀ i j, ∫ z, ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z *
      (σ * fderiv ℝ (fun y => fderiv ℝ G y (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) z
          (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))
        - fderiv ℝ (fun y => inner ℝ (𝒥 i y) (EuclideanSpace.basisFun (Fin 3) ℝ j)) z
          (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)))
      ≤ (∫ z, (G z ^ (m + 2) * w z * (σ * ((((w z)⁻¹ * fderiv ℝ w z
            (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) ^ 2) / ((m + 2 : ℕ) : ℝ)
          - (m : ℝ) / ((m + 2 : ℕ) : ℝ) * fderiv ℝ (fun y => fderiv ℝ (fun y' => Real.log (w y')) y
              (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) z (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)))
          + ((w z)⁻¹ * fderiv ℝ w z (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) ^ 2
            / (2 * ((m + 2 : ℕ) : ℝ)))))
        + (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / (2 * σ) + ((m + 2 : ℕ) : ℝ) / 2) * ∫ z, G z ^ m * w z * (inner ℝ (𝒥 i z) (EuclideanSpace.basisFun (Fin 3) ℝ j)) ^ 2 := by
    intro i j
    have h := trkH1s_perDir hσ hG hGs hG0 hw hw0 (hJ i j) hm (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))
    beta_reduce at h
    rw [integral_add (hTg i j) (((hGJ i j).const_mul (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / (2 * σ) + ((m + 2 : ℕ) : ℝ) / 2))), integral_const_mul] at h
    exact h
  -- assemble
  have hfG := int_Phi_fG hG hGs hw b hb hbx m
  simp_rw [hL, hR]
  rw [integral_sub (integrable_sum_sum _ fun i j => hI_q i j) hI_fG,
    integral_sum_sum _ fun i j => hI_q i j, hfG, integral_add I_A (integrable_sum_sum _ fun i j => hTg i j),
    integral_sum_sum _ fun i j => hTg i j]
  rw [Finset.sum_congr rfl fun i _ => hCi i]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hper i j
  simp only [Finset.sum_add_distrib, Finset.mul_sum] at hsum ⊢
  linarith [hsum]

end VPFPChaos.Tracking.H1Sharp
