module

public import RieszChaos.ProofsB.VarSup.ScoreVariation
public import RieszChaos.ProofsB.VarSup.ScoreForce
public import RieszChaos.ProofsB.VarSup.ScoreMajorant
public import RieszChaos.ProofsB.VarSup.ScoreRow

/-! # Identification of the nonlinear parameter score with the linearised evolution -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

variable {α κ L H E S Q r : ℝ} {g u : ℝ → ℝ → Phase → ℝ}

/-- Differentiation at the base parameter, with the reference frame fixed.
The differentiated force is represented by the centred kernel because
the derivative of the total mass vanishes. -/
theorem varSup_score_pointwise (hα : 2 < α ∧ α < 3) (hκ : 0 < κ+1)
    (h : VarSupScoreLine α κ H S Q r g u)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame α κ (g 0) Φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval κ) (z : Phase) :
    u 0 t (Φ t 0 z) = u 0 0 z - ∫ s in (0:ℝ)..t,
      ∫ p, pulledBackKernel α (g 0) Φ s z p * u 0 s (Φ s 0 p) ∂vlasovMeasure (g 0) 0 := by
  obtain ⟨R,hR,henv⟩ := varSup_kernel_envelope hα
  let W (a s : ℝ) (p : Phase) := g a s p * u a s p
  let V (a s : ℝ) (x : Pos) := ∫ p : Phase, W a s p • rieszKernel α (x-p.1)
  have hQH := mul_nonneg h.hQ h.hH
  have hd (a : ℝ) (ha : a ∈ Ioo (-r) r) (s : ℝ) (hs : s ∈ profileTimeInterval κ) (x : Pos) :
      HasDerivAt (fun b => rieszField α (g b) s x) (V a s x) a ∧
      ‖V a s x‖ ≤ Q*H*R := by
    obtain ⟨_,hd,hb⟩ := varSup_force_deriv h ha hs x (henv x).1
    exact ⟨hd,hb.trans (mul_le_mul_of_nonneg_left (henv x).2 hQH)⟩
  rw [varSup_score_variation h hκ hΦ V (Q*H*R) (mul_nonneg hQH hR) hd ht]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  intro s hs
  have hs' : s ∈ profileTimeInterval κ := ⟨hs.1,hs.2.trans ht.2⟩
  obtain ⟨hint,hzero⟩ := varSup_density_zero h h.zero hs' varSup_envelope_integrable
  have hK := (varSup_force_deriv h h.zero hs' (Φ s 0 z).1 (henv _).1).1
  have hrow := varSup_centered_parameter_row (α := α) (Φ := Φ)
    (hΦ.pushes_measure s hs') (varSup_frame_embedding hΦ hs') (h.pos 0 h.zero s hs')
    (h.meas h.zero hs').1 (W 0 s) z hint hzero hK
  refine hrow.symm.trans ?_
  apply integral_congr_ae
  filter_upwards with p
  dsimp only [W]
  rw [mul_div_cancel_left₀ _ (h.pos 0 h.zero s hs' _).ne']

/-- If the actual initial parameter score represents v, its pullback at
each later time represents the propagated vector. -/
theorem varSup_score_transport (hα : 2 < α ∧ α < 3) (hκ : 0 < κ+1)
    (h : VarSupScoreLine α κ H S Q r g u)
    (hf : VarSupLocal α κ L H E S (g 0))
    (D : LinearisedPropagatorData α κ (g 0))
    (v : Lp ℝ 2 (vlasovMeasure (g 0) 0))
    (hv : (v : Phase → ℝ) =ᵐ[vlasovMeasure (g 0) 0] u 0 0) :
    ∀ t ∈ profileTimeInterval κ, (D.Ufam t 0 v : Phase → ℝ) =ᵐ[vlasovMeasure (g 0) 0]
      (fun z => u 0 t (D.Φ t 0 z)) := by
  let := hf.prob
  have h0 : (0:ℝ) ∈ profileTimeInterval κ := ⟨le_rfl,hκ.le⟩
  have hid := D.frame.characteristics.identity 0 h0
  let U (s : ℝ) (z : Phase) := u 0 s (D.Φ s 0 z)
  have hu : U 0 = u 0 0 := by funext z; simp only [U,hid]
  have hc : ContinuousOn (Function.uncurry U) (profileTimeInterval κ ×ˢ Set.univ) :=
    (h.cont 0 h.zero).comp
      (continuousOn_fst.prodMk D.frame.characteristics.contDiffOn.continuousOn)
      (fun _ hp => ⟨hp.1,mem_univ _⟩)
  refine varSup_score_row hf D U v (hu.symm ▸ hv) hc
    (fun t ht z => h.bound 0 h.zero t ht (D.Φ t 0 z)) ?_
  intro t ht z
  rw [hu]
  exact varSup_score_pointwise hα hκ h D.frame ht z

end RieszChaos.ProofsB
