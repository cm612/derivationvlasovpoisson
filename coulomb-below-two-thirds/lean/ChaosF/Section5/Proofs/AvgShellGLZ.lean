module
public import ChaosF.Section5.Proofs.AvgShellMoments

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory CoulombCutoff RepulsiveChaos
open scoped ENNReal

/-- The GLZ bound for a symmetric separately centred shell with the
sharp absolute-row and sup bounds. The squared-row gain follows from
their product, not from the sup bound of the whole intermediate force. -/
theorem avg_shell_glz {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (N : ℕ) (hN : 1≤N) (p τ ρ r M : ℝ)
    (hp : 2≤p) (hτ : 0<τ) (hρ : 0<ρ) (hρr : ρ≤r) (hrτ : r≤τ) (hM : 0≤M)
    (H : α → α → ℝ) (hm : Measurable (Function.uncurry H))
    (hs : ∀ z z',H z z'=H z' z)
    (hc : ∀ z,Integrable (H z) μ ∧ ∫ z',H z z' ∂μ=0)
    (hb : ∀ z z',|H z z'|≤M/r)
    (hrow : ∀ z,∫ z',|H z z'| ∂μ≤M*τ*r) :
    eLpNorm (fun Z : Fin N → α => (N:ℝ)⁻¹*∑ i,∑ j ∈ Finset.Ioi i,H (Z i) (Z j))
      (ENNReal.ofReal p) (Measure.pi fun _ : Fin N=>μ) ≤
      ENNReal.ofReal (pcCg*M*(Real.sqrt p*Real.sqrt τ+p*τ^2+
        (p^(3/2:ℝ)/Real.sqrt N)*Real.sqrt τ+(p^2/N)/ρ)) := by
  have hr : 0<r := hρ.trans_le hρr
  have hcol (z' : α) : ∫ z,|H z z'| ∂μ≤M*τ*r := by
    simp_rw [hs _ z']
    exact hrow z'
  have hglz := pcCg_glz α μ N hN p hp H hm hs hc ⟨M/r,by positivity,hb⟩
  obtain ⟨hHN,hRow,hOp,hSup⟩ := pc_kernel_norms (μ:=μ) hm
    (div_nonneg hM hr.le) (mul_nonneg (mul_nonneg hM hτ.le) hr.le)
    (mul_nonneg (mul_nonneg hM hτ.le) hr.le) hb hrow hcol
  rw [pc_sqrt_piece hM hτ.le hr] at hHN hRow
  rw [pc_sqrt_op (mul_nonneg (mul_nonneg hM hτ.le) hr.le)] at hOp
  have hOp' := hOp.trans (ENNReal.ofReal_le_ofReal (show M*τ*r≤M*τ^2 by nlinarith [mul_le_mul_of_nonneg_left hrτ (show 0≤M*τ by positivity)]))
  have hSup' := hSup.trans (ENNReal.ofReal_le_ofReal ((div_le_div_iff₀ hr hρ).mpr (mul_le_mul_of_nonneg_left hρr hM)))
  refine hglz.trans ?_
  have hh : ENNReal.ofReal pcCg *
      (ENNReal.ofReal (Real.sqrt p)*ENNReal.ofReal (M*Real.sqrt τ)+
        ENNReal.ofReal p*ENNReal.ofReal (M*τ^2)+
        ENNReal.ofReal (p^(3/2:ℝ)/Real.sqrt N)*ENNReal.ofReal (M*Real.sqrt τ)+
        ENNReal.ofReal (p^2/N)*ENNReal.ofReal (M/ρ)) ≤
        ENNReal.ofReal (pcCg*M*(Real.sqrt p*Real.sqrt τ+p*τ^2+(p^(3/2:ℝ)/Real.sqrt N)*Real.sqrt τ+(p^2/N)/ρ)) := by
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [← ENNReal.ofReal_mul pcCg_pos.le]
    apply ENNReal.ofReal_le_ofReal
    ring_nf
    exact le_rfl
  exact le_trans (by gcongr) hh

end ChaosF.Proofs
