module

public import RepulsiveChaos.Restart.Shell.Taylor.SliceDiff
public import RepulsiveChaos.Restart.Shell.Taylor.GradMeas
public import RepulsiveChaos.Restart.Shell.Taylor.Centred
public import RepulsiveChaos.Restart.Shell.Taylor.Visit

/-! GG3: the shell gradient has `μ`-mean zero in the second mark (`∫ g z z' dμ(z') = 0`) and is
`μ`-integrable. Differentiate the mean-zero identity `∫ P(z+Ue, z') dμ(z') = 0` (GG2) under the
integral at `e = 0`, using the ST8 Lipschitz bound with the ST3 integrable weight for domination,
the ST10 a.e. slice derivative, and the GG1 measurability. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology

/-- (GG3) `∫ g z z' dμ(z') = 0` and `g z` is Bochner integrable (values in `Phase →L[ℝ] ℝ`). -/
theorem shellGradient_mean_zero (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ z : Phase, Integrable (shellGradient δ N late sh f φ t z) (markLaw f t) ∧
        (∫ z', shellGradient δ N late sh f φ t z z' ∂markLaw f t) = 0 := by
  rcases le_or_gt pad 0 with hp | hp
  · exact ⟨0, fun N f φ t late sh _ hS => absurd hS.data.pad_pos (not_lt.2 hp)⟩
  obtain ⟨B, small, hB, hsm0, hsm1, N₁, hN₁⟩ :=
    shell_primitive_lipschitz δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh 8 (le_refl 8)
  obtain ⟨B3, hB3, N₂, hN₂⟩ := shell_visit_mean δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh 8
    (by norm_num)
  obtain ⟨N₃, hN₃⟩ := shellGradient_measurable δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh
  obtain ⟨N₄, hN₄⟩ := shellPrimitive_centred δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh
  obtain ⟨N₅, hN₅⟩ := shell_gradient_ae_slice δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh
  refine ⟨max (max N₁ N₂) (max N₃ (max N₄ N₅)), fun N f φ t late sh hN hS z => ?_⟩
  have hab : max N₁ N₂ ≤ N := le_trans (le_max_left _ _) hN
  have hbig : max N₃ (max N₄ N₅) ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hab
  have hN2 : N₂ ≤ N := le_trans (le_max_right _ _) hab
  have hN3 : N₃ ≤ N := le_trans (le_max_left _ _) hbig
  have hN4 : N₄ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hbig
  have hN5 : N₅ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hbig
  have hr0 : 0 < sh.r := (hS.valid).1
  have hNpos : (0:ℝ) < N := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hS.two_le)
  have hLpos : 0 < lagEnd δ N late := by
    unfold lagEnd avgTau radiusR
    split_ifs <;> exact Real.rpow_pos_of_pos hNpos _
  have hell : 0 < shellEll δ N late sh.r := by unfold shellEll; exact div_pos hr0 hLpos
  have hρ : 0 < small * shellEll δ N late sh.r / 2 := div_pos (mul_pos hsm0 hell) two_pos
  -- Lipschitz bound in the first mark, with the visit weight as the constant
  have hlip : ∀ a : Phase, LipschitzOnWith
      (Real.nnabs (|(B * shellU δ N sh.r / shellEll δ N late sh.r) *
        shellVisit δ N late sh.r 8 φ t z a|))
      (fun e => shellPrimitive δ N late sh f φ t (z + stepUnscale N e) a)
      (Metric.ball (0 : Phase) (small * shellEll δ N late sh.r / 2)) := by
    intro a
    refine LipschitzOnWith.of_dist_le_mul (fun x hx y hy => ?_)
    have hx' : ‖x‖ < small * shellEll δ N late sh.r / 2 := mem_ball_zero_iff.1 hx
    have hy' : ‖y‖ < small * shellEll δ N late sh.r / 2 := mem_ball_zero_iff.1 hy
    have hsmall : (‖x‖ + ‖y‖) / shellEll δ N late sh.r ≤ small := by
      rw [div_le_iff₀ hell]; linarith
    have hst := hN₁ N f φ t late sh hN1 hS z a x y hsmall
    rw [Real.coe_nnabs, abs_abs, Real.dist_eq, dist_eq_norm]
    calc |shellPrimitive δ N late sh f φ t (z + stepUnscale N x) a -
          shellPrimitive δ N late sh f φ t (z + stepUnscale N y) a|
        ≤ B * shellU δ N sh.r * (‖x - y‖ / shellEll δ N late sh.r) *
            shellVisit δ N late sh.r 8 φ t z a := hst
      _ = (B * shellU δ N sh.r / shellEll δ N late sh.r * shellVisit δ N late sh.r 8 φ t z a) *
            ‖x - y‖ := by ring
      _ ≤ |(B * shellU δ N sh.r / shellEll δ N late sh.r) *
            shellVisit δ N late sh.r 8 φ t z a| * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
  have hbi : Integrable (fun a : Phase => |(B * shellU δ N sh.r / shellEll δ N late sh.r) *
      shellVisit δ N late sh.r 8 φ t z a|) (markLaw f t) :=
    ((hN₂ N f φ t late sh hN2 hS z).1.const_mul _).abs
  have hmeasG : AEStronglyMeasurable (fun a : Phase => shellGradient δ N late sh f φ t z a)
      (markLaw f t) :=
    ((hN₃ N f φ t late sh hN3 hS).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hS10 := hN₅ N f φ t late sh hN5 hS z
  have h0 : z + stepUnscale N (0 : Phase) = z := by simp [stepUnscale]
  have hF_int : Integrable (fun a : Phase => shellPrimitive δ N late sh f φ t
      (z + stepUnscale N (0 : Phase)) a) (markLaw f t) := by
    rw [h0]; exact (hN₄ N f φ t late sh hN4 hS z).1
  have hF_meas : ∀ᶠ x in 𝓝 (0 : Phase), AEStronglyMeasurable (fun a : Phase =>
      shellPrimitive δ N late sh f φ t (z + stepUnscale N x) a) (markLaw f t) :=
    Eventually.of_forall fun x => (hN₄ N f φ t late sh hN4 hS (z + stepUnscale N x)).1.aestronglyMeasurable
  have hres := hasFDerivAt_integral_of_dominated_loc_of_lip (μ := markLaw f t) (x₀ := (0 : Phase))
    (s := Metric.ball (0 : Phase) (small * shellEll δ N late sh.r / 2))
    (F := fun e a => shellPrimitive δ N late sh f φ t (z + stepUnscale N e) a)
    (F' := fun a => shellGradient δ N late sh f φ t z a)
    (bound := fun a => |(B * shellU δ N sh.r / shellEll δ N late sh.r) *
      shellVisit δ N late sh.r 8 φ t z a|)
    (Metric.ball_mem_nhds 0 hρ) hF_meas hF_int hmeasG (ae_of_all _ hlip) hbi hS10
  have hC : HasFDerivAt (fun e : Phase => ∫ a, shellPrimitive δ N late sh f φ t
      (z + stepUnscale N e) a ∂markLaw f t) (∫ a, shellGradient δ N late sh f φ t z a ∂markLaw f t)
      0 := hres.2
  have hzero : (fun e : Phase => ∫ a, shellPrimitive δ N late sh f φ t (z + stepUnscale N e) a
      ∂markLaw f t) = fun _ => (0 : ℝ) :=
    funext fun e => (hN₄ N f φ t late sh hN4 hS (z + stepUnscale N e)).2
  have hz : HasFDerivAt (fun e : Phase => ∫ a, shellPrimitive δ N late sh f φ t
      (z + stepUnscale N e) a ∂markLaw f t) (0 : Phase →L[ℝ] ℝ) 0 := by
    rw [hzero]; exact hasFDerivAt_const (0 : ℝ) (0 : Phase)
  exact ⟨hres.1, hC.unique hz⟩

end RepulsiveChaos
