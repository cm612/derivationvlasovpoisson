module

public import ChaosF.Section7.Proofs.SignedIncrDerivativeVariation
public import CoulombCutoff.Infra.VP.BoundsParts.FieldTools

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal

theorem signed_incr_derivative_mass (D : Pos → Pos) (hD : Measurable D)
    (hd : ∀ x, x ≠ 0 → DifferentiableAt ℝ D x) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ d > 0, ∃ G : Pos → ℝ, Measurable G ∧ (∀ x, 0 ≤ G x) ∧
      (∀ x y, ‖x-y‖ ≤ d → ‖D x-D y‖ ≤ G x+G y) ∧
      (∫⁻ x, ENNReal.ofReal (G x)) ≤ ENNReal.ofReal (M*d)) :
    Integrable (fun x => ‖fderiv ℝ D x‖) ∧ (∫ x, ‖fderiv ℝ D x‖) ≤ 6*M := by
  let b := fun k : Fin 3 => EuclideanSpace.single k (1:ℝ)
  have hb (k) : ‖b k‖ ≤ 1 := by
    unfold b
    rw [←EuclideanSpace.basisFun_apply]
    exact ((EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one k).le
  have hnorm (x : Pos) : ‖fderiv ℝ D x‖ ≤ ∑ k, ‖fderiv ℝ D x (b k)‖ :=
    (congrArg norm (CoulombCutoff.clm_eq_sum_smulRight_proj (fderiv ℝ D x))).le.trans
      (CoulombCutoff.norm_sum_smulRight_proj_le _)
  have hmeas (k : Fin 3) : Measurable (fun x => ENNReal.ofReal ‖fderiv ℝ D x (b k)‖) :=
    ENNReal.measurable_ofReal.comp (((continuous_eval_const _).measurable.comp (measurable_fderiv ℝ D)).norm)
  have h₁ : (∫⁻ x : Pos, ENNReal.ofReal ‖fderiv ℝ D x‖) ≤ ENNReal.ofReal (6*M) := by
    calc
      _ ≤ ∫⁻ x, ∑ k : Fin 3, ENNReal.ofReal ‖fderiv ℝ D x (b k)‖ := by
        apply lintegral_mono
        intro x
        change ENNReal.ofReal ‖fderiv ℝ D x‖ ≤ ∑ k : Fin 3, ENNReal.ofReal ‖fderiv ℝ D x (b k)‖
        rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hnorm x)
      _ = ∑ k : Fin 3, ∫⁻ x : Pos, ENNReal.ofReal ‖fderiv ℝ D x (b k)‖ :=
        lintegral_finsetSum _ (fun k _ => hmeas k)
      _ ≤ ∑ _ : Fin 3, ENNReal.ofReal (2*M) :=
        Finset.sum_le_sum (fun k _ => signed_incr_directional_variation D hD hd M hM hT (b k) (hb k))
      _ = _ := by rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]; congr 1; simp; ring
  have hmf : AEStronglyMeasurable (fun x : Pos => ‖fderiv ℝ D x‖) volume :=
    (measurable_fderiv ℝ D).norm.aestronglyMeasurable
  have hnon := ae_of_all (volume : Measure Pos) (fun x => norm_nonneg (fderiv ℝ D x))
  have hI : Integrable (fun x => ‖fderiv ℝ D x‖) :=
    (lintegral_ofReal_ne_top_iff_integrable hmf hnon).1 (ne_of_lt (h₁.trans_lt ENNReal.ofReal_lt_top))
  exact ⟨hI,ENNReal.ofReal_le_ofReal_iff (by positivity) |>.mp
    ((ofReal_integral_eq_lintegral_ofReal hI hnon).le.trans h₁)⟩

/-- Uniform spatial derivative mass for the actual fine force. The
logarithm belongs to the range of shells; there is no derivative bound
on the transition profile in this constant. -/
theorem signed_incr_fine_derivative_mass (Bs : ℕ → ℝ) :
    ∃ C₀ C₁ : ℝ, 0<C₀ ∧ 0<C₁ ∧
      ∀ {F : Pred} {N : ℕ}, Cutoff F.E.ζ →
        0 < F.E.ε N → F.E.ε N ≤ scRho N → IsSmoothed Bs (F.E.K N) (scRho N) F.Kt →
        let D := fineK F.E F.Kt N
        Integrable (fun x => ‖fderiv ℝ D x‖) ∧
          (∫ x, ‖fderiv ℝ D x‖) ≤ C₀+C₁*(Real.logb 2 ((2*scRho N)/(F.E.ε N))+2) := by
  obtain ⟨C,C',hC,hC',hU⟩ := restore_uniform_fine_weight Bs
  let B := 2+max 0 (Bs 0)
  refine ⟨6*(16*Real.pi*B+8*C*(16*Real.pi)+C'),6*(8*C*(256*Real.pi)),by positivity,by positivity,?_⟩
  intro F N hζ hε hεr hsm
  dsimp only
  let D := fineK F.E F.Kt N
  let L := Real.logb 2 ((2*scRho N)/(F.E.ε N))+2
  let M := 16*Real.pi*B+8*C*(256*Real.pi*L+16*Real.pi)+C'
  have hL : 0 ≤ L := by
    have hr : 1 ≤ (2*scRho N)/(F.E.ε N) := (le_div_iff₀ hε).2 (by linarith)
    unfold L
    linarith [Real.logb_nonneg (by norm_num : (1:ℝ) < 2) hr]
  have hM : 0 ≤ M := by unfold M B; positivity
  have hDc : Continuous D := (pi_core_continuous hζ hε).sub hsm.smooth.continuous
  have hd (x : Pos) (hx : x≠0) : DifferentiableAt ℝ D x :=
    ((restore_core_contDiffAt hζ hε hx).differentiableAt (by simp)).sub
      (hsm.smooth.differentiable (by simp) x)
  have hT (d : ℝ) (hpos : 0<d) : ∃ G : Pos → ℝ, Measurable G ∧ (∀ x,0≤G x) ∧
      (∀ x y, ‖x-y‖ ≤ d → ‖D x-D y‖ ≤ G x+G y) ∧
      (∫⁻ x, ENNReal.ofReal (G x)) ≤ ENNReal.ofReal (M*d) := by
    obtain ⟨G,hGm,hG₀,hG,hGi⟩ := hU F.E F.Kt N hζ hε hεr hsm d hpos.le
    refine ⟨G,hGm,hG₀,hG,hGi.trans_eq ?_⟩
    congr 1
    unfold M B L
    ring
  obtain ⟨hI,hI'⟩ := signed_incr_derivative_mass D hDc.measurable hd M hM hT
  refine ⟨hI,hI'.trans_eq ?_⟩
  change 6*M = _
  unfold M L B
  ring

end ChaosF.S7
