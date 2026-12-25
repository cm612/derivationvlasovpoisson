module

public import ChaosF.Final.Proofs.WeaInt4
public import ChaosF.Final.Proofs.WeaB5
public import ChaosF.Final.Proofs.WeaRem

/-! # Job W3b, part 5: integrability of the fluctuation pairing along the flow, and `wea_int` (prefix `win_`)

The pairing along a curve splits (pointwise in `u`, with integrability at `u`) into
`q sum D_i(u) - q sum (K*J_u)(x_i) - int D_u f_u + int (K*J_u)(z.1) f_u(z)`, where `D_u = D_0 phi + <E, grad_v phi>`.
Each piece is interval integrable: the first by continuity (`D_u(Z_i(u))` is a directional derivative of `phi` along
the curve and `E` is continuous), the second and fourth by measurability and boundedness of `K*J`, the third by
`wea_b`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

/-- The kernel convolution of the clamped current along a continuous curve is measurable in the time. -/
theorem win_meas_curve {F : ℝ × Pos → ℝ} (hF : Measurable F) {g : ℝ → Pos} (hg : Continuous g) :
    Measurable (fun u : ℝ => F (u, g u)) :=
  hF.comp (continuous_id.prodMk hg).measurable

theorem win_KJ_curve {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) (hφ : WeakTest T pad K φ)
    (hT : 0 < T) (hpad : 0 < pad) {g : ℝ → Pos} (hg : Continuous g) :
    Measurable (fun u : ℝ => kernelConvolution (testCurrent f φ (win_cl T u)) (g u)) :=
  win_meas_curve (win_KJ_meas hf hφ hT hpad) hg

theorem win_vg_eq {T : ℝ} {φ : ℝ → Phase → ℝ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) T) :
    velocityGrad (fun s => φ (win_cl T s)) u = velocityGrad φ u := by
  funext z
  unfold velocityGrad
  simp only [win_cl_eq hu]

/-- The linearised pairing along a continuous curve in `[0,T]` is interval integrable. -/
theorem win_pair_ii {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) (hφ : WeakTest T pad K φ)
    (hT : 0 < T) (hpad : 0 < pad) {N : ℕ} {γ : ℝ → Config N} (hγc : Continuous γ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun u => fluctuationPairing f u (linearisedGenerator f φ u) (γ u)) volume 0 t := by
  have hsub : uIcc (0 : ℝ) t ⊆ Icc 0 T := uIcc_subset_Icc (left_mem_Icc.2 hT.le) ht
  have hwin : ∀ u ∈ Icc (0 : ℝ) T, u ∈ paddedWindow T pad := fun u hu =>
    ⟨by linarith [hu.1, hf.pad_pos], by linarith [hu.2, hf.pad_pos]⟩
  have hγi : ∀ k : Fin N, Continuous fun u => γ u k := fun k => (continuous_apply k).comp hγc
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ s x, |kernelConvolution (testCurrent f φ (win_cl T s)) x| ≤ M :=
    ⟨_, fun s x => win_KJ_bound hf hφ hT hpad s x⟩
  -- the directional part `D_u(Z_i(u)) = D_0 phi + <E, grad_v phi>` is continuous along the curve
  have hDc : ∀ i : Fin N, ContinuousOn (fun u => timeTransport φ u (γ u i) +
      inner ℝ (RepulsiveChaos.E f u (γ u i).1) (velocityGrad φ u (γ u i))) (Icc 0 T) := by
    intro i
    have hΦc : ContinuousOn (fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2))
        (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
      hφ.time_C1.continuousOn_fderiv_of_isOpen (by unfold paddedWindow; exact isOpen_Ioo.prod isOpen_univ) (by norm_num)
    have hmap : MapsTo (fun u => (u, γ u i)) (Icc 0 T) (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
      fun u hu => ⟨hwin u hu, mem_univ _⟩
    have hg1 : ContinuousOn (fun u => fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (u, γ u i)) (Icc 0 T) :=
      hΦc.comp ((continuous_id.prodMk (hγi i)).continuousOn) hmap
    have hp : ContinuousOn (fun u => (γ u i).1) (Icc 0 T) := (continuous_fst.comp (hγi i)).continuousOn
    have hg2 : ContinuousOn (fun u => ((1 : ℝ), ((γ u i).2, RepulsiveChaos.E f u (γ u i).1))) (Icc 0 T) :=
      continuousOn_const.prodMk ((continuous_snd.comp (hγi i)).continuousOn.prodMk (win_E_cont hf hT hp))
    refine (hg1.clm_apply hg2).congr ?_
    intro u hu
    simp only
    rw [real_inner_comm (velocityGrad φ u (γ u i)) (RepulsiveChaos.E f u (γ u i).1)]
    exact wea_dir T pad K φ hφ (hwin u hu) (γ u i) (RepulsiveChaos.E f u (γ u i).1)
  have hD : IntervalIntegrable (fun u => (N : ℝ)⁻¹ * ∑ i, (timeTransport φ u (γ u i) +
      inner ℝ (RepulsiveChaos.E f u (γ u i).1) (velocityGrad φ u (γ u i)))) volume 0 t := by
    have hc : ContinuousOn (fun u => (N : ℝ)⁻¹ * ∑ i, (timeTransport φ u (γ u i) +
        inner ℝ (RepulsiveChaos.E f u (γ u i).1) (velocityGrad φ u (γ u i)))) (Icc 0 T) :=
      continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => hDc i)
    exact (hc.mono hsub).intervalIntegrable
  -- the kernel convolution along the curve: measurable and bounded
  have hKJs : IntervalIntegrable (fun u => (N : ℝ)⁻¹ * ∑ i, kernelConvolution (testCurrent f φ u) (γ u i).1)
      volume 0 t := by
    have hmeas : Measurable (fun u => (N : ℝ)⁻¹ * ∑ i, kernelConvolution (testCurrent f φ (win_cl T u)) (γ u i).1) := by
      refine Measurable.const_mul ?_ _
      refine Finset.measurable_sum _ fun i _ => ?_
      exact win_KJ_curve hf hφ hT hpad (g := fun u => (γ u i).1) (continuous_fst.comp (hγi i))
    have hb : ∀ u, |(N : ℝ)⁻¹ * ∑ i, kernelConvolution (testCurrent f φ (win_cl T u)) (γ u i).1| ≤
        (N : ℝ)⁻¹ * ((N : ℝ) * M) := by
      intro u
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg N))
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => hM u (γ u i).1).trans_eq ?_
      simp
    exact win_ii_congr (win_ii hmeas hb 0 t) (fun u hu => by simp only [win_cl_eq (hsub hu)])
  -- the kernel convolution against the density: measurable (Fubini) and bounded
  have hKJi : IntervalIntegrable (fun u => ∫ z : Phase, kernelConvolution (testCurrent f φ u) z.1 * f u z)
      volume 0 t := by
    have hG : Measurable (fun q : ℝ × Phase => kernelConvolution (testCurrent f φ (win_cl T q.1)) q.2.1 *
        f (win_cl T q.1) q.2) :=
      ((win_KJ_meas hf hφ hT hpad).comp (measurable_fst.prodMk measurable_snd.fst)).mul
        (win_f_cont hf hT hpad).measurable
    have hmeas := win_int_meas2 hG
    have hbd : ∀ u, |∫ z : Phase, kernelConvolution (testCurrent f φ (win_cl T u)) z.1 * f (win_cl T u) z| ≤ M := by
      intro u
      have hcl := win_cl_win hT hpad u
      have hP := hf.probability _ hcl
      have key : ∀ z : Phase, ‖kernelConvolution (testCurrent f φ (win_cl T u)) z.1 * f (win_cl T u) z‖ ≤
          M * f (win_cl T u) z := by
        intro z
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hf.positive _ hcl z).le]
        exact mul_le_mul_of_nonneg_right (hM u z.1) (hf.positive _ hcl z).le
      have h := MeasureTheory.norm_integral_le_of_norm_le (hP.1.const_mul M) (Filter.Eventually.of_forall key)
      rw [MeasureTheory.integral_const_mul, hP.2, mul_one, Real.norm_eq_abs] at h
      exact h
    exact win_ii_congr (win_ii hmeas hbd 0 t) (fun u hu => by simp only [win_cl_eq (hsub hu)])
  have hRHS := ((hD.sub hKJs).sub (wea_b T pad C c K f φ hf hφ t ht).1).add hKJi
  refine win_ii_congr hRHS (fun u hu => ?_)
  have hu' : u ∈ Icc (0 : ℝ) T := hsub hu
  have hw := hwin u hu'
  have hDf : Integrable (fun z : Phase => (timeTransport φ u z +
      inner ℝ (RepulsiveChaos.E f u z.1) (velocityGrad φ u z)) * f u z) := wrm_g1_int hf hφ hw
  have hKm : Measurable (fun x : Pos => kernelConvolution (testCurrent f φ u) x) :=
    wrm_conv_meas wc2_K_meas (wc3_J_meas hf hφ hw)
  have hKb : ∀ x, |kernelConvolution (testCurrent f φ u) x| ≤ M := by
    intro x
    have h := hM u x
    rwa [win_cl_eq hu'] at h
  have hKf : Integrable (fun z : Phase => kernelConvolution (testCurrent f φ u) z.1 * f u z) :=
    wrm_bdd_int hf hw hKm hKb
  unfold fluctuationPairing linearisedGenerator
  simp only [Finset.sum_sub_distrib, mul_sub, sub_mul]
  rw [MeasureTheory.integral_sub hDf hKf]
  ring

/-- Integrability along the flow of the two integrands of `WeakGood` and of `weaQ` (job W3b). -/
theorem wea_int (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ K : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hK : 0 < K) (f φ : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f)
    (hφ : WeakTest T pad K φ) {N : ℕ} (hN : 2 ≤ N) (Z₀ : Config N) (hZ : Z₀ ∈ goodInitial ζ β)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun u => weaQ ζ β f φ u (particleFlow ζ β u Z₀)) volume 0 t ∧
    IntervalIntegrable (fun u => fluctuationPairing f u (linearisedGenerator f φ u) (particleFlow ζ β u Z₀))
      volume 0 t := by
  have key : ∀ u, particleFlow ζ β u Z₀ = Classical.choose hZ u := fun u => by
    unfold particleFlow
    rw [dif_pos hZ]
  set γ := Classical.choose hZ with hγdef
  obtain ⟨_, _, hder⟩ := Classical.choose_spec hZ
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun u => (hder u).continuousAt
  have hsub : uIcc (0 : ℝ) t ⊆ Icc 0 T := uIcc_subset_Icc (left_mem_Icc.2 hT.le) ht
  constructor
  · refine win_ii_congr (win_weaQ_ii hζ β hf hφ hT hpad hN hγc t) (fun u hu => ?_)
    have hu' : u ∈ Icc (0 : ℝ) T := hsub hu
    simp only [key]
    unfold weaQ
    simp only [win_cl_eq hu', win_vg_eq (φ := φ) hu']
  · refine win_ii_congr (win_pair_ii hf hφ hT hpad hγc t ht) (fun u _ => ?_)
    simp only [key]

end ChaosF
