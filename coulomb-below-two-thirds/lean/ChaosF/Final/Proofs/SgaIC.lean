module

public import ChaosF.Final.Proofs.SgaIB
public import ChaosF.Final.Proofs.SgaRD
public import ChaosF.Final.Proofs.WeaA
public import ChaosF.Final.Proofs.WeaB5
public import ChaosF.Final.Proofs.WeaInt5
public import ChaosF.Final.Proofs.WeaRem
public import ChaosF.Final.Proofs.WeaC2
public import ChaosF.Final.Proofs.WeaC3
public import ChaosF.Final.Proofs.WeaInt4

/-! # Job S-A, A4 step 1-2 (prefix `sgi_`): the pathwise identity for the remainder `sgaRem`

* `sgiX`: the integrand `X_u(Z)` of the pathwise identity (bounded, no `tt` term: it cancels).
* `sgi_path`: for `Z ∈ goodInitial`, `sgaRem t Z = ∫_0^t X_u(Z) du` (from `wea_a`, `wea_b`, `wea_int`).
* `sgi_X_meas`: `(u,Z) ↦ X_{win u}(Z)` is jointly measurable (`win_cl` clamps the time to `[0,T]`).
* `sgi_X_bound`: `|X_u(Z)| ≤ M` uniformly for `u ∈ [0,T]` and all `Z`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

/-- The pathwise integrand: `X_u(Z) = q sum_i (<A_u(Z_i), F_i> - <E_u(Z_i), A_u(Z_i)> + K*J_u(Z_i)) - int (K*J_u) f_u`
with `q = 1/N`, `A = nabla_v phi`, `F_i` the Newton force, `E = E f` and `K*J = kernelConvolution (testCurrent f phi)`. -/
noncomputable def sgiX (ζ : ℝ → ℝ) (β : ℝ) (f φ : ℝ → Phase → ℝ) {N : ℕ} (u : ℝ) (Z : Config N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N,
      (inner ℝ (velocityGrad φ u (particleFlow ζ β u Z i)) (newtonForce ζ β (particleFlow ζ β u Z) i)
        - inner ℝ (E f u (particleFlow ζ β u Z i).1) (velocityGrad φ u (particleFlow ζ β u Z i))
        + kernelConvolution (testCurrent f φ u) (particleFlow ζ β u Z i).1)
    - ∫ z : Phase, kernelConvolution (testCurrent f φ u) z.1 * f u z

/-- Uniform bound of `K * J_u` at a fixed time `u ∈ [0,T]`. -/
lemma sgi_KJ_bd {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) (hφ : WeakTest T pad K φ)
    (hT : 0 < T) (hpad : 0 < pad) {u : ℝ} (hu : u ∈ Icc 0 T) :
    ∃ BK : ℝ, ∀ x : Pos, ‖kernelConvolution (testCurrent f φ u) x‖ ≤ BK :=
  ⟨_, fun x => by
    have h := win_KJ_bound hf hφ hT hpad u x
    rw [win_cl_eq hu] at h
    rw [Real.norm_eq_abs]
    exact h⟩

/-- Integrability of `z ↦ (K * J_u)(z.1) f_u(z)` at a fixed time `u ∈ [0,T]`. -/
lemma sgi_KJf_int {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) (hφ : WeakTest T pad K φ)
    (hT : 0 < T) (hpad : 0 < pad) {u : ℝ} (hu : u ∈ Icc 0 T) :
    Integrable (fun z : Phase => kernelConvolution (testCurrent f φ u) z.1 * f u z) := by
  have hwin : u ∈ paddedWindow T pad := sgi_Icc_pad hpad hu
  obtain ⟨BK, hBK⟩ := sgi_KJ_bd hf hφ hT hpad hu
  have hKm : Measurable (fun z : Phase => kernelConvolution (testCurrent f φ u) z.1) :=
    (wrm_conv_meas wc2_K_meas (wc3_J_meas hf hφ hwin)).comp measurable_fst
  have hfint : Integrable (f u) volume := (hf.probability u hwin).1
  exact Integrable.bdd_mul hfint hKm.aestronglyMeasurable (ae_of_all _ fun z => hBK z.1)

/-- Pointwise form of the integrand: `X_u(Z)` is the time-derivative part minus the mean-field part minus the
generator term at `Z(u)`. -/
theorem sgi_pt (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (T pad C₀ c₀ K : ℝ) (hT : 0 < T) (hpad : 0 < pad)
    (f φ : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f) (hφ : WeakTest T pad K φ) {N : ℕ} (hN : 2 ≤ N)
    (Z : Config N) (u : ℝ) (hu : u ∈ Icc 0 T) :
    sgiX ζ β f φ u Z =
      (N : ℝ)⁻¹ * ∑ i : Fin N, (timeTransport φ u (particleFlow ζ β u Z i) +
          inner ℝ (velocityGrad φ u (particleFlow ζ β u Z i)) (newtonForce ζ β (particleFlow ζ β u Z) i))
        - (∫ z : Phase, (timeTransport φ u z + inner ℝ (E f u z.1) (velocityGrad φ u z)) * f u z)
        - fluctuationPairing f u (linearisedGenerator f φ u) (particleFlow ζ β u Z) := by
  have hwin : u ∈ paddedWindow T pad := sgi_Icc_pad hpad hu
  have hI1 := wrm_g1_int hf hφ hwin
  have hI2 := sgi_KJf_int hf hφ hT hpad hu
  have hsplitI : ∫ z : Phase, (timeTransport φ u z + inner ℝ (E f u z.1) (velocityGrad φ u z)
      - kernelConvolution (testCurrent f φ u) z.1) * f u z =
      (∫ z : Phase, (timeTransport φ u z + inner ℝ (E f u z.1) (velocityGrad φ u z)) * f u z)
        - ∫ z : Phase, kernelConvolution (testCurrent f φ u) z.1 * f u z := by
    rw [← integral_sub hI1 hI2]
    congr 1
    funext z
    ring
  simp only [sgiX, fluctuationPairing, linearisedGenerator]
  rw [hsplitI]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- The pathwise identity: for `Z ∈ goodInitial` and `t ∈ [0,T]`, `sgaRem t Z = int_0^t X_u(Z) du`. -/
theorem sgi_path (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ K : ℝ) (hT : 0 < T)
    (hpad : 0 < pad) (f φ : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f) (hφ : WeakTest T pad K φ)
    {N : ℕ} (hN : 2 ≤ N) (Z : Config N) (hZ : Z ∈ goodInitial ζ β) (t : ℝ) (ht : t ∈ Icc 0 T) :
    sgaRem ζ β f φ t Z = ∫ u in (0 : ℝ)..t, sgiX ζ β f φ u Z := by
  have hsub : uIcc (0 : ℝ) t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  obtain ⟨hA, hEq1⟩ := wea_a ζ hζ β T pad C₀ c₀ K f φ hf hφ hN Z hZ t ht
  obtain ⟨hB, hEq2⟩ := wea_b T pad C₀ c₀ K f φ hf hφ t ht
  obtain ⟨_, hG⟩ := wea_int ζ hζ β hβ T pad C₀ c₀ K hT hpad hφ.K_pos f φ hf hφ hN Z hZ t ht
  have hQ : fluctuationPairing f t (φ t) (particleFlow ζ β t Z) - fluctuationPairing f 0 (φ 0) Z
      = (∫ u in (0 : ℝ)..t, (N : ℝ)⁻¹ * ∑ i : Fin N, (timeTransport φ u (particleFlow ζ β u Z i) +
          inner ℝ (velocityGrad φ u (particleFlow ζ β u Z i)) (newtonForce ζ β (particleFlow ζ β u Z) i)))
        - ∫ u in (0 : ℝ)..t, ∫ z : Phase, (timeTransport φ u z + inner ℝ (E f u z.1) (velocityGrad φ u z)) * f u z := by
    unfold fluctuationPairing
    linarith [hEq1, hEq2]
  have hcongr : ∫ u in (0 : ℝ)..t, sgiX ζ β f φ u Z =
      ∫ u in (0 : ℝ)..t, ((N : ℝ)⁻¹ * ∑ i : Fin N, (timeTransport φ u (particleFlow ζ β u Z i) +
          inner ℝ (velocityGrad φ u (particleFlow ζ β u Z i)) (newtonForce ζ β (particleFlow ζ β u Z) i))
        - (∫ z : Phase, (timeTransport φ u z + inner ℝ (E f u z.1) (velocityGrad φ u z)) * f u z)
        - fluctuationPairing f u (linearisedGenerator f φ u) (particleFlow ζ β u Z)) :=
    intervalIntegral.integral_congr (fun u hu => sgi_pt ζ hζ β T pad C₀ c₀ K hT hpad f φ hf hφ hN Z u (hsub hu))
  have hint : ∫ u in (0 : ℝ)..t, ((N : ℝ)⁻¹ * ∑ i : Fin N, (timeTransport φ u (particleFlow ζ β u Z i) +
          inner ℝ (velocityGrad φ u (particleFlow ζ β u Z i)) (newtonForce ζ β (particleFlow ζ β u Z) i))
        - (∫ z : Phase, (timeTransport φ u z + inner ℝ (E f u z.1) (velocityGrad φ u z)) * f u z)
        - fluctuationPairing f u (linearisedGenerator f φ u) (particleFlow ζ β u Z)) =
      (∫ u in (0 : ℝ)..t, (N : ℝ)⁻¹ * ∑ i : Fin N, (timeTransport φ u (particleFlow ζ β u Z i) +
          inner ℝ (velocityGrad φ u (particleFlow ζ β u Z i)) (newtonForce ζ β (particleFlow ζ β u Z) i)))
        - (∫ u in (0 : ℝ)..t, ∫ z : Phase, (timeTransport φ u z + inner ℝ (E f u z.1) (velocityGrad φ u z)) * f u z)
        - ∫ u in (0 : ℝ)..t, fluctuationPairing f u (linearisedGenerator f φ u) (particleFlow ζ β u Z) := by
    rw [intervalIntegral.integral_sub ((hA.sub hB)) hG, intervalIntegral.integral_sub hA hB]
  unfold sgaRem
  rw [hcongr, hint]
  linarith [hQ]

/-- Joint measurability of `(u,Z) ↦ X_{win u}(Z)`. -/
theorem sgi_X_meas (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (T pad C₀ c₀ K : ℝ) (hT : 0 < T) (hpad : 0 < pad)
    (f φ : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f) (hφ : WeakTest T pad K φ) {N : ℕ} (hN : 2 ≤ N) :
    Measurable (fun p : ℝ × Config N => sgiX ζ β f φ (win_cl T p.1) p.2) := by
  have hN1 : 1 ≤ N := by omega
  have hN0 : 0 < N := by omega
  have hτ : Measurable (fun p : ℝ × Config N => win_cl T p.1) := (win_cl_cont T).measurable.comp measurable_fst
  have hF : Measurable (fun p : ℝ × Config N => particleFlow ζ β (win_cl T p.1) p.2) :=
    (ChaosF.Proofs.tag_flow_meas ζ hζ β hN1).comp (hτ.prodMk measurable_snd)
  have hEj : Measurable (fun q : ℝ × Pos => E f (win_cl T q.1) q.2) := by
    refine measurable_uncurry_of_continuous_of_measurable (u := fun (t : ℝ) (x : Pos) => E f (win_cl T t) x) ?_ ?_
    · intro x
      have h1 : ContinuousOn (fun s => E f s x) (Icc 0 T) :=
        win_E_cont hf hT (p := fun _ => x) continuousOn_const
      exact h1.comp_continuous (win_cl_cont T) (fun t => win_cl_mem hT t)
    · intro t
      exact wrm_E_meas hf (win_cl_win hT hpad t)
  have hvg : Measurable (fun q : ℝ × Phase => velocityGrad φ (win_cl T q.1) q.2) :=
    (win_vg_cont hφ hT hpad).measurable
  have hKJ := win_KJ_meas hf hφ hT hpad
  have hpf : ∀ i : Fin N, Measurable (fun p : ℝ × Config N => particleFlow ζ β (win_cl T p.1) p.2 i) :=
    fun i => (measurable_pi_apply i).comp hF
  have hph : ∀ i : Fin N, Measurable (fun p : ℝ × Config N => ((p.1, particleFlow ζ β (win_cl T p.1) p.2 i) : ℝ × Phase)) :=
    fun i => measurable_fst.prodMk (hpf i)
  have hq : ∀ i : Fin N, Measurable (fun p : ℝ × Config N => ((p.1, (particleFlow ζ β (win_cl T p.1) p.2 i).1) : ℝ × Pos)) :=
    fun i => measurable_fst.prodMk (measurable_fst.comp (hpf i))
  have hsum : Measurable (fun p : ℝ × Config N => ∑ i : Fin N,
      (inner ℝ (velocityGrad φ (win_cl T p.1) (particleFlow ζ β (win_cl T p.1) p.2 i))
          (newtonForce ζ β (particleFlow ζ β (win_cl T p.1) p.2) i)
        - inner ℝ (E f (win_cl T p.1) (particleFlow ζ β (win_cl T p.1) p.2 i).1)
          (velocityGrad φ (win_cl T p.1) (particleFlow ζ β (win_cl T p.1) p.2 i))
        + kernelConvolution (testCurrent f φ (win_cl T p.1)) (particleFlow ζ β (win_cl T p.1) p.2 i).1)) := by
    refine Finset.measurable_sum Finset.univ (fun i _ => ?_)
    have hA : Measurable (fun p : ℝ × Config N => velocityGrad φ (win_cl T p.1) (particleFlow ζ β (win_cl T p.1) p.2 i)) :=
      hvg.comp (hph i)
    have hFi : Measurable (fun p : ℝ × Config N => newtonForce ζ β (particleFlow ζ β (win_cl T p.1) p.2) i) :=
      (sgi_force_meas_i ζ β hζ hN0 i).comp hF
    have hEi : Measurable (fun p : ℝ × Config N => E f (win_cl T p.1) (particleFlow ζ β (win_cl T p.1) p.2 i).1) :=
      hEj.comp (hq i)
    have hKi := hKJ.comp (hq i)
    have hG1 := Measurable.inner (𝕜 := ℝ) hA hFi
    have hG2 := Measurable.inner (𝕜 := ℝ) hEi hA
    have hG3 := hG1.sub hG2
    exact hG3.add hKi
  have hG : Measurable (fun w : ℝ × Phase =>
      kernelConvolution (testCurrent f φ (win_cl T w.1)) w.2.1 * f (win_cl T w.1) w.2) :=
    (hKJ.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul (win_f_cont hf hT hpad).measurable
  have hI := win_int_meas2 hG
  have hIm : Measurable (fun p : ℝ × Config N => ∫ w : Phase,
      kernelConvolution (testCurrent f φ (win_cl T p.1)) w.1 * f (win_cl T p.1) w) := hI.comp measurable_fst
  have hfin := (hsum.const_mul ((N : ℝ)⁻¹)).sub hIm
  unfold sgiX
  exact hfin

/-- Uniform bound of the pathwise integrand on `[0,T]`. -/
theorem sgi_X_bound (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ K : ℝ) (hT : 0 < T)
    (hpad : 0 < pad) (f φ : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f) (hφ : WeakTest T pad K φ)
    {N : ℕ} (hN : 2 ≤ N) :
    ∃ M : ℝ, ∀ u ∈ Icc 0 T, ∀ Z : Config N, |sgiX ζ β f φ u Z| ≤ M := by
  obtain ⟨B0, hB0⟩ : ∃ B0 : ℝ, ∀ t : ℝ, ∀ x : Pos, |kernelConvolution (testCurrent f φ (win_cl T t)) x| ≤ B0 :=
    ⟨_, win_KJ_bound hf hφ hT hpad⟩
  refine ⟨(3 * (N : ℝ) ^ 2 * K + C₀ * K + B0) + B0, fun u hu Z => ?_⟩
  have hwin : u ∈ paddedWindow T pad := sgi_Icc_pad hpad hu
  have hbd := (sgi_grad_bd hpad hφ u hu).2
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hbd 0)
  have hC0 : 0 ≤ C₀ := hf.C_pos.le
  have hB : ∀ x : Pos, ‖kernelConvolution (testCurrent f φ u) x‖ ≤ B0 := fun x => by
    have h := hB0 u x
    rw [win_cl_eq hu] at h
    rw [Real.norm_eq_abs]
    exact h
  have hterm : ∀ i : Fin N,
      ‖inner ℝ (velocityGrad φ u (particleFlow ζ β u Z i)) (newtonForce ζ β (particleFlow ζ β u Z) i)
        - inner ℝ (E f u (particleFlow ζ β u Z i).1) (velocityGrad φ u (particleFlow ζ β u Z i))
        + kernelConvolution (testCurrent f φ u) (particleFlow ζ β u Z i).1‖ ≤
        3 * (N : ℝ) ^ 2 * K + C₀ * K + B0 := by
    intro i
    have h1 : ‖inner ℝ (velocityGrad φ u (particleFlow ζ β u Z i)) (newtonForce ζ β (particleFlow ζ β u Z) i)‖
        ≤ K * (3 * (N : ℝ) ^ 2) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul (hbd _) (sga_force hζ hβ hN _ i) (norm_nonneg _) hK0)
    have h2 : ‖inner ℝ (E f u (particleFlow ζ β u Z i).1) (velocityGrad φ u (particleFlow ζ β u Z i))‖
        ≤ C₀ * K :=
      (norm_inner_le_norm _ _).trans (mul_le_mul (wrm_E_bound hf hwin _) (hbd _) (norm_nonneg _) hC0)
    have h3 := hB (particleFlow ζ β u Z i).1
    have h4 := norm_add_le (inner ℝ (velocityGrad φ u (particleFlow ζ β u Z i)) (newtonForce ζ β (particleFlow ζ β u Z) i)
        - inner ℝ (E f u (particleFlow ζ β u Z i).1) (velocityGrad φ u (particleFlow ζ β u Z i)))
      (kernelConvolution (testCurrent f φ u) (particleFlow ζ β u Z i).1)
    have h5 := norm_sub_le (inner ℝ (velocityGrad φ u (particleFlow ζ β u Z i)) (newtonForce ζ β (particleFlow ζ β u Z) i))
      (inner ℝ (E f u (particleFlow ζ β u Z i).1) (velocityGrad φ u (particleFlow ζ β u Z i)))
    nlinarith
  have hS := sgi_avg_bound (by omega : 0 < N) _ _ hterm
  have hfint : Integrable (f u) volume := (hf.probability u hwin).1
  have hI : ‖∫ z : Phase, kernelConvolution (testCurrent f φ u) z.1 * f u z‖ ≤ B0 := by
    refine (norm_integral_le_of_norm_le (g := fun z : Phase => B0 * f u z) (hfint.const_mul B0) ?_).trans ?_
    · refine ae_of_all _ fun z => ?_
      have hz := hf.positive u hwin z
      rw [norm_mul, Real.norm_eq_abs (f u z), abs_of_pos hz]
      exact mul_le_mul_of_nonneg_right (hB z.1) hz.le
    · rw [MeasureTheory.integral_const_mul, (hf.probability u hwin).2, mul_one]
  unfold sgiX
  rw [← Real.norm_eq_abs]
  exact (norm_sub_le _ _).trans (add_le_add hS hI)

end ChaosF.Proofs
