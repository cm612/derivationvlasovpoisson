module

public import ChaosF.Final.Proofs.SgaDefs
public import ChaosF.Final.Proofs.WeaInt5
public import ChaosF.Final.Proofs.TagCore

/-! # Job A-R: measurability and continuity of the remainder `R_t` (prefix `sga_`)

* `sga_tT_meas`, `sga_L_meas`: joint measurability of `(u,z) |-> L_f phi_{win_cl u} z` (clamped time).
* `sga_H_meas`, `sga_tint_meas`: measurability in `Z` of the time integral `int_0^t <nu_u, L phi_u>(Z(u)) du`.
* `sga_F_meas`: `Z |-> sgaRem`-type expression `<nu_t, phi_t> - <nu_0, phi_0> - int_0^t ...` is measurable.
* `sga_F_cont`: for fixed `Z`, `s |-> <nu_s, phi_s> - <nu_0, phi_0> - int_0^s ...` is continuous on `[0,T]`.
* `sga_gauss_int`: integrability of the Gaussian-exponential majorant on `Phase`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

theorem sga_gauss_int {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : Phase => Real.exp (-(c * ‖z.1‖)) * Real.exp (-(c * ‖z.2‖))) := by
  have hE : Integrable (fun x : Pos => Real.exp (-(c * ‖x‖))) := CoulombCutoff.integrable_exp_neg_const_mul_norm hc
  rw [Measure.volume_eq_prod]
  exact hE.mul_prod hE

theorem sga_win_mem {T pad : ℝ} (hT : 0 < T) (hpad : 0 < pad) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
    s ∈ paddedWindow T pad :=
  ⟨by linarith [hs.1, hpad], by linarith [hs.2, hpad]⟩

theorem sga_tT_meas {T pad K : ℝ} {φ : ℝ → Phase → ℝ} (hφ : WeakTest T pad K φ) (hT : 0 < T) (hpad : 0 < pad) :
    Measurable (fun p : ℝ × Phase => timeTransport φ (win_cl T p.1) p.2) := by
  have hS : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  have hD : ContinuousOn (fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2)) (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    hφ.time_C1.continuousOn_fderiv_of_isOpen hS le_rfl
  have hm : ∀ q : ℝ × Phase, (win_cl T q.1, q.2) ∈ paddedWindow T pad ×ˢ (univ : Set Phase) :=
    fun q => ⟨win_cl_win hT hpad q.1, mem_univ _⟩
  have hc : Continuous (fun q : ℝ × Phase =>
      fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (win_cl T q.1, q.2)) :=
    hD.comp_continuous (((win_cl_cont T).comp continuous_fst).prodMk continuous_snd) hm
  have hvec : Continuous (fun q : ℝ × Phase => ((1 : ℝ), (q.2.2, (0 : Pos)))) :=
    continuous_const.prodMk ((continuous_snd.comp continuous_snd).prodMk continuous_const)
  exact (hc.clm_apply hvec).measurable

set_option maxHeartbeats 400000 in
theorem sga_L_meas {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) (hφ : WeakTest T pad K φ)
    (hT : 0 < T) (hpad : 0 < pad) :
    Measurable (fun p : ℝ × Phase => linearisedGenerator f φ (win_cl T p.1) p.2) := by
  have hEj : Measurable (fun q : ℝ × Pos => E f (win_cl T q.1) q.2) := by
    refine measurable_uncurry_of_continuous_of_measurable (u := fun (t : ℝ) (x : Pos) => E f (win_cl T t) x) ?_ ?_
    · intro x
      have h1 : ContinuousOn (fun s => E f s x) (Icc 0 T) :=
        win_E_cont hf hT (p := fun _ => x) continuousOn_const
      exact h1.comp_continuous (win_cl_cont T) (fun t => win_cl_mem hT t)
    · intro t
      exact wrm_E_meas hf (win_cl_win hT hpad t)
  have h1 := sga_tT_meas hφ hT hpad
  have hA : Measurable (fun p : ℝ × Phase => E f (win_cl T p.1) p.2.1) :=
    hEj.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hB : Measurable (fun p : ℝ × Phase => velocityGrad φ (win_cl T p.1) p.2) :=
    (win_vg_cont hφ hT hpad).measurable
  have h2 := Measurable.inner (𝕜 := ℝ) hA hB
  have hm1 : Measurable (fun p : ℝ × Phase => ((p.1, p.2.1) : ℝ × Pos)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have h3 := (win_KJ_meas hf hφ hT hpad).comp hm1
  have h4 := (h1.add h2).sub h3
  unfold linearisedGenerator
  exact h4

set_option maxHeartbeats 400000 in
theorem sga_H_meas {ζ : ℝ → ℝ} (hζ : Cutoff ζ) (β : ℝ) {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) (hφ : WeakTest T pad K φ) (hT : 0 < T) (hpad : 0 < pad) {N : ℕ} (hN : 1 ≤ N) :
    Measurable (fun p : ℝ × Config N => fluctuationPairing f (win_cl T p.1)
      (fun z => linearisedGenerator f φ (win_cl T p.1) z) (particleFlow ζ β p.1 p.2)) := by
  have hL := sga_L_meas hf hφ hT hpad
  have hF := ChaosF.Proofs.tag_flow_meas ζ hζ β hN
  have hfc := (win_f_cont hf hT hpad).measurable
  have hG := hL.mul hfc
  have hI := win_int_meas2 hG
  have hsum : Measurable (fun p : ℝ × Config N => ∑ i : Fin N,
      linearisedGenerator f φ (win_cl T p.1) (particleFlow ζ β p.1 p.2 i)) :=
    Finset.measurable_sum Finset.univ (fun i _ => hL.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp hF)))
  have hI2 : Measurable (fun p : ℝ × Config N => ∫ w : Phase,
      linearisedGenerator f φ (win_cl T p.1) w * f (win_cl T p.1) w) := hI.comp measurable_fst
  have hfin := (hsum.const_mul ((N : ℝ)⁻¹)).sub hI2
  have hfe : (fun p : ℝ × Config N => fluctuationPairing f (win_cl T p.1)
      (fun z => linearisedGenerator f φ (win_cl T p.1) z) (particleFlow ζ β p.1 p.2)) =
      fun p => (N : ℝ)⁻¹ * ∑ i : Fin N, linearisedGenerator f φ (win_cl T p.1) (particleFlow ζ β p.1 p.2 i)
        - ∫ w : Phase, linearisedGenerator f φ (win_cl T p.1) w * f (win_cl T p.1) w := rfl
  rw [hfe]
  exact hfin

set_option maxHeartbeats 400000 in
theorem sga_tint_meas {ζ : ℝ → ℝ} (hζ : Cutoff ζ) (β : ℝ) {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) (hφ : WeakTest T pad K φ) (hT : 0 < T) (hpad : 0 < pad) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Measurable (fun Z : Config N => ∫ u in (0 : ℝ)..t,
      fluctuationPairing f u (linearisedGenerator f φ u) (particleFlow ζ β u Z)) := by
  have hm := (sga_H_meas hζ β hf hφ hT hpad hN).comp (measurable_snd.prodMk measurable_fst)
  have hs := hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) t))
  have heq : (fun Z : Config N => ∫ u in (0 : ℝ)..t,
      fluctuationPairing f u (linearisedGenerator f φ u) (particleFlow ζ β u Z)) =
      fun Z => ∫ u in Ioc (0 : ℝ) t, fluctuationPairing f (win_cl T u)
        (fun z => linearisedGenerator f φ (win_cl T u) z) (particleFlow ζ β u Z) := by
    funext Z
    rw [intervalIntegral.integral_of_le ht.1]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    simp only
    rw [win_cl_eq ⟨hu.1.le, hu.2.trans ht.2⟩]
  rw [heq]
  exact hs.measurable

set_option maxHeartbeats 400000 in
theorem sga_F_meas {ζ : ℝ → ℝ} (hζ : Cutoff ζ) (β : ℝ) {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) (hφ : WeakTest T pad K φ) (hT : 0 < T) (hpad : 0 < pad) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    Measurable (fun Z : Config N => fluctuationPairing f s (φ s) (particleFlow ζ β s Z)
      - fluctuationPairing f 0 (φ 0) Z
      - ∫ u in (0 : ℝ)..s, fluctuationPairing f u (linearisedGenerator f φ u) (particleFlow ζ β u Z)) := by
  have hF := ChaosF.Proofs.tag_flow_meas ζ hζ β hN
  have hFs : Measurable (fun Z : Config N => particleFlow ζ β s Z) := hF.comp (measurable_const.prodMk measurable_id)
  have hw0 : (0 : ℝ) ∈ paddedWindow T pad := sga_win_mem hT hpad 0 ⟨le_rfl, hT.le⟩
  have hws : s ∈ paddedWindow T pad := sga_win_mem hT hpad s hs
  have hφs : Measurable (φ s) := ((hφ.smooth_phase s hws).continuous).measurable
  have hφ0 : Measurable (φ 0) := ((hφ.smooth_phase 0 hw0).continuous).measurable
  have h1 : Measurable (fun Z : Config N => (N : ℝ)⁻¹ * ∑ i, φ s (particleFlow ζ β s Z i)) :=
    (Finset.measurable_sum _ fun i _ => hφs.comp ((measurable_pi_apply i).comp hFs)).const_mul _
  have h2 : Measurable (fun Z : Config N => (N : ℝ)⁻¹ * ∑ i, φ 0 (Z i)) :=
    (Finset.measurable_sum _ fun i _ => hφ0.comp (measurable_pi_apply i)).const_mul _
  have h3 := sga_tint_meas hζ β hf hφ hT hpad hN hs
  unfold fluctuationPairing
  exact ((h1.sub measurable_const).sub (h2.sub measurable_const)).sub h3

set_option maxHeartbeats 400000 in
theorem sga_F_cont (ζ : ℝ → ℝ) (β : ℝ) {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) (hφ : WeakTest T pad K φ) (hT : 0 < T) (hpad : 0 < pad) {N : ℕ} (Z : Config N) :
    ContinuousOn (fun s => fluctuationPairing f s (φ s) (particleFlow ζ β s Z)
      - fluctuationPairing f 0 (φ 0) Z
      - ∫ u in (0 : ℝ)..s, fluctuationPairing f u (linearisedGenerator f φ u) (particleFlow ζ β u Z)) (Icc 0 T) := by
  have hwin : ∀ s ∈ Icc (0 : ℝ) T, s ∈ paddedWindow T pad := fun s hs => sga_win_mem hT hpad s hs
  have hΦ : ContinuousOn (fun p : ℝ × Phase => φ p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    hφ.time_C1.continuousOn
  have hΨ : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    hf.smooth.continuousOn
  have hmapsS : ∀ z : Phase, MapsTo (fun s : ℝ => (s, z)) (Icc 0 T) (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    fun z s hs => ⟨hwin s hs, mem_univ _⟩
  -- (a1) the empirical part
  have ha1 : ContinuousOn (fun s => (N : ℝ)⁻¹ * ∑ i, φ s (particleFlow ζ β s Z i)) (Icc 0 T) := by
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => ?_)
    have hγ : Continuous (fun s => particleFlow ζ β s Z i) :=
      (continuous_apply i).comp (ChaosF.Proofs.tag_flow_cont ζ β Z)
    have hm : MapsTo (fun s => (s, particleFlow ζ β s Z i)) (Icc 0 T)
        (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
      fun s hs => ⟨hwin s hs, mem_univ _⟩
    exact hΦ.comp (continuous_id.prodMk hγ).continuousOn hm
  -- (a2) the density part
  have ha2 : ContinuousOn (fun s => ∫ z : Phase, φ s z * f s z) (Icc 0 T) := by
    refine continuousOn_of_dominated (bound := fun z : Phase => K * (C * (Real.exp (-(c * ‖z.1‖)) *
        Real.exp (-(c * ‖z.2‖)))))
        ?_ ?_ (((sga_gauss_int hf.c_pos).const_mul (K * C)).congr (ae_of_all _ fun z => by ring)) ?_
    · intro s hs
      have hw := hwin s hs
      exact (((hφ.smooth_phase s hw).continuous).measurable.mul
        ((wc2b_cd hf hw).continuous.measurable)).aestronglyMeasurable
    · intro s hs
      have hw := hwin s hs
      refine ae_of_all _ fun z => ?_
      have h1 : ‖φ s z‖ ≤ K := by
        have h := hφ.bounded s hw z 0 (by norm_num)
        rwa [norm_iteratedFDeriv_zero] at h
      have h2 := wcb_rho_pt hf hw z
      rw [norm_mul]
      exact mul_le_mul h1 h2 (norm_nonneg _) hφ.K_pos.le
    · refine ae_of_all _ fun z => ?_
      have hc : Continuous (fun s : ℝ => (s, z)) := continuous_id.prodMk continuous_const
      have hφc : ContinuousOn (fun s => φ s z) (Icc 0 T) := hΦ.comp hc.continuousOn (hmapsS z)
      have hfc : ContinuousOn (fun s => f s z) (Icc 0 T) := hΨ.comp hc.continuousOn (hmapsS z)
      exact hφc.mul hfc
  -- (b) the time integral
  have hIv := win_pair_ii hf hφ hT hpad (N := N) (γ := fun t => particleFlow ζ β t Z) (ChaosF.Proofs.tag_flow_cont ζ β Z) T
    ⟨hT.le, le_rfl⟩
  have hIcc : IntegrableOn (fun u => fluctuationPairing f u (linearisedGenerator f φ u) (particleFlow ζ β u Z))
      (uIcc 0 T) volume := by
    rw [uIcc_of_le hT.le]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).1 hIv
  have hb := continuousOn_primitive_interval (a := (0 : ℝ)) (b := T) hIcc
  rw [uIcc_of_le hT.le] at hb
  -- the empirical part at time 0 is constant
  unfold fluctuationPairing
  exact (((ha1.sub ha2).sub continuousOn_const).sub hb)
