module

public import ChaosF.Final.Proofs.ThcSplit
public import ChaosF.Final.Proofs.ThcM
public import ChaosF.Final.Proofs.ThbSkel
public import ChaosF.Final.Proofs.ThcSpeed
public import ChaosF.Final.Proofs.FbtA
public import ChaosF.Final.Proofs.FbtB

/-! # Stop removal, part A: deterministic time regularity along the Newton flow (`thc_` prefix).

Velocities, the mean speed `thc_meanspeed` and the centred mark `thb_B` are Lipschitz in time along
`particleFlow` on `goodInitial`, with constants polynomial in `N` and uniform in `f`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set RepulsiveChaos
open ChaosF.Proofs

/-- `ε⁻¹ ε⁻¹ ≤ N²` for `ε = N^(-β)`, `β ≤ 1`. -/
lemma thc_eps_inv_sq_le {β : ℝ} (hβ : BetaRange β) {N : ℕ} (hN : 1 ≤ N) :
    (coreRadius β N)⁻¹ * (coreRadius β N)⁻¹ ≤ (N : ℝ) ^ 2 := by
  unfold BetaRange at hβ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have h1 : (coreRadius β N)⁻¹ = (N : ℝ) ^ β := by
    unfold coreRadius
    rw [Real.rpow_neg hN0.le, inv_inv]
  rw [h1]
  calc (N : ℝ) ^ β * (N : ℝ) ^ β = (N : ℝ) ^ (β + β) := (Real.rpow_add hN0 _ _).symm
    _ ≤ (N : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hβ.2])
    _ = (N : ℝ) ^ 2 := Real.rpow_two _

/-- The coupling force is bounded by `2 N²`. -/
lemma thc_force_le {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {β : ℝ} (hβ : BetaRange β) {N : ℕ} (hN : 1 ≤ N) (x : Pos) :
    ‖coreForce ζ (coreRadius β N) x‖ ≤ 2 * (N : ℝ) ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < coreRadius β N := Real.rpow_pos_of_pos hN0 _
  have h := thb_coreForce_le hζ hε x
  linarith [thc_eps_inv_sq_le hβ hN]

/-- The velocity component of the Newton flow has derivative the force. -/
lemma thc_vel_hasDeriv {ζ : ℝ → ℝ} {β : ℝ} {N : ℕ} (Z : Config N) (hZ : Z ∈ goodInitial ζ β) (i : Fin N)
    (s : ℝ) :
    HasDerivAt (fun u => (particleFlow ζ β u Z i).2)
      (CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β s Z) i) s := by
  have h := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_pi.1 (thb_flow_hasDeriv ζ β Z hZ s) i)
  exact h

/-- Velocities move at most `2 N²` per unit time along the Newton flow. -/
lemma thc_vel_lip {ζ : ℝ → ℝ} {β : ℝ} {N : ℕ} (hζ : Cutoff ζ) (hβ : BetaRange β) (hN : 1 ≤ N)
    (Z : Config N) (hZ : Z ∈ goodInitial ζ β) (i : Fin N) {s t : ℝ} (hst : s ≤ t) :
    ‖(particleFlow ζ β t Z i).2 - (particleFlow ζ β s Z i).2‖ ≤ 2 * (N : ℝ) ^ 2 * (t - s) := by
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => (particleFlow ζ β u Z i).2)
    (f' := fun u => CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) (particleFlow ζ β u Z) i)
    (s := Icc s t) (C := 2 * (N : ℝ) ^ 2)
    (fun u _ => (thc_vel_hasDeriv Z hZ i u).hasDerivWithinAt)
    (fun u _ => fbt_force_bound hN (by norm_num) (fun x => thc_force_le hζ hβ hN x) _ i)
    (convex_Icc s t) (left_mem_Icc.2 hst) (right_mem_Icc.2 hst)
  rw [Real.norm_of_nonneg (sub_nonneg.2 hst)] at hmv
  exact hmv

/-- The mean speed moves at most `2 N²` per unit time along the Newton flow. -/
lemma thc_ms_lip {ζ : ℝ → ℝ} {β : ℝ} {N : ℕ} (hζ : Cutoff ζ) (hβ : BetaRange β) (hN : 1 ≤ N)
    (Z : Config N) (hZ : Z ∈ goodInitial ζ β) {s t : ℝ} (hst : s ≤ t) :
    |thc_meanspeed (particleFlow ζ β t Z) - thc_meanspeed (particleFlow ζ β s Z)| ≤
      2 * (N : ℝ) ^ 2 * (t - s) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold thc_meanspeed
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hN0)]
  have hs : |∑ i, (‖(particleFlow ζ β t Z i).2‖ - ‖(particleFlow ζ β s Z i).2‖)| ≤
      ∑ _i : Fin N, 2 * (N : ℝ) ^ 2 * (t - s) :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => (abs_norm_sub_norm_le _ _).trans (thc_vel_lip hζ hβ hN Z hZ i hst))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  calc (N : ℝ)⁻¹ * |∑ i, (‖(particleFlow ζ β t Z i).2‖ - ‖(particleFlow ζ β s Z i).2‖)|
      ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (2 * (N : ℝ) ^ 2 * (t - s))) :=
        mul_le_mul_of_nonneg_left hs (inv_nonneg.2 hN0.le)
    _ = 2 * (N : ℝ) ^ 2 * (t - s) := by field_simp

/-- Kernel bound: `‖U a b‖ ≤ M|a| + M|b|` gives a bound of the doubly centred kernel by the speeds. -/
lemma thc_abs_int_le {μ : Measure Phase} [IsProbabilityMeasure μ] {M c : ℝ}
    (hv : Integrable (fun z : Phase => ‖z.2‖) μ) {g : Phase → ℝ}
    (hg : ∀ b : Phase, ‖g b‖ ≤ M * ‖b.2‖ + c) :
    ‖∫ b, g b ∂μ‖ ≤ M * (∫ a, ‖a.2‖ ∂μ) + c := by
  have hI : Integrable (fun b : Phase => M * ‖b.2‖ + c) μ := (hv.const_mul M).add (integrable_const c)
  have h := norm_integral_le_of_norm_le hI (ae_of_all _ hg)
  rw [integral_add (hv.const_mul M) (integrable_const c), integral_const_mul, integral_const] at h
  simpa using h

lemma thc_cen_bound {μ : Measure Phase} [IsProbabilityMeasure μ] {M : ℝ}
    (hv : Integrable (fun z : Phase => ‖z.2‖) μ) (U : Phase → Phase → ℝ)
    (hU : ∀ a b, ‖U a b‖ ≤ M * ‖a.2‖ + M * ‖b.2‖) (z z' : Phase) :
    ‖centreKernel μ U z z'‖ ≤ 2 * M * ‖z.2‖ + 2 * M * ‖z'.2‖ + 4 * M * (∫ a, ‖a.2‖ ∂μ) := by
  have hin1 : ∀ a : Phase, ‖∫ b, U a b ∂μ‖ ≤ M * ‖a.2‖ + M * (∫ a, ‖a.2‖ ∂μ) := fun a => by
    have h := thc_abs_int_le (μ := μ) hv (c := M * ‖a.2‖) (g := fun b => U a b)
      (fun b => by linarith [hU a b])
    linarith
  have hin2 : ∀ b : Phase, ‖∫ a, U a b ∂μ‖ ≤ M * (∫ a, ‖a.2‖ ∂μ) + M * ‖b.2‖ := fun b =>
    thc_abs_int_le (μ := μ) hv (c := M * ‖b.2‖) (g := fun a => U a b) (fun a => hU a b)
  have hout : ‖∫ a, ∫ b, U a b ∂μ ∂μ‖ ≤ 2 * M * (∫ a, ‖a.2‖ ∂μ) := by
    have h := thc_abs_int_le (μ := μ) hv (c := M * (∫ a, ‖a.2‖ ∂μ)) (g := fun a => ∫ b, U a b ∂μ)
      (fun a => by linarith [hin1 a])
    linarith
  unfold centreKernel
  have e1 := norm_add_le (U z z' - ∫ a, U z a ∂μ - ∫ a, U a z' ∂μ) (∫ a, ∫ b, U a b ∂μ ∂μ)
  have e2 := norm_sub_le (U z z' - ∫ a, U z a ∂μ) (∫ a, U a z' ∂μ)
  have e3 := norm_sub_le (U z z') (∫ a, U z a ∂μ)
  have h1 := hU z z'
  have h2 := hin1 z
  have h3 := hin2 z'
  linarith

/-- The speed is integrable under one mark, with a moment bound uniform in `t`. -/
lemma thc_speed_int {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) (hc : 0 < c)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    Integrable (fun a : Phase => ‖a.2‖) (markLaw f t) := by
  haveI := thb_markLaw_prob hf.toDensData ht
  have hi2 := fbt_sq_integrable hf ht hc
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hi2)
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun a => ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  show ‖a.2‖ ≤ 1 + ‖a.2‖ ^ 2
  nlinarith [sq_nonneg (‖a.2‖ - 1)]

lemma thc_m1_le {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) (hc : 0 < c)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    ∫ a, ‖a.2‖ ∂(markLaw f t) ≤ 1 + (8 / c ^ 2) * thc_K0 C c := by
  haveI := thb_markLaw_prob hf.toDensData ht
  have hi2 := fbt_sq_integrable hf ht hc
  have hI := thc_speed_int hf hc ht
  calc ∫ a, ‖a.2‖ ∂(markLaw f t) ≤ ∫ a, (1 + ‖a.2‖ ^ 2) ∂(markLaw f t) :=
        integral_mono hI ((integrable_const _).add hi2) (fun a => by show ‖a.2‖ ≤ 1 + ‖a.2‖ ^ 2; nlinarith [sq_nonneg (‖a.2‖ - 1)])
    _ = 1 + ∫ a, ‖a.2‖ ^ 2 ∂(markLaw f t) := by
        rw [integral_add (integrable_const _) hi2]; simp
    _ ≤ 1 + (8 / c ^ 2) * thc_K0 C c := by linarith [fbt_sq_moment_le hf ht hc]

lemma thc_pairSum_le {μ : Measure Phase} [IsProbabilityMeasure μ] {N : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hv : Integrable (fun z : Phase => ‖z.2‖) μ) (U : Phase → Phase → ℝ)
    (hU : ∀ a b, ‖U a b‖ ≤ M * ‖a.2‖ + M * ‖b.2‖) (X : Config N) :
    ‖pairSum Finset.univ (centreKernel μ U) X‖ ≤
      2 * (N : ℝ) * (2 * M * (∑ i, ‖(X i).2‖) + 2 * M * N * (∫ a, ‖a.2‖ ∂μ)) := by
  have hm0 : 0 ≤ ∫ a, ‖a.2‖ ∂μ := integral_nonneg fun a => norm_nonneg _
  obtain ⟨A, hA⟩ : ∃ A : Fin N → ℝ, A = fun i => 2 * M * ‖(X i).2‖ + 2 * M * (∫ a, ‖a.2‖ ∂μ) :=
    ⟨_, rfl⟩
  have hA0 : ∀ i, 0 ≤ A i := fun i => by
    rw [hA]
    have := norm_nonneg (X i).2
    positivity
  have hc : ∀ i j : Fin N, ‖centreKernel μ U (X i) (X j)‖ ≤ A i + A j := fun i j => by
    have := thc_cen_bound hv U hU (X i) (X j)
    rw [hA]
    linarith
  unfold pairSum
  have step1 : ∀ i : Fin N, ‖∑ j ∈ Finset.univ.filter (fun j => i < j), centreKernel μ U (X i) (X j)‖ ≤
      ∑ j : Fin N, (A i + A j) := by
    intro i
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun j _ => hc i j) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun j _ _ => add_nonneg (hA0 i) (hA0 j)
  have step2 : ‖∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), centreKernel μ U (X i) (X j)‖ ≤
      ∑ i : Fin N, ∑ j : Fin N, (A i + A j) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => step1 i)
  have h1 : ∀ i : Fin N, ∑ j : Fin N, (A i + A j) = (N : ℝ) * A i + ∑ j, A j := fun i => by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum : ∑ i : Fin N, ∑ j : Fin N, (A i + A j) = 2 * (N : ℝ) * ∑ i, A i := by
    simp only [h1]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  have hsA : ∑ i, A i = 2 * M * (∑ i, ‖(X i).2‖) + 2 * M * N * (∫ a, ‖a.2‖ ∂μ) := by
    simp only [hA]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum]
    ring
  rw [hsA] at hsum
  exact step2.trans (le_of_eq hsum)

lemma thc_B_deriv_bound {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f)
    {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {β : ℝ} (hβ : BetaRange β) {N : ℕ} (hN : 1 ≤ N) (Z : Config N)
    {u : ℝ} (hu : u ∈ paddedWindow T pad) :
    ‖-(charge N) * pairSum Finset.univ
        (centreKernel (markLaw f u) (fun z z' => inner ℝ (z.2 - z'.2) (coreForce ζ (coreRadius β N) (z.1 - z'.1))))
        (particleFlow ζ β u Z)‖ ≤
      8 * (N : ℝ) ^ 3 * (thc_meanspeed (particleFlow ζ β u Z) + (1 + (8 / c ^ 2) * thc_K0 C c)) := by
  have hc : 0 < c := hf.c_pos
  haveI := thb_markLaw_prob hf.toDensData hu
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < coreRadius β N := Real.rpow_pos_of_pos hN0 _
  have hM0 : 0 ≤ 2 * ((coreRadius β N)⁻¹ * (coreRadius β N)⁻¹) := by positivity
  have hMle := thc_eps_inv_sq_le hβ hN
  have hU : ∀ a b : Phase, ‖inner ℝ (a.2 - b.2) (coreForce ζ (coreRadius β N) (a.1 - b.1))‖ ≤
      2 * ((coreRadius β N)⁻¹ * (coreRadius β N)⁻¹) * ‖a.2‖ + 2 * ((coreRadius β N)⁻¹ * (coreRadius β N)⁻¹) * ‖b.2‖ :=
    fun a b => thc_vK_bound hζ hε a b
  have hv := thc_speed_int hf hc hu
  have hP := thc_pairSum_le (μ := markLaw f u) (N := N) hM0 hv _ hU (particleFlow ζ β u Z)
  have hm1 := thc_m1_le hf hc hu
  have hS : 0 ≤ ∑ i, ‖(particleFlow ζ β u Z i).2‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hm0 : 0 ≤ ∫ a, ‖a.2‖ ∂(markLaw f u) := integral_nonneg fun a => norm_nonneg _
  have hNi : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 hN0
  unfold charge
  rw [norm_mul, norm_neg, Real.norm_eq_abs, abs_of_pos hNi]
  set M := 2 * ((coreRadius β N)⁻¹ * (coreRadius β N)⁻¹) with hMdef
  set S := ∑ i, ‖(particleFlow ζ β u Z i).2‖ with hSdef
  set m1 := ∫ a, ‖a.2‖ ∂(markLaw f u) with hm1def
  set P := pairSum Finset.univ (centreKernel (markLaw f u)
        (fun z z' => inner ℝ (z.2 - z'.2) (coreForce ζ (coreRadius β N) (z.1 - z'.1)))) (particleFlow ζ β u Z)
    with hPdef
  have hMle' : M ≤ 2 * (N : ℝ) ^ 2 := by rw [hMdef]; linarith
  have hPM : (N : ℝ)⁻¹ * ‖P‖ ≤ (N : ℝ)⁻¹ * (2 * (N : ℝ) * (2 * M * S + 2 * M * N * m1)) :=
    mul_le_mul_of_nonneg_left hP hNi.le
  have hkey : (N : ℝ)⁻¹ * (2 * (N : ℝ) * (2 * M * S + 2 * M * N * m1)) = 4 * M * S + 4 * M * N * m1 := by
    field_simp
    ring
  have hMS : M * S ≤ 2 * (N : ℝ) ^ 2 * S := mul_le_mul_of_nonneg_right hMle' hS
  have hMN : M * N * m1 ≤ 2 * (N : ℝ) ^ 2 * N * m1 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMle' hN0.le) hm0
  have hms : (N : ℝ) ^ 3 * thc_meanspeed (particleFlow ζ β u Z) * 8 = 8 * (N : ℝ) ^ 2 * S := by
    unfold thc_meanspeed
    rw [← hSdef]
    field_simp
  have h8 : 8 * (N : ℝ) ^ 3 * m1 ≤ 8 * (N : ℝ) ^ 3 * (1 + (8 / c ^ 2) * thc_K0 C c) :=
    mul_le_mul_of_nonneg_left hm1 (by positivity)
  have hexp : 8 * (N : ℝ) ^ 3 * (thc_meanspeed (particleFlow ζ β u Z) + (1 + (8 / c ^ 2) * thc_K0 C c)) =
      (N : ℝ) ^ 3 * thc_meanspeed (particleFlow ζ β u Z) * 8 + 8 * (N : ℝ) ^ 3 * (1 + (8 / c ^ 2) * thc_K0 C c) := by
    ring
  have hN3 : 0 ≤ (N : ℝ) ^ 3 := by positivity
  have hSN : 8 * (N : ℝ) ^ 2 * S ≥ 0 := by positivity
  nlinarith [hPM, hkey, hMS, hMN, hms, h8, hexp, hm1]

/-- Time regularity of the centred mark along the flow: if the mean speed is at most `W` on `[s,t]`,
then `|B_t - B_s| <= 8 N³ (W + m₁) (t - s)` with the uniform speed moment `m₁`. -/
lemma thc_B_lip {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f)
    {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {β : ℝ} (hβ : BetaRange β) {N : ℕ} (hN : 1 ≤ N) (Z : Config N)
    (hZ : Z ∈ goodInitial ζ β) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (W : ℝ)
    (hW : ∀ u ∈ Icc s t, thc_meanspeed (particleFlow ζ β u Z) ≤ W) :
    |thb_B ζ (coreRadius β N) f t (particleFlow ζ β t Z) - thb_B ζ (coreRadius β N) f s (particleFlow ζ β s Z)| ≤
      8 * (N : ℝ) ^ 3 * (W + (1 + (8 / c ^ 2) * thc_K0 C c)) * (t - s) := by
  have hpad := hf.pad_pos
  have hT := hf.T_pos
  have hmem : ∀ u ∈ Icc s t, u ∈ paddedWindow T pad := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hder : ∀ u ∈ Icc s t, HasDerivWithinAt
      (fun r => thb_B ζ (coreRadius β N) f r (particleFlow ζ β r Z))
      (-(charge N) * pairSum Finset.univ (centreKernel (markLaw f u)
        (fun z z' => inner ℝ (z.2 - z'.2) (coreForce ζ (coreRadius β N) (z.1 - z'.1)))) (particleFlow ζ β u Z))
      (Icc s t) u :=
    fun u hu => (thb_B_deriv hf.toBaseData hζ Z hZ (hmem u hu)).hasDerivWithinAt
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => thb_B ζ (coreRadius β N) f r (particleFlow ζ β r Z))
    (f' := fun u => -(charge N) * pairSum Finset.univ (centreKernel (markLaw f u)
        (fun z z' => inner ℝ (z.2 - z'.2) (coreForce ζ (coreRadius β N) (z.1 - z'.1)))) (particleFlow ζ β u Z))
    (s := Icc s t) (C := 8 * (N : ℝ) ^ 3 * (W + (1 + (8 / c ^ 2) * thc_K0 C c)))
    hder
    (fun u hu => by
      have h1 := thc_B_deriv_bound hf hζ hβ hN Z (hmem u hu)
      have h2 := hW u hu
      have h3 : 8 * (N : ℝ) ^ 3 * (thc_meanspeed (particleFlow ζ β u Z) + (1 + (8 / c ^ 2) * thc_K0 C c)) ≤
          8 * (N : ℝ) ^ 3 * (W + (1 + (8 / c ^ 2) * thc_K0 C c)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith)
    (convex_Icc s t) (left_mem_Icc.2 hst) (right_mem_Icc.2 hst)
  rw [Real.norm_of_nonneg (sub_nonneg.2 hst)] at hmv
  exact hmv

end ChaosF
