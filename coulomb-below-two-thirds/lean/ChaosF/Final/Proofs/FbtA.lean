module

public import ChaosF.Final.Proofs.FbtL

/-! # Thermal main bound, part A: pointwise bounds on the likelihood (`fbt_` prefix).

For `ThermalData γ T pad C c` the score is only bounded by `C + |γ| |v|` (`thermal_score_derivatives`).
Here: the rate bound, the velocity bound along the flow, the derivative of `Λ` for a general force `K`, and the
pointwise bound `|Λ_t(Z)| ≤ T · rate · (N + Σ|v_i| + ...)` on the good set. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set RepulsiveChaos
open ChaosF ChaosF.BarrierProofs

/-- The score of thermal data grows at most linearly in the velocity. -/
lemma fbt_score_bound {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (z : Phase) :
    ‖score f t z‖ ≤ C + |γ| * ‖z.2‖ := by
  have h := hf.thermal_score_derivatives t ht z 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero] at h
  have h1 : ‖score f t z - γ • z.2‖ ≤ C := h
  calc ‖score f t z‖ = ‖(score f t z - γ • z.2) + γ • z.2‖ := by rw [sub_add_cancel]
    _ ≤ ‖score f t z - γ • z.2‖ + ‖γ • z.2‖ := norm_add_le _ _
    _ ≤ C + |γ| * ‖z.2‖ := by rw [norm_smul, Real.norm_eq_abs]; linarith

/-- The field is bounded by `C` on the padded window. -/
lemma fbt_field_bound {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (x : Pos) : ‖E f t x‖ ≤ C := by
  have h := hf.field_derivatives t ht (x, 0) 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero] at h
  exact h

/-- The force `F_i = q ∑_{j≠i} K(X_i - X_j)` is bounded by `C₁ N²`. -/
lemma fbt_force_bound {K : Pos → Pos} {N : ℕ} {C₁ : ℝ} (hN : 1 ≤ N) (hC₁ : 0 ≤ C₁)
    (hK : ∀ x, ‖K x‖ ≤ C₁ * (N : ℝ) ^ 2) (Z : Config N) (i : Fin N) :
    ‖CoulombCutoff.particleForce K Z i‖ ≤ C₁ * (N : ℝ) ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold CoulombCutoff.particleForce
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hN0.le)]
  have hs : ‖∑ j ∈ Finset.univ.erase i, K ((Z i).1 - (Z j).1)‖ ≤ (N : ℝ) * (C₁ * (N : ℝ) ^ 2) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ => hK _).trans ?_)
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin N))) (a := i)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  calc (N : ℝ)⁻¹ * ‖∑ j ∈ Finset.univ.erase i, K ((Z i).1 - (Z j).1)‖
      ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (C₁ * (N : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hs (inv_nonneg.2 hN0.le)
    _ = C₁ * (N : ℝ) ^ 2 := by field_simp

/-- **Rate bound (thermal)**: `|Λ̇_t(Z)| ≤ (C+|γ|)(C₁N²+C)(N + Σ_i |v_i|)`. -/
theorem fbt_rate_bound {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {K : Pos → Pos}
    {N : ℕ} {C₁ : ℝ} (hN : 1 ≤ N) (hC₁ : 0 ≤ C₁) (hK : ∀ x, ‖K x‖ ≤ C₁ * (N : ℝ) ^ 2) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (Z : Config N) :
    |General.likelihoodRate K f t Z| ≤
      (C + |γ|) * (C₁ * (N : ℝ) ^ 2 + C) * ((N : ℝ) + ∑ i, ‖(Z i).2‖) := by
  have hterm : ∀ i : Fin N, |inner ℝ (score f t (Z i)) (CoulombCutoff.particleForce K Z i - E f t (Z i).1)| ≤
      (C + |γ|) * (C₁ * (N : ℝ) ^ 2 + C) * (1 + ‖(Z i).2‖) := by
    intro i
    have hs := fbt_score_bound hf ht (Z i)
    have hF := fbt_force_bound hN hC₁ hK Z i
    have hE := fbt_field_bound hf ht (Z i).1
    have hd : ‖CoulombCutoff.particleForce K Z i - E f t (Z i).1‖ ≤ C₁ * (N : ℝ) ^ 2 + C :=
      (norm_sub_le _ _).trans (add_le_add hF hE)
    have hpos : 0 ≤ C₁ * (N : ℝ) ^ 2 + C := by
      have := hf.C_pos
      have : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
      nlinarith
    have hv : 0 ≤ ‖(Z i).2‖ := norm_nonneg _
    have hab : 0 ≤ |γ| := abs_nonneg γ
    have hC0 : 0 ≤ C := hf.C_pos.le
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h1 : ‖score f t (Z i)‖ ≤ (C + |γ|) * (1 + ‖(Z i).2‖) := by
      refine hs.trans ?_
      nlinarith
    exact (mul_le_mul h1 hd (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  unfold General.likelihoodRate
  calc |∑ i, inner ℝ (score f t (Z i)) (CoulombCutoff.particleForce K Z i - E f t (Z i).1)|
      ≤ ∑ i, |inner ℝ (score f t (Z i)) (CoulombCutoff.particleForce K Z i - E f t (Z i).1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin N, (C + |γ|) * (C₁ * (N : ℝ) ^ 2 + C) * (1 + ‖(Z i).2‖) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = (C + |γ|) * (C₁ * (N : ℝ) ^ 2 + C) * ((N : ℝ) + ∑ i, ‖(Z i).2‖) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        simp

/-- The initial configuration is the flow at time `0` on the good set. -/
lemma fbt_flow_zero {K : Pos → Pos} {N : ℕ} {Z : Config N} (hZ : Z ∈ General.goodInitial K) :
    General.flow K 0 Z = Z := by
  unfold General.flow
  rw [dif_pos hZ]
  exact (Classical.choose_spec hZ).1

/-- **Velocity along the flow**: `|v_i(u)| ≤ |v_i(0)| + u C₁N²` for `u ≥ 0` on the good set. -/
theorem fbt_flow_speed {K : Pos → Pos} {N : ℕ} {C₁ : ℝ} (hN : 1 ≤ N) (hC₁ : 0 ≤ C₁)
    (hK : ∀ x, ‖K x‖ ≤ C₁ * (N : ℝ) ^ 2) {Z : Config N} (hZ : Z ∈ General.goodInitial K) (i : Fin N)
    {u : ℝ} (hu : 0 ≤ u) :
    ‖(General.flow K u Z i).2‖ ≤ ‖(Z i).2‖ + u * (C₁ * (N : ℝ) ^ 2) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun r => (General.flow K r Z i).2)
      (CoulombCutoff.particleForce K (General.flow K s Z) i) s := by
    intro s
    have h := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt s (lk_ld_flow_hasDerivAt hZ s i)
    exact h
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => (General.flow K r Z i).2) (f' := fun s => CoulombCutoff.particleForce K (General.flow K s Z) i)
    (s := Icc 0 u) (C := C₁ * (N : ℝ) ^ 2)
    (fun s _ => (hd s).hasDerivWithinAt)
    (fun s _ => fbt_force_bound hN hC₁ hK _ i)
    (convex_Icc 0 u) (left_mem_Icc.2 hu) (right_mem_Icc.2 hu)
  have h2 : ‖(General.flow K u Z i).2 - (General.flow K 0 Z i).2‖ ≤ u * (C₁ * (N : ℝ) ^ 2) := by
    have h := hmv
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hu, mul_comm] at h
    simpa using h
  rw [fbt_flow_zero hZ] at h2
  have h3 := norm_le_insert' (General.flow K u Z i).2 (Z i).2
  linarith

/-- The derivative of `Λ` along the flow, for a general force (copy of `thc_likelihood_derivative`). -/
theorem fbt_lik_deriv {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {K : Pos → Pos}
    (hK : General.FlowKernel K) {N : ℕ} (hN : 1 ≤ N) (Z : Config N) (hZ : Z ∈ General.goodInitial K) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun u => General.likelihood K f u Z) (General.likelihoodRate K f t (General.flow K t Z)) t := by
  have hgrp := (bf_flow_general K hK N hN).2.2.2.2.1
  have hpad : t ∈ paddedWindow T pad :=
    ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  have hsum : HasDerivAt (fun u => ∑ i, Real.log (f u (General.flow K u Z i)))
      (∑ i, -inner ℝ (score f t (General.flow K t Z i))
        (CoulombCutoff.particleForce K (General.flow K t Z) i - E f t (General.flow K t Z i).1)) t := by
    have h := HasDerivAt.sum (u := (Finset.univ : Finset (Fin N)))
      (A := fun i u => Real.log (f u (General.flow K u Z i)))
      (A' := fun i => -inner ℝ (score f t (General.flow K t Z i))
        (CoulombCutoff.particleForce K (General.flow K t Z) i - E f t (General.flow K t Z i).1))
      (fun i _ => thc_logf_hasDerivAt hf hpad (fun u => General.flow K u Z i)
        (CoulombCutoff.particleForce K (General.flow K t Z) i)
        (lk_ld_flow_hasDerivAt hZ t i))
    convert h using 1
    funext u
    simp [Finset.sum_apply]
  have hev : (fun u => General.likelihood K f u Z) =ᶠ[nhds t]
      (fun u => Real.log (∏ i, f 0 (Z i)) - ∑ i, Real.log (f u (General.flow K u Z i))) := by
    filter_upwards [(show IsOpen (paddedWindow T pad) from isOpen_Ioo).mem_nhds hpad] with u hu
    exact thc_lk_eq hf hgrp hZ hu
  have hfin := ((hasDerivAt_const t (Real.log (∏ i, f 0 (Z i)))).sub hsum).congr_of_eventuallyEq hev
  convert hfin using 1
  unfold General.likelihoodRate
  simp [Finset.sum_neg_distrib]

/-- `Λ_0 = 0` for every initial configuration. -/
lemma fbt_lik_zero {K : Pos → Pos} (hK : General.FlowKernel K) {N : ℕ} (hN : 1 ≤ N) {f : ℝ → Phase → ℝ}
    (Z : Config N) : General.likelihood K f 0 Z = 0 :=
  lk_ld_zero (bf_flow_general K hK N hN).2.2.2.2.1 Z

/-- **Likelihood bound (thermal)**: on the good set, for `t ∈ [0,T]`,
`|Λ_t(Z)| ≤ T · Q · (N + Σ_i |v_i| + N T C₁ N²)` with `Q = (C+|γ|)(C₁N²+C)`. -/
theorem fbt_lik_bound {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {K : Pos → Pos}
    (hK : General.FlowKernel K) (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hKb : ∀ x, ‖K x‖ ≤ C₁ * (N : ℝ) ^ 2) {Z : Config N} (hZ : Z ∈ General.goodInitial K) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    |General.likelihood K f t Z| ≤
      T * ((C + |γ|) * (C₁ * (N : ℝ) ^ 2 + C) *
        ((N : ℝ) + (∑ i, ‖(Z i).2‖ + N * (T * (C₁ * (N : ℝ) ^ 2))))) := by
  have hsub : Icc 0 T ⊆ paddedWindow T pad := fun u hu => ⟨by linarith [hu.1, hf.pad_pos], by linarith [hu.2, hf.pad_pos]⟩
  have hBnd : ∀ u ∈ Icc 0 T, ‖General.likelihoodRate K f u (General.flow K u Z)‖ ≤
      (C + |γ|) * (C₁ * (N : ℝ) ^ 2 + C) *
        ((N : ℝ) + (∑ i, ‖(Z i).2‖ + N * (T * (C₁ * (N : ℝ) ^ 2)))) := by
    intro u hu
    rw [Real.norm_eq_abs]
    refine (fbt_rate_bound hf hN hC₁ hKb (hsub hu) (General.flow K u Z)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by have := hf.C_pos; positivity)
    have hsp : ∑ i, ‖(General.flow K u Z i).2‖ ≤ ∑ i, (‖(Z i).2‖ + T * (C₁ * (N : ℝ) ^ 2)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := fbt_flow_speed hN hC₁ hKb hZ i hu.1
      have h2 : u * (C₁ * (N : ℝ) ^ 2) ≤ T * (C₁ * (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hu.2 (mul_nonneg hC₁ (by positivity))
      linarith
    have hsp2 : ∑ i : Fin N, (‖(Z i).2‖ + T * (C₁ * (N : ℝ) ^ 2)) =
        ∑ i, ‖(Z i).2‖ + N * (T * (C₁ * (N : ℝ) ^ 2)) := by
      rw [Finset.sum_add_distrib]
      simp
    linarith
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => General.likelihood K f u Z) (f' := fun u => General.likelihoodRate K f u (General.flow K u Z))
    (s := Icc 0 T) (C := (C + |γ|) * (C₁ * (N : ℝ) ^ 2 + C) *
        ((N : ℝ) + (∑ i, ‖(Z i).2‖ + N * (T * (C₁ * (N : ℝ) ^ 2)))))
    (fun u hu => (fbt_lik_deriv hf hK hN Z hZ hu).hasDerivWithinAt)
    (fun u hu => hBnd u hu)
    (convex_Icc 0 T) (left_mem_Icc.2 hT.le) ht
  rw [fbt_lik_zero hK hN Z, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1] at hmv
  have hR : 0 ≤ (C + |γ|) * (C₁ * (N : ℝ) ^ 2 + C) *
        ((N : ℝ) + (∑ i, ‖(Z i).2‖ + N * (T * (C₁ * (N : ℝ) ^ 2)))) := by
    have := hf.C_pos
    have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have : (0 : ℝ) ≤ ∑ i, ‖(Z i).2‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    positivity
  have h5 : t * ((C + |γ|) * (C₁ * (N : ℝ) ^ 2 + C) *
        ((N : ℝ) + (∑ i, ‖(Z i).2‖ + N * (T * (C₁ * (N : ℝ) ^ 2))))) ≤
      T * ((C + |γ|) * (C₁ * (N : ℝ) ^ 2 + C) *
        ((N : ℝ) + (∑ i, ‖(Z i).2‖ + N * (T * (C₁ * (N : ℝ) ^ 2))))) := by
    have := mul_le_mul_of_nonneg_right ht.2 hR
    linarith
  linarith [hmv, h5]

end ChaosF.Proofs
