module

public import ChaosF.Section7.Proofs.PdtB
public import ChaosF.Section7.Proofs.SignedIncrUhat

/-! # The outer path data: times, the variation `Uhat`, and the confidence bookkeeping -/

@[expose] public section

namespace ChaosF.Proofs

open Classical S6 S7 Set MeasureTheory

theorem pdo_times {T te : ℝ} {N jo : ℕ} (hN : 2 ≤ N) (hnI : 1 ≤ nInner T N) (hnA : 1 ≤ nAvg T N)
    (hl : 0 < innerLen T N) (hlh : innerLen T N ≤ scH N) (hO : outerLen T N ≤ sch1 N)
    (hA : avgLen T N ≤ scTau N) (hOeq : outerLen T N = nInner T N * innerLen T N)
    (hte : 0 ≤ te) (hj : jo < nSteps (outerLen T N) te) :
    let α := startOf (avgLen T N) (jo / nAvg T N)
    let θ := endOf (avgLen T N) te (jo / nAvg T N)
    let a := startOf (outerLen T N) jo
    let b := endOf (outerLen T N) te jo
    jo < nSteps (innerLen T N) te ∧ 0 ≤ α ∧ α ≤ a ∧ a ≤ b ∧ b ≤ θ ∧ θ ≤ te ∧ b - a ≤ sch1 N ∧ θ - α ≤ scTau N := by
  have hn0 : (0:ℝ) < nInner T N := by exact_mod_cast hnI
  have hO0 : 0 < outerLen T N := by rw [hOeq]; exact mul_pos hn0 hl
  have hjl : (jo:ℝ) * outerLen T N < te := (lt_div_iff₀ hO0).mp (Nat.lt_ceil.mp hj)
  have hj' : jo * nInner T N < nSteps (innerLen T N) te := by
    refine Nat.lt_ceil.mpr ((lt_div_iff₀ hl).mpr ?_)
    rw [hOeq] at hjl
    push_cast
    rwa [mul_assoc]
  have h := pdt_times (T := T) (te := te) (N := N) (j := jo * nInner T N) hN hnI hnA hl hlh hO hA hOeq hte hj'
  rw [Nat.mul_div_cancel _ (by omega : 0 < nInner T N)] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have he : startOf (innerLen T N) (jo * nInner T N) = startOf (outerLen T N) jo := by
    unfold startOf
    rw [hOeq]; push_cast; ring
  rw [he] at h2 h3 h8
  exact ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) hj', h1, h2, h3.trans h4, h5, h6, h8, h9⟩

theorem pdo_rproj_norm (t : ℝ) (ht : 0 ≤ t) (w : Phase) : ‖rproj t w‖ ≤ t := by
  unfold rproj
  have h0 : 0 ≤ min 1 (t / ‖w‖) := le_min zero_le_one (div_nonneg ht (norm_nonneg _))
  rw [norm_smul, Real.norm_of_nonneg h0]
  rcases (norm_nonneg w).eq_or_lt with h | h
  · rw [← h, mul_zero]; exact ht
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) h.le).trans_eq (div_mul_cancel₀ _ h.ne')

/-- The size of `Uhat` against the radius `ρ`. -/
theorem pdo_numeric (K c : ℝ) (hc : c ≤ 1 / 100) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      K * scTau N * (scGam N * Real.sqrt (charge N * sch1 N)) ≤ (N:ℝ) ^ (-c) * scRho N := by
  have ht := (tendsto_rpow_atTop (show (0:ℝ) < 1/100 by norm_num)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N₀, h⟩ := Filter.eventually_atTop.mp (ht.eventually_ge_atTop K)
  refine ⟨N₀, fun N hN hN2 => ?_⟩
  have hK : K ≤ (N:ℝ) ^ (1/100 : ℝ) := h N hN
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hs : Real.sqrt (charge N * sch1 N) = (N:ℝ) ^ ((-1 - 219583 * eta) / 2) := by
    unfold charge sch1 powScale
    rw [← Real.rpow_neg_one, ← Real.rpow_add hn, Real.sqrt_eq_rpow, ← Real.rpow_mul hn.le]
    congr 1; push_cast; ring
  rw [hs]
  unfold scTau scGam scRho powScale
  rw [mul_assoc, ← Real.rpow_add hn, ← Real.rpow_add hn, ← Real.rpow_add hn]
  refine (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hn.le _)).trans ?_
  rw [← Real.rpow_add hn]
  refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
  norm_num [eta]
  linarith

/-- The variation `Uhat` is small and continuous on the suffix (from `signed_incr_pinc_propagation`). -/
theorem pdo_vary (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ) (c : ℝ) (hc : c ≤ 1 / 100) :
    ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (Λ : ℝ), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → L.Ok F Λ → L.Outer →
      ∀ (Zh Za : Config N),
        (∀ i, ContinuousOn (Uhat F L χ Zh Za i) (Icc L.I.b L.T')) ∧
        ∀ i, ∀ u ∈ Icc L.I.b L.T', ‖Uhat F L χ Zh Za i u‖ ≤ (N : ℝ) ^ (-c) * scRho N := by
  obtain ⟨N₀, hn⟩ := pdo_numeric (1 + Real.exp (max 1 Cf)) c hc
  refine ⟨N₀, fun F N L Λ hN h hL hOut Zh Za => ⟨fun i => ?_, fun i u hu => ?_⟩⟩
  · have hp := h.env.data.pad_pos
    have hθT : F.θ ≤ F.E.T := h.ok.stop
    have h0a : 0 ≤ L.I.a := h.ok.start.trans h.mem.1
    have hw (t : ℝ) (ht : t ∈ Icc L.I.a L.T') : t ∈ paddedWindow F.E.T pad :=
      ⟨by linarith [ht.1], by linarith [ht.2, hL.stop]⟩
    have hb : L.I.b ∈ paddedWindow F.E.T pad := hw _ ⟨hL.order, hL.suffix⟩
    have hφ (z : Phase) : ContinuousOn (fun u => (F.E.φ u L.I.b z).1) (Icc L.I.b L.T') :=
      (show ContinuousOn (fun u => F.E.φ u L.I.b z) (Icc L.I.b L.T') from fun u hu =>
        (h.env.flow.deriv L.I.b hb u (hw u ⟨hL.order.trans hu.1, hu.2⟩) z).continuousAt.continuousWithinAt).fst
    exact (hφ _).sub (hφ _)
  · have h1 := (signed_incr_pinc_propagation L P Bs T pad Cf cf h hL hOut (Za i) (Jhat F L χ Zh i) u hu).1
    have hτ : 0 ≤ scTau N := by unfold scTau powScale; positivity
    have hT0 : 0 ≤ T0 L := by
      unfold T0 scGam powScale Restart.sq
      positivity
    have hJ : ‖Jhat F L χ Zh i‖ ≤ T0 L := pdo_rproj_norm _ hT0 _
    refine h1.trans ((mul_le_mul_of_nonneg_left hJ (mul_nonneg (by positivity) hτ)).trans ?_)
    unfold T0 Restart.sq
    rw [hOut.1]
    exact hn N hN h.two

theorem pdo_sample_union {N : ℕ} {a C₁ C₂ : ℝ} {μ : Measure (Config N)} {G₁ G₂ : Set (Config N)}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (h₁ : SampleGood a C₁ μ G₁) (h₂ : SampleGood a C₂ μ G₂) :
    SampleGood a (C₁ + C₂) μ (G₁ ∩ G₂) := by
  refine ⟨h₁.1.inter h₂.1, ?_⟩
  rw [Set.compl_inter, add_mul, ENNReal.ofReal_add (mul_nonneg hC₁ (Real.exp_pos _).le) (mul_nonneg hC₂ (Real.exp_pos _).le)]
  exact (measure_union_le _ _).trans (add_le_add h₁.2 h₂.2)

theorem pdo_sample_down {N : ℕ} {a b C : ℝ} {μ : Measure (Config N)} {G : Set (Config N)}
    (h : SampleGood a C μ G) (hab : b + 3 ≤ a) (hC : C ≤ 8) (hp : 1 ≤ likelihoodScale N) :
    SampleGood b 1 μ G := by
  refine ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have h8 : (8:ℝ) ≤ Real.exp 3 := by
    have h1 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h3]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 3)
  have he : 8 * Real.exp (-a * likelihoodScale N) ≤ Real.exp (-b * likelihoodScale N) := by
    refine (mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith only [mul_le_mul_of_nonneg_right hab (zero_le_one.trans hp), hp]
  rw [one_mul]
  exact (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le).trans he

end ChaosF.Proofs
