module

public import ChaosF.Section7.Proofs.SignedIncrRestorePointEnvelope
public import ChaosF.Section7.Proofs.SignedIncrRestoreWorkSupport
public import ChaosF.Section7.Proofs.SignedIncrKernelMeasurable
public import ChaosF.Section7.Proofs.SignedIncrCoarseWindow

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal NNReal RealInnerProductSpace

set_option maxHeartbeats 650000 in
/-- Integrate the six-test envelope only over the coarse visit,
uniformly over the two frozen offset arrays. -/
theorem signed_restore_time_envelope {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (Zh : Config N) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) (hP : F.P.Ok) {Λ : ℝ} (hL : L.Ok F Λ)
    (i j : Fin N) (ξ η : Fin N → Pos) (hξ : ∀ k, ‖ξ k‖ ≤ 1) (hη : ∀ k, ‖η k‖ ≤ 1)
    (K : ℝ≥0) (hK : LipschitzWith K F.P.ω) (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hR : 0 < scRf N) (hb : 0 < scBf N) (hb₁ : scBf N ≤ 1)
    (hspace : 8*scRf N ≤ scBf N) (hvel : 2*Cf*scTau N ≤ scBf N/2)
    (hspeed : scBf N/2 ≤ ‖(F.rel L.I.a Zh i j F.α).2‖)
    (hερ : F.E.ε N ≤ scRho N) (hρ : scRho N ≤ scRf N/2)
    (H₁ H₂ H₃ : Pos → ℝ) (h₁ : ∀ z, 0 ≤ H₁ z) (h₂ : ∀ z, 0 ≤ H₂ z)
    (h₃ : ∀ z, 0 ≤ H₃ z) (hH₃ : Measurable H₃)
    (M B W l : ℝ) (hW : 0 ≤ W)
    (hK₃ : ∀ x y, ‖x-y‖ ≤ l → B*‖fderiv ℝ (fineK F.E F.Kt N) x -
      fderiv ℝ (fineK F.E F.Kt N) y‖ ≤ W*(H₃ x+H₃ y)) :
    let s := L.I.a
    let Z := shift Zh ξ
    let Z' := shift Zh η
    let a := F.mult s Z i j * F.mark s Z L.Em i j
    let b := F.mult s Z' i j * F.mark s Z' L.Em i j
    let x t := (F.dz s Z i j t).1
    let y t := (F.dz s Z' i j t).1
    let q := Qhat F L χ Zh Z i j
    let r := Qhat F L χ Zh Z' i j
    let J := Icc L.I.b L.T'
    let S := {t ∈ J | ‖(F.rel s Zh i j t).1‖ ≤ 7*scRf N}
    let V := 3*Cf*(min 1 ‖(F.rel s Zh i j F.α).2‖)
    let D := fineK F.E F.Kt N
    MeasurableSet S → a ∈ Icc (0:ℝ) 1 → b ∈ Icc (0:ℝ) 1 → |a-b| ≤ M →
    (∀ t ∈ J, F.coef s Z i j t = F.coef s Z' i j t) →
    (∀ t ∈ J, ‖q t‖ ≤ scRf N/2 ∧ ‖r t‖ ≤ scRf N/2 ∧ ‖r t‖ ≤ B ∧ ‖x t-y t‖ ≤ l) →
    (∀ t ∈ J, ‖D (x t+q t)-D (x t)‖ ≤ H₁ (x t+q t)+H₁ (x t) ∧
      ‖D (x t+q t)-D (x t+r t)‖ ≤ H₂ (x t+q t)+H₂ (x t+r t)) →
    ENNReal.ofReal |incr F L χ Zh Z i j - incr F L χ Zh Z' i j| ≤
      ∫⁻ t in S, ENNReal.ofReal (charge N)*ENNReal.ofReal V *
        (ENNReal.ofReal M * (ENNReal.ofReal (H₁ (x t+q t))+ENNReal.ofReal (H₁ (x t))) +
          (ENNReal.ofReal (H₂ (x t+q t))+ENNReal.ofReal (H₂ (x t+r t))) +
          ENNReal.ofReal W * ∫⁻ u in Icc (0:ℝ) 1,
            (ENNReal.ofReal (H₃ (x t+u • r t))+ENNReal.ofReal (H₃ (y t+u • r t)))) := by
  let s := L.I.a
  let Z := shift Zh ξ
  let Z' := shift Zh η
  let a := F.mult s Z i j * F.mark s Z L.Em i j
  let b := F.mult s Z' i j * F.mark s Z' L.Em i j
  let x t := (F.dz s Z i j t).1
  let y t := (F.dz s Z' i j t).1
  let q := Qhat F L χ Zh Z i j
  let r := Qhat F L χ Zh Z' i j
  let J := Icc L.I.b L.T'
  let S := {t ∈ J | ‖(F.rel s Zh i j t).1‖ ≤ 7*scRf N}
  let u₀ := min 1 ‖(F.rel s Zh i j F.α).2‖
  let V := 3*Cf*u₀
  let D := fineK F.E F.Kt N
  dsimp only
  intro hS haa hbb hM hv hshift h12
  have hQ : 0 ≤ charge N := by unfold charge; positivity
  have hVc : 0 ≤ V := mul_nonneg (mul_nonneg (by norm_num) h.env.data.C_pos.le)
    (le_min zero_le_one (norm_nonneg _))
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by have := h.two; omega)) _
  have hs (t : ℝ) (ht : t∈J) : t∈Icc s F.θ := ⟨hL.order.trans ht.1,ht.2.trans hL.stop⟩
  have hD (z : Pos) (hz : scRho N<‖z‖) : D z=0 :=
    cap_fine_support h.env.cut h.ok.smoothed hε hερ hz.le
  obtain ⟨G,hG,hGe,hI⟩ := signed_incr_kernel_measurable L χ Zh P Bs T pad Cf cf h hP hL i j hερ
  have ge (U : Config N) (t : ℝ) (ht : t∈J) :
      G (U,t) = (charge N*(F.mult s U i j*F.mark s U L.Em i j)) *
        inner ℝ (D ((F.dz s U i j t).1+Qhat F L χ Zh U i j t)-D (F.dz s U i j t).1)
          (F.coef s U i j t) := hGe U t ht
  let C := (2+max 0 (Bs 0))/(F.E.ε N)^2
  have hC : 0 ≤ C := by unfold C; positivity
  have hC' (z : Pos) : ‖D z‖ ≤ C :=
    (cap_fine_bound h.env.cut h.ok.smoothed hε hερ z).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hε 2)
        (pow_le_pow_left₀ hε.le (le_max_left _ _) 2))
  have int (δ : Fin N → Pos) (hδ : ∀ k, ‖δ k‖ ≤ 1)
      (hunit : F.mult s (shift Zh δ) i j * F.mark s (shift Zh δ) L.Em i j ∈ Icc (0:ℝ) 1)
      (hδQ : ∀ t ∈ J, ‖Qhat F L χ Zh (shift Zh δ) i j t‖ ≤ scRf N/2) :
      IntegrableOn (fun t => G (shift Zh δ,t)) J := by
    refine Measure.integrableOn_of_bounded (M := charge N*(2*C)*V) measure_Icc_lt_top.ne
      (hG.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    let A := shift Zh δ
    let z := (F.dz s A i j t).1
    let Q := Qhat F L χ Zh A i j t
    let c := F.mult s A i j * F.mark s A L.Em i j
    rw [Real.norm_eq_abs,ge A t ht]
    change |(charge N*c)*inner ℝ (D (z+Q)-D z) (F.coef s A i j t)| ≤ _
    by_cases hz : D (z+Q)-D z=0
    · simp only [hz,inner_zero_left,mul_zero,abs_zero]
      exact mul_nonneg (mul_nonneg hQ (by positivity)) hVc
    · have hV := (signed_incr_coarse_score_on_difference s Zh δ hδ P Bs T pad Cf cf h hP K hK
        hexp hR hb hb₁ hspace hvel i j t (hs t ht) hspeed D (scRho N) hρ hD Q (hδQ t ht) hz).2.2.1
      rw [abs_mul,abs_of_nonneg (mul_nonneg hQ hunit.1)]
      have hh : ‖D (z+Q)-D z‖ ≤ 2*C :=
        (norm_sub_le _ _).trans ((add_le_add (hC' _) (hC' _)).trans_eq (by ring))
      exact (mul_le_mul (mul_le_of_le_one_right hQ hunit.2)
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul hh hV (norm_nonneg _) (by positivity)))
        (abs_nonneg _) hQ).trans_eq (by ring)
  have hi₁ := int ξ hξ haa (fun t ht => (hshift t ht).1)
  have hi₂ := int η hη hbb (fun t ht => (hshift t ht).2.1)
  let g (t : ℝ) := G (Z,t)-G (Z',t)
  have hig : IntegrableOn g J := hi₁.sub hi₂
  have hge (t : ℝ) (ht : t ∈ J) :
      g t = charge N*(a*inner ℝ (D (x t+q t)-D (x t)) (F.coef s Z i j t)-
          b*inner ℝ (D (y t+r t)-D (y t)) (F.coef s Z i j t)) := by
    unfold g
    rw [ge Z t ht,ge Z' t ht,←hv t ht]
    change (charge N*a)*inner ℝ (D (x t+q t)-D (x t)) _ -
        (charge N*b)*inner ℝ (D (y t+r t)-D (y t)) _ = _
    ring
  have hsupp (t : ℝ) (ht : t∈J) (hg : g t ≠ 0) :
      t∈S ∧ ‖F.coef s Z i j t‖ ≤ V := by
    have hne : a*inner ℝ (D (x t+q t)-D (x t)) (F.coef s Z i j t)-
          b*inner ℝ (D (y t+r t)-D (y t)) (F.coef s Z i j t) ≠ 0 := by
      intro hz
      exact hg (by rw [hge t ht,hz,mul_zero])
    have h := signed_restore_work_support s Zh ξ η hξ hη P Bs T pad Cf cf h hP K hK
      hexp hR hb hb₁ hspace hvel i j t (hs t ht) hspeed D (scRho N) hρ hD
      (q t) (r t) (hshift t ht).1 (hshift t ht).2.1 a b (hv t ht) hne
    exact ⟨⟨ht,h.1⟩,h.2⟩
  have hvS : (∫⁻ t in J, ENNReal.ofReal |g t|) = ∫⁻ t in S, ENNReal.ofReal |g t| := by
    rw [←lintegral_indicator measurableSet_Icc,←lintegral_indicator hS]
    apply lintegral_congr
    intro t
    by_cases ht : t∈S
    · rw [indicator_of_mem ht,indicator_of_mem ht.1]
    · rw [indicator_of_notMem ht]
      by_cases hj : t∈J
      · have hz : g t = 0 := by
          by_contra hz
          exact ht (hsupp t hj hz).1
        rw [indicator_of_mem hj,hz,abs_zero,ENNReal.ofReal_zero]
      · exact indicator_of_notMem hj _
  change ENNReal.ofReal |incr F L χ Zh Z i j - incr F L χ Zh Z' i j| ≤ _
  rw [hI Z,hI Z',←integral_sub hi₁ hi₂]
  change ENNReal.ofReal |∫ t in J, g t| ≤ _
  refine (show ENNReal.ofReal |∫ t in J, g t| ≤ ∫⁻ t in J, ENNReal.ofReal |g t| by
    simpa only [←Real.norm_eq_abs,ofReal_norm] using eNorm_integral_le_lintegral_eNorm g).trans ?_
  rw [hvS]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hS] with t ht
  by_cases hg : g t = 0
  · simp [hg]
  rw [hge t ht.1,abs_mul,abs_of_nonneg hQ,ENNReal.ofReal_mul hQ]
  simp only [mul_assoc]
  apply mul_le_mul' le_rfl
  simpa only [V,u₀,mul_assoc] using
    (signed_restore_point_envelope h.env.cut hε hερ h.ok.smoothed
      (x t) (y t) (q t) (r t) (F.coef s Z i j t) a b M V hbb hM (hsupp t ht.1 hg).2
      H₁ H₂ H₃ h₁ h₂ h₃ hH₃ B W l (hshift t ht.1).2.2.1 hW (hshift t ht.1).2.2.2
      (h12 t ht.1).1 (h12 t ht.1).2 hK₃)

end ChaosF.S7
