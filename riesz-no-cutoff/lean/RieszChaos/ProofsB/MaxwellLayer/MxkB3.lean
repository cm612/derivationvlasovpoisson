module

public import RieszChaos.ProofsB.MaxwellLayer.MxkB2

/-! # Weighted double-integral bounds under the Vlasov measure -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

lemma mxkPhi_measurable : Measurable mxkPhi := by
  unfold mxkPhi
  exact (measurable_const.add (measurable_norm.pow_const 2)).pow_const _

lemma mxk_phi_lintegral_lt_top' : ∫⁻ y, ENNReal.ofReal (mxkPhi y) < ⊤ := by
  have hnn : 0 ≤ᵐ[volume] fun y : Pos => mxkPhi y := ae_of_all _ fun y => mxkPhi_nonneg y
  exact (hasFiniteIntegral_iff_ofReal hnn).mp mxkPhi_integrable.2

lemma mxk_meas_of_cont {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) : Measurable (f t) :=
  (h.schwartz.contDiff t ht).continuous.measurable

/-- Pointwise majorant in `ENNReal` form. -/
lemma mxk_pt_bound {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ENNReal.ofReal (f t z) * ENNReal.ofReal ((1 + ‖z.1‖) ^ (2 * k)) ≤
        ENNReal.ofReal A * (ENNReal.ofReal (mxkPhi z.1) * ENNReal.ofReal (mxkPhi z.2)) := by
  obtain ⟨A, hA, H⟩ := mxk_density_majorant h k
  refine ⟨A, hA, fun t ht z => ?_⟩
  rw [← ENNReal.ofReal_mul (h.positive t ht z).le, ← ENNReal.ofReal_mul (mxkPhi_nonneg z.1),
    ← ENNReal.ofReal_mul hA]
  exact ENNReal.ofReal_le_ofReal (H t ht z)

/-- The single weighted integral against the Vlasov measure is bounded uniformly in the point. -/
lemma mxk_M1 {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) (k : ℕ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ∫⁻ w, ENNReal.ofReal ((1 + ‖w.1‖) ^ (2 * k)) * ENNReal.ofReal (‖x - w.1‖ ^ (-(2 : ℝ)))
        ∂(vlasovMeasure f t) ≤ C := by
  obtain ⟨A, hA, hpt⟩ := mxk_pt_bound h k
  obtain ⟨CK, hCK, hconv⟩ := mxk_conv_uniform
  refine ⟨ENNReal.ofReal A * (CK * ∫⁻ y, ENNReal.ofReal (mxkPhi y)), ?_, ?_⟩
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top hCK mxk_phi_lintegral_lt_top')
  intro t ht x
  have hm := mxk_meas_of_cont h ht
  have hF : Measurable (fun w : Phase => ENNReal.ofReal ((1 + ‖w.1‖) ^ (2 * k)) *
      ENNReal.ofReal (‖x - w.1‖ ^ (-(2 : ℝ)))) := by
    exact (((measurable_const.add (measurable_fst.norm)).pow_const _).ennreal_ofReal).mul
      (((measurable_const.sub measurable_fst).norm.pow_const _).ennreal_ofReal)
  rw [mxk_vlasov_lintegral hm _ hF]
  have hprod : ∫⁻ w : Phase, (ENNReal.ofReal (mxkPhi w.1) * ENNReal.ofReal (‖x - w.1‖ ^ (-(2 : ℝ))))
      * ENNReal.ofReal (mxkPhi w.2) = (∫⁻ x', ENNReal.ofReal (mxkPhi x') *
        ENNReal.ofReal (‖x - x'‖ ^ (-(2 : ℝ)))) * ∫⁻ y, ENNReal.ofReal (mxkPhi y) := by
    rw [Measure.volume_eq_prod]
    refine lintegral_prod_mul (f := fun x' => ENNReal.ofReal (mxkPhi x') *
        ENNReal.ofReal (‖x - x'‖ ^ (-(2 : ℝ)))) (g := fun y => ENNReal.ofReal (mxkPhi y)) ?_ ?_
    · exact ((ENNReal.measurable_ofReal.comp mxkPhi_measurable).mul
        (((measurable_const.sub measurable_id).norm.pow_const _).ennreal_ofReal)).aemeasurable
    · exact (ENNReal.measurable_ofReal.comp mxkPhi_measurable).aemeasurable
  calc ∫⁻ w : Phase, ENNReal.ofReal (f t w) * (ENNReal.ofReal ((1 + ‖w.1‖) ^ (2 * k)) *
        ENNReal.ofReal (‖x - w.1‖ ^ (-(2 : ℝ))))
      ≤ ∫⁻ w : Phase, ENNReal.ofReal A * ((ENNReal.ofReal (mxkPhi w.1) *
          ENNReal.ofReal (‖x - w.1‖ ^ (-(2 : ℝ)))) * ENNReal.ofReal (mxkPhi w.2)) := by
        apply lintegral_mono
        intro w
        have hw := hpt t ht w
        calc ENNReal.ofReal (f t w) * (ENNReal.ofReal ((1 + ‖w.1‖) ^ (2 * k)) *
              ENNReal.ofReal (‖x - w.1‖ ^ (-(2 : ℝ))))
            = (ENNReal.ofReal (f t w) * ENNReal.ofReal ((1 + ‖w.1‖) ^ (2 * k))) *
                ENNReal.ofReal (‖x - w.1‖ ^ (-(2 : ℝ))) := by ring
          _ ≤ (ENNReal.ofReal A * (ENNReal.ofReal (mxkPhi w.1) * ENNReal.ofReal (mxkPhi w.2))) *
                ENNReal.ofReal (‖x - w.1‖ ^ (-(2 : ℝ))) := by gcongr
          _ = _ := by ring
    _ = ENNReal.ofReal A * ((∫⁻ x', ENNReal.ofReal (mxkPhi x') *
          ENNReal.ofReal (‖x - x'‖ ^ (-(2 : ℝ)))) * ∫⁻ y, ENNReal.ofReal (mxkPhi y)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hprod]
    _ ≤ ENNReal.ofReal A * (CK * ∫⁻ y, ENNReal.ofReal (mxkPhi y)) := by
        gcongr
        exact hconv x

/-- The double weighted integral against the product Vlasov measure is bounded uniformly. -/
lemma mxk_M2 {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) (k : ℕ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ∈ profileTimeInterval T,
      ∫⁻ p, ENNReal.ofReal ((1 + ‖p.1.1‖) ^ (2 * k)) * (ENNReal.ofReal ((1 + ‖p.2.1‖) ^ (2 * k)) *
        ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ (-(2 : ℝ))))
        ∂((vlasovMeasure f t).prod (vlasovMeasure f t)) ≤ C := by
  obtain ⟨C1, hC1, hM1⟩ := mxk_M1 h k
  obtain ⟨A, hA, hpt⟩ := mxk_pt_bound h k
  refine ⟨ENNReal.ofReal A * ((∫⁻ y, ENNReal.ofReal (mxkPhi y)) *
      (∫⁻ y, ENNReal.ofReal (mxkPhi y))) * C1, ?_, ?_⟩
  · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top mxk_phi_lintegral_lt_top' mxk_phi_lintegral_lt_top')) hC1
  intro t ht
  have hm := mxk_meas_of_cont h ht
  have m1 : Measurable (fun p : Phase × Phase => ENNReal.ofReal ((1 + ‖p.1.1‖) ^ (2 * k))) :=
    ((measurable_const.add ((measurable_fst.comp measurable_fst).norm)).pow_const _).ennreal_ofReal
  have m2 : Measurable (fun p : Phase × Phase => ENNReal.ofReal ((1 + ‖p.2.1‖) ^ (2 * k))) :=
    ((measurable_const.add ((measurable_fst.comp measurable_snd).norm)).pow_const _).ennreal_ofReal
  have m3 : Measurable (fun p : Phase × Phase =>
      ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ (-(2 : ℝ)))) :=
    ((((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)).norm.pow_const _)).ennreal_ofReal
  have hmeasF : Measurable (fun p : Phase × Phase => ENNReal.ofReal ((1 + ‖p.1.1‖) ^ (2 * k)) *
      (ENNReal.ofReal ((1 + ‖p.2.1‖) ^ (2 * k)) *
        ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ (-(2 : ℝ))))) := m1.mul (m2.mul m3)
  rw [lintegral_prod _ hmeasF.aemeasurable]
  have hF2 : Measurable (fun z : Phase => ENNReal.ofReal ((1 + ‖z.1‖) ^ (2 * k))) :=
    ((measurable_const.add measurable_fst.norm).pow_const _).ennreal_ofReal
  calc ∫⁻ z : Phase, ∫⁻ w : Phase, ENNReal.ofReal ((1 + ‖z.1‖) ^ (2 * k)) * (ENNReal.ofReal ((1 + ‖w.1‖) ^ (2 * k)) *
          ENNReal.ofReal (‖z.1 - w.1‖ ^ (-(2 : ℝ)))) ∂(vlasovMeasure f t) ∂(vlasovMeasure f t)
      ≤ ∫⁻ z : Phase, ENNReal.ofReal ((1 + ‖z.1‖) ^ (2 * k)) * C1 ∂(vlasovMeasure f t) := by
        have key : ∀ z : Phase, ∫⁻ w : Phase, ENNReal.ofReal ((1 + ‖z.1‖) ^ (2 * k)) *
            (ENNReal.ofReal ((1 + ‖w.1‖) ^ (2 * k)) * ENNReal.ofReal (‖z.1 - w.1‖ ^ (-(2 : ℝ))))
            ∂(vlasovMeasure f t) = ENNReal.ofReal ((1 + ‖z.1‖) ^ (2 * k)) *
              ∫⁻ w : Phase, ENNReal.ofReal ((1 + ‖w.1‖) ^ (2 * k)) *
                ENNReal.ofReal (‖z.1 - w.1‖ ^ (-(2 : ℝ))) ∂(vlasovMeasure f t) := by
          intro z
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply lintegral_mono
        intro z
        exact (le_of_eq (key z)).trans (mul_le_mul' le_rfl (hM1 t ht z.1))
    _ = (∫⁻ z : Phase, ENNReal.ofReal ((1 + ‖z.1‖) ^ (2 * k)) ∂(vlasovMeasure f t)) * C1 := by
        rw [lintegral_mul_const' _ _ hC1.ne]
    _ = (∫⁻ z : Phase, ENNReal.ofReal (f t z) * ENNReal.ofReal ((1 + ‖z.1‖) ^ (2 * k))) * C1 := by
        rw [mxk_vlasov_lintegral hm _ hF2]
    _ ≤ (∫⁻ z : Phase, ENNReal.ofReal A * (ENNReal.ofReal (mxkPhi z.1) * ENNReal.ofReal (mxkPhi z.2))) * C1 :=
        mul_le_mul' (lintegral_mono (fun z => hpt t ht z)) le_rfl
    _ = ENNReal.ofReal A * ((∫⁻ y, ENNReal.ofReal (mxkPhi y)) *
          (∫⁻ y, ENNReal.ofReal (mxkPhi y))) * C1 := by
        have hP : ∫⁻ a : Phase, ENNReal.ofReal (mxkPhi a.1) * ENNReal.ofReal (mxkPhi a.2)
            ∂(Measure.prod volume volume) =
            (∫⁻ y, ENNReal.ofReal (mxkPhi y)) * (∫⁻ y, ENNReal.ofReal (mxkPhi y)) :=
          lintegral_prod_mul (f := fun y => ENNReal.ofReal (mxkPhi y))
            (g := fun y => ENNReal.ofReal (mxkPhi y))
            (ENNReal.measurable_ofReal.comp mxkPhi_measurable).aemeasurable
            (ENNReal.measurable_ofReal.comp mxkPhi_measurable).aemeasurable
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.volume_eq_prod, hP]

end RieszChaos.ProofsB.Mxw
