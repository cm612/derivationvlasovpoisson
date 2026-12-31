module

public import RieszChaos.ProofsB.Cut.CutMicroRows
public import RieszChaos.ProofsB.Cut.MixBracket
public import RieszChaos.ProofsB.Cut.AsmRefMoments
public import RieszChaos.ProofsB.Cut.DiscardSymbolWeight
public import RieszChaos.ProofsB.Cut.SourceWeightedRows
public import RieszChaos.ProofsB.Cut.DiscardFastRows
public import RieszChaos.ProofsB.Cut.SymbolRows

/-! # Auxiliary lemmas for the cost of centring with the profile -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory RieszChaos.Proofs
open scoped ENNReal

theorem psj_centre_weight (D : CutTrial)
    (hmix : CutMixture D.α D.T D.g D.flow.Φ D.F) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∀ s ∈ profileTimeInterval D.T, ∀ z : Phase,
      ENNReal.ofReal (D.F N s z * japaneseBracket z ^ k) ≤ cut_chart_weight C (velocity z) := by
  obtain ⟨C,hC,h⟩ := cut_mix_density_bracket D hmix (k+8)
  refine ⟨C,hC,fun N s hs z => ENNReal.ofReal_le_ofReal ?_⟩
  have h0 := japaneseBracket_pos z
  have hb : japaneseBracket z ^ (-(8 : ℝ)) ≤ (1 + ‖velocity z‖^2)^(-(4:ℝ)) := by
    rw [show (-(8:ℝ)) = (2:ℝ)*(-(4:ℝ)) by norm_num, Real.rpow_mul h0.le,
      Real.rpow_two, japaneseBracket_sq]
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
    change 1 + ‖z.2‖ ^ 2 ≤ 1 + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
    linarith [sq_nonneg ‖z.1‖]
  refine (mul_le_mul_of_nonneg_right (h N s hs z).2 (pow_nonneg h0.le k)).trans ?_
  rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add h0,
    show -(((k+8:ℕ):ℝ)) + (k:ℝ) = -8 by push_cast; ring]
  exact mul_le_mul_of_nonneg_left hb hC

theorem psj_centre_symbol_meas {a : ℝ → Phase → Pos} {s : ℝ} (ha : Measurable (a s)) :
    Measurable (Function.uncurry (symbolKernel 2 a s)) := by
  exact ((ha.comp measurable_fst).sub (ha.comp measurable_snd)).inner
    ((pr_rieszKernel_measurable 2).comp
      ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)))

set_option maxHeartbeats 630000 in
/-- Pointwise row bound, uniform in the particle number: the `L¹` norm of the row of a polynomial
symbol against the mixture density is at most a polynomial in the bracket of the first point. -/
theorem psj_centre_row (D : CutTrial)
    (hmix : CutMixture D.α D.T D.g D.flow.Φ D.F) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ (a : ℝ → Phase → Pos) (M : ℝ), 0 ≤ M →
      (∀ t ∈ profileTimeInterval D.T, Measurable (a t)) →
      (∀ t ∈ profileTimeInterval D.T, ∀ z w : Phase,
        ‖a t z - a t w‖ ≤ M * japaneseBracket z ^ k * japaneseBracket w ^ k) →
      ∀ s ∈ profileTimeInterval D.T, ∀ z : Phase,
        Integrable (symbolKernel 2 a s z) (vlasovMeasure (D.F N) s) ∧
        (∫ w, |symbolKernel 2 a s z w| ∂vlasovMeasure (D.F N) s) ≤
          M * A * japaneseBracket z ^ k := by
  obtain ⟨C,hC,hweight⟩ := psj_centre_weight D hmix k
  obtain ⟨G,hG,hGi⟩ := cut_asm_mix_bracket_moment D hmix k
  obtain ⟨_,_,hDensity⟩ := cut_mix_density_bracket D hmix 0
  let g := fun z => japaneseBracket z ^ k
  let W := cut_chart_weight C
  let c := (∫⁻ v : Pos, W v).toReal
  have hg : Measurable g := by
    apply Continuous.measurable
    unfold g japaneseBracket phaseNormSq
    fun_prop
  have hg₀ (z : Phase) : 0 ≤ g z := pow_nonneg (japaneseBracket_pos z).le _
  have hW : Measurable W := cut_chart_weight_meas C
  have hwf : (∫⁻ v : Pos, W v) < ⊤ := by
    let _ := cut_chart_weight_finite C
    have h := measure_lt_top ((volume : Measure Pos).withDensity W) univ
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using h
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hci : (∫⁻ v : Pos, W v) ≤ ENNReal.ofReal c := (ENNReal.ofReal_toReal hwf.ne).ge
  let L : ℝ := 4 * Real.pi * (2:ℝ)^(1+(0:ℝ)) / (1+0) * (1:ℝ)^(1+(0:ℝ))
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨L*c+G, add_nonneg (mul_nonneg hL hc) hG, ?_⟩
  intro N hN a M hM ha hSym s hs z
  let _ : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN s hs
  set μ := vlasovMeasure (D.F N) s with hμdef
  have hf₀ (z : Phase) : 0 ≤ D.F N s z := (hDensity N s hs z).1
  have hgm : Integrable g μ := (hGi N hN s hs).1
  have hm := psj_centre_symbol_meas (ha s hs)
  let B := M*(L*c+G)
  have hB : 0 ≤ B := by
    unfold B
    exact mul_nonneg hM (add_nonneg (mul_nonneg hL hc) hG)
  have hrow (z : Phase) : Integrable (symbolKernel 2 a s z) μ ∧
      (∫ w, |symbolKernel 2 a s z w| ∂μ) ≤ B*g z := by
    have hgz := hg₀ z
    apply cut_discard_row_abs_integrable
      (hm.comp (measurable_const.prodMk measurable_id)) (mul_nonneg hB hgz)
    let U := cut_tree_radial 1 0
    have hU : Measurable U := cut_discard_radial_meas _ _
    have hn := cut_source_weighted_row (f := D.F N) (s := s)
      (D.meas N hN s hs) hf₀
      hg hW hU (V := fun _ => 1) measurable_const (hweight N s hs) z
    simp only [mul_one] at hn
    have hu : (∫⁻ y : Pos, U y) = ENNReal.ofReal L := cut_tree_radial_integral one_pos le_rfl
    have hfar : (∫⁻ w, ENNReal.ofReal (g w) ∂μ) ≤ ENNReal.ofReal G := by
      rw [← ofReal_integral_eq_lintegral_ofReal hgm (ae_of_all _ hg₀)]
      exact ENNReal.ofReal_le_ofReal (hGi N hN s hs).2
    let R := fun w => ENNReal.ofReal (g w) * U (position z-position w)
    have hr : Measurable R := hg.ennreal_ofReal.mul (hU.comp (measurable_const.sub measurable_fst))
    have hb : (∫⁻ w, R w ∂μ) ≤ ENNReal.ofReal L * ENNReal.ofReal c := by
      rw [hu] at hn
      exact hn.trans (mul_le_mul' le_rfl hci)
    calc
      _ ≤ ∫⁻ w, ENNReal.ofReal (M*g z) * (R w + ENNReal.ofReal (g w)) ∂μ := by
        refine lintegral_mono fun w => ?_
        have hw := hg₀ w
        have hle : |symbolKernel 2 a s z w| ≤ (M*g z*g w)*‖rieszKernel 2 (position z-position w)‖ :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hSym s hs z w) (norm_nonneg _))
        refine (ENNReal.ofReal_le_ofReal hle).trans ?_
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),mul_assoc]
        refine mul_le_mul' le_rfl ?_
        simpa only [R,U,mul_add,mul_one] using
          mul_le_mul' (le_refl (ENNReal.ofReal (g w))) (cut_symbol_radial (position z-position w))
      _ ≤ ENNReal.ofReal (M*g z) * (ENNReal.ofReal L * ENNReal.ofReal c + ENNReal.ofReal G) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left hr]
        exact mul_le_mul' le_rfl (add_le_add hb hfar)
      _ = _ := by
        rw [← ENNReal.ofReal_mul hL, ← ENNReal.ofReal_add (by positivity) hG,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold B
        ring
  exact hrow z

theorem psj_centre_prob (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {t : ℝ}
    (ht : t ∈ profileTimeInterval D.T) : IsProbabilityMeasure (vlasovMeasure D.g t) := by
  have h0 : (0:ℝ) ∈ profileTimeInterval D.T := ⟨le_rfl, by linarith [D.hT]⟩
  haveI : IsProbabilityMeasure (vlasovMeasure D.g 0) := by
    constructor
    rw [vlasovMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hm.classical.integrable 0 h0)
        (ae_of_all _ (hm.nonnegative 0 h0)), hm.mass, ENNReal.ofReal_one]
  have hpres := D.frame.pushes_measure_backward t ht
  have hval : (Measure.map (D.flow.Φ 0 t) (vlasovMeasure D.g t)) Set.univ = 1 := by
    rw [hpres.map_eq]
    exact measure_univ
  rw [Measure.map_apply hpres.measurable MeasurableSet.univ, Set.preimage_univ] at hval
  constructor
  exact hval

theorem psj_centre_dens (u : Phase → ℝ) (hu : Measurable u) (h0 : ∀ z, 0 ≤ u z)
    (φ : Phase → ℝ) :
    ∫ z, φ z ∂(volume.withDensity fun z => ENNReal.ofReal (u z)) = ∫ z, u z * φ z := by
  rw [integral_withDensity_eq_integral_toReal_smul hu.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (h0 z), smul_eq_mul]

theorem psj_centre_dens_int (u : Phase → ℝ) (hu : Measurable u) (h0 : ∀ z, 0 ≤ u z)
    (φ : Phase → ℝ) :
    Integrable φ (volume.withDensity fun z => ENNReal.ofReal (u z)) ↔
      Integrable (fun z => u z * φ z) := by
  rw [integrable_withDensity_iff_integrable_smul' hu.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h0 _), smul_eq_mul]

theorem psj_centre_int_bound {h ρ : Phase → ℝ} (hh : Measurable h) (hρ : Integrable ρ)
    (hb : ∀ x, |h x| ≤ ρ x) : Integrable h :=
  Integrable.mono' hρ hh.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hb x)

theorem psj_centre_mul_int {f F1 φ : Phase → ℝ} {c : ℝ} (hf : Measurable f)
    (hφ : Measurable φ) (hF : Integrable (fun x => F1 x * |φ x|))
    (h : ∀ x, |f x| ≤ c * F1 x) : Integrable (fun x => f x * φ x) := by
  have hρ : Integrable (fun x => c * F1 x * |φ x|) := by
    simpa only [mul_assoc] using hF.const_mul c
  refine Integrable.mono' hρ (hf.mul hφ).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (h x) (abs_nonneg _)

theorem psj_centre_bound {f F1 φ : Phase → ℝ} {c : ℝ}
    (hF : Integrable (fun x => F1 x * |φ x|)) (h : ∀ x, |f x| ≤ c * F1 x) :
    |∫ x, f x * φ x| ≤ c * ∫ x, F1 x * |φ x| := by
  have hρ : Integrable (fun x => c * F1 x * |φ x|) := by
    simpa only [mul_assoc] using hF.const_mul c
  have key : ∀ x, ‖f x * φ x‖ ≤ c * F1 x * |φ x| := fun x => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (h x) (abs_nonneg _)
  have h2 : ∫ x, c * F1 x * |φ x| = c * ∫ x, F1 x * |φ x| := by
    rw [← integral_const_mul]
    congr 1
    funext x
    ring
  calc |∫ x, f x * φ x| = ‖∫ x, f x * φ x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, c * F1 x * |φ x| := norm_integral_le_of_norm_le hρ (ae_of_all _ key)
    _ = c * ∫ x, F1 x * |φ x| := h2

theorem psj_centre_meas_int {Q : Phase → Phase → ℝ} (hQ : Measurable (Function.uncurry Q))
    {f : Phase → ℝ} (hf : Measurable f) : Measurable (fun z => ∫ x, f x * Q z x) := by
  have hh : Measurable (fun p : Phase × Phase => f p.2 * Q p.1 p.2) :=
    (hf.comp measurable_snd).mul hQ
  exact (hh.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem psj_centre_pair_meas {N : ℕ} {P : Phase → Phase → ℝ}
    (hP : Measurable (Function.uncurry P)) :
    Measurable (fun Z : Config N => pairKernelAverage P Z) := by
  have hij : ∀ i j : Fin N,
      Measurable (fun Z : Config N => if i < j then P (Z i) (Z j) else 0) := by
    intro i j
    by_cases h : i < j
    · simp only [h, ite_true]
      have hZ : Measurable (fun Z : Config N => (Z i, Z j)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      exact hP.comp hZ
    · simp only [h, ite_false]
      exact measurable_const
  unfold pairKernelAverage
  exact measurable_const.mul
    (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => hij i j)

theorem psj_centre_pair_bound {N : ℕ} (hN : 1 ≤ N) {R : Phase → Phase → ℝ} {m : Phase → ℝ}
    {E : ℝ} (hm0 : ∀ z, 0 ≤ m z) (hE : 0 ≤ E) (hR : ∀ z w, |R z w| ≤ m z + m w + E)
    (Z : Config N) : |pairKernelAverage R Z| ≤ 2 * ∑ i, m (Z i) + N * E := by
  unfold pairKernelAverage
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
  have hsum : |∑ i : Fin N, ∑ j : Fin N, (if i < j then R (Z i) (Z j) else 0)| ≤
      ∑ i : Fin N, ∑ j : Fin N, (m (Z i) + m (Z j) + E) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    split_ifs
    · exact hR _ _
    · rw [abs_zero]
      have := hm0 (Z i)
      have := hm0 (Z j)
      linarith
  have hcalc : ∑ i : Fin N, ∑ j : Fin N, (m (Z i) + m (Z j) + E) =
      (N:ℝ) * (2 * ∑ i, m (Z i)) + (N:ℝ) * (N:ℝ) * E := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hinv : (0:ℝ) ≤ (N:ℝ)⁻¹ := inv_nonneg.mpr hNpos.le
  calc (N:ℝ)⁻¹ * |∑ i : Fin N, ∑ j : Fin N, (if i < j then R (Z i) (Z j) else 0)|
      ≤ (N:ℝ)⁻¹ * ((N:ℝ) * (2 * ∑ i, m (Z i)) + (N:ℝ) * (N:ℝ) * E) :=
        mul_le_mul_of_nonneg_left (hsum.trans hcalc.le) hinv
    _ = 2 * ∑ i, m (Z i) + N * E := by field_simp

theorem psj_centre_pt {gv Gv Fv F1v η : ℝ} (hg : 0 ≤ gv) (hG : 0 ≤ Gv) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1/2) (hF : Fv = (1-η)*gv + η*Gv) (hF1 : F1v = (1/2)*gv + (1/2)*Gv) :
    |gv| ≤ 2*F1v ∧ 0 ≤ Fv ∧ Fv ≤ 2*F1v ∧ 0 ≤ F1v ∧ |gv - Fv| ≤ 2*η*F1v := by
  have h2 : 2*F1v = gv + Gv := by rw [hF1]; ring
  have hF1nn : 0 ≤ F1v := by linarith
  have h1η : (0:ℝ) ≤ 1 - η := by linarith
  have hFnn : 0 ≤ Fv := by
    rw [hF]; nlinarith [mul_nonneg h1η hg, mul_nonneg hη0 hG]
  refine ⟨?_, hFnn, ?_, hF1nn, ?_⟩
  · rw [abs_of_nonneg hg]; linarith
  · rw [hF]
    nlinarith [mul_nonneg hη0 hg, mul_nonneg h1η hG]
  · have e : gv - Fv = η*(gv - Gv) := by rw [hF]; ring
    have h3 : |gv - Gv| ≤ 2*F1v := by
      rw [abs_le]; constructor <;> linarith
    rw [e, abs_mul, abs_of_nonneg hη0]
    calc η*|gv - Gv| ≤ η*(2*F1v) := mul_le_mul_of_nonneg_left h3 hη0
      _ = 2*η*F1v := by ring

theorem psj_centre_final {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] {m : Phase → ℝ}
    {L : Config N → ℝ} {E : ℝ} (hm : Integrable m μ) (hLm : Measurable L)
    (hLb : ∀ Z, |L Z| ≤ 2 * ∑ i, m (Z i) + N * E) :
    Integrable L (Measure.pi fun _ : Fin N => μ) ∧
      ∫ Z, |L Z| ∂(Measure.pi fun _ : Fin N => μ) ≤ 2 * N * ∫ x, m x ∂μ + N * E := by
  have hf : ∀ i : Fin N, Integrable (fun Z : Config N => m (Z i)) (Measure.pi fun _ : Fin N => μ) :=
    fun i => integrable_comp_eval (μ := fun _ : Fin N => μ) (i := i) hm
  have hI : Integrable (fun Z : Config N => 2 * ∑ i, m (Z i) + (N:ℝ) * E)
      (Measure.pi fun _ : Fin N => μ) :=
    ((integrable_finsetSum _ fun i _ => hf i).const_mul 2).add (integrable_const _)
  refine ⟨Integrable.mono' hI hLm.aestronglyMeasurable
    (ae_of_all _ fun Z => by rw [Real.norm_eq_abs]; exact hLb Z), ?_⟩
  have hc : ∀ i : Fin N, ∫ Z : Config N, m (Z i) ∂(Measure.pi fun _ : Fin N => μ) =
      ∫ x, m x ∂μ := fun i => integral_comp_eval (μ := fun _ : Fin N => μ) (i := i)
        hm.aestronglyMeasurable
  have hsplit : ∫ Z : Config N, (2 * ∑ i, m (Z i) + (N:ℝ) * E) ∂(Measure.pi fun _ : Fin N => μ) =
      2 * (N:ℝ) * ∫ x, m x ∂μ + N * E := by
    rw [integral_add ((integrable_finsetSum _ fun i _ => hf i).const_mul 2)
      (integrable_const _), integral_const_mul, integral_finsetSum _ fun i _ => hf i,
      integral_const]
    simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      probReal_univ, one_smul, smul_eq_mul, mul_one]
    ring
  calc ∫ Z, |L Z| ∂(Measure.pi fun _ : Fin N => μ)
      ≤ ∫ Z : Config N, (2 * ∑ i, m (Z i) + (N:ℝ) * E) ∂(Measure.pi fun _ : Fin N => μ) :=
        integral_mono_of_nonneg (ae_of_all _ fun Z => abs_nonneg _) hI (ae_of_all _ hLb)
    _ = _ := hsplit

end RieszChaos.ProofsB
