module

public import RieszChaos.ProofsB.Cut.SwcMarkMoment
public import RieszChaos.ProofsB.Cut.SwcPolynomialEnvelope
public import RieszChaos.ProofsB.Cut.SwcInterval
public import RieszChaos.ProofsB.Cut.TriOrdinaryTail
public import RieszChaos.ProofsB.S11.Weighted.KernelDefs

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter S11
open scoped ENNReal

noncomputable def cut_swc_mark_env {N : ℕ} (i j : Fin N) (k : ℕ) (Z : Config N) : ℝ :=
  japaneseBracket (Z i)^k+japaneseBracket (Z j)^k

theorem cut_swc_mark_env_meas {N : ℕ} (i j : Fin N) (k : ℕ) :
    Measurable (cut_swc_mark_env i j k) := by
  have hc : Continuous (fun z : Phase => japaneseBracket z) := by
    unfold japaneseBracket phaseNormSq
    fun_prop
  exact ((hc.measurable.comp (measurable_pi_apply i)).pow_const _).add
    ((hc.measurable.comp (measurable_pi_apply j)).pow_const _)

theorem cut_swc_mark_env_nonneg {N : ℕ} (i j : Fin N) (k : ℕ) (Z : Config N) :
    0 ≤ cut_swc_mark_env i j k Z :=
  add_nonneg (pow_nonneg (japaneseBracket_pos _).le _) (pow_nonneg (japaneseBracket_pos _).le _)

set_option maxHeartbeats 650000 in
/-- Polynomial-score switch integrability from the fourth phase-mark
moment and the Newton force in (L^{4/3}). -/
theorem cut_swc_polynomial_integrable (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g) {a : ℝ → Phase → Pos}
    (ha : UniformPolynomialSymbolBounds D.T a) (heq : ∀ N, D.a N = a)
    (n : ℕ) (hn : 0 < n) {N : ℕ} (hN : 1 ≤ N)
    (s : ℝ) (hs : s ∈ Icc 0 D.T) (i j : Fin N) (hij : i ≠ j) :
    let h := signH D.row N
    let μ := productLaw (D.F N) s N
    let X (u : ℝ) (Z : Config N) :=
      |cutEta D.χ D.row N u * cut_raw D n N s i j u Z *
        fderiv ℝ (cutSwitch D.χ D.row i j) Z (fun k =>
          ((0 : Pos), S10.newtonAccel D.α N Z k - rieszField D.α D.g s (position (Z k))))|
    IntervalIntegrable (fun u => ∫ Z, X u Z ∂μ) volume 0 h ∧
    ∀ e : Fin N × Bool,
      (∀ u ∈ Icc 0 h, Integrable (cut_swc_edge D n s i j e u) μ) ∧
      IntervalIntegrable (fun u => ∫ Z, cut_swc_edge D n s i j e u Z ∂μ) volume 0 h := by
  intro h μ X
  obtain ⟨k,C,p,hC,HC⟩ := cut_swc_polynomial_envelope D hf ha heq
  obtain ⟨A,hA,HA⟩ := cut_swc_mark_moment hf k 4
  obtain ⟨B,e,hB,HB⟩ := exists_productLaw_crudeH_rpow43_le hf D.hα
    (by linarith [predictionRow_d_nonneg D.hrow,D.hd])
  let W := cut_swc_mark_env i j k
  let H := fun Z : Config N => crudeH D.α Z
  let Q := C*(signm D.row N/signB D.row N)*(N : ℝ)^p
  have hW : Measurable W := cut_swc_mark_env_meas i j k
  have hH : Measurable H := measurable_crudeH
  have hWn := cut_swc_mark_env_nonneg i j k
  have hHn := crudeH_nonneg (N := N) D.α
  have hA' : (∫⁻ Z, ENNReal.ofReal (W Z^4) ∂μ) ≤ ENNReal.ofReal A := by
    simpa [μ,hF N,W,cut_swc_mark_env] using HA s (profileTimeInterval_subset hs) N i j
  have hB' : (∫⁻ Z, ENNReal.ofReal (H Z^(4/3:ℝ)) ∂μ) ≤
      ENNReal.ofReal (B*(N : ℝ)^e) := by simpa [μ,hF N,H] using (HB s hs N hN).1
  have hbound := cut_swc_holder_product hW hH hWn hHn hA (by positivity) hA' hB'
  have hprod : Integrable (fun Z => W Z * H Z) μ := by
    refine ⟨(hW.mul hH).aestronglyMeasurable,?_⟩
    change (∫⁻ Z, ‖W Z * H Z‖ₑ ∂μ) < ⊤
    have hn (Z : Config N) : ‖W Z * H Z‖ = W Z * H Z :=
      Real.norm_of_nonneg (mul_nonneg (hWn Z) (hHn Z))
    simp_rw [← ofReal_norm,hn]
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  exact cut_swc_interval_of_majorant D hf n hN s hs i j _ (hprod.const_mul Q)
    (fun e u hu Z => HC N hN s hs n hn i j hij e u hu Z)

set_option maxHeartbeats 700000 in
/-- Arbitrary inverse-power switch tail on the polynomial branch, using
the eighth phase-mark moment and the (4/3) force moment. -/
theorem cut_swc_polynomial_tail (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g) {a : ℝ → Phase → Pos}
    (ha : UniformPolynomialSymbolBounds D.T a) (heq : ∀ N, D.a N = a)
    {δ : ℝ} (hδ : 0 < δ) (S : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
      ∀ i j : Fin N, i ≠ j → ∀ e : Fin N × Bool, ∀ u ∈ Icc 0 (signH D.row N),
      (∫⁻ Z in (cut_tri_good_marks D s N δ)ᶜ, ENNReal.ofReal (cut_swc_edge D n s i j e u Z)
        ∂productLaw (D.F N) s N) ≤
        ENNReal.ofReal (C*(signm D.row N/signB D.row N)*(N : ℝ)^(-S)) := by
  obtain ⟨k,C,p,hC,HC⟩ := cut_swc_polynomial_envelope D hf ha heq
  obtain ⟨A,hA,HA⟩ := cut_swc_mark_moment hf k 8
  obtain ⟨B,e,hB,HB⟩ := exists_productLaw_crudeH_rpow43_le hf D.hα
    (by linarith [predictionRow_d_nonneg D.hrow,D.hd])
  let t := 8*(p + (3/4:ℝ)*e + S)
  refine ⟨C*A^(1/8:ℝ)*B^(3/4:ℝ),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),cut_tri_ordinary_tail_probability D hf hF hδ t]
    with N hN HT
  intro s hs n hn i j hij v u hu
  let μ := productLaw (D.F N) s N
  let E := (cut_tri_good_marks D s N δ)ᶜ
  let W := cut_swc_mark_env i j k
  let H := fun Z : Config N => crudeH D.α Z
  let Q := C*(signm D.row N/signB D.row N)*(N : ℝ)^p
  have hW : Measurable W := cut_swc_mark_env_meas i j k
  have hH : Measurable H := measurable_crudeH
  have hWn := cut_swc_mark_env_nonneg i j k
  have hHn := crudeH_nonneg (N := N) D.α
  have hE : MeasurableSet E := (cut_tri_good_marks_measurable D hf s hs N δ).compl
  have hA' : (∫⁻ Z, ENNReal.ofReal (W Z^8) ∂μ) ≤ ENNReal.ofReal A := by
    simpa [μ,hF N,W,cut_swc_mark_env] using HA s (profileTimeInterval_subset hs) N i j
  have hB' : (∫⁻ Z in E, ENNReal.ofReal (H Z^(4/3:ℝ)) ∂μ) ≤
      ENNReal.ofReal (B*(N : ℝ)^e) := by
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
    simpa [μ,hF N,H] using (HB s hs N hN).1
  have hT : (∫⁻ Z in E, ENNReal.ofReal (W Z^4) ∂μ) ≤
      ENNReal.ofReal (A^(1/2:ℝ)*((N : ℝ)^(-t))^(1/2:ℝ)) :=
    cut_swc_holder_fourth_tail hE hW hWn hA (by positivity) hA' (HT s hs)
  have hbound := cut_swc_holder_product hW hH hWn hHn (by positivity)
    (by positivity) hT hB'
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity [signm_pos D.row hN,signB_pos D.row hN]
  have hN' : 0 < (N : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hN)
  calc
    _ ≤ ∫⁻ Z in E, ENNReal.ofReal Q * ENNReal.ofReal (W Z*H Z) ∂μ := by
      apply lintegral_mono
      intro Z
      dsimp only
      rw [← ENNReal.ofReal_mul hQ]
      exact ENNReal.ofReal_le_ofReal (HC N hN s hs n hn i j hij v u hu Z)
    _ ≤ ENNReal.ofReal Q * ENNReal.ofReal
         ((A^(1/2:ℝ)*((N : ℝ)^(-t))^(1/2:ℝ))^(1/4:ℝ)*(B*(N : ℝ)^e)^(3/4:ℝ)) := by
      rw [lintegral_const_mul _ (show Measurable (fun Z => ENNReal.ofReal (W Z*H Z)) from (hW.mul hH).ennreal_ofReal)]
      exact mul_le_mul' le_rfl hbound
    _ = _ := by
      rw [← ENNReal.ofReal_mul hQ, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hB (by positivity)]
      repeat rw [← Real.rpow_mul (by positivity : 0 ≤ (N : ℝ))]
      rw [← Real.rpow_mul hA]
      have hpow : (N : ℝ)^p * (N : ℝ)^((-t)*(1/2:ℝ)*(1/4:ℝ)) *
          (N : ℝ)^(e*(3/4:ℝ)) = (N : ℝ)^(-S) := by
        rw [← Real.rpow_add hN',← Real.rpow_add hN']
        congr 1
        unfold t
        ring
      congr 1
      unfold Q
      rw [show (1/2:ℝ)*(1/4:ℝ) = 1/8 by norm_num]
      linear_combination (C*A^(1/8:ℝ)*B^(3/4:ℝ)*(signm D.row N/signB D.row N))*hpow

end RieszChaos.ProofsB
