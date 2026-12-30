module

public import RieszChaos.ProofsB.Cut.TriChart
public import RieszChaos.ProofsB.Cut.TriVisitSlice

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 600000 in
/-- The spatial chart for one prediction and one retained visit pays one
radial force integral and one switch-section integral. The discarded visit
is tested only through the majorant on the retained velocity variables. -/
theorem cut_tri_mixed_chart (D : CutTrial) (n N : ℕ) (s : ℝ) (i j k : Fin N) (u : ℝ)
    (μ : Measure (Config N)) (ν : Measure (Phase × Pos × Pos))
    (J : Phase × Pos × Pos → ℝ≥0∞) (hJ : Measurable J) (q : ℝ≥0∞)
    (hN : 1 ≤ N) (hR : 2 * signRstar D.row N ≤ 1) {C M : ℝ}
    (hC : 0 ≤ C) (hM : 2 * signRstar D.row N ≤ M)
    (hu : ∀ᵐ Z ∂μ,
      ‖velocity (predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u Z) -
        velocity (predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u Z)‖ ≤ M)
    (hsym : ∀ z z', ‖D.a N (flowClamp D.T (s + u)) z - D.a N (flowClamp D.T (s + u)) z'‖ ≤
      C * phaseDist z z') :
    let w := fun Z : Config N => (Z i, velocity (Z j), velocity (Z k))
    let Y := fun Z => (w Z, cut_tree_position D n N s i j u Z, position (Z k))
    let P := fun p : Phase × Pos × Pos => velocity p.1 - p.2.2
    let S := fun p => ENNReal.ofReal (5400 * signM D.row N *
      predictionRho D.row N (signB D.row N) (P p) ^ (-2 * predictionP D.row) * (1 + ‖P p‖))
    (∀ᵐ Z ∂μ, cut_raw D n N s i j u Z ≠ 0 →
      switchS D.row N (Z i) (Z k) ≠ 0 →
      ENNReal.ofReal (switchS D.row N (Z j) (Z k)) ≤ J (w Z)) →
    (μ.map Y ≤ q • ν.prod ((volume : Measure Pos).prod volume)) →
    let d : ℝ := D.row.d
    (∫⁻ Z, ENNReal.ofReal (|cut_raw D n N s i j u Z| * switchS D.row N (Z i) (Z k) *
      switchS D.row N (Z j) (Z k)) ∂μ) ≤
        q * ENNReal.ofReal (2 * C * M) *
          ENNReal.ofReal ((4 * Real.pi * (2 : ℝ) ^ (1+d) / (1+d)) * signRstar D.row N ^ (1+d)) *
          ∫⁻ p, J p * S p ∂ν := by
  intro w Y P S hJbound hchart d
  let K := cut_tree_radial (signRstar D.row N) d
  let L := fun (p : Phase × Pos × Pos) (x : Pos) => ENNReal.ofReal (switchS D.row N p.1 (x,p.2.2))
  let A := ENNReal.ofReal (2 * C * M)
  let F := fun p : (Phase × Pos × Pos) × Pos × Pos =>
    A * (J p.1 * (K p.2.1 * L p.1 p.2.2))
  have hK : Measurable K := (measurable_norm.pow_const _).ennreal_ofReal.indicator
    Metric.isOpen_ball.measurableSet
  have hPos : Measurable (cut_tree_position D n N s i j u) := by
    have hm : Measurable (fun Z : Config N => (u, (s, Z))) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    have hz (l : Fin N) := (cut_meas_predictedPath (α := D.α) D.hχ D.row
      D.flow.measurable n N i j l).comp hm
    exact (measurable_fst.comp (hz i)).sub (measurable_fst.comp (hz j))
  have hY : Measurable Y := by
    refine (?_ : Measurable w).prodMk (hPos.prodMk (measurable_fst.comp (measurable_pi_apply k)))
    exact (measurable_pi_apply i).prodMk
      ((measurable_snd.comp (measurable_pi_apply j)).prodMk (measurable_snd.comp (measurable_pi_apply k)))
  let Sfun : Phase × Phase → ℝ := fun p => switchS D.row N p.1 p.2
  have hSfun : Measurable Sfun := measurable_switchS D.row hN
  let Lmap : (Phase × Pos × Pos) × Pos → Phase × Phase := fun p => (p.1.1, (p.2,p.1.2.2))
  have hLmap : Measurable Lmap := by
    refine Measurable.prodMk (measurable_fst.comp measurable_fst) ?_
    exact measurable_snd.prodMk (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hLcomp : Measurable (Sfun ∘ Lmap) := hSfun.comp hLmap
  have hL : Measurable (fun p : (Phase × Pos × Pos) × Pos => L p.1 p.2) := by
    change Measurable (fun p => ENNReal.ofReal ((Sfun ∘ Lmap) p))
    exact hLcomp.ennreal_ofReal
  let Mmap : (Phase × Pos × Pos) × Pos × Pos → (Phase × Pos × Pos) × Pos := fun p => (p.1,p.2.2)
  have hMmap : Measurable Mmap := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hLM : Measurable (fun p : (Phase × Pos × Pos) × Pos × Pos => L p.1 p.2.2) := by
    change Measurable ((fun q : (Phase × Pos × Pos) × Pos => L q.1 q.2) ∘ Mmap)
    exact hL.comp hMmap
  have hKM : Measurable (fun p : (Phase × Pos × Pos) × Pos × Pos => K p.2.1) :=
    hK.comp (measurable_fst.comp measurable_snd)
  have hF : Measurable F := measurable_const.mul ((hJ.comp measurable_fst).mul (hKM.mul hLM))
  have hL' (p : Phase × Pos × Pos) : Measurable (L p) := by
    let M : Pos → (Phase × Pos × Pos) × Pos := fun x => (p,x)
    have hm : Measurable M := measurable_const.prodMk measurable_id
    change Measurable ((fun q : (Phase × Pos × Pos) × Pos => L q.1 q.2) ∘ M)
    exact hL.comp hm
  have hW : ∀ Z : Config N, 0 ≤ switchS D.row N (Z i) (Z k) := by
    intro Z
    unfold switchS
    split <;> norm_num
  calc
    _ ≤ ∫⁻ Z, F (Y Z) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hu, hJbound] with Z hZu hZ
      by_cases h₀ : cut_raw D n N s i j u Z = 0
      · simp [h₀]
      by_cases h₁ : switchS D.row N (Z i) (Z k) = 0
      · simp [h₁]
      rw [ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (hW Z)), ENNReal.ofReal_mul (abs_nonneg _)]
      have hb := cut_tree_raw_radial D n N s i j u Z hN hR hM hC hZu hsym
      have hc := mul_le_mul' (mul_le_mul' hb (le_refl (L (w Z) (position (Z k))))) (hZ h₀ h₁)
      have he : L (w Z) (position (Z k)) = ENNReal.ofReal (switchS D.row N (Z i) (Z k)) := by
        change ENNReal.ofReal (switchS D.row N (Z i) (position (Z k), velocity (Z k))) = _
        rw [show (position (Z k), velocity (Z k)) = Z k from Prod.eta _]
      change _ ≤ A * (J (w Z) * (K (cut_tree_position D n N s i j u Z) * L (w Z) (position (Z k))))
      rw [← he]
      exact hc.trans_eq (by dsimp [A, K, d]; ac_rfl)
    _ = ∫⁻ p, F p ∂μ.map Y := (lintegral_map hF hY).symm
    _ ≤ ∫⁻ p, F p ∂(q • ν.prod ((volume : Measure Pos).prod volume)) := lintegral_mono' hchart le_rfl
    _ = q * ∫⁻ p, ∫⁻ xy, F (p,xy) ∂((volume : Measure Pos).prod volume) ∂ν := by
      rw [lintegral_smul_measure, smul_eq_mul, lintegral_prod _ hF.aemeasurable]
    _ ≤ _ := by
      rw [mul_assoc]
      have hbound : ∀ p : Phase × Pos × Pos,
          (∫⁻ xy, F (p, xy) ∂((volume : Measure Pos).prod volume)) ≤
            A * ENNReal.ofReal ((4 * Real.pi * (2 : ℝ) ^ (1+d) / (1+d)) *
              signRstar D.row N ^ (1+d)) * (J p * S p) := by
        intro p
        change (∫⁻ xy : Pos × Pos, A * (J p * (K xy.1 * L p xy.2)) ∂((volume : Measure Pos).prod volume)) ≤ _
        have hm : Measurable (fun xy : Pos × Pos => K xy.1 * L p xy.2) :=
          (hK.comp measurable_fst).mul ((hL' p).comp measurable_snd)
        have hm' : Measurable (fun xy : Pos × Pos => J p * (K xy.1 * L p xy.2)) :=
          measurable_const.mul hm
        rw [lintegral_const_mul _ hm', lintegral_const_mul _ hm,
          lintegral_prod_mul hK.aemeasurable (hL' p).aemeasurable,
          cut_tree_radial_integral (signRstar_pos D.row hN) (row_d_nonneg_of_isSignScaleRow D.hrow)]
        have hv := cut_tri_visit_slice D.hrow hN p.1 p.2.2
        refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hv))).trans_eq ?_
        dsimp [P, S, d]
        ac_rfl
      have hI := lintegral_mono hbound (μ := ν)
      have hJS : Measurable (fun p => J p * S p) := by
        have hP : Measurable P := (measurable_snd.comp measurable_fst).sub
          (measurable_snd.comp measurable_snd)
        have hρ : Continuous (fun W : Pos => predictionRho D.row N (signB D.row N) W) := by
          unfold predictionRho
          have hden : Continuous (fun W : Pos => (1 : ℝ) + ‖W‖ ^ 2) :=
            continuous_const.add (continuous_norm.pow 2)
          exact (((continuous_const.add (continuous_norm.pow 2)).div hden
            (fun W => ne_of_gt (show (0 : ℝ) < 1 + ‖W‖ ^ 2 by positivity)))).sqrt
        exact hJ.mul ((measurable_const.mul ((hρ.measurable.comp hP).pow_const _)).mul
          (measurable_const.add hP.norm)).ennreal_ofReal
      rw [lintegral_const_mul _ hJS] at hI
      exact (mul_le_mul' le_rfl hI).trans_eq (by dsimp [A]; ac_rfl)

end RieszChaos.ProofsB
