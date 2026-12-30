module

public import RieszChaos.ProofsB.Lead.CrfB

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace RieszChaos.ProofsB

lemma crf_lint_prod_mul {F G : Phase → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) :
    ∫⁻ p : CrsVar, F p.1 * G p.2 = (∫⁻ q : Phase, F q) * ∫⁻ q : Phase, G q := by
  rw [Measure.volume_eq_prod]
  exact lintegral_prod_mul hF.aemeasurable hG.aemeasurable

lemma crf_lint_prod_mul_ph {F G : Pos → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) :
    ∫⁻ q : Phase, F q.1 * G q.2 = (∫⁻ x, F x) * ∫⁻ y, G y := by
  rw [Measure.volume_eq_prod]
  exact lintegral_prod_mul hF.aemeasurable hG.aemeasurable

/-- The set `‖y + (v - w)‖ ≤ b` on `((x,v),(w,y))`. -/
def crfS2 (b : ℝ) : Set CrsVar := {p | ‖p.2.2 + (p.1.2 - p.2.1)‖ ≤ b}

lemma crfS2_ind_y (b : ℝ) (q : Phase) (w y : Pos) :
    (crfS2 b).indicator (fun _ => (1 : ℝ≥0∞)) (q, (w, y)) =
      (Metric.closedBall (w - q.2) b).indicator (fun _ => (1 : ℝ≥0∞)) y := by
  by_cases h : ‖y + (q.2 - w)‖ ≤ b
  · rw [indicator_of_mem (show (q, (w, y)) ∈ crfS2 b from h),
      indicator_of_mem ((crf_mem_ball2 q.2 w y b).1 h)]
  · rw [indicator_of_notMem (show (q, (w, y)) ∉ crfS2 b from h),
      indicator_of_notMem (fun hm => h ((crf_mem_ball2 q.2 w y b).2 hm))]

lemma crfS2_ind_w (b : ℝ) (q : Phase) (y w : Pos) :
    (crfS2 b).indicator (fun _ => (1 : ℝ≥0∞)) (q, (w, y)) =
      (Metric.closedBall (y + q.2) b).indicator (fun _ => (1 : ℝ≥0∞)) w := by
  by_cases h : ‖y + (q.2 - w)‖ ≤ b
  · rw [indicator_of_mem (show (q, (w, y)) ∈ crfS2 b from h),
      indicator_of_mem ((crf_mem_ball2' q.2 y w b).1 h)]
  · rw [indicator_of_notMem (show (q, (w, y)) ∉ crfS2 b from h),
      indicator_of_notMem (fun hm => h ((crf_mem_ball2' q.2 y w b).2 hm))]

lemma crf_ind_one_vol (c : Pos) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ y, (Metric.closedBall c r).indicator (fun _ => (1 : ℝ≥0∞)) y = ENNReal.ofReal (r ^ 3) * crfKap := by
  rw [lintegral_indicator_const measurableSet_closedBall, one_mul, crf_vol_closedBall c hr]

lemma crf_ind_one_vol_dual (c : Pos) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ w, (Metric.closedBall c r).indicator (fun _ => (1 : ℝ≥0∞)) w = ENNReal.ofReal (r ^ 3) * crfKap :=
  crf_ind_one_vol c hr

lemma crf_ind_one_ne_top {r : ℝ} : ENNReal.ofReal (r ^ 3) * crfKap ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top crfKap_ne_top

/-- Bound on the set `{‖y‖ ≤ a}` (first marginal). -/
theorem crf_P_R1 {f : ℝ → Phase → ℝ} {r C : ℝ} (hC0 : 0 ≤ C)
    (hpos : ∀ z : Phase, 0 ≤ f r z)
    (hmaj : ∀ x v : Pos, f r (x, v) ≤ C * (crfPhi x * crfPhi v))
    {a : ℝ} (ha : 0 ≤ a) :
    crfP f r {p : CrsVar | ‖p.2.2‖ ≤ a} ≤
      ENNReal.ofReal (C ^ 2) * ((∫⁻ p, crfW1 p) * ((∫⁻ w, crfW2 w) *
        (ENNReal.ofReal (a ^ 3) * crfKap))) := by
  set S := {p : CrsVar | ‖p.2.2‖ ≤ a} with hSdef
  set H : CrsVar → ℝ≥0∞ := fun p => ENNReal.ofReal (C ^ 2) * (crfW1 p.1 *
    (crfW2 p.2.1 * (Metric.closedBall (0 : Pos) a).indicator (fun _ => (1 : ℝ≥0∞)) p.2.2)) with hHdef
  have hH : ∀ p ∈ S, ENNReal.ofReal (crfDens f r p) ≤ H p := by
    intro p hp
    have hmem : p.2.2 ∈ Metric.closedBall (0 : Pos) a := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hp
    rw [hHdef]
    simp only
    rw [indicator_of_mem hmem, mul_one]
    exact crf_dens_le hC0 hpos hmaj p
  refine le_trans (crfP_le_of (crf_ind_meas_R1 a) hH) (le_of_eq ?_)
  rw [hHdef]
  simp only
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  rw [crf_lint_prod_mul (F := crfW1)
    (G := fun q : Phase => crfW2 q.1 * (Metric.closedBall (0 : Pos) a).indicator (fun _ => (1 : ℝ≥0∞)) q.2)
    crfW1_meas ((crfW2_meas.comp measurable_fst).mul
      (measurable_const.indicator measurableSet_closedBall |>.comp measurable_snd))]
  congr 1
  rw [crf_lint_prod_mul_ph (F := crfW2)
    (G := (Metric.closedBall (0 : Pos) a).indicator (fun _ => (1 : ℝ≥0∞)))
    crfW2_meas (measurable_const.indicator measurableSet_closedBall)]
  rw [crf_ind_one_vol 0 ha]

end RieszChaos.ProofsB

namespace RieszChaos.ProofsB

lemma crf_ind_ne_top (s : Set Pos) (y : Pos) : s.indicator (fun _ => (1 : ℝ≥0∞)) y ≠ ∞ := by
  unfold Set.indicator; split_ifs <;> simp

lemma crf_W2_le_one (w : Pos) : crfW2 w ≤ 1 :=
  ENNReal.ofReal_le_one.2 (crfPhi_le_one w)

lemma crf_W1_ne_top (p : Phase) : crfW1 p ≠ ∞ := ENNReal.ofReal_ne_top

lemma crf_W2_ne_top (w : Pos) : crfW2 w ≠ ∞ := ENNReal.ofReal_ne_top

/-- Bound on the set `{‖y + (v-w)‖ ≤ b}` (second marginal). -/
theorem crf_P_R2 {f : ℝ → Phase → ℝ} {r C : ℝ} (hC0 : 0 ≤ C)
    (hpos : ∀ z : Phase, 0 ≤ f r z)
    (hmaj : ∀ x v : Pos, f r (x, v) ≤ C * (crfPhi x * crfPhi v))
    {b : ℝ} (hb : 0 ≤ b) :
    crfP f r (crfS2 b) ≤
      ENNReal.ofReal (C ^ 2) * ((∫⁻ p, crfW1 p) * ((∫⁻ w, crfW2 w) *
        (ENNReal.ofReal (b ^ 3) * crfKap))) := by
  have hS : MeasurableSet (crfS2 b) := crf_ind_meas_R2 b
  have hmeasInd : Measurable ((crfS2 b).indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hS
  set H : CrsVar → ℝ≥0∞ := fun p => ENNReal.ofReal (C ^ 2) * (crfW1 p.1 *
    (crfW2 p.2.1 * (crfS2 b).indicator (fun _ => (1 : ℝ≥0∞)) p)) with hHdef
  have hH : ∀ p ∈ crfS2 b, ENNReal.ofReal (crfDens f r p) ≤ H p := by
    intro p hp
    rw [hHdef]
    simp only
    rw [indicator_of_mem hp, mul_one]
    exact crf_dens_le hC0 hpos hmaj p
  refine le_trans (crfP_le_of hS hH) (le_of_eq ?_)
  rw [hHdef]
  simp only
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  have hmeasF : Measurable (fun a : CrsVar => crfW1 a.1 *
      (crfW2 a.2.1 * (crfS2 b).indicator (fun _ => (1 : ℝ≥0∞)) a)) :=
    (crfW1_meas.comp measurable_fst).mul
      ((crfW2_meas.comp (measurable_fst.comp measurable_snd)).mul hmeasInd)
  have inner : ∀ q : Phase, ∫⁻ r : Phase, crfW1 q *
      (crfW2 r.1 * (crfS2 b).indicator (fun _ => (1 : ℝ≥0∞)) (q, r))
      = crfW1 q * ((∫⁻ w, crfW2 w) * (ENNReal.ofReal (b ^ 3) * crfKap)) := by
    intro q
    rw [lintegral_const_mul' _ _ (crf_W1_ne_top q)]
    congr 1
    have hw : ∀ w : Pos, ∫⁻ y : Pos, crfW2 w * (crfS2 b).indicator (fun _ => (1 : ℝ≥0∞)) (q, (w, y))
        = crfW2 w * (ENNReal.ofReal (b ^ 3) * crfKap) := by
      intro w
      simp only [crfS2_ind_y]
      rw [lintegral_const_mul' _ _ (crf_W2_ne_top w), crf_ind_one_vol _ hb]
    have hmeasG : Measurable (fun r : Phase => crfW2 r.1 *
        (crfS2 b).indicator (fun _ => (1 : ℝ≥0∞)) (q, r)) :=
      (crfW2_meas.comp measurable_fst).mul (hmeasInd.comp (measurable_const.prodMk measurable_id))
    have hp : ∫⁻ r : Phase, crfW2 r.1 * (crfS2 b).indicator (fun _ => (1 : ℝ≥0∞)) (q, r)
        = ∫⁻ w : Pos, ∫⁻ y : Pos, crfW2 w * (crfS2 b).indicator (fun _ => (1 : ℝ≥0∞)) (q, (w, y)) := by
      rw [Measure.volume_eq_prod]
      exact lintegral_prod _ hmeasG.aemeasurable
    rw [hp]
    simp only [hw]
    rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top crfKap_ne_top)]
  have houter : ∫⁻ a : CrsVar, crfW1 a.1 * (crfW2 a.2.1 * (crfS2 b).indicator (fun _ => (1 : ℝ≥0∞)) a)
      = ∫⁻ q : Phase, ∫⁻ r : Phase, crfW1 q *
          (crfW2 r.1 * (crfS2 b).indicator (fun _ => (1 : ℝ≥0∞)) (q, r)) := by
    rw [Measure.volume_eq_prod]
    exact lintegral_prod _ hmeasF.aemeasurable
  rw [houter]
  simp only [inner]
  rw [lintegral_mul_const _ crfW1_meas]

end RieszChaos.ProofsB

namespace RieszChaos.ProofsB

/-- Bound on the set `{‖y‖ ≤ a} ∩ {‖y + (v-w)‖ ≤ b}` (joint bound). -/
theorem crf_P_R12 {f : ℝ → Phase → ℝ} {r C : ℝ} (hC0 : 0 ≤ C)
    (hpos : ∀ z : Phase, 0 ≤ f r z)
    (hmaj : ∀ x v : Pos, f r (x, v) ≤ C * (crfPhi x * crfPhi v))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    crfP f r ({p : CrsVar | ‖p.2.2‖ ≤ a} ∩ crfS2 b) ≤
      ENNReal.ofReal (C ^ 2) * ((∫⁻ p, crfW1 p) * ((ENNReal.ofReal (a ^ 3) * crfKap) *
        (ENNReal.ofReal (b ^ 3) * crfKap))) := by
  have hSA : MeasurableSet {p : CrsVar | ‖p.2.2‖ ≤ a} := crf_ind_meas_R1 a
  have hS : MeasurableSet (crfS2 b) := crf_ind_meas_R2 b
  have hindA : Measurable ((Metric.closedBall (0 : Pos) a).indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator measurableSet_closedBall
  have hindS : Measurable ((crfS2 b).indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hS
  set H : CrsVar → ℝ≥0∞ := fun p => ENNReal.ofReal (C ^ 2) * (crfW1 p.1 *
    ((Metric.closedBall (0 : Pos) a).indicator (fun _ => (1 : ℝ≥0∞)) p.2.2 *
      (crfS2 b).indicator (fun _ => (1 : ℝ≥0∞)) p)) with hHdef
  have hH : ∀ p ∈ ({p : CrsVar | ‖p.2.2‖ ≤ a} ∩ crfS2 b), ENNReal.ofReal (crfDens f r p) ≤ H p := by
    intro p hp
    have hmemA : p.2.2 ∈ Metric.closedBall (0 : Pos) a := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hp.1
    have e : H p = ENNReal.ofReal (C ^ 2) * (crfW1 p.1 * 1) := by
      rw [hHdef]
      simp only
      rw [indicator_of_mem hmemA, indicator_of_mem hp.2, mul_one, mul_one]
    rw [e]
    calc ENNReal.ofReal (crfDens f r p)
        ≤ ENNReal.ofReal (C ^ 2) * (crfW1 p.1 * crfW2 p.2.1) := crf_dens_le hC0 hpos hmaj p
      _ ≤ ENNReal.ofReal (C ^ 2) * (crfW1 p.1 * 1) :=
          by gcongr; exact crf_W2_le_one _
  refine le_trans (crfP_le_of (hSA.inter hS) hH) (le_of_eq ?_)
  rw [hHdef]
  simp only
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  have hmeasF : Measurable (fun a' : CrsVar => crfW1 a'.1 *
      ((Metric.closedBall (0 : Pos) a).indicator (fun _ => (1 : ℝ≥0∞)) a'.2.2 *
        (crfS2 b).indicator (fun _ => (1 : ℝ≥0∞)) a')) :=
    (crfW1_meas.comp measurable_fst).mul ((hindA.comp (measurable_snd.snd)).mul hindS)
  have inner : ∀ q : Phase, ∫⁻ r : Phase, crfW1 q *
      ((Metric.closedBall (0 : Pos) a).indicator (fun _ => (1 : ℝ≥0∞)) r.2 *
        (crfS2 b).indicator (fun _ => (1 : ℝ≥0∞)) (q, r))
      = crfW1 q * ((ENNReal.ofReal (a ^ 3) * crfKap) * (ENNReal.ofReal (b ^ 3) * crfKap)) := by
    intro q
    rw [lintegral_const_mul' _ _ (crf_W1_ne_top q)]
    congr 1
    have hmeasG : Measurable (fun r : Phase =>
        (Metric.closedBall (0 : Pos) a).indicator (fun _ => (1 : ℝ≥0∞)) r.2 *
          (crfS2 b).indicator (fun _ => (1 : ℝ≥0∞)) (q, r)) :=
      (hindA.comp measurable_snd).mul (hindS.comp (measurable_const.prodMk measurable_id))
    have hy : ∀ y : Pos, ∫⁻ w : Pos, (Metric.closedBall (0 : Pos) a).indicator (fun _ => (1 : ℝ≥0∞)) y *
        (crfS2 b).indicator (fun _ => (1 : ℝ≥0∞)) (q, (w, y))
        = (Metric.closedBall (0 : Pos) a).indicator (fun _ => (1 : ℝ≥0∞)) y *
          (ENNReal.ofReal (b ^ 3) * crfKap) := by
      intro y
      simp only [crfS2_ind_w]
      rw [lintegral_const_mul' _ _ (crf_ind_ne_top _ y), crf_ind_one_vol _ hb]
    have hp : ∫⁻ r : Phase, (Metric.closedBall (0 : Pos) a).indicator (fun _ => (1 : ℝ≥0∞)) r.2 *
          (crfS2 b).indicator (fun _ => (1 : ℝ≥0∞)) (q, r)
        = ∫⁻ y : Pos, ∫⁻ w : Pos, (Metric.closedBall (0 : Pos) a).indicator (fun _ => (1 : ℝ≥0∞)) y *
          (crfS2 b).indicator (fun _ => (1 : ℝ≥0∞)) (q, (w, y)) := by
      rw [Measure.volume_eq_prod]
      exact lintegral_prod_symm _ hmeasG.aemeasurable
    rw [hp]
    simp only [hy]
    rw [lintegral_mul_const _ hindA, crf_ind_one_vol 0 ha]
  have houter : ∫⁻ a' : CrsVar, crfW1 a'.1 *
      ((Metric.closedBall (0 : Pos) a).indicator (fun _ => (1 : ℝ≥0∞)) a'.2.2 *
        (crfS2 b).indicator (fun _ => (1 : ℝ≥0∞)) a')
      = ∫⁻ q : Phase, ∫⁻ r : Phase, crfW1 q *
        ((Metric.closedBall (0 : Pos) a).indicator (fun _ => (1 : ℝ≥0∞)) r.2 *
          (crfS2 b).indicator (fun _ => (1 : ℝ≥0∞)) (q, r)) := by
    rw [Measure.volume_eq_prod]
    exact lintegral_prod _ hmeasF.aemeasurable
  rw [houter]
  simp only [inner]
  rw [lintegral_mul_const _ crfW1_meas]

end RieszChaos.ProofsB
