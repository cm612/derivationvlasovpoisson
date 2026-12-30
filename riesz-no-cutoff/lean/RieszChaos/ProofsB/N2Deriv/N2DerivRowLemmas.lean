module

public import RieszChaos.ProofsB.N2Deriv.N2DerivEstimate
public import RieszChaos.ProofsB.N2.N2RowAux

/-!
# N2: auxiliary estimates for the velocity derivative row bounds

Operator-valued `L¹` row bound, integrability of the shell majorants, and
the integrated majorant estimate obtained from the visit bounds.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- Uniform `L¹` row and column bounds for an operator-valued kernel, with
genuine integrability. -/
def RowL1BoundCLM (μ : Measure Phase) (F : Phase → Phase → Pos →L[ℝ] Pos)
    (b : ℝ) : Prop :=
  (∀ w, Integrable (fun w' => ‖F w w'‖) μ) ∧
    (∀ w', Integrable (fun w => ‖F w w'‖) μ) ∧
      (∀ w, ∫ w', ‖F w w'‖ ∂μ ≤ b) ∧
        (∀ w', ∫ w, ‖F w w'‖ ∂μ ≤ b)

lemma RowL1BoundCLM.mono {μ : Measure Phase} {F : Phase → Phase → Pos →L[ℝ] Pos}
    {b b' : ℝ} (h : RowL1BoundCLM μ F b) (hbb : b ≤ b') :
    RowL1BoundCLM μ F b' := by
  rcases h with ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, fun w => (h3 w).trans hbb, fun w' => (h4 w').trans hbb⟩

lemma integrable_shellMajorant3_of_measurable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {B d : ℝ} (hB : 0 < B) (J : ℕ)
    {Y : X → Pos} (hY : Measurable Y) :
    Integrable (fun x => shellMajorant3 B d J (Y x)) μ := by
  set S : ℝ := ∑ j ∈ Finset.range J, shellM3 B d j
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => shellM3_nonneg hB d j
  have hmeas : AEStronglyMeasurable (fun x => shellMajorant3 B d J (Y x)) μ :=
    ((measurable_shellMajorant3 B d J).comp hY).aestronglyMeasurable
  refine Integrable.of_bound hmeas S (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (shellMajorant3_nonneg hB J (Y x))]
  refine Finset.sum_le_sum fun j _ => ?_
  have hind : Set.indicator {y : Pos | ‖y‖ ≤ shellA B j} (fun _ => (1 : ℝ)) (Y x) ≤ 1 := by
    by_cases hx : Y x ∈ {y : Pos | ‖y‖ ≤ shellA B j} <;> simp [hx]
  calc shellM3 B d j * Set.indicator {y : Pos | ‖y‖ ≤ shellA B j}
        (fun _ => (1 : ℝ)) (Y x)
      ≤ shellM3 B d j * 1 := mul_le_mul_of_nonneg_left hind (shellM3_nonneg hB d j)
    _ = shellM3 B d j := mul_one _

lemma integrable_shellMajorant2V_of_measurable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {B d ν : ℝ} (hB : 0 < B) (J : ℕ)
    {Y W : X → Pos} (hY : Measurable Y) (hW : Measurable W) :
    Integrable (fun x => shellMajorant2V B d ν J (Y x) (W x)) μ := by
  set S : ℝ := ∑ j ∈ Finset.range J, shellM B d j
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => shellM_nonneg hB d j
  have hpair : Measurable (fun x : X => (Y x, W x)) := hY.prodMk hW
  have hmeas : AEStronglyMeasurable
      (fun x => shellMajorant2V B d ν J (Y x) (W x)) μ :=
    ((measurable_shellMajorant2V B d ν J).comp hpair).aestronglyMeasurable
  refine Integrable.of_bound hmeas S (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (shellMajorant2V_nonneg hB ν J (Y x) (W x))]
  refine Finset.sum_le_sum fun j _ => ?_
  have hind : Set.indicator {q : Pos × Pos | ‖q.1‖ ≤ shellA B j ∧ ‖q.2‖ ≤ 3 * ν}
      (fun _ => (1 : ℝ)) (Y x, W x) ≤ 1 := by
    by_cases hx : (Y x, W x) ∈ {q : Pos × Pos | ‖q.1‖ ≤ shellA B j ∧ ‖q.2‖ ≤ 3 * ν} <;>
      simp [hx]
  calc shellM B d j * Set.indicator {q : Pos × Pos | ‖q.1‖ ≤ shellA B j ∧ ‖q.2‖ ≤ 3 * ν}
        (fun _ => (1 : ℝ)) (Y x, W x)
      ≤ shellM B d j * 1 := mul_le_mul_of_nonneg_left hind (shellM_nonneg hB d j)
    _ = shellM B d j := mul_one _

lemma shellMajorant3_congr_norm {B d : ℝ} {J : ℕ} {Y Y' : Pos}
    (h : ‖Y‖ = ‖Y'‖) :
    shellMajorant3 B d J Y = shellMajorant3 B d J Y' := by
  unfold shellMajorant3
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  by_cases hx : ‖Y‖ ≤ shellA B j
  · have hx' : ‖Y'‖ ≤ shellA B j := by rwa [← h]
    rw [Set.indicator_of_mem (show Y ∈ {x : Pos | ‖x‖ ≤ shellA B j} from hx),
      Set.indicator_of_mem (show Y' ∈ {x : Pos | ‖x‖ ≤ shellA B j} from hx')]
  · have hx' : ¬ ‖Y'‖ ≤ shellA B j := by rwa [← h]
    rw [Set.indicator_of_notMem (show Y ∉ {x : Pos | ‖x‖ ≤ shellA B j} from hx),
      Set.indicator_of_notMem (show Y' ∉ {x : Pos | ‖x‖ ≤ shellA B j} from hx')]

lemma shellMajorant2V_congr_norm {B d ν : ℝ} {J : ℕ} {Y Y' W W' : Pos}
    (hY : ‖Y‖ = ‖Y'‖) (hW : ‖W‖ = ‖W'‖) :
    shellMajorant2V B d ν J Y W = shellMajorant2V B d ν J Y' W' := by
  unfold shellMajorant2V
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  by_cases hx : ‖Y‖ ≤ shellA B j ∧ ‖W‖ ≤ 3 * ν
  · have hx' : ‖Y'‖ ≤ shellA B j ∧ ‖W'‖ ≤ 3 * ν := by
      exact ⟨by rw [← hY]; exact hx.1, by rw [← hW]; exact hx.2⟩
    rw [Set.indicator_of_mem (show (Y, W) ∈ {q : Pos × Pos |
        ‖q.1‖ ≤ shellA B j ∧ ‖q.2‖ ≤ 3 * ν} from hx),
      Set.indicator_of_mem (show (Y', W') ∈ {q : Pos × Pos |
        ‖q.1‖ ≤ shellA B j ∧ ‖q.2‖ ≤ 3 * ν} from hx')]
  · have hx' : ¬ (‖Y'‖ ≤ shellA B j ∧ ‖W'‖ ≤ 3 * ν) := by
      rwa [← hY, ← hW]
    rw [Set.indicator_of_notMem (show (Y, W) ∉ {q : Pos × Pos |
        ‖q.1‖ ≤ shellA B j ∧ ‖q.2‖ ≤ 3 * ν} from hx),
      Set.indicator_of_notMem (show (Y', W') ∉ {q : Pos × Pos |
        ‖q.1‖ ≤ shellA B j ∧ ‖q.2‖ ≤ 3 * ν} from hx')]

lemma rawMajorant_swap {P Q B c d ν Bv s : ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (u : ℝ) (z w : Phase) :
    rawMajorant P Q B c d ν Bv s Φ u z w =
      rawMajorant P Q B c d ν Bv s Φ u w z := by
  unfold rawMajorant rawMajorant'
  have h := norm_relPos_relVel_swap Φ (s + u) s z w
  rw [shellMajorant3_congr_norm h.1, shellMajorant2V_congr_norm h.1 h.2]

/-- Integrated majorant bound for a fixed mark, obtained from the one-time and
phase-box visit bounds. -/
lemma integral_rawMajorant'_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ)
    {P Q B c d ν Ap Bv : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hB : 0 < B) (hc : 0 < c) (hν : 0 < ν) (hcB : c ≤ B)
    (hd0 : 0 ≤ d) (hdhalf : d < 1 / 2) (hAp : 0 ≤ Ap) (hBv : 0 ≤ Bv)
    {s r : ℝ} (hs : s ∈ profileTimeInterval T) (hr : r ∈ profileTimeInterval T)
    {Cv Cbox : ℝ} (hCv : 0 ≤ Cv) (hCbox : 0 ≤ Cbox)
    (hvisit3 : ∀ r ∈ profileTimeInterval T, ∀ a : ℝ, 0 < a → ∀ p : Phase,
      (vlasovMeasure f s).real {x : Phase | ‖relPos Φ r s x p‖ ≤ a} ≤ Cv * a ^ 3)
    (hvisitbox : ∀ r ∈ profileTimeInterval T, ∀ a b : ℝ, 0 < a → 0 < b → ∀ p : Phase,
      (vlasovMeasure f s).real {x : Phase |
        ‖relPos Φ r s x p‖ ≤ a ∧ ‖relVel Φ r s x p‖ ≤ b} ≤ Cbox * a ^ 3 * b ^ 3)
    (p : Phase) :
    Integrable (fun x : Phase => rawMajorant' P Q B c d ν Ap Bv
        (relPos Φ r s x p) (relVel Φ r s x p)) (vlasovMeasure f s) ∧
      ∫ x : Phase, rawMajorant' P Q B c d ν Ap Bv
          (relPos Φ r s x p) (relVel Φ r s x p) ∂(vlasovMeasure f s) ≤
        P * Ap * (Cv * 16 * (shellJ B c : ℝ) * B ^ d) +
          Q * Bv * ν⁻¹ * (Cbox * (3 * ν) ^ (3 : ℕ) * 16 *
            (shellJ B c : ℝ) * B ^ (1 + d)) := by
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hs
  have hflow := continuous_flow_shifted hframe hr hs
  have hY : Measurable (fun x : Phase => relPos Φ r s x p) := by
    unfold relPos
    exact (continuous_fst.comp hflow |>.sub continuous_const).measurable
  have hW : Measurable (fun x : Phase => relVel Φ r s x p) := by
    unfold relVel
    exact (continuous_snd.comp hflow |>.sub continuous_const).measurable
  have hM3int : Integrable
      (fun x : Phase => shellMajorant3 B d (shellJ B c) (relPos Φ r s x p))
      (vlasovMeasure f s) :=
    integrable_shellMajorant3_of_measurable hB (shellJ B c) hY
  have hM2int : Integrable
      (fun x : Phase => shellMajorant2V B d ν (shellJ B c)
        (relPos Φ r s x p) (relVel Φ r s x p)) (vlasovMeasure f s) :=
    integrable_shellMajorant2V_of_measurable hB (shellJ B c) hY hW
  have hraw_eq : (fun x : Phase => rawMajorant' P Q B c d ν Ap Bv
        (relPos Φ r s x p) (relVel Φ r s x p)) =
      fun x => (P * Ap) * shellMajorant3 B d (shellJ B c) (relPos Φ r s x p) +
        (Q * Bv * ν⁻¹) * shellMajorant2V B d ν (shellJ B c)
          (relPos Φ r s x p) (relVel Φ r s x p) := by
    funext x
    unfold rawMajorant'
    ring
  rw [hraw_eq]
  have h3int : Integrable (fun x : Phase =>
      (P * Ap) * shellMajorant3 B d (shellJ B c) (relPos Φ r s x p))
      (vlasovMeasure f s) := hM3int.const_mul _
  have h2int : Integrable (fun x : Phase =>
      (Q * Bv * ν⁻¹) * shellMajorant2V B d ν (shellJ B c)
        (relPos Φ r s x p) (relVel Φ r s x p)) (vlasovMeasure f s) :=
    hM2int.const_mul _
  constructor
  · exact h3int.add h2int
  · have hint : ∫ x : Phase, (P * Ap) * shellMajorant3 B d (shellJ B c)
          (relPos Φ r s x p) +
        (Q * Bv * ν⁻¹) * shellMajorant2V B d ν (shellJ B c)
          (relPos Φ r s x p) (relVel Φ r s x p) ∂(vlasovMeasure f s) =
        (P * Ap) * ∫ x : Phase, shellMajorant3 B d (shellJ B c)
            (relPos Φ r s x p) ∂(vlasovMeasure f s) +
          (Q * Bv * ν⁻¹) * ∫ x : Phase, shellMajorant2V B d ν (shellJ B c)
            (relPos Φ r s x p) (relVel Φ r s x p) ∂(vlasovMeasure f s) := by
      rw [integral_add h3int h2int, integral_const_mul, integral_const_mul]
    rw [hint]
    have hb3 := integral_shellMajorant3_le (f := f) (Φ := Φ) hbase hframe
      hB hc hcB hd0 hdhalf hs hr hCv (hvisit3 r hr) p
    have hb2 := integral_shellMajorant2V_le (f := f) (Φ := Φ) hbase hframe
      hB hc hcB hd0 hdhalf hν hs hr hCbox (hvisitbox r hr) p
    have h1 := mul_le_mul_of_nonneg_left hb3 (mul_nonneg hP hAp)
    have h2 := mul_le_mul_of_nonneg_left hb2
      (mul_nonneg (mul_nonneg hQ hBv) (inv_nonneg.mpr hν.le))
    linarith

lemma measurable_rawMajorant'_param_comp {X : Type*} [MeasurableSpace X]
    {P Q B c d ν Bv : ℝ} {Ap : X → ℝ} {Y W : X → Pos}
    (hAp : Measurable Ap) (hY : Measurable Y) (hW : Measurable W) :
    Measurable (fun x => rawMajorant' P Q B c d ν (Ap x) Bv (Y x) (W x)) := by
  unfold rawMajorant'
  refine Measurable.add ?_ ?_
  · exact (hAp.const_mul P).mul ((measurable_shellMajorant3 B d (shellJ B c)).comp hY)
  · have hWm : Measurable (fun x => shellMajorant2V B d ν (shellJ B c) (Y x) (W x)) := by
      unfold shellMajorant2V
      refine Finset.measurable_sum _ fun j _ => ?_
      have hset : MeasurableSet {x : X | ‖Y x‖ ≤ shellA B j ∧ ‖W x‖ ≤ 3 * ν} :=
        (((continuous_norm.measurable.comp hY) measurableSet_Iic).inter
          ((continuous_norm.measurable.comp hW) measurableSet_Iic))
      exact measurable_const.mul (measurable_const.indicator hset)
    exact measurable_const.mul hWm

noncomputable def rawMajorantClamped (P Q B c d ν Bv s L : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (u : ℝ) (z w : Phase) : ℝ :=
  rawMajorant' P Q B c d ν (2 * u) Bv
    (relPos Φ (s + clamp01 L u) s z w) (relVel Φ (s + clamp01 L u) s z w)

lemma rawMajorantClamped_eq_rawMajorant {P Q B c d ν Bv s L u : ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {z w : Phase} (hu : u ∈ Set.Ioc (0 : ℝ) L) :
    rawMajorantClamped P Q B c d ν Bv s L Φ u z w =
      rawMajorant P Q B c d ν Bv s Φ u z w := by
  unfold rawMajorantClamped rawMajorant
  rw [clamp01_eq_of_mem_Ioc hu]

lemma measurable_rawMajorantClamped_row {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {s L : ℝ} (hs : s ∈ Set.Icc 0 T) (hL0 : 0 ≤ L) (hL1 : L ≤ 1)
    (z : Phase) (P Q B c d ν Bv : ℝ) :
    Measurable (fun q : ℝ × Phase =>
      rawMajorantClamped P Q B c d ν Bv s L Φ q.1 z q.2) := by
  have hflow := continuous_flow_clamped (f := f) hframe hs hL0 hL1
  have hz : Continuous (fun q : ℝ × Phase =>
      Φ (s + clamp01 L q.1) s z) :=
    hflow.comp (continuous_fst.prodMk continuous_const)
  have hY : Measurable (fun q : ℝ × Phase =>
      relPos Φ (s + clamp01 L q.1) s z q.2) := by
    unfold relPos
    exact ((continuous_fst.comp hz).sub (continuous_fst.comp hflow)).measurable
  have hW : Measurable (fun q : ℝ × Phase =>
      relVel Φ (s + clamp01 L q.1) s z q.2) := by
    unfold relVel
    exact ((continuous_snd.comp hz).sub (continuous_snd.comp hflow)).measurable
  have hAp : Measurable (fun q : ℝ × Phase => 2 * q.1) :=
    measurable_const.mul measurable_fst
  exact measurable_rawMajorant'_param_comp (P := P) (Q := Q) (B := B) (c := c)
    (d := d) (ν := ν) (Bv := Bv) (Ap := fun q : ℝ × Phase => 2 * q.1) hAp hY hW

lemma measurable_rawMajorantClamped_col {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {s L : ℝ} (hs : s ∈ Set.Icc 0 T) (hL0 : 0 ≤ L) (hL1 : L ≤ 1)
    (w : Phase) (P Q B c d ν Bv : ℝ) :
    Measurable (fun q : ℝ × Phase =>
      rawMajorantClamped P Q B c d ν Bv s L Φ q.1 q.2 w) := by
  have hflow := continuous_flow_clamped (f := f) hframe hs hL0 hL1
  have hw : Continuous (fun q : ℝ × Phase =>
      Φ (s + clamp01 L q.1) s w) :=
    hflow.comp (continuous_fst.prodMk continuous_const)
  have hY : Measurable (fun q : ℝ × Phase =>
      relPos Φ (s + clamp01 L q.1) s q.2 w) := by
    unfold relPos
    exact ((continuous_fst.comp hflow).sub (continuous_fst.comp hw)).measurable
  have hW : Measurable (fun q : ℝ × Phase =>
      relVel Φ (s + clamp01 L q.1) s q.2 w) := by
    unfold relVel
    exact ((continuous_snd.comp hflow).sub (continuous_snd.comp hw)).measurable
  have hAp : Measurable (fun q : ℝ × Phase => 2 * q.1) :=
    measurable_const.mul measurable_fst
  exact measurable_rawMajorant'_param_comp (P := P) (Q := Q) (B := B) (c := c)
    (d := d) (ν := ν) (Bv := Bv) (Ap := fun q : ℝ × Phase => 2 * q.1) hAp hY hW

lemma measurable_rawMajorant_pair_shifted {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {s r : ℝ} (hs : s ∈ profileTimeInterval T) (hr : r ∈ profileTimeInterval T)
    (P Q B c d ν Ap Bv : ℝ) :
    Measurable (fun p : Phase × Phase =>
      rawMajorant' P Q B c d ν Ap Bv
        (relPos Φ r s p.1 p.2) (relVel Φ r s p.1 p.2)) := by
  have hflow := continuous_flow_shifted hframe hr hs
  have hY : Measurable (fun p : Phase × Phase => relPos Φ r s p.1 p.2) := by
    unfold relPos
    have h1 : Continuous (fun p : Phase × Phase => position (Φ r s p.1)) :=
      (continuous_fst.comp hflow).comp continuous_fst
    have h2 : Continuous (fun p : Phase × Phase => position (Φ r s p.2)) :=
      (continuous_fst.comp hflow).comp continuous_snd
    exact (h1.sub h2).measurable
  have hW : Measurable (fun p : Phase × Phase => relVel Φ r s p.1 p.2) := by
    unfold relVel
    have h1 : Continuous (fun p : Phase × Phase => velocity (Φ r s p.1)) :=
      (continuous_snd.comp hflow).comp continuous_fst
    have h2 : Continuous (fun p : Phase × Phase => velocity (Φ r s p.2)) :=
      (continuous_snd.comp hflow).comp continuous_snd
    exact (h1.sub h2).measurable
  exact measurable_rawMajorant'_param_comp (P := P) (Q := Q) (B := B) (c := c)
    (d := d) (ν := ν) (Bv := Bv) (Ap := fun _ : Phase × Phase => Ap)
    measurable_const hY hW

lemma integrable_rawMajorant_rel {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ)
    {P Q B c d ν Ap Bv : ℝ} (hB : 0 < B)
    {s r : ℝ} (hs : s ∈ profileTimeInterval T) (hr : r ∈ profileTimeInterval T)
    (p : Phase) :
    Integrable (fun x : Phase => rawMajorant' P Q B c d ν Ap Bv
        (relPos Φ r s x p) (relVel Φ r s x p)) (vlasovMeasure f s) := by
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hs
  have hflow := continuous_flow_shifted hframe hr hs
  have hY : Measurable (fun x : Phase => relPos Φ r s x p) := by
    unfold relPos
    exact ((continuous_fst.comp hflow).sub continuous_const).measurable
  have hW : Measurable (fun x : Phase => relVel Φ r s x p) := by
    unfold relVel
    exact ((continuous_snd.comp hflow).sub continuous_const).measurable
  have hM3int : Integrable
      (fun x : Phase => shellMajorant3 B d (shellJ B c) (relPos Φ r s x p))
      (vlasovMeasure f s) :=
    integrable_shellMajorant3_of_measurable hB (shellJ B c) hY
  have hM2int : Integrable
      (fun x : Phase => shellMajorant2V B d ν (shellJ B c)
        (relPos Φ r s x p) (relVel Φ r s x p)) (vlasovMeasure f s) :=
    integrable_shellMajorant2V_of_measurable hB (shellJ B c) hY hW
  have hraw_eq : (fun x : Phase => rawMajorant' P Q B c d ν Ap Bv
        (relPos Φ r s x p) (relVel Φ r s x p)) =
      fun x => (P * Ap) * shellMajorant3 B d (shellJ B c) (relPos Φ r s x p) +
        (Q * Bv * ν⁻¹) * shellMajorant2V B d ν (shellJ B c)
          (relPos Φ r s x p) (relVel Φ r s x p) := by
    funext x
    unfold rawMajorant'
    ring
  rw [hraw_eq]
  exact (hM3int.const_mul _).add (hM2int.const_mul _)

end RieszChaos.N2
