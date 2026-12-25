module

public import RieszChaos.ProofsB.N2Deriv.N2DerivMajorant

/-!
# N2: pointwise majorants for the velocity derivative of `A`
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

lemma measurable_shellMajorant3 (B d : ℝ) (J : ℕ) :
    Measurable (shellMajorant3 B d J) := by
  unfold shellMajorant3
  refine Finset.measurable_sum _ fun j _ => ?_
  exact measurable_const.mul
    (measurable_const.indicator ((continuous_norm.measurable) measurableSet_Iic))

lemma measurable_shellMajorant2V (B d ν : ℝ) (J : ℕ) :
    Measurable (fun q : Pos × Pos => shellMajorant2V B d ν J q.1 q.2) := by
  unfold shellMajorant2V
  refine Finset.measurable_sum _ fun j _ => ?_
  exact measurable_const.mul (measurable_const.indicator
    (((continuous_norm.comp continuous_fst).measurable measurableSet_Iic).inter
      ((continuous_norm.comp continuous_snd).measurable measurableSet_Iic)))

noncomputable def derivP (α Cχ : ℝ) : ℝ := 8 * (4 * (2 + α) + 6 * Cχ)

noncomputable def derivQ (Cχ : ℝ) : ℝ := 8 * Cχ

noncomputable def shellMajorantM (B d : ℝ) (J : ℕ) (Y : Pos) : ℝ :=
  ∑ j ∈ Finset.range J, shellM B d j *
    Set.indicator {x : Pos | ‖x‖ ≤ shellA B j} (fun _ => (1 : ℝ)) Y

lemma shellMajorant2V_eq (B d ν : ℝ) (J : ℕ) (Y W : Pos) :
    shellMajorant2V B d ν J Y W =
      if ‖W‖ ≤ 3 * ν then shellMajorantM B d J Y else 0 := by
  by_cases hW : ‖W‖ ≤ 3 * ν
  · rw [if_pos hW]
    unfold shellMajorant2V shellMajorantM
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    by_cases hY : ‖Y‖ ≤ shellA B j
    · have hmem : (Y, W) ∈ {x : Pos × Pos | ‖x.1‖ ≤ shellA B j ∧ ‖x.2‖ ≤ 3 * ν} :=
        ⟨hY, hW⟩
      have hmem' : Y ∈ {x : Pos | ‖x‖ ≤ shellA B j} := hY
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
    · have hmem : (Y, W) ∉ {x : Pos × Pos | ‖x.1‖ ≤ shellA B j ∧ ‖x.2‖ ≤ 3 * ν} :=
        fun h => hY h.1
      have hmem' : Y ∉ {x : Pos | ‖x‖ ≤ shellA B j} := hY
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
  · rw [if_neg hW]
    unfold shellMajorant2V
    apply Finset.sum_eq_zero
    intro j _
    have hnot : (Y, W) ∉ {x : Pos × Pos | ‖x.1‖ ≤ shellA B j ∧ ‖x.2‖ ≤ 3 * ν} :=
      fun h => hW h.2
    rw [Set.indicator_of_notMem hnot, mul_zero]

lemma shellMajorantM_nonneg {B d : ℝ} (hB : 0 < B) (J : ℕ) (Y : Pos) :
    0 ≤ shellMajorantM B d J Y :=
  Finset.sum_nonneg fun j _ =>
    mul_nonneg (shellM_nonneg hB d j) (Set.indicator_nonneg (fun _ _ => by norm_num) _)

noncomputable def rawMajorant' (P Q B c d ν Ap Bv : ℝ) (Y W : Pos) : ℝ :=
  P * Ap * shellMajorant3 B d (shellJ B c) Y +
    Q * Bv * ν⁻¹ * shellMajorant2V B d ν (shellJ B c) Y W

noncomputable def rawMajorant (P Q B c d ν Bv s : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (u : ℝ) (z w : Phase) : ℝ :=
  rawMajorant' P Q B c d ν (2 * u) Bv (relPos Φ (s + u) s z w) (relVel Φ (s + u) s z w)

lemma rawMajorant'_nonneg {P Q B c d ν Ap Bv : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hB : 0 < B) (hν : 0 < ν) (hAp : 0 ≤ Ap) (hBv : 0 ≤ Bv) (Y W : Pos) :
    0 ≤ rawMajorant' P Q B c d ν Ap Bv Y W := by
  unfold rawMajorant'
  have h3 := shellMajorant3_nonneg (B := B) (d := d) hB (shellJ B c) Y
  have h2 := shellMajorant2V_nonneg (B := B) (d := d) hB ν (shellJ B c) Y W
  positivity

lemma norm_rawKernelVelFirst_le_majorant {α B c ν d Ap Bv : ℝ} {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (hB : 0 < B) (hc : 0 < c) (hnu : 0 < ν) (hcB : c ≤ B)
    (hα : 0 < α) (hd0 : 0 ≤ d) (hdhalf : d < 1 / 2) (hdα : α ≤ 2 - d)
    (h2B : 2 * B ≤ 1 / 2)
    {Cχ : ℝ} (hCχ0 : 0 ≤ Cχ) (hCχ : ∀ r : ℝ, 0 < r → |deriv χ r| ≤ Cχ)
    (hAp0 : 0 ≤ Ap) (hBv0 : 0 ≤ Bv) {Φ : ℝ → ℝ → Phase → Phase} {r s : ℝ}
    (hposlip : ∀ (x v₁ v₂ : Pos),
      ‖position (Φ r s (x, v₁)) - position (Φ r s (x, v₂))‖ ≤ Ap * ‖v₁ - v₂‖)
    (hvellip : ∀ (x v₁ v₂ : Pos),
      ‖velocity (Φ r s (x, v₁)) - velocity (Φ r s (x, v₂))‖ ≤ Bv * ‖v₁ - v₂‖)
    (z w : Phase) :
    ‖rawKernelVelFirst α χ B c ν Φ r s z w‖ ≤
      rawMajorant' (derivP α Cχ) (derivQ Cχ) B c d ν Ap Bv
        (relPos Φ r s z w) (relVel Φ r s z w) := by
  have hY := norm_rawKernelVelFirst_le (α := α) (B := B) (c := c) (ν := ν) (d := d)
    (Ap := Ap) (Bv := Bv) hχ hB hc hnu hcB hα hd0 hdα h2B hCχ0 hCχ hAp0 hBv0
    Φ hposlip hvellip z w
  set Y := relPos Φ r s z w
  set W := relVel Φ r s z w
  by_cases hout : ‖Y‖ < c / 2 ∨ 2 * B < ‖Y‖
  · rw [if_pos hout] at hY
    refine hY.trans ?_
    unfold rawMajorant'
    have hP0 : 0 ≤ derivP α Cχ := by unfold derivP; positivity
    have hQ0 : 0 ≤ derivQ Cχ := by unfold derivQ; positivity
    exact rawMajorant'_nonneg hP0 hQ0 hB hnu hAp0 hBv0 Y W
  · rw [if_neg hout] at hY
    push_neg at hout
    obtain ⟨hYlo, hYhi⟩ := hout
    have h3 := rpow_le_shellMajorant3 hB hc hcB hd0 hdhalf hYlo hYhi
    have hM := rpow_le_shellMajorantM hB hc hcB hd0 hdhalf hYlo hYhi
    have hK1 : 0 ≤ 4 * (2 + α) + 6 * Cχ := by positivity
    by_cases hW3 : ‖W‖ ≤ 3 * ν
    · unfold rawMajorant' derivP derivQ
      rw [shellMajorant2V_eq, if_pos hW3]
      have hb1 := mul_le_mul_of_nonneg_left h3
        (by positivity : 0 ≤ (4 * (2 + α) + 6 * Cχ) * Ap)
      have hb2 := mul_le_mul_of_nonneg_left hM
        (by positivity : 0 ≤ Cχ * Bv * ν⁻¹)
      have hY' := hY
      rw [if_pos hW3] at hY'
      calc ‖rawKernelVelFirst α χ B c ν Φ r s z w‖
          ≤ (4 * (2 + α) + 6 * Cχ) * Ap * ‖Y‖ ^ (-(3 - d)) +
              Cχ * Bv * ν⁻¹ * ‖Y‖ ^ (-(2 - d)) := by simpa using hY'
        _ ≤ (4 * (2 + α) + 6 * Cχ) * Ap * (8 * shellMajorant3 B d (shellJ B c) Y) +
              Cχ * Bv * ν⁻¹ * (8 * shellMajorantM B d (shellJ B c) Y) := by
            exact add_le_add hb1 hb2
        _ = 8 * (4 * (2 + α) + 6 * Cχ) * Ap * shellMajorant3 B d (shellJ B c) Y +
              8 * Cχ * Bv * ν⁻¹ * shellMajorantM B d (shellJ B c) Y := by ring
    · have hW3' : ¬ ‖W‖ ≤ 3 * ν := hW3
      rw [if_neg hW3'] at hY
      unfold rawMajorant' derivP derivQ
      rw [shellMajorant2V_eq, if_neg hW3']
      have hb1 := mul_le_mul_of_nonneg_left h3
        (by positivity : 0 ≤ (4 * (2 + α) + 6 * Cχ) * Ap)
      calc ‖rawKernelVelFirst α χ B c ν Φ r s z w‖
          ≤ (4 * (2 + α) + 6 * Cχ) * Ap * ‖Y‖ ^ (-(3 - d)) := by simpa using hY
        _ ≤ (4 * (2 + α) + 6 * Cχ) * Ap * (8 * shellMajorant3 B d (shellJ B c) Y) := by
            exact hb1
        _ = 8 * (4 * (2 + α) + 6 * Cχ) * Ap * shellMajorant3 B d (shellJ B c) Y := by ring
        _ = 8 * (4 * (2 + α) + 6 * Cχ) * Ap * shellMajorant3 B d (shellJ B c) Y +
              8 * Cχ * Bv * ν⁻¹ * 0 := by ring

lemma measurable_rawMajorant'_comp {X : Type*} [MeasurableSpace X]
    {P Q B c d ν Ap Bv : ℝ} {Y W : X → Pos} (hY : Measurable Y) (hW : Measurable W) :
    Measurable (fun x => rawMajorant' P Q B c d ν Ap Bv (Y x) (W x)) := by
  unfold rawMajorant'
  refine Measurable.add ?_ ?_
  · exact measurable_const.mul ((measurable_shellMajorant3 B d (shellJ B c)).comp hY)
  · have hWm : Measurable (fun x => shellMajorant2V B d ν (shellJ B c) (Y x) (W x)) := by
      unfold shellMajorant2V
      refine Finset.measurable_sum _ fun j _ => ?_
      have hset : MeasurableSet {x : X | ‖Y x‖ ≤ shellA B j ∧ ‖W x‖ ≤ 3 * ν} :=
        (((continuous_norm.measurable.comp hY) measurableSet_Iic).inter
          ((continuous_norm.measurable.comp hW) measurableSet_Iic))
      exact measurable_const.mul (measurable_const.indicator hset)
    exact measurable_const.mul hWm

lemma rawMajorant'_le_sum {P Q B c d ν Ap Bv : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hB : 0 < B) (hAp : 0 ≤ Ap) (hν : 0 < ν) (hBv : 0 ≤ Bv) (Y W : Pos) :
    rawMajorant' P Q B c d ν Ap Bv Y W ≤
      P * Ap * (∑ j ∈ Finset.range (shellJ B c), shellM3 B d j) +
      Q * Bv * ν⁻¹ * (∑ j ∈ Finset.range (shellJ B c), shellM B d j) := by
  unfold rawMajorant' shellMajorant3 shellMajorant2V
  have hsum3 : (∑ j ∈ Finset.range (shellJ B c), shellM3 B d j *
      Set.indicator {x : Pos | ‖x‖ ≤ shellA B j} (fun _ => (1 : ℝ)) Y) ≤
      ∑ j ∈ Finset.range (shellJ B c), shellM3 B d j := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hind : Set.indicator {x : Pos | ‖x‖ ≤ shellA B j} (fun _ => (1 : ℝ)) Y ≤ 1 := by
      by_cases hx : Y ∈ {x : Pos | ‖x‖ ≤ shellA B j} <;> simp [hx]
    calc shellM3 B d j * Set.indicator {x : Pos | ‖x‖ ≤ shellA B j} (fun _ => (1 : ℝ)) Y
        ≤ shellM3 B d j * 1 := mul_le_mul_of_nonneg_left hind
          (shellM3_nonneg hB d j)
      _ = shellM3 B d j := mul_one _
  have hsum2 : (∑ j ∈ Finset.range (shellJ B c), shellM B d j *
      Set.indicator {x : Pos × Pos | ‖x.1‖ ≤ shellA B j ∧ ‖x.2‖ ≤ 3 * ν}
        (fun _ => (1 : ℝ)) (Y, W)) ≤
      ∑ j ∈ Finset.range (shellJ B c), shellM B d j := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hind : Set.indicator {x : Pos × Pos | ‖x.1‖ ≤ shellA B j ∧ ‖x.2‖ ≤ 3 * ν}
        (fun _ => (1 : ℝ)) (Y, W) ≤ 1 := by
      by_cases hx : (Y, W) ∈ {x : Pos × Pos | ‖x.1‖ ≤ shellA B j ∧ ‖x.2‖ ≤ 3 * ν} <;>
        simp [hx]
    calc shellM B d j * Set.indicator {x : Pos × Pos | ‖x.1‖ ≤ shellA B j ∧ ‖x.2‖ ≤ 3 * ν}
          (fun _ => (1 : ℝ)) (Y, W)
        ≤ shellM B d j * 1 := mul_le_mul_of_nonneg_left hind (shellM_nonneg hB d j)
      _ = shellM B d j := mul_one _
  have h1 := mul_le_mul_of_nonneg_left hsum3 (by positivity : 0 ≤ P * Ap)
  have h2 := mul_le_mul_of_nonneg_left hsum2 (by positivity : 0 ≤ Q * Bv * ν⁻¹)
  linarith

lemma norm_centredKernelVel_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {B c ν d L Bv : ℝ} (hB : 0 < B) (hc : 0 < c) (hnu : 0 < ν) (hcB : c ≤ B)
    (hα : 0 < α) (hd0 : 0 ≤ d) (hdhalf : d < 1 / 2) (hdα : α ≤ 2 - d)
    (h2B : 2 * B ≤ 1 / 2)
    {Cχ : ℝ} (hCχ0 : 0 ≤ Cχ) (hCχ : ∀ r : ℝ, 0 < r → |deriv χ r| ≤ Cχ)
    (hBv0 : 0 ≤ Bv) {s u : ℝ} (hs : s ∈ Set.Icc 0 T) (hu : u ∈ Set.Ioc (0 : ℝ) L)
    (hL1 : L ≤ 1)
    (hposlip : ∀ (x v₁ v₂ : Pos),
      ‖position (Φ (s + u) s (x, v₁)) - position (Φ (s + u) s (x, v₂))‖ ≤ 2 * u * ‖v₁ - v₂‖)
    (hvellip : ∀ (x v₁ v₂ : Pos),
      ‖velocity (Φ (s + u) s (x, v₁)) - velocity (Φ (s + u) s (x, v₂))‖ ≤ Bv * ‖v₁ - v₂‖)
    (z w : Phase) :
    ‖fderiv ℝ (fun v : Pos =>
        centredKernel α f χ B c ν Φ (s + u) s (position z, v) w) (velocity z)‖ ≤
      rawMajorant (derivP α Cχ) (derivQ Cχ) B c d ν Bv s Φ u z w +
        ∫ w' : Phase, rawMajorant (derivP α Cχ) (derivQ Cχ) B c d ν Bv s Φ u z w'
          ∂(vlasovMeasure f s) := by
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  have hr : s + u ∈ profileTimeInterval T :=
    ⟨by linarith [hs.1, hu.1.le], by linarith [hs.2, hu.2, hL1]⟩
  have hmem : s + u ∈ profileTimeInterval T := hr
  let P : ℝ := derivP α Cχ
  let Q : ℝ := derivQ Cχ
  have hP0 : 0 ≤ P := by unfold P derivP; positivity
  have hQ0 : 0 ≤ Q := by unfold Q derivQ; positivity
  let G : Phase → ℝ := fun w' =>
    rawMajorant P Q B c d ν Bv s Φ u z w'
  have hG_eq : ∀ w' : Phase, G w' =
      rawMajorant' P Q B c d ν (2 * u) Bv
        (relPos Φ (s + u) s z w') (relVel Φ (s + u) s z w') := fun w' => rfl
  have hflow := continuous_flow_shifted hframe hr hsprof
  have hrelcont : Continuous (fun w' : Phase =>
      (relPos Φ (s + u) s z w', relVel Φ (s + u) s z w')) := by
    unfold relPos relVel
    have h1 : Continuous (fun w' : Phase => position (Φ (s + u) s w')) :=
      continuous_fst.comp hflow
    have h2 : Continuous (fun w' : Phase => velocity (Φ (s + u) s w')) :=
      continuous_snd.comp hflow
    exact (continuous_const.sub h1).prodMk (continuous_const.sub h2)
  have hGmeas : Measurable G := by
    have h := measurable_rawMajorant'_comp (P := P) (Q := Q) (B := B) (c := c) (d := d)
      (ν := ν) (Ap := 2 * u) (Bv := Bv)
      ((measurable_fst.comp hrelcont.measurable)) (measurable_snd.comp hrelcont.measurable)
    exact h
  have hGle : ∀ w' : Phase, G w' ≤
      P * (2 * u) * (∑ j ∈ Finset.range (shellJ B c), shellM3 B d j) +
        Q * Bv * ν⁻¹ * (∑ j ∈ Finset.range (shellJ B c), shellM B d j) := by
    intro w'
    rw [hG_eq]
    exact rawMajorant'_le_sum hP0 hQ0 hB (by linarith [hu.1.le]) hnu hBv0 _ _
  let Cmax : ℝ := P * (2 * u) *
      (∑ j ∈ Finset.range (shellJ B c), shellM3 B d j) +
      Q * Bv * ν⁻¹ * (∑ j ∈ Finset.range (shellJ B c), shellM B d j)
  have hCmax0 : 0 ≤ Cmax := by
    have h1 : 0 ≤ ∑ j ∈ Finset.range (shellJ B c), shellM3 B d j :=
      Finset.sum_nonneg fun j _ => shellM3_nonneg hB d j
    have h2 : 0 ≤ ∑ j ∈ Finset.range (shellJ B c), shellM B d j :=
      Finset.sum_nonneg fun j _ => shellM_nonneg hB d j
    have hAp0 : 0 ≤ P * (2 * u) := mul_nonneg hP0 (by linarith [hu.1.le])
    have hQv0 : 0 ≤ Q * Bv * ν⁻¹ :=
      mul_nonneg (mul_nonneg hQ0 hBv0) (inv_nonneg.mpr hnu.le)
    exact add_nonneg (mul_nonneg hAp0 h1) (mul_nonneg hQv0 h2)
  have hGint : Integrable G (vlasovMeasure f s) :=
    Integrable.of_bound hGmeas.aestronglyMeasurable Cmax
      (Eventually.of_forall fun w' => by
        rw [Real.norm_of_nonneg (by
          rw [hG_eq]; exact rawMajorant'_nonneg hP0 hQ0 hB hnu (by linarith [hu.1.le]) hBv0 _ _)]
        exact hGle w')
  have hGnonneg : ∀ w', 0 ≤ G w' := by
    intro w'
    rw [hG_eq]
    exact rawMajorant'_nonneg hP0 hQ0 hB hnu (by linarith [hu.1.le]) hBv0 _ _
  have hGint_nonneg : 0 ≤ ∫ w' : Phase, G w' ∂(vlasovMeasure f s) :=
    integral_nonneg hGnonneg
  obtain ⟨Mraw, hMraw0, hMraw⟩ := norm_fderiv_rawKernel_phase_le (f := f) hbase hframe
    hχ hB hc hnu hcB hα hd0 hdα h2B hCχ0 hCχ
  let Ccrude : ℝ := (4 * (2 + α) + 6 * Cχ) * Mraw * ((c / 2) ^ (-(3 - d))) +
    Cχ * Mraw * ν⁻¹ * ((c / 2) ^ (-(2 - d)))
  have hCcrude0 : 0 ≤ Ccrude := by positivity
  let Lraw : Phase → Phase →L[ℝ] Pos := fun w' =>
    fderiv ℝ (fun z' : Phase => rawKernel α χ B c ν Φ (s + u) s z' w') z
  have hLraw_meas : AEStronglyMeasurable Lraw (vlasovMeasure f s) :=
    aeStronglyMeasurable_fderiv_rawKernel_row (f := f) hframe hr hsprof hχ hB hc hnu hcB z
  have hLraw_int : Integrable Lraw (vlasovMeasure f s) := by
    refine Integrable.of_bound hLraw_meas Ccrude (Eventually.of_forall fun w' => ?_)
    simpa [Lraw, Ccrude] using hMraw (s + u) hr s hs z w'
  have hraw_bound : ∀ w' : Phase,
      ‖(Lraw w').comp (ContinuousLinearMap.inr ℝ Pos Pos)‖ ≤ rawMajorant P Q B c d ν Bv s Φ u z w' := by
    intro w'
    have hpos : position z = z.1 := rfl
    have hvel : velocity z = z.2 := rfl
    have hslice := fderiv_pos_slice_eq (differentiableAt_rawKernel_phase hframe hr hs hχ hB hc hnu hcB z w')
    have heq : rawKernelVelFirst α χ B c ν Φ (s + u) s z w' =
        (Lraw w').comp (ContinuousLinearMap.inr ℝ Pos Pos) := by
      simpa [rawKernelVelFirst, Lraw, hpos, hvel] using hslice
    rw [← heq]
    exact norm_rawKernelVelFirst_le_majorant (χ := χ) (Cχ := Cχ) hχ hB hc hnu hcB hα hd0
      hdhalf hdα h2B hCχ0 hCχ (by linarith [hu.1]) hBv0
      (Φ := Φ) (r := s + u) (s := s) hposlip hvellip z w'
  have hint_bound : ‖(∫ w' : Phase, Lraw w' ∂(vlasovMeasure f s)).comp
      (ContinuousLinearMap.inr ℝ Pos Pos)‖ ≤ ∫ w' : Phase, G w' ∂(vlasovMeasure f s) := by
    refine ContinuousLinearMap.opNorm_le_bound _ hGint_nonneg fun h => ?_
    rw [ContinuousLinearMap.comp_apply]
    rw [ContinuousLinearMap.integral_apply hLraw_int (ContinuousLinearMap.inr ℝ Pos Pos h)]
    have hnorm1 : ‖∫ w' : Phase, Lraw w' (ContinuousLinearMap.inr ℝ Pos Pos h)
        ∂(vlasovMeasure f s)‖ ≤
        ∫ w' : Phase, ‖Lraw w' (ContinuousLinearMap.inr ℝ Pos Pos h)‖
          ∂(vlasovMeasure f s) := norm_integral_le_integral_norm _
    have hlept : ∀ w' : Phase, ‖Lraw w' (ContinuousLinearMap.inr ℝ Pos Pos h)‖ ≤
        G w' * ‖h‖ := by
      intro w'
      calc ‖Lraw w' (ContinuousLinearMap.inr ℝ Pos Pos h)‖
          = ‖((Lraw w').comp (ContinuousLinearMap.inr ℝ Pos Pos)) h‖ := rfl
        _ ≤ ‖(Lraw w').comp (ContinuousLinearMap.inr ℝ Pos Pos)‖ * ‖h‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ rawMajorant P Q B c d ν Bv s Φ u z w' * ‖h‖ :=
            mul_le_mul_of_nonneg_right (hraw_bound w') (norm_nonneg h)
        _ = G w' * ‖h‖ := rfl
    have hEvalInt : Integrable (fun w' : Phase =>
        ‖Lraw w' (ContinuousLinearMap.inr ℝ Pos Pos h)‖) (vlasovMeasure f s) := by
      have hmeas : AEStronglyMeasurable (fun w' : Phase =>
          ‖Lraw w' (ContinuousLinearMap.inr ℝ Pos Pos h)‖) (vlasovMeasure f s) :=
        ((hLraw_meas.apply_continuousLinearMap (ContinuousLinearMap.inr ℝ Pos Pos h)).norm)
      have hle : ∀ᵐ w' ∂(vlasovMeasure f s),
          ‖‖Lraw w' (ContinuousLinearMap.inr ℝ Pos Pos h)‖‖ ≤ Ccrude * ‖h‖ := by
        filter_upwards with w'
        have h1 := ContinuousLinearMap.le_opNorm (Lraw w')
          (ContinuousLinearMap.inr ℝ Pos Pos h)
        have hinr : ‖(ContinuousLinearMap.inr ℝ Pos Pos) h‖ ≤ ‖h‖ := by
          refine ContinuousLinearMap.le_opNorm _ h |>.trans ?_
          change ‖ContinuousLinearMap.inr ℝ Pos Pos‖ * ‖h‖ ≤ ‖h‖
          have hsnd : ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ≤ 1 := by
            refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
            simp [ContinuousLinearMap.inr]
          nlinarith [norm_nonneg h]
        have h2 : ‖Lraw w' (ContinuousLinearMap.inr ℝ Pos Pos h)‖ ≤
            ‖Lraw w'‖ * ‖h‖ := h1.trans (mul_le_mul_of_nonneg_left hinr (norm_nonneg _))
        have hb : ‖Lraw w'‖ ≤ Ccrude := by
          simpa [Lraw, Ccrude] using hMraw (s + u) hr s hs z w'
        calc ‖‖Lraw w' (ContinuousLinearMap.inr ℝ Pos Pos h)‖‖
            = ‖Lraw w' (ContinuousLinearMap.inr ℝ Pos Pos h)‖ := norm_norm _
          _ ≤ ‖Lraw w'‖ * ‖h‖ := h2
          _ ≤ Ccrude * ‖h‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg h)
      exact Integrable.of_bound hmeas (Ccrude * ‖h‖) hle
    have hle2 : ∫ w' : Phase, ‖Lraw w' (ContinuousLinearMap.inr ℝ Pos Pos h)‖
        ∂(vlasovMeasure f s) ≤ ∫ w' : Phase, G w' * ‖h‖ ∂(vlasovMeasure f s) :=
      integral_mono hEvalInt (hGint.mul_const ‖h‖) hlept
    have hEq3 : ∫ w' : Phase, G w' * ‖h‖ ∂(vlasovMeasure f s) =
        (∫ w' : Phase, G w' ∂(vlasovMeasure f s)) * ‖h‖ := by
      rw [integral_mul_const]
    calc ‖∫ w' : Phase, Lraw w' (ContinuousLinearMap.inr ℝ Pos Pos h)
          ∂(vlasovMeasure f s)‖
        ≤ ∫ w' : Phase, ‖Lraw w' (ContinuousLinearMap.inr ℝ Pos Pos h)‖
            ∂(vlasovMeasure f s) := hnorm1
      _ ≤ ∫ w' : Phase, G w' * ‖h‖ ∂(vlasovMeasure f s) := hle2
      _ = (∫ w' : Phase, G w' ∂(vlasovMeasure f s)) * ‖h‖ := hEq3
  -- rewrite the slice derivative
  have hpos : position z = z.1 := rfl
  have hvel : velocity z = z.2 := rfl
  have hd := hasFDerivAt_centredKernel_phase (f := f) hbase hframe hχ hB hc hnu hcB hα hd0 hdα
    h2B hr hs z w
  have hsliceC : fderiv ℝ (fun v : Pos =>
      centredKernel α f χ B c ν Φ (s + u) s (position z, v) w) (velocity z) =
      (fderiv ℝ (fun z' : Phase =>
        centredKernel α f χ B c ν Φ (s + u) s z' w) z).comp
          (ContinuousLinearMap.inr ℝ Pos Pos) := by
    have := fderiv_pos_slice_eq hd.differentiableAt
    simpa [hpos, hvel] using this
  rw [hsliceC, hd.fderiv]
  rw [ContinuousLinearMap.sub_comp]
  have hrawG : (Lraw w).comp (ContinuousLinearMap.inr ℝ Pos Pos) =
      rawKernelVelFirst α χ B c ν Φ (s + u) s z w := by
    have hpos : position z = z.1 := rfl
    have hvel : velocity z = z.2 := rfl
    have hslice := fderiv_pos_slice_eq (differentiableAt_rawKernel_phase hframe hr hs hχ hB hc hnu hcB z w)
    simpa [rawKernelVelFirst, Lraw, hpos, hvel] using hslice.symm
  calc ‖(Lraw w).comp (ContinuousLinearMap.inr ℝ Pos Pos) -
        (∫ w' : Phase, Lraw w' ∂(vlasovMeasure f s)).comp
          (ContinuousLinearMap.inr ℝ Pos Pos)‖
      ≤ ‖(Lraw w).comp (ContinuousLinearMap.inr ℝ Pos Pos)‖ +
          ‖(∫ w' : Phase, Lraw w' ∂(vlasovMeasure f s)).comp
            (ContinuousLinearMap.inr ℝ Pos Pos)‖ := norm_sub_le _ _
    _ ≤ rawMajorant P Q B c d ν Bv s Φ u z w +
          ∫ w' : Phase, G w' ∂(vlasovMeasure f s) := by
        exact add_le_add (hraw_bound w) hint_bound
    _ = rawMajorant (derivP α Cχ) (derivQ Cχ) B c d ν Bv s Φ u z w +
          ∫ w' : Phase, rawMajorant (derivP α Cχ) (derivQ Cχ) B c d ν Bv s Φ u z w'
            ∂(vlasovMeasure f s) := by rfl

end RieszChaos.N2
