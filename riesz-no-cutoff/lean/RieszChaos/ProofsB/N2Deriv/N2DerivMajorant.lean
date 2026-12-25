module

public import RieszChaos.ProofsB.N2Deriv.N2DerivSlice

/-!
# N2: shell majorants and visit integrations for the derivative bound
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

lemma rpow_le_shell_weight_sum {B c p : ℝ} (hB : 0 < B) (hc : 0 < c) (hcB : c ≤ B)
    (hp0 : 0 ≤ p) (hp3 : p ≤ 3) {Y : Pos} (hYlo : c / 2 ≤ ‖Y‖) (hYhi : ‖Y‖ ≤ 2 * B) :
    ‖Y‖ ^ (-p) ≤ 8 * ∑ j ∈ Finset.range (shellJ B c),
      (shellA B j / 2) ^ (-p) * Set.indicator {x : Pos | ‖x‖ ≤ shellA B j}
        (fun _ => (1 : ℝ)) Y := by
  set J := shellJ B c with hJdef
  have hJspec : shellA B J ≤ c := shellJ_spec hB hc
  have hJpos : 0 < J := by
    by_contra h0
    have hJ0 : J = 0 := Nat.eq_zero_of_not_pos h0
    rw [hJ0, shellA_zero] at hJspec
    linarith
  have hJmin : c < shellA B (J - 1) := shellJ_min hB hc (j := J - 1) (by omega)
  have haJ : shellA B J = shellA B (J - 1) / 2 := by
    rw [← shellA_succ]
    congr 1
    omega
  have hAJpos : 0 < shellA B J := shellA_pos hB J
  have hterm_nonneg : ∀ j ∈ Finset.range J,
      0 ≤ (shellA B j / 2) ^ (-p) *
        Set.indicator {x : Pos | ‖x‖ ≤ shellA B j} (fun _ => (1 : ℝ)) Y := by
    intro j _
    exact mul_nonneg (Real.rpow_nonneg (by have := shellA_pos hB j; positivity) _)
      (Set.indicator_nonneg (fun _ _ => by norm_num) _)
  by_cases hYc : ‖Y‖ ≤ c
  · have hmem : J - 1 ∈ Finset.range J := Finset.mem_range.mpr (by omega)
    have hYleA : ‖Y‖ ≤ shellA B (J - 1) := by linarith
    have htermJ : (shellA B (J - 1) / 2) ^ (-p) *
        Set.indicator {x : Pos | ‖x‖ ≤ shellA B (J - 1)} (fun _ => (1 : ℝ)) Y =
        (shellA B (J - 1) / 2) ^ (-p) := by
      rw [Set.indicator_of_mem (show Y ∈ {x : Pos | ‖x‖ ≤ shellA B (J - 1)} from hYleA)]
      simp
    have hleSum : shellA B J ^ (-p) ≤
        ∑ k ∈ Finset.range J, (shellA B k / 2) ^ (-p) *
          Set.indicator {x : Pos | ‖x‖ ≤ shellA B k} (fun _ => (1 : ℝ)) Y := by
      have h := Finset.single_le_sum (fun k hk => hterm_nonneg k hk) hmem
      have h' : (shellA B (J - 1) / 2) ^ (-p) ≤
          ∑ k ∈ Finset.range J, (shellA B k / 2) ^ (-p) *
            Set.indicator {x : Pos | ‖x‖ ≤ shellA B k} (fun _ => (1 : ℝ)) Y := by
        simpa [htermJ] using h
      rw [← haJ] at h'
      exact h'
    have hratio : shellA B J ≤ 2 * ‖Y‖ := by linarith [hJspec, hYlo]
    have hpow : (2 * ‖Y‖) ^ (-p) ≤ shellA B J ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos hAJpos hratio (by linarith)
    have hmul : (2 * ‖Y‖) ^ (-p) = (2 : ℝ) ^ (-p) * ‖Y‖ ^ (-p) :=
      Real.mul_rpow (by norm_num) (norm_nonneg Y)
    have h2p : (2 : ℝ) ^ p ≤ 8 := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp3
      have h8 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
      rwa [h8] at h
    have h2p_pos : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) _
    have h2inv : (2 : ℝ) ^ (-p) * (2 : ℝ) ^ p = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      simp
    have hYpow0 : 0 ≤ ‖Y‖ ^ (-p) := Real.rpow_nonneg (norm_nonneg Y) _
    calc ‖Y‖ ^ (-p) = 1 * ‖Y‖ ^ (-p) := (one_mul _).symm
      _ = ((2 : ℝ) ^ (-p) * (2 : ℝ) ^ p) * ‖Y‖ ^ (-p) := by rw [h2inv]
      _ ≤ ((2 : ℝ) ^ (-p) * 8) * ‖Y‖ ^ (-p) := by gcongr
      _ = 8 * ((2 : ℝ) ^ (-p) * ‖Y‖ ^ (-p)) := by ring
      _ = 8 * (2 * ‖Y‖) ^ (-p) := by rw [hmul]
      _ ≤ 8 * shellA B J ^ (-p) := by gcongr
      _ ≤ 8 * ∑ k ∈ Finset.range J, (shellA B k / 2) ^ (-p) *
            Set.indicator {x : Pos | ‖x‖ ≤ shellA B k} (fun _ => (1 : ℝ)) Y := by gcongr
  · have hgt : c < ‖Y‖ := lt_of_not_ge hYc
    obtain ⟨j, hjJ, hjlow, hjup⟩ := mem_shell_of_lt hB hc hJspec hgt hYhi
    have hmem : j ∈ Finset.range J := Finset.mem_range.mpr hjJ
    have htermj : (shellA B j / 2) ^ (-p) *
        Set.indicator {x : Pos | ‖x‖ ≤ shellA B j} (fun _ => (1 : ℝ)) Y =
        (shellA B j / 2) ^ (-p) := by
      rw [Set.indicator_of_mem (show Y ∈ {x : Pos | ‖x‖ ≤ shellA B j} from hjup)]
      simp
    have hleTerm : (shellA B j / 2) ^ (-p) ≤
        ∑ k ∈ Finset.range J, (shellA B k / 2) ^ (-p) *
          Set.indicator {x : Pos | ‖x‖ ≤ shellA B k} (fun _ => (1 : ℝ)) Y := by
      have h := Finset.single_le_sum (fun k hk => hterm_nonneg k hk) hmem
      simpa [htermj] using h
    have hpow : ‖Y‖ ^ (-p) ≤ (shellA B j / 2) ^ (-p) := by
      rw [← shellA_succ B j]
      exact Real.rpow_le_rpow_of_nonpos (shellA_pos hB (j + 1)) hjlow.le (by linarith)
    calc ‖Y‖ ^ (-p) ≤ (shellA B j / 2) ^ (-p) := hpow
      _ ≤ ∑ k ∈ Finset.range J, (shellA B k / 2) ^ (-p) *
            Set.indicator {x : Pos | ‖x‖ ≤ shellA B k} (fun _ => (1 : ℝ)) Y := hleTerm
      _ ≤ 8 * ∑ k ∈ Finset.range J, (shellA B k / 2) ^ (-p) *
            Set.indicator {x : Pos | ‖x‖ ≤ shellA B k} (fun _ => (1 : ℝ)) Y := by
          have h0 : 0 ≤ ∑ k ∈ Finset.range J, (shellA B k / 2) ^ (-p) *
              Set.indicator {x : Pos | ‖x‖ ≤ shellA B k} (fun _ => (1 : ℝ)) Y :=
            Finset.sum_nonneg hterm_nonneg
          linarith

noncomputable def shellMajorant3 (B d : ℝ) (J : ℕ) (Y : Pos) : ℝ :=
  ∑ j ∈ Finset.range J, shellM3 B d j *
    Set.indicator {x : Pos | ‖x‖ ≤ shellA B j} (fun _ => (1 : ℝ)) Y

noncomputable def shellMajorant2V (B d ν : ℝ) (J : ℕ) (Y W : Pos) : ℝ :=
  ∑ j ∈ Finset.range J, shellM B d j *
    Set.indicator {x : Pos × Pos | ‖x.1‖ ≤ shellA B j ∧ ‖x.2‖ ≤ 3 * ν}
      (fun _ => (1 : ℝ)) (Y, W)

lemma shellMajorant3_nonneg {B d : ℝ} (hB : 0 < B) (J : ℕ) (Y : Pos) :
    0 ≤ shellMajorant3 B d J Y :=
  Finset.sum_nonneg fun j _ =>
    mul_nonneg (shellM3_nonneg hB d j) (Set.indicator_nonneg (fun _ _ => by norm_num) _)

lemma shellMajorant2V_nonneg {B d : ℝ} (hB : 0 < B) (ν : ℝ) (J : ℕ) (Y W : Pos) :
    0 ≤ shellMajorant2V B d ν J Y W :=
  Finset.sum_nonneg fun j _ =>
    mul_nonneg (shellM_nonneg hB d j) (Set.indicator_nonneg (fun _ _ => by norm_num) _)

lemma rpow_le_shellMajorant3 {B c d : ℝ} (hB : 0 < B) (hc : 0 < c) (hcB : c ≤ B)
    (hd0 : 0 ≤ d) (hdhalf : d < 1 / 2) {Y : Pos} (hlo : c / 2 ≤ ‖Y‖) (hhi : ‖Y‖ ≤ 2 * B) :
    ‖Y‖ ^ (-(3 - d)) ≤ 8 * shellMajorant3 B d (shellJ B c) Y := by
  simpa [shellMajorant3, shellM3] using
    rpow_le_shell_weight_sum (p := 3 - d) hB hc hcB (by linarith [hdhalf]) (by linarith [hd0]) hlo hhi

lemma shellM_eq_rpow {B d : ℝ} (hB : 0 < B) (j : ℕ) :
    shellM B d j = (shellA B j / 2) ^ (-(2 - d)) := rfl

lemma rpow_le_shellMajorantM {B c d : ℝ} (hB : 0 < B) (hc : 0 < c) (hcB : c ≤ B)
    (hd0 : 0 ≤ d) (hdhalf : d < 1 / 2) {Y : Pos} (hlo : c / 2 ≤ ‖Y‖) (hhi : ‖Y‖ ≤ 2 * B) :
    ‖Y‖ ^ (-(2 - d)) ≤ 8 * ∑ j ∈ Finset.range (shellJ B c), shellM B d j *
      Set.indicator {x : Pos | ‖x‖ ≤ shellA B j} (fun _ => (1 : ℝ)) Y := by
  simpa [shellM] using
    rpow_le_shell_weight_sum (p := 2 - d) hB hc hcB (by linarith [hdhalf]) (by linarith [hd0]) hlo hhi

lemma integral_weighted_shell_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {weights bnd : ℕ → ℝ} {E : ℕ → Set Phase} {J : ℕ}
    (hw : ∀ j, 0 ≤ weights j) (hEmeas : ∀ j, MeasurableSet (E j))
    (hμE : ∀ j ∈ Finset.range J, μ.real (E j) ≤ bnd j)
    (hbnd0 : ∀ j ∈ Finset.range J, 0 ≤ bnd j) :
    Integrable (fun x : Phase => ∑ j ∈ Finset.range J,
        weights j * (E j).indicator (fun _ => (1 : ℝ)) x) μ ∧
      ∫ x : Phase, (∑ j ∈ Finset.range J,
        weights j * (E j).indicator (fun _ => (1 : ℝ)) x) ∂μ ≤
        ∑ j ∈ Finset.range J, weights j * bnd j := by
  let f : ℕ → Phase → ℝ := fun j x =>
    weights j * (E j).indicator (fun _ => (1 : ℝ)) x
  have hfint : ∀ j, Integrable (f j) μ := by
    intro j
    have hm : Measurable (f j) :=
      measurable_const.mul (measurable_const.indicator (hEmeas j))
    refine Integrable.of_bound hm.aestronglyMeasurable (weights j) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw j)]
    have hind : |(E j).indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
      by_cases hx : x ∈ E j <;> simp [hx]
    calc weights j * |(E j).indicator (fun _ => (1 : ℝ)) x|
        ≤ weights j * 1 := mul_le_mul_of_nonneg_left hind (hw j)
      _ = weights j := mul_one _
  refine ⟨integrable_finsetSum _ (fun j _ => hfint j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => hfint j)]
  have hterm : ∀ j ∈ Finset.range J, ∫ x, f j x ∂μ = weights j * μ.real (E j) := by
    intro j _
    have h1 : ∫ x, f j x ∂μ = weights j * ∫ x, (E j).indicator (fun _ => (1 : ℝ)) x ∂μ := by
      dsimp only [f]
      rw [integral_const_mul]
    rw [h1]
    have h2 : ∫ x, (E j).indicator (fun _ => (1 : ℝ)) x ∂μ = μ.real (E j) := by
      have heq : (fun x => (E j).indicator (fun _ => (1 : ℝ)) x) =
          (E j).indicator (1 : Phase → ℝ) := by
        funext x; by_cases hx : x ∈ E j <;> simp [hx]
      rw [heq]
      exact integral_indicator_one (hEmeas j)
    rw [h2]
  calc ∑ j ∈ Finset.range J, ∫ x, f j x ∂μ
      = ∑ j ∈ Finset.range J, weights j * μ.real (E j) :=
        Finset.sum_congr rfl hterm
    _ ≤ ∑ j ∈ Finset.range J, weights j * bnd j := by
        refine Finset.sum_le_sum fun j hj => ?_
        exact mul_le_mul_of_nonneg_left (hμE j hj) (hw j)

lemma volume_phaseBox_le (x₀ v₀ : Pos) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (volume : Measure Phase)
        {z : Phase | ‖position z - x₀‖ ≤ a ∧ ‖velocity z - v₀‖ ≤ b} ≤
      ENNReal.ofReal (V3 ^ 2 * a ^ 3 * b ^ 3) := by
  set A : Set Phase := {z : Phase | ‖position z - x₀‖ ≤ a ∧ ‖velocity z - v₀‖ ≤ b}
  have hxm : Measurable (fun z : Phase => ‖position z - x₀‖) :=
    (continuous_norm.comp (continuous_fst.sub continuous_const)).measurable
  have hvm : Measurable (fun z : Phase => ‖velocity z - v₀‖) :=
    (continuous_norm.comp (continuous_snd.sub continuous_const)).measurable
  have hAmeas : MeasurableSet A := (hxm measurableSet_Iic).inter (hvm measurableSet_Iic)
  have hvolA : (volume : Measure Phase) A =
      ∫⁻ x : Pos, (volume : Measure Pos) (Prod.mk x ⁻¹' A) ∂(volume : Measure Pos) := by
    rw [show (volume : Measure Phase) =
      (volume : Measure Pos).prod (volume : Measure Pos) from rfl]
    exact Measure.prod_apply hAmeas
  have hsec : ∀ x : Pos, (volume : Measure Pos) (Prod.mk x ⁻¹' A) ≤
      (Metric.closedBall x₀ a).indicator
        (fun _ => (volume : Measure Pos) (Metric.closedBall v₀ b)) x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall x₀ a
    · rw [Set.indicator_of_mem hx]
      have hsub : Prod.mk x ⁻¹' A ⊆ Metric.closedBall v₀ b := by
        intro v hv
        simpa [A, position, velocity, Metric.mem_closedBall, dist_eq_norm] using hv.2
      exact measure_mono hsub
    · rw [Set.indicator_of_notMem hx]
      have hempty : Prod.mk x ⁻¹' A = ∅ := by
        ext v
        simp only [hAmeas, Set.mem_preimage, A, Set.mem_setOf_eq, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro h1 _
        apply hx
        simpa [Metric.mem_closedBall, dist_eq_norm, position, velocity] using h1
      rw [hempty, measure_empty]
  have hcl : ∀ (y r : Pos) (t : ℝ), 0 ≤ t →
      (volume : Measure Pos) (Metric.closedBall y t) =
        ENNReal.ofReal (t ^ 3) * (volume : Measure Pos) (Metric.ball (0 : Pos) 1) := by
    intro y r t ht
    have h := Measure.addHaar_closedBall (μ := (volume : Measure Pos)) y ht
    rw [finrank_euclideanSpace_fin] at h
    exact h
  calc (volume : Measure Phase) A
      = ∫⁻ x : Pos, (volume : Measure Pos) (Prod.mk x ⁻¹' A) ∂(volume : Measure Pos) := hvolA
    _ ≤ ∫⁻ x : Pos, (Metric.closedBall x₀ a).indicator
          (fun _ => (volume : Measure Pos) (Metric.closedBall v₀ b)) x
          ∂(volume : Measure Pos) := lintegral_mono hsec
    _ = (volume : Measure Pos) (Metric.closedBall v₀ b) *
          (volume : Measure Pos) (Metric.closedBall x₀ a) :=
        lintegral_indicator_const measurableSet_closedBall _
    _ = (ENNReal.ofReal (b ^ 3) * ENNReal.ofReal V3) *
          (ENNReal.ofReal (a ^ 3) * ENNReal.ofReal V3) := by
        rw [hcl v₀ v₀ b hb, hcl x₀ x₀ a ha, ofReal_V3]
    _ = ENNReal.ofReal (V3 ^ 2 * a ^ 3 * b ^ 3) := by
        have hV : 0 ≤ V3 := V3_nonneg
        have e1 : ENNReal.ofReal (b ^ 3) * ENNReal.ofReal V3 =
            ENNReal.ofReal (b ^ 3 * V3) := by rw [ENNReal.ofReal_mul (by positivity)]
        have e2 : ENNReal.ofReal (a ^ 3) * ENNReal.ofReal V3 =
            ENNReal.ofReal (a ^ 3 * V3) := by rw [ENNReal.ofReal_mul (by positivity)]
        rw [e1, e2]
        have e3 : ENNReal.ofReal (b ^ 3 * V3) * ENNReal.ofReal (a ^ 3 * V3) =
            ENNReal.ofReal ((b ^ 3 * V3) * (a ^ 3 * V3)) := by
          exact (ENNReal.ofReal_mul (by positivity : 0 ≤ b ^ 3 * V3)).symm
        rw [e3]
        congr 1
        ring

lemma visit_phaseBox_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ r ∈ profileTimeInterval T,
      ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b → ∀ p : Phase,
        (vlasovMeasure f s).real {x : Phase |
          ‖relPos Φ r s x p‖ ≤ a ∧ ‖relVel Φ r s x p‖ ≤ b} ≤ C * a ^ 3 * b ^ 3 := by
  obtain ⟨M, hM0, hM⟩ := density_value_bound_of_baseProfile hbase
  have hV0 : 0 ≤ V3 := V3_nonneg
  refine ⟨M * V3 ^ 2, by positivity, fun s hs r hr a ha b hb p => ?_⟩
  set p' : Phase := Φ r s p
  set A : Set Phase := {z : Phase | ‖position z - position p'‖ ≤ a ∧
    ‖velocity z - velocity p'‖ ≤ b}
  have hxm : Measurable (fun z : Phase => ‖position z - position p'‖) :=
    (continuous_norm.comp (continuous_fst.sub continuous_const)).measurable
  have hvm : Measurable (fun z : Phase => ‖velocity z - velocity p'‖) :=
    (continuous_norm.comp (continuous_snd.sub continuous_const)).measurable
  have hAmeas : MeasurableSet A := (hxm measurableSet_Iic).inter (hvm measurableSet_Iic)
  have hmp : MeasurePreserving (Φ r s) (vlasovMeasure f s) (vlasovMeasure f r) :=
    measurePreserving_shifted hframe hr hs
  set S : Set Phase := {x : Phase | ‖relPos Φ r s x p‖ ≤ a ∧ ‖relVel Φ r s x p‖ ≤ b}
  have hpre : S = (Φ r s) ⁻¹' A := by
    ext x
    simp [S, A, p', relPos, relVel]
  have hEq : vlasovMeasure f s S = vlasovMeasure f r A := by
    rw [hpre]
    exact hmp.measure_preimage hAmeas.nullMeasurableSet
  have hreal : (vlasovMeasure f s).real S = (vlasovMeasure f r).real A := by
    rw [measureReal_def, measureReal_def, hEq]
  rw [hreal]
  have hle : vlasovMeasure f r A ≤ ENNReal.ofReal (M * V3 ^ 2 * a ^ 3 * b ^ 3) := by
    calc vlasovMeasure f r A
        = ∫⁻ z in A, ENNReal.ofReal (f r z) ∂(volume : Measure Phase) := by
          rw [vlasovMeasure, withDensity_apply _ hAmeas]
      _ ≤ ∫⁻ z in A, ENNReal.ofReal M ∂(volume : Measure Phase) :=
          lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hM r hr z)
      _ = ENNReal.ofReal M * (volume : Measure Phase) A := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (V3 ^ 2 * a ^ 3 * b ^ 3) :=
          mul_le_mul_of_nonneg_left (volume_phaseBox_le _ _ ha.le hb.le) zero_le
      _ = ENNReal.ofReal (M * V3 ^ 2 * a ^ 3 * b ^ 3) := by
          rw [← ENNReal.ofReal_mul hM0]
          congr 1
          ring
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle

lemma norm_relPos_relVel_swap (Φ : ℝ → ℝ → Phase → Phase) (r s : ℝ) (z w : Phase) :
    ‖relPos Φ r s z w‖ = ‖relPos Φ r s w z‖ ∧
    ‖relVel Φ r s z w‖ = ‖relVel Φ r s w z‖ := by
  constructor
  · unfold relPos
    rw [show position (Φ r s z) - position (Φ r s w) =
      -(position (Φ r s w) - position (Φ r s z)) by abel, norm_neg]
  · unfold relVel
    rw [show velocity (Φ r s z) - velocity (Φ r s w) =
      -(velocity (Φ r s w) - velocity (Φ r s z)) by abel, norm_neg]

lemma integral_shellMajorant3_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) {B c d Cv : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hcB : c ≤ B) (hd0 : 0 ≤ d) (hdhalf : d < 1 / 2)
    {s r : ℝ} (hs : s ∈ profileTimeInterval T) (hr : r ∈ profileTimeInterval T)
    (hCv : 0 ≤ Cv)
    (hvisit : ∀ a : ℝ, 0 < a → ∀ p : Phase,
      (vlasovMeasure f s).real {x : Phase | ‖relPos Φ r s x p‖ ≤ a} ≤ Cv * a ^ 3)
    (p : Phase) :
    ∫ x : Phase, shellMajorant3 B d (shellJ B c) (relPos Φ r s x p)
        ∂(vlasovMeasure f s) ≤ Cv * 16 * (shellJ B c : ℝ) * B ^ d := by
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hs
  let E : ℕ → Set Phase := fun j => {x : Phase | ‖relPos Φ r s x p‖ ≤ shellA B j}
  have hEmeas : ∀ j, MeasurableSet (E j) := by
    intro j
    have hcont : Continuous (fun x : Phase => ‖relPos Φ r s x p‖) := by
      unfold relPos
      refine continuous_norm.comp ?_
      exact (continuous_fst.comp (continuous_flow_shifted hframe hr hs)).sub continuous_const
    exact (hcont.measurable measurableSet_Iic)
  have hμE : ∀ j ∈ Finset.range (shellJ B c), (vlasovMeasure f s).real (E j) ≤
      Cv * (shellA B j) ^ (3 : ℕ) := by
    intro j _
    exact hvisit (shellA B j) (shellA_pos hB j) p
  have hmain := integral_weighted_shell_le (μ := vlasovMeasure f s)
    (weights := shellM3 B d) (bnd := fun j => Cv * (shellA B j) ^ (3 : ℕ))
    (E := E) (J := shellJ B c) (fun j => shellM3_nonneg hB d j) hEmeas hμE
    (fun j _ => mul_nonneg hCv (pow_nonneg (shellA_pos hB j).le 3))
  refine hmain.2.trans ?_
  have hsum : ∑ j ∈ Finset.range (shellJ B c), shellM3 B d j *
      (Cv * (shellA B j) ^ (3 : ℕ)) =
      Cv * ∑ j ∈ Finset.range (shellJ B c), shellM3 B d j * (shellA B j) ^ (3 : ℕ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum]
  have hle := sum_shellM3_cube_le (B := B) (d := d) hB hd0 hdhalf (shellJ B c)
  calc Cv * ∑ j ∈ Finset.range (shellJ B c), shellM3 B d j * (shellA B j) ^ (3 : ℕ)
      ≤ Cv * (16 * (shellJ B c : ℝ) * B ^ d) := mul_le_mul_of_nonneg_left hle hCv
    _ = Cv * 16 * (shellJ B c : ℝ) * B ^ d := by ring

lemma integral_shellMajorant2V_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) {B c d ν Cbox : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hcB : c ≤ B) (hd0 : 0 ≤ d) (hdhalf : d < 1 / 2)
    (hν : 0 < ν) {s r : ℝ} (hs : s ∈ profileTimeInterval T) (hr : r ∈ profileTimeInterval T)
    (hCbox : 0 ≤ Cbox)
    (hvisit : ∀ a b : ℝ, 0 < a → 0 < b → ∀ p : Phase,
      (vlasovMeasure f s).real {x : Phase |
        ‖relPos Φ r s x p‖ ≤ a ∧ ‖relVel Φ r s x p‖ ≤ b} ≤ Cbox * a ^ 3 * b ^ 3)
    (p : Phase) :
    ∫ x : Phase, shellMajorant2V B d ν (shellJ B c) (relPos Φ r s x p) (relVel Φ r s x p)
        ∂(vlasovMeasure f s) ≤
      Cbox * (3 * ν) ^ (3 : ℕ) * 16 * (shellJ B c : ℝ) * B ^ (1 + d) := by
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hs
  let E : ℕ → Set Phase := fun j => {x : Phase |
    ‖relPos Φ r s x p‖ ≤ shellA B j ∧ ‖relVel Φ r s x p‖ ≤ 3 * ν}
  have hEmeas : ∀ j, MeasurableSet (E j) := by
    intro j
    have hrel : Measurable (fun x : Phase =>
        (relPos Φ r s x p, relVel Φ r s x p)) := by
      unfold relPos relVel
      refine Measurable.prodMk ?_ ?_
      · exact ((continuous_fst.comp (continuous_flow_shifted hframe hr hs)).sub
          continuous_const).measurable
      · exact ((continuous_snd.comp (continuous_flow_shifted hframe hr hs)).sub
          continuous_const).measurable
    have hbor : MeasurableSet {q : Pos × Pos | ‖q.1‖ ≤ shellA B j ∧ ‖q.2‖ ≤ 3 * ν} := by
      exact ((continuous_norm.comp continuous_fst).measurable measurableSet_Iic).inter
        ((continuous_norm.comp continuous_snd).measurable measurableSet_Iic)
    exact hrel hbor
  have hμE : ∀ j ∈ Finset.range (shellJ B c), (vlasovMeasure f s).real (E j) ≤
      Cbox * (shellA B j) ^ (3 : ℕ) * (3 * ν) ^ (3 : ℕ) := by
    intro j _
    exact hvisit (shellA B j) (3 * ν) (shellA_pos hB j) (by positivity) p
  have hmain := integral_weighted_shell_le (μ := vlasovMeasure f s)
    (weights := shellM B d)
    (bnd := fun j => Cbox * (shellA B j) ^ (3 : ℕ) * (3 * ν) ^ (3 : ℕ))
    (E := E) (J := shellJ B c) (fun j => shellM_nonneg hB d j) hEmeas hμE
    (fun j _ => mul_nonneg (mul_nonneg hCbox (pow_nonneg (shellA_pos hB j).le 3))
      (pow_nonneg (by positivity) 3))
  refine hmain.2.trans ?_
  have hsum : ∑ j ∈ Finset.range (shellJ B c), shellM B d j *
      (Cbox * (shellA B j) ^ (3 : ℕ) * (3 * ν) ^ (3 : ℕ)) =
      Cbox * (3 * ν) ^ (3 : ℕ) *
        ∑ j ∈ Finset.range (shellJ B c), shellM B d j * (shellA B j) ^ (3 : ℕ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum]
  have hle := sum_shellM_cube_le (B := B) (d := d) hB hd0 hdhalf (shellJ B c)
  calc Cbox * (3 * ν) ^ (3 : ℕ) *
        ∑ j ∈ Finset.range (shellJ B c), shellM B d j * (shellA B j) ^ (3 : ℕ)
      ≤ Cbox * (3 * ν) ^ (3 : ℕ) * (16 * (shellJ B c : ℝ) * B ^ (1 + d)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = Cbox * (3 * ν) ^ (3 : ℕ) * 16 * (shellJ B c : ℝ) * B ^ (1 + d) := by ring

end RieszChaos.N2
