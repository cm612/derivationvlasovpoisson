module
public import RieszChaos.ProofsB.Cut.MixJetWeightedVisit
public import RieszChaos.ProofsB.Cut.MixJetCanonical
public import RieszChaos.ProofsB.Cut.SwcMixField
public import RieszChaos.ProofsB.N2.N2TimePair
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 RieszChaos.Proofs Set MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 650000 in
/-- **M2 (TeX eq:weighted).** -/
theorem cut_mix_shift_visits (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (hα2 : D.α ≤ 2)
    (hpush : ∀ N, 1 ≤ N → ∀ s ∈ profileTimeInterval D.T, ∀ t ∈ profileTimeInterval D.T,
      MeasurePreserving (D.flow.Φ t s) (vlasovMeasure (D.F N) s) (vlasovMeasure (D.F N) t))
    {d : ℝ} (hd0 : 0 ≤ d) (hdα : d ≤ 2 - D.α) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ N, 1 ≤ N → ∀ r h s u : ℝ, 0 < r → r ≤ h → 0 < h → h ≤ h₀ → s ∈ Set.Icc (0 : ℝ) D.T →
        0 ≤ u → u ≤ h → ∀ (ζ : Pos) (zi : Phase),
        ∫⁻ zj, ENNReal.ofReal
            (Set.indicator {zj : Phase | ‖position (D.flow.Φ (s + u) s zi) - position (D.flow.Φ (s + u) s zj)‖ ≤ 2 * r}
              (fun zj => ‖rieszKernel D.α (position zj - ζ)‖) zj)
          ∂(vlasovMeasure (D.F N) s)
          ≤ ENNReal.ofReal (C * r ^ 3 * (r + u) ^ (-2 + d)) := by
  have hα1 := D.hα.one_lt
  obtain ⟨C, hC0, u₀, hu₀pos, hu₀le, hvis⟩ := cut_mix_two_radius D hm hpush
  obtain ⟨C1, hC10, hC1⟩ := cut_mix_one_radius D hm hpush
  set β : ℝ := 2 - d with hβdef
  have hβ2 : β ≤ 2 := by linarith
  have hαβ : D.α ≤ β := by linarith
  have hα0 : 0 < D.α := by linarith
  have hβ0 : 0 < β := by linarith
  refine ⟨min u₀ (1 / 4), lt_min hu₀pos (by norm_num), 8 * C1 + 512 * C, by positivity, ?_⟩
  intro N hN r h s u hr hrh hh0 hh hs hu0 huh ζ zi
  have hh14 : h ≤ 1 / 4 := le_trans hh (min_le_right _ _)
  have hhu : h ≤ u₀ := le_trans hh (min_le_left _ _)
  have hsI : s ∈ profileTimeInterval D.T := ⟨hs.1, by linarith [hs.2]⟩
  have hsuI : s + u ∈ profileTimeInterval D.T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have huu : u ≤ u₀ := by linarith
  have hRpos : 0 < r + u := by linarith
  have hRhalf : r + u ≤ 1 / 2 := by linarith
  have hsI' : s ∈ profileTimeInterval D.T := hsI
  have hc : Continuous (fun w : Phase => D.flow.Φ (s + u) s w) :=
    flow_two_time_continuous D.frame hsI hsuI
  set μ : Measure Phase := vlasovMeasure (D.F N) s with hμ
  set x1 : Pos := position (D.flow.Φ (s + u) s zi) with hx1
  set A : Set Phase := {zj : Phase | ‖position (D.flow.Φ (s + u) s zi) - position (D.flow.Φ (s + u) s zj)‖ ≤ 2 * r}
    with hA
  set S : ℕ → Set Phase := fun k => {zj : Phase | ‖position zj - ζ‖ ≤ (r + u) * (1 / 2) ^ k}
    with hS
  have hAmeas : MeasurableSet A := by
    have h2 : Measurable (fun zj : Phase => ‖position (D.flow.Φ (s + u) s zi) - position (D.flow.Φ (s + u) s zj)‖) :=
      (continuous_norm.comp (continuous_const.sub (continuous_fst.comp hc))).measurable
    exact measurableSet_le h2 measurable_const
  have hSmeas : ∀ k, MeasurableSet (S k) := by
    intro k
    have h1 : Measurable (fun zj : Phase => ‖position zj - ζ‖) :=
      (continuous_norm.comp (continuous_fst.sub continuous_const)).measurable
    exact measurableSet_le h1 measurable_const
  -- the weight function and the pointwise dyadic bound
  set w : ℕ → ℝ := fun k => (((r + u) * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β)) with hw
  set c0 : ENNReal := ENNReal.ofReal ((r + u) ^ (-β)) with hc0
  have hpoint : ∀ zj : Phase,
      ENNReal.ofReal (Set.indicator A (fun zj => ‖rieszKernel D.α (position zj - ζ)‖) zj) ≤
        A.indicator (fun _ => c0) zj +
          ∑' k : ℕ, (A ∩ S k).indicator (fun _ => ENNReal.ofReal (w k)) zj := by
    intro zj
    by_cases hzj : zj ∈ A
    · rw [Set.indicator_of_mem hzj, Set.indicator_of_mem hzj]
      have key := shl_shell_pointwise (α := D.α) (β := β) (R := r + u) hα0 hαβ hβ0 hRpos
        (by linarith) (position zj - ζ)
      refine key.trans (add_le_add le_rfl (le_of_eq (tsum_congr fun k => ?_)))
      by_cases hk : zj ∈ S k
      · have hk' : (position zj - ζ) ∈ {y : Pos | ‖y‖ ≤ (r + u) * (1 / 2) ^ k} := hk
        rw [Set.indicator_of_mem hk', Set.indicator_of_mem (show zj ∈ A ∩ S k from ⟨hzj, hk⟩)]
      · have hk' : (position zj - ζ) ∉ {y : Pos | ‖y‖ ≤ (r + u) * (1 / 2) ^ k} := hk
        rw [Set.indicator_of_notMem hk',
          Set.indicator_of_notMem (show zj ∉ A ∩ S k from fun h' => hk h'.2)]
    · rw [Set.indicator_of_notMem hzj, ENNReal.ofReal_zero]
      exact zero_le
  -- measures of the pieces
  have hμA : μ A ≤ ENNReal.ofReal (8 * C1 * r ^ 3) := by
    have hset : A = {w : Phase | ‖position (D.flow.Φ (s + u) s w) - x1‖ ≤ 2 * r} := by
      ext w
      simp only [hA, hx1, mem_setOf_eq]
      rw [norm_sub_rev]
    rw [hset, hμ]
    refine (hC1 N hN s hsI (s + u) hsuI x1 (2 * r) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact le_of_eq (by ring)
  have hμAS : ∀ k : ℕ, μ (A ∩ S k) ≤ ENNReal.ofReal (64 * C * r ^ 3 * (1 / 8 : ℝ) ^ k) := by
    intro k
    have ha : 0 < (r + u) * (1 / 2 : ℝ) ^ k := by positivity
    have hset : A ∩ S k = {w : Phase | ‖position w - ζ‖ ≤ (r + u) * (1 / 2 : ℝ) ^ k ∧
        ‖position (D.flow.Φ (s + u) s w) - x1‖ ≤ 2 * r} := by
      ext w
      simp only [hA, hS, hx1, mem_inter_iff, mem_setOf_eq]
      rw [norm_sub_rev]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
    rw [hset, hμ]
    refine (hvis N hN s hsI u hu0 huu hsuI _ (2 * r) ha (by positivity) ζ x1).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hb := shl_visitBound2_le (r := r) (u := u) (a := (r + u) * (1 / 2 : ℝ) ^ k) hr hu0 ha
    have heq : 64 * ((r + u) * (1 / 2 : ℝ) ^ k) ^ 3 * r ^ 3 / (r + u) ^ 3 =
        64 * r ^ 3 * (1 / 8 : ℝ) ^ k := by
      rw [mul_pow, ← shl_half_pow_cube]
      field_simp
    calc C * visitBound2 ((r + u) * (1 / 2 : ℝ) ^ k) (2 * r) u
        ≤ C * (64 * ((r + u) * (1 / 2 : ℝ) ^ k) ^ 3 * r ^ 3 / (r + u) ^ 3) :=
          mul_le_mul_of_nonneg_left hb hC0
      _ = 64 * C * r ^ 3 * (1 / 8 : ℝ) ^ k := by rw [heq]; ring
  -- constants
  set t : ℝ := (1 / 2 : ℝ) ^ (-β) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg (by norm_num) _
  have ht4 : t ≤ 4 := by
    have h1 : (1 / 2 : ℝ) ^ (-β) ≤ (1 / 2 : ℝ) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    have h2 : (1 / 2 : ℝ) ^ (-2 : ℝ) = 4 := by
      rw [Real.rpow_neg (by norm_num)]; norm_num
    rw [ht]; linarith
  set Rb : ℝ := (r + u) ^ (-β) with hRb
  have hRb0 : 0 ≤ Rb := Real.rpow_nonneg hRpos.le _
  set ρ : ℝ := t / 8 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 / 2 := by rw [hρ]; linarith
  have hwnn : ∀ k : ℕ, 0 ≤ w k := fun k => Real.rpow_nonneg (by positivity) _
  have hT : ∀ k : ℕ, ENNReal.ofReal (w k) * μ (A ∩ S k) ≤
      ENNReal.ofReal (Rb * t * (64 * C * r ^ 3) * ρ ^ k) := by
    intro k
    calc ENNReal.ofReal (w k) * μ (A ∩ S k)
        ≤ ENNReal.ofReal (w k) * ENNReal.ofReal (64 * C * r ^ 3 * (1 / 8 : ℝ) ^ k) :=
          mul_le_mul' le_rfl (hμAS k)
      _ = ENNReal.ofReal (w k * (64 * C * r ^ 3 * (1 / 8 : ℝ) ^ k)) :=
          (ENNReal.ofReal_mul (hwnn k)).symm
      _ = ENNReal.ofReal (Rb * t * (64 * C * r ^ 3) * ρ ^ k) := by
          congr 1
          have hρ' : ρ = t * (1 / 8 : ℝ) := by rw [hρ]; ring
          show ((r + u) * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β) * (64 * C * r ^ 3 * (1 / 8 : ℝ) ^ k) =
            Rb * t * (64 * C * r ^ 3) * ρ ^ k
          rw [shl_weight_eq hRpos k, ← ht, ← hRb, hρ', mul_pow]
          ring
  have hsum : ∑' k : ℕ, ENNReal.ofReal (Rb * t * (64 * C * r ^ 3) * ρ ^ k) ≤
      ENNReal.ofReal (2 * (Rb * t * (64 * C * r ^ 3))) := by
    have hsumm : Summable (fun k : ℕ => Rb * t * (64 * C * r ^ 3) * ρ ^ k) :=
      (summable_geometric_of_lt_one hρ0 (by linarith)).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumm]
    apply ENNReal.ofReal_le_ofReal
    rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 (by linarith)]
    have hpos : 0 ≤ Rb * t * (64 * C * r ^ 3) := by positivity
    have h1ρ : (1 / 2 : ℝ) ≤ 1 - ρ := by linarith
    have hinv : (1 - ρ)⁻¹ ≤ 2 := by
      calc (1 - ρ)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1ρ
        _ = 2 := by norm_num
    nlinarith [mul_le_mul_of_nonneg_left hinv hpos]
  -- the integral
  have hmeas_k : ∀ k : ℕ, Measurable ((A ∩ S k).indicator (fun _ => ENNReal.ofReal (w k))) :=
    fun k => measurable_const.indicator (hAmeas.inter (hSmeas k))
  have hfin : ∫⁻ zj, ENNReal.ofReal
        (Set.indicator A (fun zj => ‖rieszKernel D.α (position zj - ζ)‖) zj) ∂μ ≤
      c0 * μ A + ∑' k : ℕ, ENNReal.ofReal (w k) * μ (A ∩ S k) := by
    refine (lintegral_mono hpoint).trans (le_of_eq ?_)
    rw [lintegral_add_left (measurable_const.indicator hAmeas),
      lintegral_indicator_const hAmeas,
      lintegral_tsum (fun k => (hmeas_k k).aemeasurable)]
    congr 1
    exact tsum_congr (fun k => lintegral_indicator_const (hAmeas.inter (hSmeas k)) _)
  have hexp : (-2 + d : ℝ) = -β := by rw [hβdef]; ring
  rw [hexp]
  have hc0' : c0 = ENNReal.ofReal Rb := rfl
  calc ∫⁻ zj, ENNReal.ofReal
        (Set.indicator A (fun zj => ‖rieszKernel D.α (position zj - ζ)‖) zj) ∂μ
      ≤ c0 * μ A + ∑' k : ℕ, ENNReal.ofReal (w k) * μ (A ∩ S k) := hfin
    _ ≤ ENNReal.ofReal (Rb * (8 * C1 * r ^ 3)) +
          ∑' k : ℕ, ENNReal.ofReal (Rb * t * (64 * C * r ^ 3) * ρ ^ k) := by
        refine add_le_add ?_ (ENNReal.tsum_le_tsum hT)
        rw [hc0']
        calc ENNReal.ofReal Rb * μ A ≤ ENNReal.ofReal Rb * ENNReal.ofReal (8 * C1 * r ^ 3) :=
              mul_le_mul' le_rfl hμA
          _ = ENNReal.ofReal (Rb * (8 * C1 * r ^ 3)) := (ENNReal.ofReal_mul hRb0).symm
    _ ≤ ENNReal.ofReal (Rb * (8 * C1 * r ^ 3)) +
          ENNReal.ofReal (2 * (Rb * t * (64 * C * r ^ 3))) := add_le_add le_rfl hsum
    _ = ENNReal.ofReal (Rb * (8 * C1 * r ^ 3) + 2 * (Rb * t * (64 * C * r ^ 3))) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal ((8 * C1 + 512 * C) * r ^ 3 * Rb) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hCr : 0 ≤ Rb * C * r ^ 3 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left ht4 hCr]
    _ = ENNReal.ofReal ((8 * C1 + 512 * C) * r ^ 3 * (r + u) ^ (-β)) := rfl

set_option maxHeartbeats 650000 in
theorem cut_mix_shift_visit (V : CutTrial)
    (hm : CutMixture V.α V.T V.g V.flow.Φ V.F) (hα2 : V.α ≤ 2) :
    ∃ C ≥ 0, ∃ L₀ > 0, L₀ ≤ 1 ∧
      ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Icc 0 V.T, ∀ L : ℝ, 0 < L → L ≤ L₀ →
      ∀ a u : ℝ, 0 < a → a ≤ 2*L → u ∈ Icc 0 L → ∀ ζ : Pos, ∀ p : Phase,
      (∫ z, ({z : Phase | ‖relPos V.flow.Φ (s+u) s z p‖ ≤ a}).indicator
        (fun z => ‖rieszKernel V.α (ζ-position z)‖) z ∂vlasovMeasure (V.F N) s)
        ≤ C*a^3*(max a u)^(-V.α) := by
  have hα1 := V.hα.one_lt
  obtain ⟨L₀,hL₀,C,hC,H⟩ := cut_mix_shift_visits V hm hα2
    (cut_mix_canonical_measure_preserving V hm) (d := 2-V.α) (by linarith) le_rfl
  obtain ⟨K,hK,HK⟩ := cut_swc_mix_kernel_row V hm
  refine ⟨C*(2:ℝ)^V.α,by positivity,min L₀ 1,lt_min hL₀ zero_lt_one,min_le_right _ _,?_⟩
  intro N hN s hs L hL hLL a u ha haL hu ζ p
  let μ := vlasovMeasure (V.F N) s
  let E := {z : Phase | ‖relPos V.flow.Φ (s+u) s z p‖ ≤ a}
  let G (z : Phase) := ‖rieszKernel V.α (ζ-position z)‖
  let S := {z : Phase | ‖position (V.flow.Φ (s+u) s p)-position (V.flow.Φ (s+u) s z)‖ ≤ 2*(a/2)}
  have hE : E = S := by
    ext z
    simp only [E,S,mem_setOf_eq,relPos,norm_sub_rev (position (V.flow.Φ (s+u) s p))]
    rw [show 2 * (a/2)=a by ring]
  have hnorm (z : Phase) : ‖rieszKernel V.α (position z-ζ)‖ = G z := by
    unfold G
    rw [show position z-ζ=-(ζ-position z) by abel,pr_norm_riesz_neg]
  have H' := H N hN (a/2) L s u (by positivity) (by linarith)
    hL (hLL.trans (min_le_left _ _)) hs hu.1 hu.2 ζ p
  change (∫⁻ z, ENNReal.ofReal (S.indicator (fun z => ‖rieszKernel V.α (position z-ζ)‖) z) ∂μ) ≤ _ at H'
  simp only [hnorm,←hE,show (-2+(2-V.α):ℝ) = -V.α by ring] at H'
  have hL1 := hLL.trans (min_le_right _ _)
  have ht : s+u ∈ profileTimeInterval V.T := ⟨by linarith [hs.1,hu.1],by linarith [hs.2, hu.2]⟩
  have hEm : MeasurableSet E := (continuous_norm.comp ((continuous_fst.comp
    (flow_two_time_continuous V.frame (profileTimeInterval_subset hs) ht)).sub continuous_const)).measurable measurableSet_Iic
  have hGm : Measurable G := ((pr_rieszKernel_measurable V.α).comp
    (measurable_const.sub (measurable_fst : Measurable (position : Phase → Pos)))).norm
  have hGI : Integrable G μ := by
    refine ⟨hGm.aestronglyMeasurable,?_⟩
    unfold HasFiniteIntegral
    simp only [G,Real.eNorm_eq_ofReal_abs,abs_of_nonneg (norm_nonneg _)]
    exact (HK N hN s hs ζ).trans_lt ENNReal.ofReal_lt_top
  have hG0 : ∀ z, 0 ≤ E.indicator G z := fun z => indicator_nonneg (fun _ _ => norm_nonneg _) z
  have hm : 0 < max a u := ha.trans_le (le_max_left _ _)
  have hau : 0 < a/2+u := by linarith [hu.1]
  have hn0 : 0 ≤ C*(a/2)^3*(a/2+u)^(-V.α) := by positivity
  have hh := ENNReal.toReal_le_of_le_ofReal hn0 H'
  rw [← ofReal_integral_eq_lintegral_ofReal (hGI.indicator hEm) (ae_of_all _ hG0),
    ENNReal.toReal_ofReal (integral_nonneg hG0)] at hh
  refine hh.trans ?_
  have hMax : max a u/2 ≤ a/2+u := by
    rw [div_le_iff₀ (by norm_num : 0 < (2:ℝ)),max_le_iff]
    constructor <;> linarith [hu.1]
  calc
    C*(a/2)^3*(a/2+u)^(-V.α)
        ≤ C*a^3*(max a u/2)^(-V.α) :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) 3) hC)
        (Real.rpow_le_rpow_of_nonpos (by positivity [hm]) hMax (by linarith)) (by positivity) (by positivity)
    _ = C*(2:ℝ)^V.α*a^3*(max a u)^(-V.α) := by
      rw [Real.div_rpow (ha.le.trans (le_max_left _ _)) (by norm_num : 0 ≤ (2:ℝ)),
        Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ)),div_inv_eq_mul]
      ring

end RieszChaos.ProofsB
