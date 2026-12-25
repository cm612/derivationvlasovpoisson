module

public import RieszChaos.ProofsB.ShlWeighted

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

/-- `(1/2)^{k+1}` raised to `-β`, as a geometric power. -/
lemma shl_half_pow_rpow (β : ℝ) (k : ℕ) :
    ((1 / 2 : ℝ) ^ (k + 1)) ^ (-β) = ((1 / 2 : ℝ) ^ (-β)) ^ (k + 1) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num)]
  congr 1
  push_cast
  ring

lemma shl_weight_eq {R β : ℝ} (hR : 0 < R) (k : ℕ) :
    (R * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β) = R ^ (-β) * ((1 / 2 : ℝ) ^ (-β)) ^ (k + 1) := by
  rw [Real.mul_rpow hR.le (by positivity), shl_half_pow_rpow]

lemma shl_half_pow_cube (k : ℕ) : ((1 / 2 : ℝ) ^ k) ^ 3 = (1 / 8 : ℝ) ^ k := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- **M2 (TeX eq:weighted).** -/
theorem shl_M2_weighted {α T : ℝ} {χ : ℝ → ℝ} {d : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hd0 : 0 ≤ d) (hdα : d ≤ 2 - α) (hd : d < 1 / 2)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ r h s u : ℝ, 0 < r → r ≤ h → 0 < h → h ≤ h₀ → s ∈ Set.Icc (0 : ℝ) T →
        0 ≤ u → u ≤ h → ∀ (ζ : Pos) (zi : Phase),
        ∫⁻ zj, ENNReal.ofReal
            (Set.indicator {zj : Phase | ‖position (Φ (s + u) s zi) - position (Φ (s + u) s zj)‖ ≤ 2 * r}
              (fun zj => ‖rieszKernel α (position zj - ζ)‖) zj)
          ∂(vlasovMeasure f s)
          ≤ ENNReal.ofReal (C * r ^ 3 * (r + u) ^ (-2 + d)) := by
  obtain ⟨C, hC0, u₀, hu₀pos, hu₀le, hvis⟩ := shl_visit_bound2 hbase hframe
  obtain ⟨C1, hC10, hC1⟩ := shl_one_radius_bound hbase hframe
  set β : ℝ := 2 - d with hβdef
  have hβ2 : β ≤ 2 := by linarith
  have hαβ : α ≤ β := by linarith
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  refine ⟨min u₀ (1 / 4), lt_min hu₀pos (by norm_num), 8 * C1 + 512 * C, by positivity, ?_⟩
  intro r h s u hr hrh hh0 hh hs hu0 huh ζ zi
  have hh14 : h ≤ 1 / 4 := le_trans hh (min_le_right _ _)
  have hhu : h ≤ u₀ := le_trans hh (min_le_left _ _)
  have hsI : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hsuI : s + u ∈ profileTimeInterval T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have huu : u ≤ u₀ := by linarith
  have hRpos : 0 < r + u := by linarith
  have hRhalf : r + u ≤ 1 / 2 := by linarith
  have hsI' : s ∈ profileTimeInterval T := hsI
  have hc : Continuous (fun w : Phase => Φ (s + u) s w) :=
    flow_two_time_continuous hframe hsI hsuI
  set μ : Measure Phase := vlasovMeasure f s with hμ
  set x1 : Pos := position (Φ (s + u) s zi) with hx1
  set A : Set Phase := {zj : Phase | ‖position (Φ (s + u) s zi) - position (Φ (s + u) s zj)‖ ≤ 2 * r}
    with hA
  set S : ℕ → Set Phase := fun k => {zj : Phase | ‖position zj - ζ‖ ≤ (r + u) * (1 / 2) ^ k}
    with hS
  have hAmeas : MeasurableSet A := by
    have h2 : Measurable (fun zj : Phase => ‖position (Φ (s + u) s zi) - position (Φ (s + u) s zj)‖) :=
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
      ENNReal.ofReal (Set.indicator A (fun zj => ‖rieszKernel α (position zj - ζ)‖) zj) ≤
        A.indicator (fun _ => c0) zj +
          ∑' k : ℕ, (A ∩ S k).indicator (fun _ => ENNReal.ofReal (w k)) zj := by
    intro zj
    by_cases hzj : zj ∈ A
    · rw [Set.indicator_of_mem hzj, Set.indicator_of_mem hzj]
      have key := shl_shell_pointwise (α := α) (β := β) (R := r + u) hα0 hαβ hβ0 hRpos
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
    have hset : A = {w : Phase | ‖position (Φ (s + u) s w) - x1‖ ≤ 2 * r} := by
      ext w
      simp only [hA, hx1, mem_setOf_eq]
      rw [norm_sub_rev]
    rw [hset, hμ]
    refine (hC1 s hsI (s + u) hsuI x1 (2 * r) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact le_of_eq (by ring)
  have hμAS : ∀ k : ℕ, μ (A ∩ S k) ≤ ENNReal.ofReal (64 * C * r ^ 3 * (1 / 8 : ℝ) ^ k) := by
    intro k
    have ha : 0 < (r + u) * (1 / 2 : ℝ) ^ k := by positivity
    have hset : A ∩ S k = {w : Phase | ‖position w - ζ‖ ≤ (r + u) * (1 / 2 : ℝ) ^ k ∧
        ‖position (Φ (s + u) s w) - x1‖ ≤ 2 * r} := by
      ext w
      simp only [hA, hS, hx1, mem_inter_iff, mem_setOf_eq]
      rw [norm_sub_rev]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
    rw [hset, hμ]
    refine (hvis s hsI u hu0 huu hsuI _ (2 * r) ha (by positivity) ζ x1).trans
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
        (Set.indicator A (fun zj => ‖rieszKernel α (position zj - ζ)‖) zj) ∂μ ≤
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
        (Set.indicator A (fun zj => ‖rieszKernel α (position zj - ζ)‖) zj) ∂μ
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

end RieszChaos.ProofsB
