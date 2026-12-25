module

public import RieszChaos.ProofsB.ShgL2Core
public import RieszChaos.ProofsB.ShgL2Pt
public import RieszChaos.ProofsB.ShlStatements

/-!
# M1 L² bounds (TeX eq:shell, second line): `shl_M1_L2_thm`

The statement is that of `RieszChaos.ProofsB.shl_M1_L2` in `ShlStatements.lean`.
The proof: the pointwise bound `|b_u| ≤ 2^α K r^{-α} 1_{A_u} + K r^{3-α}` (score bound),
the visit-measure estimates, and Tonelli, assembled in `shg_L2_core`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

theorem shl_M1_L2_thm {α T : ℝ} {χ : ℝ → ℝ} {d : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hd0 : 0 ≤ d) (hdα : d ≤ 2 - α) (hd : d < 1 / 2)
    (hχ : SmoothCutoff χ) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ r h s : ℝ, 0 < r → r ≤ h → h ≤ h₀ → s ∈ Set.Icc (0 : ℝ) T →
        (∀ z : Phase, ∫⁻ z', ENNReal.ofReal (shlP T h α χ r f Φ s z z' ^ 2) ∂(vlasovMeasure f s)
            ≤ ENNReal.ofReal (C ^ 2 * h * r ^ (2 * d))) ∧
        (∀ z' : Phase, ∫⁻ z, ENNReal.ofReal (shlP T h α χ r f Φ s z z' ^ 2) ∂(vlasovMeasure f s)
            ≤ ENNReal.ofReal (C ^ 2 * h * r ^ (2 * d))) ∧
        (∀ z : Phase, ∫⁻ z', ENNReal.ofReal (shlHint T h α χ r f Φ s z z' ^ 2)
            ∂(vlasovMeasure f s) ≤ ENNReal.ofReal (C ^ 2 * h * r ^ (2 * d))) := by
  have hα : 0 < α := by linarith
  obtain ⟨Cv, hCv0, u₀, hu₀pos, hu₀le, hvis⟩ := shl_visit_bound2 hbase hframe
  obtain ⟨C1, hC10, hC1⟩ := shl_one_radius_bound hbase hframe
  obtain ⟨K, hK0, hK⟩ := shg_b_bound (χ := χ) hα hbase hχ
  have hT : 0 < T := hbase.hT
  refine ⟨u₀, hu₀pos, 10 * (K * (2 : ℝ) ^ α + K) * (1 + (C1 + Cv)), by positivity, ?_⟩
  intro r h s hr hrh hhh hs
  have hhu : h ≤ u₀ := hhh
  have hh0 : 0 ≤ h := le_trans hr.le hrh
  have hh1 : h ≤ 1 := le_trans hhu hu₀le
  have hr1 : r ≤ 1 := le_trans hrh hh1
  -- the kernel bound with the indicator of the visit set
  have hG : ∀ u ∈ Ioc (0 : ℝ) h, ∀ x w : Phase,
      |shellSymmetrisedKernel α χ r f (micClamp T (s + u)) (Φ (micClamp T (s + u)) s x)
          (Φ (micClamp T (s + u)) s w)| ≤
        K * (2 : ℝ) ^ α * r ^ (-α) *
          (shgVis T Φ s r x u).indicator (fun _ => (1 : ℝ)) w + K * r ^ (3 - α) := by
    intro u hu x w
    have hb := hK r hr (micClamp T (s + u)) (micClamp_mem hT _) (Φ (micClamp T (s + u)) s x)
      (Φ (micClamp T (s + u)) s w)
    rw [Real.norm_eq_abs] at hb
    have hind : (shgVis T Φ s r x u).indicator (fun _ => (1 : ℝ)) w =
        if ‖position (Φ (micClamp T (s + u)) s x) - position (Φ (micClamp T (s + u)) s w)‖
          ≤ 2 * r then 1 else 0 := by
      by_cases hw : ‖position (Φ (micClamp T (s + u)) s x) -
          position (Φ (micClamp T (s + u)) s w)‖ ≤ 2 * r
      · have hmem : w ∈ shgVis T Φ s r x u := hw
        rw [indicator_of_mem hmem, if_pos hw]
      · have hmem : w ∉ shgVis T Φ s r x u := hw
        rw [indicator_of_notMem hmem, if_neg hw]
    rw [hind]
    calc |shellSymmetrisedKernel α χ r f (micClamp T (s + u)) (Φ (micClamp T (s + u)) s x)
          (Φ (micClamp T (s + u)) s w)|
        ≤ K * (if ‖position (Φ (micClamp T (s + u)) s x) - position (Φ (micClamp T (s + u)) s w)‖
            ≤ 2 * r then 2 ^ α * r ^ (-α) else 0) + K * r ^ (3 - α) := hb
      _ = K * (2 : ℝ) ^ α * r ^ (-α) * (if ‖position (Φ (micClamp T (s + u)) s x) -
            position (Φ (micClamp T (s + u)) s w)‖ ≤ 2 * r then 1 else 0) + K * r ^ (3 - α) := by
          split_ifs <;> ring
  -- the weighted kernel is bounded by the unweighted one
  have hFw : ∀ u ∈ Ioc (0 : ℝ) h, ∀ x w : Phase,
      |(1 - u / h) * shellSymmetrisedKernel α χ r f (micClamp T (s + u))
          (Φ (micClamp T (s + u)) s x) (Φ (micClamp T (s + u)) s w)| ≤
        K * (2 : ℝ) ^ α * r ^ (-α) *
          (shgVis T Φ s r x u).indicator (fun _ => (1 : ℝ)) w + K * r ^ (3 - α) := by
    intro u hu x w
    have hw1 : |1 - u / h| ≤ 1 := by
      have h0 : 0 ≤ u / h := div_nonneg hu.1.le hh0
      have h1' : u / h ≤ 1 := by
        rw [div_le_one (by linarith [hu.1])]
        exact hu.2
      rw [abs_le]
      constructor <;> linarith
    rw [abs_mul]
    calc |1 - u / h| * |shellSymmetrisedKernel α χ r f (micClamp T (s + u))
          (Φ (micClamp T (s + u)) s x) (Φ (micClamp T (s + u)) s w)|
        ≤ 1 * |shellSymmetrisedKernel α χ r f (micClamp T (s + u))
          (Φ (micClamp T (s + u)) s x) (Φ (micClamp T (s + u)) s w)| :=
          mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hG u hu x w
  have hsh1 : ∀ z z' : Phase, shlP T h α χ r f Φ s z z' =
      ∫ u in (0 : ℝ)..h, (1 - u / h) * shellSymmetrisedKernel α χ r f (micClamp T (s + u))
        (Φ (micClamp T (s + u)) s z) (Φ (micClamp T (s + u)) s z') :=
    fun z z' => rfl
  have hsym : ∀ z z' : Phase, shlP T h α χ r f Φ s z z' = shlP T h α χ r f Φ s z' z := by
    intro z z'
    rw [hsh1, hsh1]
    congr 1
    funext u
    rw [shg_shell_symm]
  have hsI : s ∈ Set.Icc (0 : ℝ) T := hs
  refine ⟨?_, ?_, ?_⟩
  · intro z
    simp only [hsh1]
    exact shg_L2_core hα hT hbase hframe hK0 hC10 hCv0 hC1 hvis hu₀le hd0 hdα hs hr hr1 hh0
      hh1 hhu (fun u x w => (1 - u / h) * shellSymmetrisedKernel α χ r f (micClamp T (s + u))
        (Φ (micClamp T (s + u)) s x) (Φ (micClamp T (s + u)) s w)) hFw z
  · intro z'
    calc ∫⁻ z, ENNReal.ofReal (shlP T h α χ r f Φ s z z' ^ 2) ∂(vlasovMeasure f s)
        = ∫⁻ z, ENNReal.ofReal (shlP T h α χ r f Φ s z' z ^ 2) ∂(vlasovMeasure f s) :=
          lintegral_congr fun z => by rw [hsym z z']
      _ ≤ _ := by
          simp only [hsh1]
          exact shg_L2_core hα hT hbase hframe hK0 hC10 hCv0 hC1 hvis hu₀le hd0 hdα hs hr hr1
            hh0 hh1 hhu (fun u x w => (1 - u / h) * shellSymmetrisedKernel α χ r f
              (micClamp T (s + u)) (Φ (micClamp T (s + u)) s x) (Φ (micClamp T (s + u)) s w))
            hFw z'
  · intro z
    have hH : ∀ z' : Phase, shlHint T h α χ r f Φ s z z' =
        ∫ u in (0 : ℝ)..h, shellSymmetrisedKernel α χ r f (micClamp T (s + u))
          (Φ (micClamp T (s + u)) s z) (Φ (micClamp T (s + u)) s z') :=
      fun z' => rfl
    simp only [hH]
    have hG' : ∀ u ∈ Ioc (0 : ℝ) h, ∀ x w : Phase,
        |shellSymmetrisedKernel α χ r f (micClamp T (s + u)) (Φ (micClamp T (s + u)) s x)
          (Φ (micClamp T (s + u)) s w)| ≤
          K * (2 : ℝ) ^ α * r ^ (-α) *
            (shgVis T Φ s r x u).indicator (fun _ => (1 : ℝ)) w + K * r ^ (3 - α) := hG
    exact shg_L2_core hα hT hbase hframe hK0 hC10 hCv0 hC1 hvis hu₀le hd0 hdα hs hr hr1 hh0
      hh1 hhu (fun u x w => shellSymmetrisedKernel α χ r f (micClamp T (s + u))
        (Φ (micClamp T (s + u)) s x) (Φ (micClamp T (s + u)) s w)) hG' z

end RieszChaos.ProofsB
