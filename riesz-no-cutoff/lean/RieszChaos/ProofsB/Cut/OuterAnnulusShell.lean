module

public import RieszChaos.ProofsB.Cut.OuterShell
public import RieszChaos.ProofsB.Cut.OuterAnnulusMoment
public import RieszChaos.ProofsB.Cut.OuterAnnulusVariance
public import RieszChaos.ProofsB.Cut.OuterAnnulusTruncate
public import RieszChaos.ProofsB.Cut.OuterAnnulusIntegrable

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter
open scoped ENNReal

/-- Independent transport bound for any annulus with an endpoint
ratio at most two. The radius used in the bound is the outer endpoint. -/
def cut_outer_annulus_target (α T d : ℝ) (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) : Prop :=
  ∃ h₀ > 0, h₀ ≤ 1 ∧ ∃ C ≥ 0, ∀ N : ℕ, 2 ≤ N →
    ∀ S : ℝ → Config N → Config N, IsRieszParticleFlow α S →
      ∀ a r h b s : ℝ, 0 < a → a ≤ r → r ≤ 2*a → r ≤ h → h ≤ h₀ →
        0 < b → b ≤ 1 → s ∈ Icc 0 T →
        let Q := bKernel (cut_annulus_pair α χ a r f)
        configL1Norm f s (fun Z : Config N =>
          particleTransportDerivative T S (mshPClamp T h Q Φ) s Z +
            pairKernelAverage (Q s) Z) ≤
          C * (h ^ (-(1 / 2 : ℝ)) * r ^ d + N * h ^ 2 * r ^ d * b ^ (1 + d) +
            (N : ℝ) ^ (-(1 / 2 : ℝ)) * h ^ (3 / 2 : ℝ) * r ^ (-1 + d) * b ^ (-1 / 2 + d))

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 740000 in
/-- One shell with all parameters fixed (see the file header). -/
theorem cut_outer_annulus_shell {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    {d ξ γ c η : ℝ} {l : ℕ}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hd0 : 0 < d) (hdα : d ≤ 2 - α) (hd : d < 1 / 2)
    (hχ : SmoothCutoff χ) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hT : cut_outer_annulus_target α T d χ f Φ)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 2 * d) (hγpos : 0 < γ)
    (hc : 0 < c) (y₀ : ℝ → ℝ)
    (hexp : ∀ z ∈ Set.Icc (0 : ℝ) γ,
      0 < y₀ z ∧ 1 - (2 * ξ + d) * z - (1 + d) * y₀ z ≤ -c ∧
      -1 / 2 + (1 - d - 3 * ξ / 2) * z + (1 / 2 - d) * y₀ z ≤ -c)
    {Λ : ℝ → ℝ} (hΛc : ContDiff ℝ 1 Λ) (hΛ1 : ∀ x : ℝ, |x| ≤ 1 → deriv Λ x = 1)
    (hΛb : ∀ x : ℝ, |Λ x| ≤ 2) (hΛd : ∀ x : ℝ, 0 ≤ deriv Λ x ∧ deriv Λ x ≤ 1)
    (hη : 0 < η) (hηξ : η ≤ ξ / 2 + d) (hηγ : η ≤ 1 / γ - 1 + d) (hl : 1 ≤ l)
    (hηl : 3 ≤ η * l) :
    ∃ R0 : ℝ, 0 < R0 ∧ R0 ≤ 1 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ S : ℝ → Config N → Config N, IsRieszParticleFlow α S →
      ∀ a r : ℝ, 0 < a → a ≤ r → r ≤ 2*a → r ≤ R0 → (N : ℝ) ^ (-γ) ≤ r → ∀ s ∈ Set.Icc (0 : ℝ) T,
        (∀ Z : Config N, |micTruncObs Λ (r ^ (η / 2))
            (mshPClamp (N := N) T (r ^ ξ) (bKernel (cut_annulus_pair α χ a r f)) Φ) s Z|
              ≤ 2 * r ^ (η / 2)) ∧
        SmoothSymmetricCorrection T S (micTruncObs Λ (r ^ (η / 2))
            (mshPClamp (N := N) T (r ^ ξ) (bKernel (cut_annulus_pair α χ a r f)) Φ)) ∧
        MicroIntegrable T f S (micTruncObs Λ (r ^ (η / 2))
            (mshPClamp (N := N) T (r ^ ξ) (bKernel (cut_annulus_pair α χ a r f)) Φ))
            (bKernel (cut_annulus_pair α χ a r f)) s ∧
        configL1Norm f s (fun Z : Config N =>
            particleTransportDerivative T S (micTruncObs Λ (r ^ (η / 2))
                (mshPClamp (N := N) T (r ^ ξ) (bKernel (cut_annulus_pair α χ a r f)) Φ)) s Z +
              pairKernelAverage (bKernel (cut_annulus_pair α χ a r f) s) Z) ≤
          C * (r ^ (d - ξ / 2) + (N : ℝ) ^ (-c) + r) := by
  obtain ⟨h1, hh1, hh1le, CT, hCT, hTb⟩ := hT
  obtain ⟨CB, hCB, hvar⟩ := cut_outer_annulus_variance hα1 hα2 hdα hχ hbase hframe
  obtain ⟨h2, hh2, hh2le, Cm0, hCm0, hmom⟩ :=
    cut_outer_annulus_moment hα1 hα2 hd0.le hdα hd hχ hbase hframe l hl
  set hm := min h1 h2 with hhm
  have hm0 : 0 < hm := lt_min hh1 hh2
  have hmle1 : hm ≤ 1 := le_trans (min_le_left _ _) hh1le
  have hmh1 : hm ≤ h1 := min_le_left _ _
  have hmh2 : hm ≤ h2 := min_le_right _ _
  have hξ1' : ξ < 1 := by linarith
  set R0 := min 1 (hm ^ (1 / ξ)) with hR0
  have hR0pos : 0 < R0 := lt_min one_pos (Real.rpow_pos_of_pos hm0 _)
  refine ⟨R0, hR0pos, min_le_left _ _, 2 * CT + CB * (2 * Cm0) ^ l, by positivity, ?_⟩
  intro N hN S hS a r ha har hra hrR hNr s hs
  have hr : 0 < r := ha.trans_le har
  have hr1 : r ≤ 1 := le_trans hrR (min_le_left _ _)
  have hRξ : R0 ^ ξ ≤ hm := by
    have h1' : R0 ≤ hm ^ (1 / ξ) := min_le_right _ _
    calc R0 ^ ξ ≤ (hm ^ (1 / ξ)) ^ ξ := Real.rpow_le_rpow hR0pos.le h1' hξ0.le
      _ = hm := by
        rw [← Real.rpow_mul hm0.le, one_div_mul_cancel hξ0.ne', Real.rpow_one]
  have hrξle : r ^ ξ ≤ hm :=
    le_trans (Real.rpow_le_rpow hr.le hrR hξ0.le) hRξ
  have hrh : r ≤ r ^ ξ := by
    have := Real.rpow_le_rpow_of_exponent_ge hr hr1 hξ1'.le
    simpa using this
  have hh0 : 0 < r ^ ξ := Real.rpow_pos_of_pos hr ξ
  have hhb : r ^ ξ ≤ 1 := le_trans hrξle hmle1
  have hhh1 : r ^ ξ ≤ h1 := le_trans hrξle hmh1
  have hhh2 : r ^ ξ ≤ h2 := le_trans hrξle hmh2
  -- the log variable of the shell
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hL : 0 < Real.log N := Real.log_pos hN1
  set z : ℝ := -Real.log r / Real.log N with hzdef
  have hz : Real.log r = -z * Real.log N := by
    rw [hzdef]; field_simp
  have hz0 : 0 ≤ z := by
    rw [hzdef]
    exact div_nonneg (by linarith [Real.log_nonpos hr.le hr1]) hL.le
  have hzγ : z ≤ γ := by
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hN0 (-γ)) hNr
    rw [Real.log_rpow hN0] at hlog
    rw [hzdef, div_le_iff₀ hL]
    nlinarith [hlog]
  obtain ⟨hy0, hE1, hE2⟩ := hexp z ⟨hz0, hzγ⟩
  let y := y₀ z
  have hy : 0 < y := hy0
  set b : ℝ := (N : ℝ) ^ (-y) with hbdef
  have hb0 : 0 < b := Real.rpow_pos_of_pos hN0 _
  have hb1 : b ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1.le (by linarith)
  have hlogb : Real.log b = -y * Real.log N := by
    rw [hbdef, Real.log_rpow hN0]
  -- the three terms of IndTarget
  have hT1 : (r ^ ξ) ^ (-(1 / 2 : ℝ)) * r ^ d = r ^ (d - ξ / 2) := by
    rw [← Real.rpow_mul hr.le, ← Real.rpow_add hr]; congr 1; ring
  have hE1' : 1 - (2 * ξ + d) * z - (1 + d) * y ≤ -c := hE1
  have hE2' : -1 / 2 + (1 - d - 3 * ξ / 2) * z + (1 / 2 - d) * y ≤ -c := hE2
  have hT2 := indf_T1 hN1 hr hb0 hz hlogb hE1'
  have hT3 := indf_T2 hN1 hr hb0 hz hlogb hE2'
  have hTgt := hTb N hN S hS a r (r ^ ξ) b s ha har hra hrh hhh1 hb0 hb1 hs
  set e : ℝ := CT * ((r ^ ξ) ^ (-(1 / 2 : ℝ)) * r ^ d + (N : ℝ) * (r ^ ξ) ^ 2 * r ^ d * b ^ (1 + d)
      + (N : ℝ) ^ (-(1 / 2 : ℝ)) * (r ^ ξ) ^ (3 / 2 : ℝ) * r ^ (-1 + d) * b ^ (-1 / 2 + d))
    with hedef
  have he0 : configL1Norm f s (fun Z : Config N =>
      particleTransportDerivative T S (mshPClamp (N := N) T (r ^ ξ)
        (bKernel (cut_annulus_pair α χ a r f)) Φ) s Z +
      pairKernelAverage (bKernel (cut_annulus_pair α χ a r f) s) Z) ≤ e :=
    hTgt.trans (le_of_eq (by rw [hedef]))
  -- the moment bound
  have hsq : Real.sqrt (r ^ ξ) * r ^ d ≤ r ^ η := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  have hinv : (N : ℝ)⁻¹ ≤ r ^ (1 / γ) := by
    have hlog := Real.rpow_le_rpow (Real.rpow_pos_of_pos hN0 (-γ)).le hNr
      (div_nonneg zero_le_one hγpos.le)
    rw [← Real.rpow_mul hN0.le, show -γ * (1 / γ) = -1 by field_simp,
      Real.rpow_neg_one] at hlog
    exact hlog
  have hinv' : (N : ℝ)⁻¹ * r ^ (-1 + d) ≤ r ^ η := by
    calc (N : ℝ)⁻¹ * r ^ (-1 + d) ≤ r ^ (1 / γ) * r ^ (-1 + d) :=
          mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hr.le _)
      _ = r ^ (1 / γ - 1 + d) := by rw [← Real.rpow_add hr]; congr 1; ring
      _ ≤ r ^ η := Real.rpow_le_rpow_of_exponent_ge hr hr1 hηγ
  have hmom' := hmom N (by omega) a r (r ^ ξ) s ha har hra hrh hhh2 hs
  have hmom'' : eLpNorm (fun Z : Config N =>
      pairKernelAverage (micTriKernel T (r ^ ξ) (bKernel (cut_annulus_pair α χ a r f)) Φ s) Z)
      (ENNReal.ofReal (2 * (l : ℝ))) (productLaw f s N) ≤
      ENNReal.ofReal ((2 * Cm0) * r ^ η) := by
    refine hmom'.trans (ENNReal.ofReal_le_ofReal ?_)
    have hsum : Real.sqrt (r ^ ξ) * r ^ d + (N : ℝ)⁻¹ * r ^ (-1 + d) ≤ 2 * r ^ η := by
      linarith [hsq, hinv']
    calc Cm0 * (Real.sqrt (r ^ ξ) * r ^ d + (N : ℝ)⁻¹ * r ^ (-1 + d))
        ≤ Cm0 * (2 * r ^ η) := mul_le_mul_of_nonneg_left hsum hCm0
      _ = (2 * Cm0) * r ^ η := by ring
  have hsub : s ∈ profileTimeInterval T := Set.Icc_subset_Icc le_rfl (by linarith [hs.2]) hs
  have hvar' : eLpNorm (fun Z : Config N => pairKernelAverage
      (bKernel (cut_annulus_pair α χ a r f) s) Z) 2 (productLaw f s N) ≤
      ENNReal.ofReal (CB * r ^ (-1 / 2 + d)) := hvar N a r ha har hra hr1 s hsub
  have hres := cut_outer_annulus_truncate hα1 hα2 hd0.le hχ hbase hframe hΛc hΛ1 hΛb hΛd hl hηl hη hS
    ha har hr hr1 hrh hh0 hhb hs hCB (by positivity : (0 : ℝ) ≤ 2 * Cm0) hvar' hmom''
    (cut_outer_annulus_ssc ⟨hα1,by linarith⟩ hbase hframe hh0 χ hχ a r ha har hS)
    (cut_outer_annulus_microIntegrable ⟨hα1,by linarith⟩ hbase hframe hS hχ ha har hh0 hsub) he0
  obtain ⟨hsup, hssc, hmi, hL1⟩ := hres
  refine ⟨hsup, hssc, hmi, ?_⟩
  -- assemble the constant
  have hA0 : 0 ≤ r ^ (d - ξ / 2) := Real.rpow_nonneg hr.le _
  have hB0 : 0 ≤ (N : ℝ) ^ (-c) := Real.rpow_nonneg hN0.le _
  have hK : 0 ≤ CB * (2 * Cm0) ^ l := by positivity
  have heA : e ≤ CT * (r ^ (d - ξ / 2) + 2 * (N : ℝ) ^ (-c)) := by
    rw [hedef, hT1]
    apply mul_le_mul_of_nonneg_left _ hCT
    linarith [hT2, hT3]
  calc _ ≤ e + CB * (2 * Cm0) ^ l * r := hL1
    _ ≤ (2 * CT + CB * (2 * Cm0) ^ l) * (r ^ (d - ξ / 2) + (N : ℝ) ^ (-c) + r) := by
      nlinarith [mul_nonneg hCT hA0, mul_nonneg hCT hr.le, mul_nonneg hK hA0,
        mul_nonneg hK hB0, mul_nonneg hCT hB0, mul_nonneg hK hr.le]

end RieszChaos.ProofsB
