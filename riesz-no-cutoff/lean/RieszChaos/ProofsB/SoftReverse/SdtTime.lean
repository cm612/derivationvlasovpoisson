module

public import RieszChaos.ProofsB.SoftReverse.SdtKprod
public import RieszChaos.ProofsB.SoftReverse.SdtPair
public import RieszChaos.ProofsB.SoftReverse.SdtRowMain

/-! # Time integrals of `E_2` (prefix `sdt_`): helpers and `sdt_time2` -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal
open RieszChaos RieszChaos.ProofsB.SoftUniform

namespace RieszChaos.ProofsB

lemma sdt_int_of_bdd {μ : Measure Phase} [IsProbabilityMeasure μ] {f : Phase → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ z, |f z| ≤ B) : Integrable f μ :=
  Integrable.mono' (integrable_const B) hf.aestronglyMeasurable
    (ae_of_all _ (fun z => by rw [Real.norm_eq_abs]; exact hB z))

/-- `E_3 ≤ d^{-1/2} E_{5/2}` pointwise. -/
lemma sdt_E3_le {d : ℝ} (hd : 0 < d) (x : Pos) :
    sdyE 3 d x ≤ d ^ (-(1/2:ℝ)) * sdyE (5/2) d x := by
  unfold sdyE
  have hm : 0 < max ‖x‖ d := lt_max_of_lt_right hd
  have e : (max ‖x‖ d) ^ (-(3:ℝ)) = (max ‖x‖ d) ^ (-(1/2:ℝ)) * (max ‖x‖ d) ^ (-(5/2:ℝ)) := by
    rw [← Real.rpow_add hm]
    norm_num
  rw [e]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hm.le _)
  exact Real.rpow_le_rpow_of_nonpos hd (le_max_right _ _) (by norm_num)

set_option maxHeartbeats 400000 in
/-- Joint continuity of `(u,z') ↦ E_a(X_{clamp u}(z,z'))` on `ℝ × Phase`, `clamp u ∈ [s,t] ⊆ [0,T]`. -/
lemma sdt_clamp_cont {T : ℝ} {g : ℝ → Phase → ℝ} {K : Pos → Pos} {Φ : ℝ → ℝ → Phase → Phase}
    (hfr : sun_KernelSoftVlasovFrameOn K T g Φ) (a : ℝ) {d : ℝ} (hd : 0 < d) (z : Phase)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    Continuous (fun q : ℝ × Phase => sdyE a d (sdyX Φ (max s (min t q.1)) z q.2)) := by
  have hj := sdt_sdyE_joint_continuousOn hfr a hd
  have hc1 : Continuous (fun q : ℝ × Phase => max s (min t q.1)) :=
    continuous_const.max (continuous_const.min (continuous_fst))
  have hc2 : Continuous (fun q : ℝ × Phase => q.2) := continuous_snd
  have hmap : Continuous (fun q : ℝ × Phase => ((max s (min t q.1), z, q.2) : ℝ × Phase × Phase)) :=
    hc1.prodMk (continuous_const.prodMk hc2)
  have hmem : ∀ q : ℝ × Phase, ((max s (min t q.1), z, q.2) : ℝ × Phase × Phase) ∈
      softTimeInterval T ×ˢ ((Set.univ : Set Phase) ×ˢ (Set.univ : Set Phase)) := by
    intro q
    refine ⟨⟨le_max_of_le_left hs, max_le (hst.trans htT) ((min_le_left _ _).trans htT)⟩,
      Set.mem_univ _, Set.mem_univ _⟩
  have key := hj.comp_continuous hmap hmem
  exact key

/-- Clamping the time argument does not change an integral over `[s,t]`. -/
lemma sdt_clamp_integral (G : ℝ → Phase → ℝ) {s t : ℝ} (hst : s ≤ t) (z' : Phase) :
    ∫ u in s..t, G (max s (min t u)) z' = ∫ u in s..t, G u z' := by
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le hst] at hu
  simp only
  rw [min_eq_right hu.2, max_eq_right hu.1]

/-- The pair bound `∫ E_2(X_u) E_2(X_v) ≤ Cp (d+|u-v|)^{-1}` for `u,v ∈ [0,T]`, in kernel form. -/
lemma sdt_time2_pair {C : ℝ} {Cp : ℝ}
    (hCp : ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase), SdyData C d T χ g Φ →
      ∀ s ∈ softTimeInterval T, ∀ r ∈ softTimeInterval T, ∀ z : Phase,
        Integrable (fun z' : Phase => sdyE 2 d (sdyX Φ s z z') * sdyE 2 d (sdyX Φ r z z'))
            (vlasovMeasure g 0) ∧
          ∫ z', sdyE 2 d (sdyX Φ s z z') * sdyE 2 d (sdyX Φ r z z') ∂(vlasovMeasure g 0)
            ≤ Cp * (d + |r - s|) ^ (-((2:ℝ) + 2 - 3)))
    (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (hD : SdyData C d T χ g Φ)
    {u v : ℝ} (hu : u ∈ softTimeInterval T) (hv : v ∈ softTimeInterval T) (z : Phase) :
    ∫ z', sdyE 2 d (sdyX Φ u z z') * sdyE 2 d (sdyX Φ v z z') ∂(vlasovMeasure g 0) ≤
      Cp * (d + |u - v|) ^ (-((2:ℝ) + 2 - 3)) := by
  have := (hCp d T χ g Φ hD u hu v hv z).2
  rwa [abs_sub_comm]

lemma sdt_prod_const {a1 b1 a2 b2 c : ℝ} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) :
    ∫ _p, c ∂((volume.restrict (Ioc a1 b1)).prod (volume.restrict (Ioc a2 b2))) =
      (b1 - a1) * (b2 - a2) * c := by
  have hu : (Set.univ : Set (ℝ × ℝ)) = Set.univ ×ˢ Set.univ := Set.univ_prod_univ.symm
  rw [integral_const, Measure.real, hu, Measure.prod_prod, Measure.restrict_apply_univ,
    Measure.restrict_apply_univ, Real.volume_Ioc, Real.volume_Ioc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith),
    smul_eq_mul]

/-- Generic Fubini wrapper: the time-integral product is bounded by the integral of the kernel
`Kc (d+|u-v|)^{-α}` over `I₁ × I₂`, given the pair bound on the intervals. -/
lemma sdt_timeFub {μ : Measure Phase} [IsProbabilityMeasure μ] {F1 F2 : ℝ → Phase → ℝ}
    (hF1 : Continuous (fun q : ℝ × Phase => F1 q.1 q.2))
    (hF2 : Continuous (fun q : ℝ × Phase => F2 q.1 q.2))
    {B1 B2 : ℝ} (hB1 : ∀ u z, |F1 u z| ≤ B1) (hB2 : ∀ u z, |F2 u z| ≤ B2)
    {a1 b1 a2 b2 : ℝ} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2)
    {d Kc α : ℝ} (hd : 0 < d) (hKc : 0 ≤ Kc) (hα : 0 ≤ α)
    (hpair : ∀ u ∈ Icc a1 b1, ∀ v ∈ Icc a2 b2,
      ∫ z, F1 u z * F2 v z ∂μ ≤ Kc * (d + |u - v|) ^ (-α)) :
    ∫ z, (∫ u in a1..b1, F1 u z) * (∫ v in a2..b2, F2 v z) ∂μ ≤
      ∫ p : ℝ × ℝ, Kc * (d + |p.1 - p.2|) ^ (-α)
        ∂((volume.restrict (Ioc a1 b1)).prod (volume.restrict (Ioc a2 b2))) := by
  have hK : Continuous (fun p : ℝ × ℝ => Kc * (d + |p.1 - p.2|) ^ (-α)) := by
    apply Continuous.mul continuous_const
    apply Continuous.rpow_const (by fun_prop)
    intro p
    left
    have : 0 < d + |p.1 - p.2| := by linarith [abs_nonneg (p.1 - p.2)]
    exact this.ne'
  have hK0 : ∀ p : ℝ × ℝ, 0 ≤ Kc * (d + |p.1 - p.2|) ^ (-α) := fun p =>
    mul_nonneg hKc (Real.rpow_nonneg (by linarith [abs_nonneg (p.1 - p.2)]) _)
  have hKB : ∀ p : ℝ × ℝ, Kc * (d + |p.1 - p.2|) ^ (-α) ≤ Kc * d ^ (-α) := by
    intro p
    apply mul_le_mul_of_nonneg_left _ hKc
    exact Real.rpow_le_rpow_of_nonpos hd (by linarith [abs_nonneg (p.1 - p.2)]) (neg_nonpos.mpr hα)
  exact sdt_fubini hF1 hF2 hB1 hB2 h1 h2 hK hK0 hKB hpair

end RieszChaos.ProofsB
