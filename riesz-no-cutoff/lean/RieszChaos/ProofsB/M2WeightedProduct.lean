module

public import RieszChaos.ProofsB.M2WeightedReplace
public import RieszChaos.ProofsB.M2ProductOsc

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators

namespace RieszChaos.ProofsB.Mixture

open RieszChaos PathLossMixture

noncomputable section

section ConvexMoments

variable {l : ℕ}

/-- Second-moment integral under a convex combination of probability measures. -/
lemma norm_sq_integral_convex {μ ν : Measure (Euc l)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hab : a + b = 1)
    (hμ2 : Integrable (fun z : Euc l => ‖z‖ ^ 2) μ)
    (hν2 : Integrable (fun z : Euc l => ‖z‖ ^ 2) ν) :
    Integrable (fun z : Euc l => ‖z‖ ^ 2)
        (ENNReal.ofReal a • μ + ENNReal.ofReal b • ν) ∧
      (∫ z : Euc l, ‖z‖ ^ 2 ∂(ENNReal.ofReal a • μ + ENNReal.ofReal b • ν)) =
        a * (∫ z : Euc l, ‖z‖ ^ 2 ∂μ) + b * (∫ z : Euc l, ‖z‖ ^ 2 ∂ν) := by
  have h1 : Integrable (fun z : Euc l => ‖z‖ ^ 2) (ENNReal.ofReal a • μ) :=
    hμ2.smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable (fun z : Euc l => ‖z‖ ^ 2) (ENNReal.ofReal b • ν) :=
    hν2.smul_measure ENNReal.ofReal_ne_top
  have hsum_int : Integrable (fun z : Euc l => ‖z‖ ^ 2)
      (ENNReal.ofReal a • μ + ENNReal.ofReal b • ν) :=
    integrable_add_measure.mpr ⟨h1, h2⟩
  have hsum_eq := integral_add_measure h1 h2
  refine ⟨hsum_int, ?_⟩
  rw [hsum_eq, integral_smul_measure, integral_smul_measure]
  rw [ENNReal.toReal_ofReal ha0, ENNReal.toReal_ofReal hb0]
  simp [smul_eq_mul]

/-- Mean norm under a convex combination of probability measures. -/
lemma norm_mean_convex_le {μ ν : Measure (Euc l)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hab : a + b = 1)
    (hμ2 : Integrable (fun z : Euc l => ‖z‖ ^ 2) μ)
    (hν2 : Integrable (fun z : Euc l => ‖z‖ ^ 2) ν) :
    ‖∫ z : Euc l, z ∂(ENNReal.ofReal a • μ + ENNReal.ofReal b • ν)‖ ≤
      a * Real.sqrt (∫ z : Euc l, ‖z‖ ^ 2 ∂μ) +
        b * Real.sqrt (∫ z : Euc l, ‖z‖ ^ 2 ∂ν) := by
  have hμ1 : Integrable (fun z : Euc l => z) μ :=
    integrable_of_norm2 (by simpa using hμ2) aestronglyMeasurable_id
  have hν1 : Integrable (fun z : Euc l => z) ν :=
    integrable_of_norm2 (by simpa using hν2) aestronglyMeasurable_id
  have h1 : Integrable (fun z : Euc l => z) (ENNReal.ofReal a • μ) :=
    hμ1.smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable (fun z : Euc l => z) (ENNReal.ofReal b • ν) :=
    hν1.smul_measure ENNReal.ofReal_ne_top
  have hsum_eq := integral_add_measure h1 h2
  rw [hsum_eq, integral_smul_measure, integral_smul_measure]
  rw [ENNReal.toReal_ofReal ha0, ENNReal.toReal_ofReal hb0]
  calc ‖a • (∫ z : Euc l, z ∂μ) + b • (∫ z : Euc l, z ∂ν)‖
      ≤ ‖a • (∫ z : Euc l, z ∂μ)‖ + ‖b • (∫ z : Euc l, z ∂ν)‖ := norm_add_le _ _
    _ = a * ‖∫ z : Euc l, z ∂μ‖ + b * ‖∫ z : Euc l, z ∂ν‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha0, Real.norm_of_nonneg hb0]
    _ ≤ a * Real.sqrt (∫ z : Euc l, ‖z‖ ^ 2 ∂μ) +
          b * Real.sqrt (∫ z : Euc l, ‖z‖ ^ 2 ∂ν) :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_integral_le_sqrt_second_moment hμ2) ha0)
          (mul_le_mul_of_nonneg_left (norm_integral_le_sqrt_second_moment hν2) hb0)

lemma norm_mean_convex_zero_le {μ ν : Measure (Euc l)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hab : a + b = 1)
    (hμmean : (∫ z : Euc l, z ∂μ) = 0)
    (hμ2 : Integrable (fun z : Euc l => ‖z‖ ^ 2) μ)
    (hν2 : Integrable (fun z : Euc l => ‖z‖ ^ 2) ν) :
    ‖∫ z : Euc l, z ∂(ENNReal.ofReal a • μ + ENNReal.ofReal b • ν)‖ ≤
      b * Real.sqrt (∫ z : Euc l, ‖z‖ ^ 2 ∂ν) := by
  have hμ1 : Integrable (fun z : Euc l => z) μ :=
    integrable_of_norm2 (by simpa using hμ2) aestronglyMeasurable_id
  have hν1 : Integrable (fun z : Euc l => z) ν :=
    integrable_of_norm2 (by simpa using hν2) aestronglyMeasurable_id
  have h1 : Integrable (fun z : Euc l => z) (ENNReal.ofReal a • μ) :=
    hμ1.smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable (fun z : Euc l => z) (ENNReal.ofReal b • ν) :=
    hν1.smul_measure ENNReal.ofReal_ne_top
  have hsum_eq := integral_add_measure h1 h2
  rw [hsum_eq, integral_smul_measure, integral_smul_measure]
  rw [ENNReal.toReal_ofReal ha0, ENNReal.toReal_ofReal hb0]
  rw [hμmean]
  simp only [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg hb0]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_sqrt_second_moment hν2) hb0

end ConvexMoments

section WeightedUpdate

/-- One-coordinate convex update with an averaged oscillation bound depending on
the norm of the remaining coordinates. -/
lemma integral_pi_update_convex_weighted_le {l n : ℕ} (hn : 1 ≤ n)
    (j : Fin (n + 1)) (lam : Fin (n + 1) → Measure (Euc l))
    [∀ i, IsProbabilityMeasure (lam i)]
    (hint2 : ∀ i, Integrable (fun z : Euc l => ‖z‖ ^ 2) (lam i))
    {M2 : ℝ} (hM20 : 0 ≤ M2)
    (hM2 : ∀ i, (∫ z : Euc l, ‖z‖ ^ 2 ∂(lam i)) ≤ M2)
    (hmeanlam : ∀ i : Fin (n + 1),
      ‖∫ z : Euc l, z ∂(lam i)‖ ≤ (((n + 1 : ℕ) : ℝ))⁻¹ * Real.sqrt M2)
    {ν : Measure (Euc l)} [IsProbabilityMeasure ν]
    (hint2ν : Integrable (fun z : Euc l => ‖z‖ ^ 2) ν)
    (hM2ν : (∫ z : Euc l, ‖z‖ ^ 2 ∂ν) ≤ M2)
    {s K : ℝ} (hs0 : 0 ≤ s) (hK0 : 0 ≤ K)
    {f : Euc l → ℝ} (hf_cont : Continuous f) (hfbdd : ∀ x, |f x| ≤ 1)
    (hf_lip : ∀ u v : Euc l,
      |f u - f v| ≤ K * (‖u‖ + ‖v‖) * ‖u - v‖) :
    let b : ℝ := (((n + 1 : ℕ) : ℝ))⁻¹
    let q : Measure (Euc l) :=
      ENNReal.ofReal (1 - b) • lam j + ENNReal.ofReal b • ν
    |(∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x)
        ∂(Measure.pi (Function.update lam j q))) -
      (∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x)
        ∂(Measure.pi lam))| ≤
      16 * b * K * s ^ 2 * Real.sqrt (((n + 1 : ℕ) : ℝ)) * M2 := by
  classical
  let b : ℝ := (((n + 1 : ℕ) : ℝ))⁻¹
  let q : Measure (Euc l) :=
    ENNReal.ofReal (1 - (((n + 1 : ℕ) : ℝ))⁻¹) • lam j +
      ENNReal.ofReal (((n + 1 : ℕ) : ℝ))⁻¹ • ν
  change |(∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x)
        ∂(Measure.pi (Function.update lam j q))) -
      (∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x)
        ∂(Measure.pi lam))| ≤
      16 * b * K * s ^ 2 * Real.sqrt (((n + 1 : ℕ) : ℝ)) * M2
  let N : ℝ := ((n + 1 : ℕ) : ℝ)
  have hNpos : 0 < N := by dsimp [N]; positivity
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hab : (1 - b) + b = 1 := by ring
  have ha0 : 0 ≤ 1 - b := by
    have hNge1 : (1 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    dsimp [b]
    have : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hNge1
    linarith
  haveI hqprob : IsProbabilityMeasure q := isProbabilityMeasure_convex ha0 hb0 hab
  let lamq : Fin (n + 1) → Measure (Euc l) := Function.update lam j q
  haveI hlamqprob : ∀ i, IsProbabilityMeasure (lamq i) := by
    intro i
    by_cases hi : i = j
    · subst hi
      have hval : lamq i = q := by simp [lamq]
      rw [hval]; infer_instance
    · have hval : lamq i = lam i := by simp [lamq, Function.update, hi]
      rw [hval]; infer_instance
  let Xcoord : (Fin (n + 1) → Euc l) → Euc l := fun x => sumNorm_v3 n s x
  let g : (Fin (n + 1) → Euc l) → ℝ := fun x => f (sumNorm_v3 n s x)
  have hgmeas : Measurable g := by
    have hcont : Continuous (fun x : Fin (n + 1) → Euc l => sumNorm_v3 n s x) := by
      unfold sumNorm_v3
      fun_prop
    exact hf_cont.measurable.comp hcont.measurable
  have hgbdd : ∀ x, |g x| ≤ 1 := fun x => hfbdd _
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Euc l) j
  let ρr : Measure (Fin n → Euc l) :=
    Measure.pi (fun t : Fin n => lam (j.succAbove t))
  let G : Euc l × (Fin n → Euc l) → ℝ := fun p => g (e.symm p)
  have hGmeas : Measurable G := hgmeas.comp e.symm.measurable
  have hGbound : ∀ p, |G p| ≤ 1 := fun p => hgbdd _
  let H : Euc l → ℝ := fun z => ∫ r : Fin n → Euc l, G (z, r) ∂ρr
  have hHmeas : Measurable H := by
    have hswap : StronglyMeasurable (fun p : (Fin n → Euc l) × Euc l => G (p.2, p.1)) :=
      hGmeas.stronglyMeasurable.comp_measurable measurable_swap
    exact (hswap.integral_prod_left' (μ := ρr)).measurable
  have hHbound : ∀ z : Euc l, |H z| ≤ 1 := by
    intro z
    have hzmeas : AEStronglyMeasurable (fun r : Fin n → Euc l => G (z, r)) ρr :=
      (hGmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hzint : Integrable (fun r : Fin n → Euc l => |G (z, r)|) ρr := by
      refine Integrable.of_bound hzmeas.norm 1 ?_
      filter_upwards with r
      rw [Real.norm_eq_abs, abs_abs]
      exact hGbound (z, r)
    calc |H z| ≤ ∫ r : Fin n → Euc l, |G (z, r)| ∂ρr := abs_integral_le_integral_abs
      _ ≤ ∫ _r : Fin n → Euc l, (1 : ℝ) ∂ρr :=
          integral_mono hzint (integrable_const 1) (fun r => hGbound (z, r))
      _ = 1 := by rw [integral_const]; simp
  -- integral identities via coordinate splitting
  have hHexact : (∫ x, g x ∂(Measure.pi lam)) = ∫ z, H z ∂(lam j) := by
    have h := integral_pi_split j lam g hgmeas hgbdd
    refine h.trans ?_
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    dsimp only [H, G]
    have hsymm : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Euc l) j).symm (z, r) =
        Fin.insertNth j z r := by
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
      exact Fin.insertNthEquiv_apply (fun _ : Fin (n + 1) => Euc l) j (z, r)
    rw [hsymm]
  have hHexactq : (∫ x, g x ∂(Measure.pi lamq)) = ∫ z, H z ∂q := by
    have h := integral_pi_split j lamq g hgmeas hgbdd
    refine h.trans ?_
    have hrest : (fun t : Fin n => lamq (j.succAbove t)) =
        fun t : Fin n => lam (j.succAbove t) := by
      funext t
      have hne : j.succAbove t ≠ j := Fin.succAbove_ne j t
      simp [lamq, Function.update, hne]
    have hρr : (Measure.pi (fun t : Fin n => lamq (j.succAbove t))) = ρr := by
      rw [hrest]
    have hqj : lamq j = q := by simp [lamq]
    rw [hρr, hqj]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    dsimp only [H, G]
    have hsymm : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Euc l) j).symm (z, r) =
        Fin.insertNth j z r := by
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
      exact Fin.insertNthEquiv_apply (fun _ : Fin (n + 1) => Euc l) j (z, r)
    rw [hsymm]
  have hH_lam_j : Integrable H (lam j) :=
    Integrable.of_bound hHmeas.aestronglyMeasurable 1
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hHbound z)
  have hH_ν : Integrable H ν :=
    Integrable.of_bound hHmeas.aestronglyMeasurable 1
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hHbound z)
  have hH_smul1 : Integrable H (ENNReal.ofReal (1 - b) • lam j) :=
    hH_lam_j.smul_measure ENNReal.ofReal_ne_top
  have hH_smul2 : Integrable H (ENNReal.ofReal b • ν) :=
    hH_ν.smul_measure ENNReal.ofReal_ne_top
  have hq_int : (∫ z, H z ∂q) =
      (1 - b) * (∫ z, H z ∂(lam j)) + b * (∫ z, H z ∂ν) := by
    dsimp [q]
    rw [integral_add_measure hH_smul1 hH_smul2, integral_smul_measure,
      integral_smul_measure]
    rw [ENNReal.toReal_ofReal ha0, ENNReal.toReal_ofReal hb0]
    simp [smul_eq_mul]
  have hdiff_eq : (∫ z, H z ∂q) - (∫ z, H z ∂(lam j)) =
      b * ((∫ z, H z ∂ν) - (∫ z, H z ∂(lam j))) := by
    rw [hq_int]
    have ha : 1 - b = 1 - b := rfl
    ring
  -- bound the difference of the two H-integrals by the product integral
  have hHdiff_abs : |(∫ z, H z ∂ν) - (∫ z, H z ∂(lam j))| ≤
      ∫ p : Euc l × Euc l, |H p.1 - H p.2| ∂(ν.prod (lam j)) := by
    let F : Euc l × Euc l → ℝ := fun p => H p.1 - H p.2
    have hFmeas : Measurable F := (hHmeas.comp measurable_fst).sub (hHmeas.comp measurable_snd)
    have hFint : Integrable F (ν.prod (lam j)) := by
      refine Integrable.of_bound hFmeas.aestronglyMeasurable 2 ?_
      filter_upwards with p
      rw [Real.norm_eq_abs]
      have h1 := hHbound p.1
      have h2 := hHbound p.2
      calc |H p.1 - H p.2| ≤ |H p.1| + |H p.2| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add h1 h2
        _ = 2 := by norm_num
    have hprod : (∫ p, F p ∂(ν.prod (lam j))) =
        (∫ z, H z ∂ν) - (∫ z, H z ∂(lam j)) := by
      rw [integral_prod F hFint]
      have hinner : ∀ z : Euc l, (∫ y, F (z, y) ∂(lam j)) = H z - ∫ y, H y ∂(lam j) := by
        intro z
        have hsub := integral_sub (integrable_const (μ := lam j) (H z)) hH_lam_j
        have hfun : (fun y => F (z, y)) = fun y => H z - H y := rfl
        rw [hfun, hsub, integral_const]
        simp
      simp_rw [hinner]
      rw [integral_sub hH_ν (integrable_const (μ := ν) (∫ y, H y ∂(lam j)))]
      rw [integral_const]
      simp
    rw [← hprod]
    exact abs_integral_le_integral_abs
  -- oscillation bound for H
  have hmean_rest : ‖∑ t : Fin n, (∫ z : Euc l, z ∂(lam (j.succAbove t)))‖ ≤ Real.sqrt M2 := by
    calc ‖∑ t : Fin n, (∫ z : Euc l, z ∂(lam (j.succAbove t)))‖
        ≤ ∑ t : Fin n, ‖∫ z : Euc l, z ∂(lam (j.succAbove t))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _t : Fin n, (b * Real.sqrt M2) := by
          refine Finset.sum_le_sum fun t _ => ?_
          exact hmeanlam (j.succAbove t)
      _ = (n : ℝ) * (b * Real.sqrt M2) := by simp
      _ ≤ Real.sqrt M2 := by
          have hsqrt : 0 ≤ Real.sqrt M2 := Real.sqrt_nonneg _
          have hnle : (n : ℝ) ≤ N := by
            dsimp [N]
            exact_mod_cast Nat.le_succ n
          have hNinv : N * b = 1 := by
            dsimp [b, N]
            field_simp [hNpos.ne']
          have hnb : (n : ℝ) * b ≤ 1 := by
            have := mul_le_mul_of_nonneg_right hnle hb0
            rwa [hNinv] at this
          calc (n : ℝ) * (b * Real.sqrt M2) = ((n : ℝ) * b) * Real.sqrt M2 := by ring
            _ ≤ 1 * Real.sqrt M2 := mul_le_mul_of_nonneg_right hnb hsqrt
            _ = Real.sqrt M2 := one_mul _
  have hrest_bound : (∫ r : Fin n → Euc l, ‖∑ t : Fin n, r t‖ ∂ρr) ≤
      3 * Real.sqrt (n : ℝ) * Real.sqrt M2 := by
    dsimp [ρr]
    refine integral_norm_sum_pi_le hn (fun t : Fin n => lam (j.succAbove t))
      (fun t => hint2 (j.succAbove t)) hM20 (fun t => hM2 (j.succAbove t)) hmean_rest
  have hosc : ∀ z z' : Euc l, |H z - H z'| ≤
      K * s ^ 2 * (‖z‖ + ‖z'‖ + 6 * Real.sqrt (n : ℝ) * Real.sqrt M2) * ‖z - z'‖ := by
    intro z z'
    have hz_int : Integrable (fun r : Fin n → Euc l => G (z, r)) ρr := by
      refine Integrable.of_bound
        (hGmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1 ?_
      filter_upwards with r
      rw [Real.norm_eq_abs]
      exact hGbound (z, r)
    have hz'_int : Integrable (fun r : Fin n → Euc l => G (z', r)) ρr := by
      refine Integrable.of_bound
        (hGmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1 ?_
      filter_upwards with r
      rw [Real.norm_eq_abs]
      exact hGbound (z', r)
    have hsub : H z - H z' = ∫ r : Fin n → Euc l, (G (z, r) - G (z', r)) ∂ρr := by
      dsimp [H]
      rw [integral_sub hz_int hz'_int]
    have hpoint : ∀ r : Fin n → Euc l, |G (z, r) - G (z', r)| ≤
        K * s ^ 2 * (‖z‖ + ‖z'‖ + 2 * ‖∑ t : Fin n, r t‖) * ‖z - z'‖ := by
      intro r
      have hU : sumNorm_v3 n s (e.symm (z, r)) = s • z + s • ∑ t : Fin n, r t :=
        sumNorm_piFinSuccAbove_symm_v3 n s j (z, r)
      have hV : sumNorm_v3 n s (e.symm (z', r)) = s • z' + s • ∑ t : Fin n, r t :=
        sumNorm_piFinSuccAbove_symm_v3 n s j (z', r)
      have hGdiff : G (z, r) - G (z', r) =
          f (sumNorm_v3 n s (e.symm (z, r))) - f (sumNorm_v3 n s (e.symm (z', r))) := rfl
      rw [hGdiff, hU, hV]
      have hlip := hf_lip (s • z + s • ∑ t : Fin n, r t) (s • z' + s • ∑ t : Fin n, r t)
      have hUd : ‖(s • z + s • ∑ t : Fin n, r t) -
            (s • z' + s • ∑ t : Fin n, r t)‖ = s * ‖z - z'‖ := by
        have hvec : (s • z + s • ∑ t : Fin n, r t) -
            (s • z' + s • ∑ t : Fin n, r t) = s • (z - z') := by
          rw [smul_sub]; abel
        rw [hvec, norm_smul, Real.norm_of_nonneg hs0]
      have hsum : ‖s • z + s • ∑ t : Fin n, r t‖ +
            ‖s • z' + s • ∑ t : Fin n, r t‖ ≤
          s * (‖z‖ + ‖z'‖ + 2 * ‖∑ t : Fin n, r t‖) := by
        have h1 := norm_add_le (s • z) (s • ∑ t : Fin n, r t)
        have h2 := norm_add_le (s • z') (s • ∑ t : Fin n, r t)
        have h1' : ‖s • z + s • ∑ t : Fin n, r t‖ ≤
            s * ‖z‖ + s * ‖∑ t : Fin n, r t‖ := by
          simpa [norm_smul, Real.norm_of_nonneg hs0] using h1
        have h2' : ‖s • z' + s • ∑ t : Fin n, r t‖ ≤
            s * ‖z'‖ + s * ‖∑ t : Fin n, r t‖ := by
          simpa [norm_smul, Real.norm_of_nonneg hs0] using h2
        calc ‖s • z + s • ∑ t : Fin n, r t‖ +
              ‖s • z' + s • ∑ t : Fin n, r t‖
            ≤ (s * ‖z‖ + s * ‖∑ t : Fin n, r t‖) +
                (s * ‖z'‖ + s * ‖∑ t : Fin n, r t‖) := add_le_add h1' h2'
          _ = s * (‖z‖ + ‖z'‖ + 2 * ‖∑ t : Fin n, r t‖) := by ring
      calc |f (s • z + s • ∑ t : Fin n, r t) - f (s • z' + s • ∑ t : Fin n, r t)|
          ≤ K * (‖s • z + s • ∑ t : Fin n, r t‖ +
              ‖s • z' + s • ∑ t : Fin n, r t‖) *
              ‖(s • z + s • ∑ t : Fin n, r t) - (s • z' + s • ∑ t : Fin n, r t)‖ := hlip
        _ = K * (‖s • z + s • ∑ t : Fin n, r t‖ +
              ‖s • z' + s • ∑ t : Fin n, r t‖) * (s * ‖z - z'‖) := by rw [hUd]
        _ ≤ K * (s * (‖z‖ + ‖z'‖ + 2 * ‖∑ t : Fin n, r t‖)) * (s * ‖z - z'‖) := by
            gcongr
        _ = K * s ^ 2 * (‖z‖ + ‖z'‖ + 2 * ‖∑ t : Fin n, r t‖) * ‖z - z'‖ := by ring
    have hint_abs : Integrable (fun r : Fin n → Euc l => |G (z, r) - G (z', r)|) ρr :=
      (hz_int.sub hz'_int).abs
    have hmajor : Integrable (fun r : Fin n → Euc l =>
        K * s ^ 2 * (‖z‖ + ‖z'‖ + 2 * ‖∑ t : Fin n, r t‖) * ‖z - z'‖) ρr := by
      have hsum_int : Integrable (fun r : Fin n → Euc l => ‖∑ t : Fin n, r t‖) ρr :=
        integrable_norm_of_sq
          (Finset.measurable_sum Finset.univ (fun t _ => measurable_pi_apply t)).aestronglyMeasurable
          (integrable_norm2_sum (X := fun (t : Fin n) (r : Fin n → Euc l) => r t)
            (P := ρr) (fun t => measurable_pi_apply t)
            (fun t => by
              have h := integrable_comp_eval (μ := fun t : Fin n => lam (j.succAbove t))
                (i := t) (f := fun z : Euc l => ‖z‖ ^ 2) (hint2 (j.succAbove t))
              simpa [ρr] using h) Finset.univ)
      have hconst : Integrable (fun _ : Fin n → Euc l =>
          K * s ^ 2 * (‖z‖ + ‖z'‖) * ‖z - z'‖) ρr := integrable_const _
      have hterm : Integrable (fun r : Fin n → Euc l =>
          (K * s ^ 2 * (2 * ‖∑ t : Fin n, r t‖)) * ‖z - z'‖) ρr := by
        have h := hsum_int.const_mul (K * s ^ 2 * 2 * ‖z - z'‖)
        refine h.congr (Eventually.of_forall fun r => ?_)
        ring
      refine (hconst.add hterm).congr (Eventually.of_forall fun r => ?_)
      simp only [Pi.add_apply]
      ring
    calc |H z - H z'|
        = |∫ r : Fin n → Euc l, (G (z, r) - G (z', r)) ∂ρr| := by rw [hsub]
      _ ≤ ∫ r : Fin n → Euc l, |G (z, r) - G (z', r)| ∂ρr := abs_integral_le_integral_abs
      _ ≤ ∫ r : Fin n → Euc l,
            K * s ^ 2 * (‖z‖ + ‖z'‖ + 2 * ‖∑ t : Fin n, r t‖) * ‖z - z'‖ ∂ρr :=
          integral_mono hint_abs hmajor hpoint
      _ = K * s ^ 2 * (‖z‖ + ‖z'‖ + 2 * (∫ r : Fin n → Euc l, ‖∑ t : Fin n, r t‖ ∂ρr)) *
            ‖z - z'‖ := by
          have hsplit : (fun r : Fin n → Euc l =>
              K * s ^ 2 * (‖z‖ + ‖z'‖ + 2 * ‖∑ t : Fin n, r t‖) * ‖z - z'‖) =
              fun r => K * s ^ 2 * (‖z‖ + ‖z'‖) * ‖z - z'‖ +
                (K * s ^ 2 * (2 * ‖∑ t : Fin n, r t‖)) * ‖z - z'‖ := by
            funext r; ring
          have hconst_int : Integrable (fun _ : Fin n → Euc l =>
              K * s ^ 2 * (‖z‖ + ‖z'‖) * ‖z - z'‖) ρr := integrable_const _
          have hterm_int : Integrable (fun r : Fin n → Euc l =>
              (K * s ^ 2 * (2 * ‖∑ t : Fin n, r t‖)) * ‖z - z'‖) ρr := by
            have hsum_int : Integrable (fun r : Fin n → Euc l => ‖∑ t : Fin n, r t‖) ρr :=
              integrable_norm_of_sq
                (Finset.measurable_sum Finset.univ
                  (fun t _ => measurable_pi_apply t)).aestronglyMeasurable
                (integrable_norm2_sum (X := fun (t : Fin n) (r : Fin n → Euc l) => r t)
                  (P := ρr) (fun t => measurable_pi_apply t)
                  (fun t => by
                    have h := integrable_comp_eval
                      (μ := fun t : Fin n => lam (j.succAbove t))
                      (i := t) (f := fun z : Euc l => ‖z‖ ^ 2) (hint2 (j.succAbove t))
                    simpa [ρr] using h) Finset.univ)
            have h := hsum_int.const_mul (K * s ^ 2 * 2 * ‖z - z'‖)
            refine h.congr (Eventually.of_forall fun r => ?_)
            ring
          rw [hsplit, integral_add hconst_int hterm_int, integral_const]
          have hterm_eq_fun : (fun r : Fin n → Euc l =>
              K * s ^ 2 * (2 * ‖∑ t : Fin n, r t‖) * ‖z - z'‖) =
              fun r => (K * s ^ 2 * 2 * ‖z - z'‖) * ‖∑ t : Fin n, r t‖ := by
            funext r; ring
          rw [hterm_eq_fun, integral_const_mul]
          have hρr_real : ρr.real Set.univ = 1 := by
            rw [Measure.real, measure_univ, ENNReal.toReal_one]
          rw [hρr_real, one_smul]
          ring
      _ ≤ K * s ^ 2 * (‖z‖ + ‖z'‖ + 6 * Real.sqrt (n : ℝ) * Real.sqrt M2) * ‖z - z'‖ := by
          have hbracket : ‖z‖ + ‖z'‖ + 2 * (∫ r : Fin n → Euc l, ‖∑ t : Fin n, r t‖ ∂ρr) ≤
              ‖z‖ + ‖z'‖ + 6 * Real.sqrt (n : ℝ) * Real.sqrt M2 := by
            have heq : 2 * (3 * Real.sqrt (n : ℝ) * Real.sqrt M2) =
                6 * Real.sqrt (n : ℝ) * Real.sqrt M2 := by ring
            linarith [hrest_bound, heq]
          have hK : 0 ≤ K * s ^ 2 := mul_nonneg hK0 (sq_nonneg s)
          have hnn : 0 ≤ ‖z - z'‖ := norm_nonneg _
          calc K * s ^ 2 * (‖z‖ + ‖z'‖ + 2 * (∫ r : Fin n → Euc l, ‖∑ t : Fin n, r t‖ ∂ρr)) *
                ‖z - z'‖
              ≤ K * s ^ 2 * (‖z‖ + ‖z'‖ + 6 * Real.sqrt (n : ℝ) * Real.sqrt M2) * ‖z - z'‖ := by
                gcongr
          _ = _ := rfl
  -- integrate the H oscillation over ν × lam j
  let Bound : Euc l × Euc l → ℝ := fun p =>
      K * s ^ 2 * (‖p.1‖ + ‖p.2‖ + 6 * Real.sqrt (n : ℝ) * Real.sqrt M2) * ‖p.1 - p.2‖
  have hBound_meas : Measurable Bound := by
    unfold Bound
    fun_prop
  let C0 : ℝ := 6 * Real.sqrt (n : ℝ) * Real.sqrt M2
  have hC0 : 0 ≤ C0 := by dsimp [C0]; positivity
  have hK_s2 : 0 ≤ K * s ^ 2 := mul_nonneg hK0 (sq_nonneg s)
  have hBound_int : Integrable Bound (ν.prod (lam j)) := by
    have hfst2 : Integrable (fun p : Euc l × Euc l => ‖p.1‖ ^ 2) (ν.prod (lam j)) :=
      hint2ν.comp_fst (lam j)
    have hsnd2 : Integrable (fun p : Euc l × Euc l => ‖p.2‖ ^ 2) (ν.prod (lam j)) :=
      (hint2 j).comp_snd ν
    let major : Euc l × Euc l → ℝ := fun p =>
      K * s ^ 2 * (3 * ‖p.1‖ ^ 2 + 3 * ‖p.2‖ ^ 2 + C0 ^ 2)
    have hmajor_int : Integrable major (ν.prod (lam j)) := by
      have h1 := hfst2.const_mul (3 * (K * s ^ 2))
      have h2 := hsnd2.const_mul (3 * (K * s ^ 2))
      have h3 : Integrable (fun _ : Euc l × Euc l => K * s ^ 2 * C0 ^ 2)
          (ν.prod (lam j)) := integrable_const _
      have hsum := (h1.add h2).add h3
      refine hsum.congr ?_
      filter_upwards with p
      dsimp [major]
      ring
    refine Integrable.mono' hmajor_int hBound_meas.aestronglyMeasurable ?_
    filter_upwards with p
    dsimp [Bound, major]
    have hnonneg : 0 ≤ K * s ^ 2 * (‖p.1‖ + ‖p.2‖ + 6 * Real.sqrt (n : ℝ) * Real.sqrt M2) *
        ‖p.1 - p.2‖ := by positivity
    rw [abs_of_nonneg hnonneg]
    have hC0eq : 6 * Real.sqrt (n : ℝ) * Real.sqrt M2 = C0 := rfl
    rw [hC0eq]
    set a := ‖p.1‖
    set b' := ‖p.2‖
    have ha : 0 ≤ a := norm_nonneg _
    have hb' : 0 ≤ b' := norm_nonneg _
    have hsub : ‖p.1 - p.2‖ ≤ a + b' := norm_sub_le _ _
    have hD : 0 ≤ a + b' + C0 := by positivity
    have h1 : (a + b' + C0) * ‖p.1 - p.2‖ ≤ (a + b' + C0) * (a + b') := by
      exact mul_le_mul_of_nonneg_left hsub hD
    have h2 : (a + b' + C0) * (a + b') ≤
        3 * a ^ 2 + 3 * b' ^ 2 + C0 ^ 2 := by
      nlinarith [sq_nonneg (a - b'), sq_nonneg (a - C0), sq_nonneg (b' - C0),
        sq_nonneg (a + b' - C0)]
    have h3 : K * s ^ 2 * ((a + b' + C0) * ‖p.1 - p.2‖) ≤
        K * s ^ 2 * (3 * a ^ 2 + 3 * b' ^ 2 + C0 ^ 2) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) hK_s2
    simpa [mul_assoc] using h3
  -- bound the integral of the oscillation majorant
  have hHdiff_int : Integrable (fun p : Euc l × Euc l => |H p.1 - H p.2|) (ν.prod (lam j)) := by
    refine Integrable.of_bound
      ((hHmeas.comp measurable_fst).sub (hHmeas.comp measurable_snd)).norm.aestronglyMeasurable 2 ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_abs]
    have h1 := hHbound p.1
    have h2 := hHbound p.2
    calc |H p.1 - H p.2| ≤ |H p.1| + |H p.2| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add h1 h2
      _ = 2 := by norm_num
  have h_bound_step1 : (∫ p : Euc l × Euc l, |H p.1 - H p.2| ∂(ν.prod (lam j))) ≤
      ∫ p : Euc l × Euc l, Bound p ∂(ν.prod (lam j)) :=
    integral_mono hHdiff_int hBound_int (fun p => hosc p.1 p.2)
  -- estimate the two pieces of the majorant integral
  have hν2le : (∫ z : Euc l, ‖z‖ ^ 2 ∂ν) ≤ M2 := hM2ν
  have hlam2le : (∫ z : Euc l, ‖z‖ ^ 2 ∂(lam j)) ≤ M2 := hM2 j
  have hν_norm_le : (∫ z : Euc l, ‖z‖ ∂ν) ≤ Real.sqrt M2 :=
    (integral_norm_le_sqrt_integral_norm_sq (μ := ν)
      (g := fun z : Euc l => z) aestronglyMeasurable_id hint2ν).trans
      (Real.sqrt_le_sqrt hν2le)
  have hlam_norm_le : (∫ z : Euc l, ‖z‖ ∂(lam j)) ≤ Real.sqrt M2 :=
    (integral_norm_le_sqrt_integral_norm_sq (μ := lam j)
      (g := fun z : Euc l => z) aestronglyMeasurable_id (hint2 j)).trans
      (Real.sqrt_le_sqrt hlam2le)
  have hprod1 : (∫ p : Euc l × Euc l,
      (‖p.1‖ + ‖p.2‖) * ‖p.1 - p.2‖ ∂(ν.prod (lam j))) ≤ 4 * M2 := by
    have hmeas1 : AEStronglyMeasurable
        (fun p : Euc l × Euc l => (‖p.1‖ + ‖p.2‖) * ‖p.1 - p.2‖) (ν.prod (lam j)) := by
      have hcont : Continuous (fun p : Euc l × Euc l =>
          (‖p.1‖ + ‖p.2‖) * ‖p.1 - p.2‖) := by fun_prop
      exact hcont.aestronglyMeasurable
    have hmajor : Integrable (fun p : Euc l × Euc l =>
        2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2) (ν.prod (lam j)) := by
      have h1 := (hint2ν.comp_fst (lam j)).const_mul 2
      have h2 := ((hint2 j).comp_snd ν).const_mul 2
      exact h1.add h2
    have hle : ∀ p : Euc l × Euc l,
        (‖p.1‖ + ‖p.2‖) * ‖p.1 - p.2‖ ≤ 2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2 := by
      intro p
      have hsub := norm_sub_le p.1 p.2
      have hD : ‖p.1‖ + ‖p.2‖ ≥ 0 := by positivity
      calc (‖p.1‖ + ‖p.2‖) * ‖p.1 - p.2‖
          ≤ (‖p.1‖ + ‖p.2‖) * (‖p.1‖ + ‖p.2‖) :=
            mul_le_mul_of_nonneg_left hsub hD
        _ ≤ 2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2 := by
            nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖), norm_nonneg p.1, norm_nonneg p.2]
    have hle' : ∀ p : Euc l × Euc l,
        ‖(‖p.1‖ + ‖p.2‖) * ‖p.1 - p.2‖‖ ≤ 2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2 := by
      intro p
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hle p
    have hint_le : Integrable (fun p : Euc l × Euc l =>
        (‖p.1‖ + ‖p.2‖) * ‖p.1 - p.2‖) (ν.prod (lam j)) :=
      Integrable.mono' hmajor hmeas1 (Eventually.of_forall hle')
    calc ∫ p, (‖p.1‖ + ‖p.2‖) * ‖p.1 - p.2‖ ∂(ν.prod (lam j))
        ≤ ∫ p, (2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2) ∂(ν.prod (lam j)) :=
          integral_mono hint_le hmajor hle
      _ = 2 * (∫ z, ‖z‖ ^ 2 ∂ν) + 2 * (∫ z, ‖z‖ ^ 2 ∂(lam j)) := by
          rw [integral_add ((hint2ν.comp_fst (lam j)).const_mul 2)
            (((hint2 j).comp_snd ν).const_mul 2)]
          have hfst : (∫ p : Euc l × Euc l, 2 * ‖p.1‖ ^ 2 ∂(ν.prod (lam j))) =
              2 * (∫ z : Euc l, ‖z‖ ^ 2 ∂ν) := by
            rw [integral_const_mul]
            congr 1
            have h := integral_fun_fst (μ := ν) (ν := lam j) (f := fun z : Euc l => ‖z‖ ^ 2)
            simpa using h
          have hsnd : (∫ p : Euc l × Euc l, 2 * ‖p.2‖ ^ 2 ∂(ν.prod (lam j))) =
              2 * (∫ z : Euc l, ‖z‖ ^ 2 ∂(lam j)) := by
            rw [integral_const_mul]
            congr 1
            have h := integral_fun_snd (μ := ν) (ν := lam j) (f := fun z : Euc l => ‖z‖ ^ 2)
            simpa using h
          rw [hfst, hsnd]
      _ ≤ 4 * M2 := by nlinarith [hν2le, hlam2le]
  have hprod2 : (∫ p : Euc l × Euc l, C0 * ‖p.1 - p.2‖ ∂(ν.prod (lam j))) ≤
      12 * Real.sqrt (n : ℝ) * M2 := by
    have hν_norm_int : Integrable (fun z : Euc l => ‖z‖) ν :=
      integrable_norm_of_sq aestronglyMeasurable_id hint2ν
    have hlam_norm_int : Integrable (fun z : Euc l => ‖z‖) (lam j) :=
      integrable_norm_of_sq aestronglyMeasurable_id (hint2 j)
    let major2 : Euc l × Euc l → ℝ := fun p => C0 * (‖p.1‖ + ‖p.2‖)
    have hmajor2_int : Integrable major2 (ν.prod (lam j)) := by
      have h1 := (hν_norm_int.comp_fst (lam j)).const_mul C0
      have h2 := (hlam_norm_int.comp_snd ν).const_mul C0
      refine (h1.add h2).congr ?_
      filter_upwards with p
      dsimp [major2]
      ring
    have hle2 : ∀ p : Euc l × Euc l, C0 * ‖p.1 - p.2‖ ≤ major2 p := by
      intro p
      have hsub := norm_sub_le p.1 p.2
      exact mul_le_mul_of_nonneg_left hsub hC0
    have hle2' : ∀ p : Euc l × Euc l, ‖C0 * ‖p.1 - p.2‖‖ ≤ major2 p := by
      intro p
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hle2 p
    have hint2le : Integrable (fun p : Euc l × Euc l => C0 * ‖p.1 - p.2‖)
        (ν.prod (lam j)) := by
      have hcont : Continuous (fun p : Euc l × Euc l => C0 * ‖p.1 - p.2‖) := by fun_prop
      exact Integrable.mono' hmajor2_int hcont.aestronglyMeasurable (Eventually.of_forall hle2')
    calc ∫ p, C0 * ‖p.1 - p.2‖ ∂(ν.prod (lam j))
        ≤ ∫ p, major2 p ∂(ν.prod (lam j)) := integral_mono hint2le hmajor2_int hle2
      _ = C0 * (∫ z, ‖z‖ ∂ν) + C0 * (∫ z, ‖z‖ ∂(lam j)) := by
          have hfun2 : major2 = fun p : Euc l × Euc l =>
              C0 * ‖p.1‖ + C0 * ‖p.2‖ := by
            funext p; dsimp [major2]; ring
          rw [hfun2]
          have h1 := (hν_norm_int.comp_fst (lam j)).const_mul C0
          have h2 := ((hlam_norm_int.comp_snd ν).const_mul C0)
          rw [integral_add h1 h2]
          have hfst : (∫ p : Euc l × Euc l, C0 * ‖p.1‖ ∂(ν.prod (lam j))) =
              ∫ z : Euc l, C0 * ‖z‖ ∂ν := by
            have h := integral_fun_fst (μ := ν) (ν := lam j) (f := fun z : Euc l => C0 * ‖z‖)
            simpa using h
          have hsnd : (∫ p : Euc l × Euc l, C0 * ‖p.2‖ ∂(ν.prod (lam j))) =
              ∫ z : Euc l, C0 * ‖z‖ ∂(lam j) := by
            have h := integral_fun_snd (μ := ν) (ν := lam j) (f := fun z : Euc l => C0 * ‖z‖)
            simpa using h
          rw [hfst, hsnd, integral_const_mul, integral_const_mul]
      _ ≤ C0 * Real.sqrt M2 + C0 * Real.sqrt M2 :=
          add_le_add (mul_le_mul_of_nonneg_left hν_norm_le hC0)
            (mul_le_mul_of_nonneg_left hlam_norm_le hC0)
      _ = 12 * Real.sqrt (n : ℝ) * M2 := by
          dsimp [C0]
          have hsq : Real.sqrt M2 * Real.sqrt M2 = M2 := Real.mul_self_sqrt hM20
          rw [show 6 * Real.sqrt (n : ℝ) * Real.sqrt M2 * Real.sqrt M2 +
              6 * Real.sqrt (n : ℝ) * Real.sqrt M2 * Real.sqrt M2 =
              12 * Real.sqrt (n : ℝ) * (Real.sqrt M2 * Real.sqrt M2) by ring, hsq]
  -- combine the two integral pieces
  let piece1 : Euc l × Euc l → ℝ := fun p => (‖p.1‖ + ‖p.2‖) * ‖p.1 - p.2‖
  let piece2 : Euc l × Euc l → ℝ := fun p => C0 * ‖p.1 - p.2‖
  have hpiece1_int : Integrable piece1 (ν.prod (lam j)) := by
    have hmeas1 : AEStronglyMeasurable piece1 (ν.prod (lam j)) := by
      have hcont : Continuous piece1 := by
        dsimp [piece1]; fun_prop
      exact hcont.aestronglyMeasurable
    have hmajor : Integrable (fun p : Euc l × Euc l =>
        2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2) (ν.prod (lam j)) := by
      have h1 := (hint2ν.comp_fst (lam j)).const_mul 2
      have h2 := ((hint2 j).comp_snd ν).const_mul 2
      exact h1.add h2
    refine Integrable.mono' hmajor hmeas1 ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [piece1]; positivity)]
    have hsub := norm_sub_le p.1 p.2
    have hD : 0 ≤ ‖p.1‖ + ‖p.2‖ := by positivity
    calc (‖p.1‖ + ‖p.2‖) * ‖p.1 - p.2‖
        ≤ (‖p.1‖ + ‖p.2‖) * (‖p.1‖ + ‖p.2‖) :=
          mul_le_mul_of_nonneg_left hsub hD
      _ ≤ 2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2 := by
          nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖), norm_nonneg p.1, norm_nonneg p.2]
  have hpiece2_int : Integrable piece2 (ν.prod (lam j)) := by
    have hν_norm_int : Integrable (fun z : Euc l => ‖z‖) ν :=
      integrable_norm_of_sq aestronglyMeasurable_id hint2ν
    have hlam_norm_int : Integrable (fun z : Euc l => ‖z‖) (lam j) :=
      integrable_norm_of_sq aestronglyMeasurable_id (hint2 j)
    have hmajor2 : Integrable (fun p : Euc l × Euc l => C0 * (‖p.1‖ + ‖p.2‖))
        (ν.prod (lam j)) := by
      have h1 := (hν_norm_int.comp_fst (lam j)).const_mul C0
      have h2 := ((hlam_norm_int.comp_snd ν).const_mul C0)
      refine (h1.add h2).congr (Eventually.of_forall fun p => ?_)
      dsimp
      ring
    have hmeas2 : AEStronglyMeasurable piece2 (ν.prod (lam j)) := by
      have hcont : Continuous piece2 := by
        dsimp [piece2]; fun_prop
      exact hcont.aestronglyMeasurable
    refine Integrable.mono' hmajor2 hmeas2 ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [piece2]; positivity)]
    have hsub := norm_sub_le p.1 p.2
    dsimp [piece2]
    have := mul_le_mul_of_nonneg_left hsub hC0
    nlinarith
  have hBound_integral : (∫ p : Euc l × Euc l, Bound p ∂(ν.prod (lam j))) ≤
      16 * K * s ^ 2 * Real.sqrt (n : ℝ) * M2 := by
    have hfun : Bound = fun p => K * s ^ 2 * (piece1 p + piece2 p) := by
      funext p
      dsimp [Bound, piece1, piece2, C0]
      ring
    rw [hfun, integral_const_mul, integral_add hpiece1_int hpiece2_int]
    have hsum_le : (∫ p, piece1 p ∂(ν.prod (lam j))) +
        (∫ p, piece2 p ∂(ν.prod (lam j))) ≤
        4 * M2 + 12 * Real.sqrt (n : ℝ) * M2 :=
      add_le_add hprod1 hprod2
    have h16 : 4 * M2 + 12 * Real.sqrt (n : ℝ) * M2 ≤
        16 * Real.sqrt (n : ℝ) * M2 := by
      have hn1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
      nlinarith
    calc K * s ^ 2 * ((∫ p, piece1 p ∂(ν.prod (lam j))) +
          (∫ p, piece2 p ∂(ν.prod (lam j))))
        ≤ K * s ^ 2 * (4 * M2 + 12 * Real.sqrt (n : ℝ) * M2) :=
          mul_le_mul_of_nonneg_left hsum_le hK_s2
      _ ≤ K * s ^ 2 * (16 * Real.sqrt (n : ℝ) * M2) :=
          mul_le_mul_of_nonneg_left h16 hK_s2
      _ = 16 * K * s ^ 2 * Real.sqrt (n : ℝ) * M2 := by ring
  -- put everything together
  have hH_sub_le : |(∫ z, H z ∂ν) - (∫ z, H z ∂(lam j))| ≤
      16 * K * s ^ 2 * Real.sqrt (n : ℝ) * M2 := by
    calc |(∫ z, H z ∂ν) - (∫ z, H z ∂(lam j))|
        ≤ ∫ p, |H p.1 - H p.2| ∂(ν.prod (lam j)) := hHdiff_abs
      _ ≤ ∫ p, Bound p ∂(ν.prod (lam j)) := h_bound_step1
      _ ≤ 16 * K * s ^ 2 * Real.sqrt (n : ℝ) * M2 := hBound_integral
  have hmain : |(∫ x, g x ∂(Measure.pi lamq)) -
      (∫ x, g x ∂(Measure.pi lam))| ≤
      16 * b * K * s ^ 2 * Real.sqrt N * M2 := by
    rw [hHexactq, hHexact]
    have h1 : |(∫ z, H z ∂q) - (∫ z, H z ∂(lam j))| =
        b * |(∫ z, H z ∂ν) - (∫ z, H z ∂(lam j))| := by
      rw [hdiff_eq, abs_mul, abs_of_nonneg hb0]
    rw [h1]
    have h2 : b * |(∫ z, H z ∂ν) - (∫ z, H z ∂(lam j))| ≤
        b * (16 * K * s ^ 2 * Real.sqrt (n : ℝ) * M2) :=
      mul_le_mul_of_nonneg_left hH_sub_le hb0
    refine h2.trans ?_
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt N := by
      apply Real.sqrt_le_sqrt
      dsimp [N]
      exact_mod_cast Nat.le_succ n
    have hcoef : 0 ≤ 16 * b * K * s ^ 2 * M2 := by positivity
    calc b * (16 * K * s ^ 2 * Real.sqrt (n : ℝ) * M2)
        = (16 * b * K * s ^ 2 * M2) * Real.sqrt (n : ℝ) := by ring
      _ ≤ (16 * b * K * s ^ 2 * M2) * Real.sqrt N :=
          mul_le_mul_of_nonneg_left hsqrt_le hcoef
      _ = 16 * b * K * s ^ 2 * Real.sqrt N * M2 := by ring
  have hNcast : N = (n : ℝ) + 1 := by
    dsimp [N]
    push_cast
    ring
  rw [hNcast] at hmain
  simpa [g, lamq] using hmain

end WeightedUpdate

section ProductConvex

/-- Product-measure replacement for the mixture one-particle law: telescoping
the weighted one-coordinate estimate over all coordinates. -/
lemma integral_pi_convex_weighted_le {l n : ℕ} (hn : 1 ≤ n)
    {μ ν : Measure (Euc l)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμmean : (∫ z : Euc l, z ∂μ) = 0)
    (hμ2 : Integrable (fun z : Euc l => ‖z‖ ^ 2) μ)
    (hν2 : Integrable (fun z : Euc l => ‖z‖ ^ 2) ν)
    {M2 : ℝ} (hM20 : 0 ≤ M2)
    (hμ2le : (∫ z : Euc l, ‖z‖ ^ 2 ∂μ) ≤ M2)
    (hν2le : (∫ z : Euc l, ‖z‖ ^ 2 ∂ν) ≤ M2)
    {f : Euc l → ℝ} (hf_cont : Continuous f) (hfbdd : ∀ x, |f x| ≤ 1)
    {K : ℝ} (hK0 : 0 ≤ K)
    (hf_lip : ∀ u v : Euc l,
      |f u - f v| ≤ K * (‖u‖ + ‖v‖) * ‖u - v‖)
    {s : ℝ} (hs0 : 0 ≤ s) :
    |(∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x)
        ∂(Measure.pi (fun _ : Fin (n + 1) =>
          ENNReal.ofReal (1 - (((n + 1 : ℕ) : ℝ))⁻¹) • μ +
            ENNReal.ofReal (((n + 1 : ℕ) : ℝ))⁻¹ • ν))) -
      (∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x)
        ∂(Measure.pi (fun _ : Fin (n + 1) => μ)))| ≤
      16 * K * s ^ 2 * Real.sqrt (((n + 1 : ℕ) : ℝ)) * M2 := by
  classical
  let N : ℝ := ((n + 1 : ℕ) : ℝ)
  let b : ℝ := (((n + 1 : ℕ) : ℝ))⁻¹
  let a : ℝ := 1 - b
  let q : Measure (Euc l) := ENNReal.ofReal a • μ + ENNReal.ofReal b • ν
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have ha0 : 0 ≤ a := by
    dsimp [a, b]
    have hNge1 : (1 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hineq : (((n + 1 : ℕ) : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hNge1
    linarith
  have hab : a + b = 1 := by dsimp [a]; ring
  have hqprob : IsProbabilityMeasure q := isProbabilityMeasure_convex ha0 hb0 hab
  have hq2data := norm_sq_integral_convex (μ := μ) (ν := ν) ha0 hb0 hab hμ2 hν2
  have hq2int : Integrable (fun z : Euc l => ‖z‖ ^ 2) q := hq2data.1
  have hq2le : (∫ z : Euc l, ‖z‖ ^ 2 ∂q) ≤ M2 := by
    rw [hq2data.2]
    have h1 : a * (∫ z : Euc l, ‖z‖ ^ 2 ∂μ) ≤ a * M2 :=
      mul_le_mul_of_nonneg_left hμ2le ha0
    have h2 : b * (∫ z : Euc l, ‖z‖ ^ 2 ∂ν) ≤ b * M2 :=
      mul_le_mul_of_nonneg_left hν2le hb0
    calc a * (∫ z : Euc l, ‖z‖ ^ 2 ∂μ) + b * (∫ z : Euc l, ‖z‖ ^ 2 ∂ν)
        ≤ a * M2 + b * M2 := add_le_add h1 h2
      _ = (a + b) * M2 := by ring
      _ = M2 := by rw [hab, one_mul]
  have hqmean_le : ‖∫ z : Euc l, z ∂q‖ ≤ b * Real.sqrt M2 := by
    have h := norm_mean_convex_zero_le (μ := μ) (ν := ν) ha0 hb0 hab hμmean hμ2 hν2
    exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hν2le) hb0)
  let lam : ℕ → Fin (n + 1) → Measure (Euc l) := fun k i =>
    if (i : ℕ) < k then q else μ
  have hlamprob : ∀ k : ℕ, ∀ i : Fin (n + 1), IsProbabilityMeasure (lam k i) := by
    intro k i
    dsimp [lam]
    split_ifs
    · exact hqprob
    · infer_instance
  have hlam2int : ∀ k : ℕ, ∀ i : Fin (n + 1),
      Integrable (fun z : Euc l => ‖z‖ ^ 2) (lam k i) := by
    intro k i
    dsimp [lam]
    split_ifs
    · exact hq2int
    · exact hμ2
  have hlam2le : ∀ k : ℕ, ∀ i : Fin (n + 1),
      (∫ z : Euc l, ‖z‖ ^ 2 ∂(lam k i)) ≤ M2 := by
    intro k i
    dsimp [lam]
    split_ifs
    · exact hq2le
    · exact hμ2le
  have hlammean : ∀ k : ℕ, ∀ i : Fin (n + 1),
      ‖∫ z : Euc l, z ∂(lam k i)‖ ≤
        (((n + 1 : ℕ) : ℝ))⁻¹ * Real.sqrt M2 := by
    intro k i
    dsimp [lam]
    split_ifs
    · simpa [b] using hqmean_le
    · rw [hμmean, norm_zero]
      have hsqrt : 0 ≤ Real.sqrt M2 := Real.sqrt_nonneg _
      have : 0 ≤ b * Real.sqrt M2 := mul_nonneg hb0 hsqrt
      simpa [b] using this
  let I : ℕ → ℝ := fun k =>
    ∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x) ∂(Measure.pi (lam k))
  have hstep : ∀ k : ℕ, k < n + 1 →
      |I (k + 1) - I k| ≤ 16 * b * K * s ^ 2 * Real.sqrt N * M2 := by
    intro k hk
    let j : Fin (n + 1) := ⟨k, hk⟩
    have hlamk1 : lam (k + 1) = Function.update (lam k) j q := by
      funext i
      by_cases hi : i = j
      · subst hi
        simp [lam, j]
      · have hvalne : (i : ℕ) ≠ k := by
          intro h
          exact hi (Fin.ext h)
        have hlt : ((i : ℕ) < k + 1) ↔ ((i : ℕ) < k) := by omega
        simp [lam, hi, hlt]
    have hlamkj : lam k j = μ := by
      dsimp [lam, j]
      simp
    have hupd := integral_pi_update_convex_weighted_le (l := l) (n := n) hn j (lam k)
      (hlam2int k) hM20 (hlam2le k) (hlammean k) hν2 hν2le hs0 hK0 hf_cont hfbdd hf_lip
    have hqeq : (ENNReal.ofReal (1 - (((n + 1 : ℕ) : ℝ))⁻¹) • lam k j +
          ENNReal.ofReal (((n + 1 : ℕ) : ℝ))⁻¹ • ν) = q := by
      rw [hlamkj]
    have hupd' : |(∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x)
          ∂(Measure.pi (lam (k + 1)))) -
        (∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x)
          ∂(Measure.pi (lam k)))| ≤
        16 * b * K * s ^ 2 * Real.sqrt N * M2 := by
      have h := hupd
      rw [hlamk1]
      -- unfold the `let b` and `let q` inside the update lemma
      dsimp only at h
      rw [hqeq] at h
      simpa [b, N] using h
    simpa [I] using hupd'
  have htelescope : I (n + 1) - I 0 =
      Finset.sum (Finset.range (n + 1)) (fun k => I (k + 1) - I k) :=
    (Finset.sum_range_sub I (n + 1)).symm
  have hsum_abs : |I (n + 1) - I 0| ≤
      Finset.sum (Finset.range (n + 1)) (fun k => |I (k + 1) - I k|) := by
    rw [htelescope]
    exact Finset.abs_sum_le_sum_abs (fun k => I (k + 1) - I k) (Finset.range (n + 1))
  have hsum_le : Finset.sum (Finset.range (n + 1)) (fun k => |I (k + 1) - I k|) ≤
      Finset.sum (Finset.range (n + 1))
        (fun _k => 16 * b * K * s ^ 2 * Real.sqrt N * M2) := by
    refine Finset.sum_le_sum fun k hk => ?_
    exact hstep k (Finset.mem_range.mp hk)
  have hsum_val : Finset.sum (Finset.range (n + 1))
        (fun _k => 16 * b * K * s ^ 2 * Real.sqrt N * M2) =
      16 * K * s ^ 2 * Real.sqrt N * M2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hNpos : N ≠ 0 := by dsimp [N]; positivity
    have hb : b = N⁻¹ := by dsimp [b, N]
    rw [hb]
    field_simp [hNpos]
    ring
  have hIN : I (n + 1) = ∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x)
      ∂(Measure.pi (fun _ : Fin (n + 1) => q)) := by
    have hlamN : lam (n + 1) = fun _ : Fin (n + 1) => q := by
      funext i; simp [lam, i.isLt]
    dsimp [I]
    rw [hlamN]
  have hI0 : I 0 = ∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x)
      ∂(Measure.pi (fun _ : Fin (n + 1) => μ)) := by
    have hlam0 : lam 0 = fun _ : Fin (n + 1) => μ := by
      funext i; simp [lam]
    dsimp [I]
    rw [hlam0]
  have hfin : |I (n + 1) - I 0| ≤ 16 * K * s ^ 2 * Real.sqrt N * M2 := by
    calc |I (n + 1) - I 0|
        ≤ Finset.sum (Finset.range (n + 1)) (fun k => |I (k + 1) - I k|) := hsum_abs
      _ ≤ Finset.sum (Finset.range (n + 1))
            (fun _k => 16 * b * K * s ^ 2 * Real.sqrt N * M2) := hsum_le
      _ = 16 * K * s ^ 2 * Real.sqrt N * M2 := hsum_val
  rw [hIN, hI0] at hfin
  simpa [q, a, b, N] using hfin

end ProductConvex

end

end RieszChaos.ProofsB.Mixture
