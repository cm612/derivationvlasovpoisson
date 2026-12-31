module

public import RieszChaos.ProofsB.Cut.CoulMixtureAssembly
public import RieszChaos.ProofsB.Cut.CoulMixtureRows
public import RieszChaos.ProofsB.Cut.CoulMixturePairNorm

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory RieszChaos.Proofs
open scoped InnerProductSpace ENNReal

/-- A bounded measurable function is integrable for a probability measure. -/
theorem cut_outer_int {μ : Measure Phase} [IsProbabilityMeasure μ] {g : Phase → ℝ} {M : ℝ}
    (hg : Measurable g) (hb : ∀ x, |g x| ≤ M) : Integrable g μ :=
  (integrable_const M).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)

/-- For a probability measure the square of the mean is at most the mean of the square. -/
theorem cut_outer_jensen {μ : Measure Phase} [IsProbabilityMeasure μ] {g : Phase → ℝ}
    {M : ℝ} (hg : Measurable g) (hb : ∀ x, |g x| ≤ M) :
    (∫ w, g w ∂μ) ^ 2 ≤ ∫ w, g w ^ 2 ∂μ := by
  have hi := cut_outer_int (μ := μ) hg hb
  have hi2 : Integrable (fun w => g w ^ 2) μ :=
    cut_outer_int (hg.pow_const 2) (M := M ^ 2) fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
  have hc : 0 ≤ ∫ w, (g w - ∫ v, g v ∂μ) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hexp : ∫ w, (g w - ∫ v, g v ∂μ) ^ 2 ∂μ =
      ∫ w, g w ^ 2 ∂μ - (∫ v, g v ∂μ) ^ 2 := by
    have e : (fun w => (g w - ∫ v, g v ∂μ) ^ 2) =
        fun w => (g w ^ 2 - (2 * ∫ v, g v ∂μ) * g w) + (∫ v, g v ∂μ) ^ 2 := by
      funext w; ring
    have f1 : Integrable (fun w => g w ^ 2 - (2 * ∫ v, g v ∂μ) * g w) μ :=
      hi2.sub (hi.const_mul _)
    have f2 : Integrable (fun _ : Phase => (∫ v, g v ∂μ) ^ 2) μ := integrable_const _
    rw [e, integral_add f1 f2, integral_sub hi2 (hi.const_mul _), integral_const_mul,
      integral_const]
    simp only [probReal_univ, one_smul]
    ring
  linarith

/-- Separate centring of a bounded symmetric kernel with bounded second row moments. -/
theorem cut_outer_centred {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Q : Phase → Phase → ℝ}
    {M V : ℝ} (hQm : Measurable (Function.uncurry Q)) (hQb : ∀ z w, |Q z w| ≤ M)
    (hsymm : ∀ z w, Q z w = Q w z) (hV : ∀ z, ∫ w, Q z w ^ 2 ∂μ ≤ V) :
    Measurable (Function.uncurry (separatelyCentredKernel μ Q)) ∧
      (∀ z w, separatelyCentredKernel μ Q z w = separatelyCentredKernel μ Q w z) ∧
      IsSeparatelyCentredKernel μ (separatelyCentredKernel μ Q) ∧
      (∀ z w, |separatelyCentredKernel μ Q z w| ≤ 4 * M) ∧
      (∀ z, ∫ w, separatelyCentredKernel μ Q z w ^ 2 ∂μ ≤ 16 * V) := by
  obtain ⟨A, hA⟩ : ∃ A : Phase → ℝ, ∀ z, A z = ∫ w, Q z w ∂μ :=
    ⟨_, fun z => rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = ∫ w, A w ∂μ := ⟨_, rfl⟩
  have hsl : ∀ z, Measurable (fun w : Phase => Q z w) := fun z =>
    hQm.comp (measurable_const.prodMk measurable_id)
  have hcol : ∀ w, (∫ v, Q v w ∂μ) = A w := fun w => by
    rw [hA w]; congr 1; funext v; exact hsymm v w
  have hd2 : ∫ w, ∫ w', Q w w' ∂μ ∂μ = d := by
    rw [hd]; congr 1; funext w; rw [hA w]
  have hP : ∀ z w, separatelyCentredKernel μ Q z w = Q z w - A z - A w + d := by
    intro z w
    unfold separatelyCentredKernel
    rw [← hA z, hcol w, hd2]
  have hPs : ∀ z w, separatelyCentredKernel μ Q z w = separatelyCentredKernel μ Q w z := by
    intro z w
    rw [hP z w, hP w z, hsymm z w]; ring
  have hAm : Measurable A := by
    have e : A = fun x => ∫ y, Function.uncurry Q (x, y) ∂μ := funext hA
    rw [e]
    exact (hQm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hAb : ∀ z, |A z| ≤ M := by
    intro z
    have h : ‖∫ w, Q z w ∂μ‖ ≤ M * μ.real univ :=
      norm_integral_le_of_norm_le_const
        (ae_of_all _ fun w => by show ‖Q z w‖ ≤ M; rw [Real.norm_eq_abs]; exact hQb z w)
    rw [probReal_univ, mul_one, ← hA z, Real.norm_eq_abs] at h
    exact h
  have hdb : |d| ≤ M := by
    have h : ‖∫ w, A w ∂μ‖ ≤ M * μ.real univ :=
      norm_integral_le_of_norm_le_const
        (ae_of_all _ fun w => by show ‖A w‖ ≤ M; rw [Real.norm_eq_abs]; exact hAb w)
    rw [probReal_univ, mul_one, ← hd, Real.norm_eq_abs] at h
    exact h
  have hPm : Measurable (Function.uncurry (separatelyCentredKernel μ Q)) := by
    have e : Function.uncurry (separatelyCentredKernel μ Q) =
        fun p : Phase × Phase => Q p.1 p.2 - A p.1 - A p.2 + d :=
      funext fun p => hP p.1 p.2
    rw [e]
    exact ((hQm.sub (hAm.comp measurable_fst)).sub (hAm.comp measurable_snd)).add measurable_const
  have hPb : ∀ z w, |separatelyCentredKernel μ Q z w| ≤ 4 * M := by
    intro z w
    rw [hP z w]
    obtain ⟨q1, q2⟩ := abs_le.1 (hQb z w)
    obtain ⟨a1, a2⟩ := abs_le.1 (hAb z)
    obtain ⟨b1, b2⟩ := abs_le.1 (hAb w)
    obtain ⟨c1, c2⟩ := abs_le.1 hdb
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hAsq : ∀ w, A w ^ 2 ≤ V := fun w => by
    rw [hA w]; exact (cut_outer_jensen (hsl w) (hQb w)).trans (hV w)
  have hQ2 : ∀ z, Integrable (fun w => Q z w ^ 2) μ := fun z =>
    cut_outer_int ((hsl z).pow_const 2) (M := M ^ 2) fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hQb z x) 2
  have hAi2 : Integrable (fun w => A w ^ 2) μ :=
    cut_outer_int (hAm.pow_const 2) (M := M ^ 2) fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hAb x) 2
  have hA2 : ∫ w, A w ^ 2 ∂μ ≤ V :=
    calc ∫ w, A w ^ 2 ∂μ ≤ ∫ _w, V ∂μ := integral_mono hAi2 (integrable_const V) hAsq
      _ = V := by simp
  have hdsq : d ^ 2 ≤ V := by
    rw [hd]; exact (cut_outer_jensen hAm hAb).trans hA2
  have hI : ∀ z, ∫ w, separatelyCentredKernel μ Q z w ^ 2 ∂μ ≤ 16 * V := by
    intro z
    have hint1 : Integrable (fun w => separatelyCentredKernel μ Q z w ^ 2) μ :=
      cut_outer_int ((hPm.comp (measurable_const.prodMk measurable_id)).pow_const 2)
        (M := (4 * M) ^ 2) fun x => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hPb z x) 2
    have hint2 : Integrable (fun w => 4 * (Q z w ^ 2 + A z ^ 2 + A w ^ 2 + d ^ 2)) μ :=
      ((((hQ2 z).add (integrable_const _)).add hAi2).add (integrable_const _)).const_mul 4
    have hpt : ∀ w, separatelyCentredKernel μ Q z w ^ 2 ≤
        4 * (Q z w ^ 2 + A z ^ 2 + A w ^ 2 + d ^ 2) := by
      intro w
      rw [hP z w]
      nlinarith [sq_nonneg (Q z w + A z), sq_nonneg (Q z w + A w), sq_nonneg (Q z w - d),
        sq_nonneg (A z - A w), sq_nonneg (A z + d), sq_nonneg (A w + d)]
    calc ∫ w, separatelyCentredKernel μ Q z w ^ 2 ∂μ
        ≤ ∫ w, 4 * (Q z w ^ 2 + A z ^ 2 + A w ^ 2 + d ^ 2) ∂μ :=
          integral_mono hint1 hint2 hpt
      _ = 4 * (∫ w, Q z w ^ 2 ∂μ + A z ^ 2 + ∫ w, A w ^ 2 ∂μ + d ^ 2) := by
        have i_a := hQ2 z
        have i_b : Integrable (fun _ : Phase => A z ^ 2) μ := integrable_const _
        have i_d : Integrable (fun _ : Phase => d ^ 2) μ := integrable_const _
        have i_ab : Integrable (fun w => Q z w ^ 2 + A z ^ 2) μ := i_a.add i_b
        have i_abc : Integrable (fun w => Q z w ^ 2 + A z ^ 2 + A w ^ 2) μ := i_ab.add hAi2
        rw [integral_const_mul, integral_add i_abc i_d, integral_add i_ab hAi2,
          integral_add i_a i_b]
        simp only [integral_const, probReal_univ, one_smul]
      _ ≤ 16 * V := by linarith [hV z, hAsq z, hA2, hdsq]
  have hc1 : ∀ z, ∫ w, separatelyCentredKernel μ Q z w ∂μ = 0 := by
    intro z
    have i1 : Integrable (fun w => Q z w) μ := cut_outer_int (hsl z) (hQb z)
    have i2 : Integrable (fun w => A w) μ := cut_outer_int hAm hAb
    have e : (fun w => separatelyCentredKernel μ Q z w) =
        fun w => ((Q z w - A z) - A w) + d := funext fun w => hP z w
    have ca : Integrable (fun _ : Phase => A z) μ := integrable_const _
    have cd : Integrable (fun _ : Phase => d) μ := integrable_const _
    have h1 : Integrable (fun w => Q z w - A z) μ := i1.sub ca
    have h2 : Integrable (fun w => Q z w - A z - A w) μ := h1.sub i2
    rw [e, integral_add h2 cd, integral_sub h1 i2, integral_sub i1 ca]
    simp only [integral_const, probReal_univ, one_smul]
    rw [← hA z, ← hd]
    ring
  refine ⟨hPm, hPs, ⟨hc1, fun w => ?_⟩, hPb, hI⟩
  have e : (fun z => separatelyCentredKernel μ Q z w) =
      fun z => separatelyCentredKernel μ Q w z := funext fun z => hPs z w
  rw [e]
  exact hc1 w

set_option maxHeartbeats 720000 in
/-- The outer part has a bounded second moment, up to a small power of the particle number. -/
theorem cut_coul_mixture_outer_of_score (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (ha : cut_mix_symbol D)
    (hScore : ∀ ε : ℝ, 0 < ε → ∃ L ≥ 0, ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Icc 0 D.T, ∀ z, ‖D.a N s z‖ ≤ L*(N:ℝ)^ε) :
    cut_coul_mixture_outer_data D := by
  intro ε hε
  obtain ⟨C,E,hC,hE,H⟩ := cut_coul_mixture_pair_rows D hm
  obtain ⟨L,hL,HL⟩ := hScore ε hε
  have hA : 0 ≤ E.toReal := ENNReal.toReal_nonneg
  refine ⟨8*L*Real.sqrt E.toReal*Real.sqrt 2, ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  filter_upwards [HL, eventually_ge_atTop (1:ℕ)] with N HL hN
  intro s hs
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = (N:ℝ)^ε := ⟨_, rfl⟩
  rw [← hXdef] at HL
  rw [← hXdef]
  have hX : 0 ≤ X := by rw [hXdef]; exact Real.rpow_nonneg (Nat.cast_nonneg N) ε
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = cut_coul_shell_top_at N := ⟨_, rfl⟩
  obtain ⟨hR, hR₁, hRe⟩ := cut_coul_shell_outer_scale hN
  rw [← hRdef] at hR hR₁ hRe
  have ht := profileTimeInterval_subset hs
  have : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN s ht
  have hα : IsRieszExponent (2:ℝ) := by constructor <;> norm_num
  have hab : ∀ z w, ‖D.a N s z - D.a N s w‖ ≤ 2*(L*X) := fun z w => by
    have h1 := HL s hs z
    have h2 := HL s hs w
    have h3 := norm_sub_le (D.a N s z) (D.a N s w)
    linarith
  obtain ⟨Q, hQdef⟩ : ∃ Q : Phase → Phase → ℝ, Q = fun z w =>
      ⟪D.a N s z - D.a N s w, regularisedKernel 2 D.χ R (position z - position w)⟫_ℝ :=
    ⟨_, rfl⟩
  have hQapp : ∀ z w, Q z w =
      ⟪D.a N s z - D.a N s w, regularisedKernel 2 D.χ R (position z - position w)⟫_ℝ :=
    fun z w => by rw [hQdef]
  have hKm : Measurable (regularisedKernel 2 D.χ R) := pr_regKernel_measurable D.hχ hR
  have hψm : Measurable (D.a N s) := cut_mix_trial_score_meas D N hN ht
  have hQm : Measurable (Function.uncurry Q) := by
    have hk : Measurable (fun p : Phase × Phase =>
        regularisedKernel 2 D.χ R (position p.1 - position p.2)) :=
      hKm.comp ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))
    have e : Function.uncurry Q = fun p : Phase × Phase =>
        ⟪D.a N s p.1 - D.a N s p.2,
          regularisedKernel 2 D.χ R (position p.1 - position p.2)⟫_ℝ :=
      funext fun p => hQapp p.1 p.2
    rw [e]
    exact ((hψm.comp measurable_fst).sub (hψm.comp measurable_snd)).inner hk
  have hslm : ∀ z, Measurable (fun w : Phase => Q z w) := fun z =>
    hQm.comp (measurable_const.prodMk measurable_id)
  have hsymm : ∀ z w, Q z w = Q w z := by
    intro z w
    rw [hQapp z w, hQapp w z, show D.a N s w - D.a N s z = -(D.a N s z - D.a N s w) by abel,
      show position w - position z = -(position z - position w) by abel,
      regularisedKernel_neg D.hχ hR.le, inner_neg_neg]
  have hQb : ∀ z w, |Q z w| ≤ 2*(L*X)*R^(-(2:ℝ)) := by
    intro z w
    rw [hQapp z w]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hab z w) (pr_regKernel_bound hα D.hχ hR _) (norm_nonneg _)
        (mul_nonneg (by norm_num) (mul_nonneg hL hX)))
  have hV : ∀ z, ∫ w, Q z w ^ 2 ∂(vlasovMeasure (D.F N) s) ≤
      4*(L*X)^2*(E.toReal*R^(-1:ℝ)) := by
    intro z
    have hFm : Measurable (fun w : Phase => regularisedKernel 2 D.χ R (position z - position w)) :=
      hKm.comp (measurable_const.sub measurable_fst)
    have hGi : Integrable
        (fun w : Phase => ‖regularisedKernel 2 D.χ R (position z - position w)‖ ^ 2)
        (vlasovMeasure (D.F N) s) := by
      refine (integrable_const ((R^(-(2:ℝ)))^2)).mono' (hFm.norm.pow_const _).aestronglyMeasurable
        (ae_of_all _ fun w => ?_)
      show ‖‖regularisedKernel 2 D.χ R (position z - position w)‖ ^ 2‖ ≤ (R^(-(2:ℝ)))^2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (pr_regKernel_bound hα D.hχ hR _) _
    have hpt : ∀ w, Q z w ^ 2 ≤
        4*(L*X)^2 * ‖regularisedKernel 2 D.χ R (position z - position w)‖ ^ 2 := by
      intro w
      rw [hQapp z w]
      have h1 := abs_real_inner_le_norm (D.a N s z - D.a N s w)
        (regularisedKernel 2 D.χ R (position z - position w))
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs, mul_pow] at h2
      have h3 : ‖D.a N s z - D.a N s w‖ ^ 2 ≤ (2*(L*X)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hab z w) 2
      have h4 := mul_le_mul_of_nonneg_right h3
        (sq_nonneg ‖regularisedKernel 2 D.χ R (position z - position w)‖)
      exact (h2.trans h4).trans_eq (by ring)
    have hQ2 : Integrable (fun w => Q z w ^ 2) (vlasovMeasure (D.F N) s) := by
      refine (hGi.const_mul (4*(L*X)^2)).mono' ((hslm z).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun w => ?_)
      show ‖Q z w ^ 2‖ ≤
        4*(L*X)^2 * ‖regularisedKernel 2 D.χ R (position z - position w)‖ ^ 2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt w
    have hGa : (∫ w, ‖regularisedKernel 2 D.χ R (position z - position w)‖ ^ 2
        ∂(vlasovMeasure (D.F N) s)) ≤ E.toReal * R^(-1:ℝ) := by
      rw [Real.rpow_neg_one]
      apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA (inv_nonneg.2 hR.le))).1
      rw [ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ fun _ => sq_nonneg _),
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hE.ne]
      exact (H N hN s hs (position z)).2 R hR hR₁
    calc ∫ w, Q z w ^ 2 ∂(vlasovMeasure (D.F N) s)
        ≤ ∫ w, 4*(L*X)^2 * ‖regularisedKernel 2 D.χ R (position z - position w)‖ ^ 2
          ∂(vlasovMeasure (D.F N) s) := integral_mono hQ2 (hGi.const_mul _) hpt
      _ = 4*(L*X)^2 * ∫ w, ‖regularisedKernel 2 D.χ R (position z - position w)‖ ^ 2
          ∂(vlasovMeasure (D.F N) s) := integral_const_mul _ _
      _ ≤ 4*(L*X)^2 * (E.toReal * R^(-1:ℝ)) :=
          mul_le_mul_of_nonneg_left hGa (by positivity)
  obtain ⟨hPm, hPs, hPc, hPb, hPv⟩ :=
    cut_outer_centred (μ := vlasovMeasure (D.F N) s) hQm hQb hsymm hV
  obtain ⟨J, hJdef⟩ : ∃ J : Phase → Phase → ℝ, J = fun z w =>
      (1/2:ℝ) * separatelyCentredKernel (vlasovMeasure (D.F N) s) Q z w := ⟨_, rfl⟩
  have hJapp : ∀ z w, J z w =
      (1/2:ℝ) * separatelyCentredKernel (vlasovMeasure (D.F N) s) Q z w :=
    fun z w => by rw [hJdef]
  have hJm : Measurable (Function.uncurry J) := by
    have e : Function.uncurry J = fun p : Phase × Phase =>
        (1/2:ℝ) * separatelyCentredKernel (vlasovMeasure (D.F N) s) Q p.1 p.2 :=
      funext fun p => hJapp p.1 p.2
    rw [e]
    exact measurable_const.mul hPm
  have hJcent : IsSeparatelyCentredKernel (vlasovMeasure (D.F N) s) J := by
    refine ⟨fun z => ?_, fun w => ?_⟩
    · simp only [hJapp]
      rw [integral_const_mul, hPc.1 z, mul_zero]
    · simp only [hJapp]
      rw [integral_const_mul, hPc.2 w, mul_zero]
  have hJb : ∀ z w, |J z w| ≤ 2*(2*(L*X)*R^(-(2:ℝ))) := by
    intro z w
    rw [hJapp, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith [hPb z w]
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = 8*(L*X)*Real.sqrt E.toReal*R^(-(1:ℝ)/2) := ⟨_, rfl⟩
  have hB : 0 ≤ B := by
    rw [hBdef]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hL hX))
      (Real.sqrt_nonneg _)) (Real.rpow_nonneg hR.le _)
  have hBsq : B ^ 2 / 4 = 4 * (4*(L*X)^2*(E.toReal*R^(-1:ℝ))) := by
    have hsq : (R^(-(1:ℝ)/2)) ^ 2 = R^(-1:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]; norm_num
    rw [hBdef]
    calc (8*(L*X)*Real.sqrt E.toReal*R^(-(1:ℝ)/2)) ^ 2 / 4
        = 16*(L*X)^2*(Real.sqrt E.toReal)^2*(R^(-(1:ℝ)/2))^2 := by ring
      _ = 4 * (4*(L*X)^2*(E.toReal*R^(-1:ℝ))) := by
        rw [Real.sq_sqrt hA, hsq]; ring
  have hRow : ∀ z, ∫ w, J z w ^ 2 ∂(vlasovMeasure (D.F N) s) ≤ B ^ 2 / 4 := by
    intro z
    have e1 : ∫ w, J z w ^ 2 ∂(vlasovMeasure (D.F N) s) =
        1/4 * ∫ w, separatelyCentredKernel (vlasovMeasure (D.F N) s) Q z w ^ 2
          ∂(vlasovMeasure (D.F N) s) := by
      rw [← integral_const_mul]
      congr 1
      funext w
      rw [hJapp]
      ring
    rw [e1, hBsq]
    exact (mul_le_mul_of_nonneg_left (hPv z) (by norm_num)).trans_eq (by ring)
  obtain ⟨hi, hFirst⟩ := cut_coul_slice_second_to_first (f := D.F N) (s := s) (N := N)
    (K := J) hJm hJcent hJb hB hRow
  have hO : cut_coul_mixture_outer D N s =
      separatelyCentredKernel (vlasovMeasure (D.F N) s) Q := by
    rw [hQdef, hRdef]
    rfl
  have heq : cut_coul_mixture_outer D N s = fun z w => J z w + J w z := by
    rw [hO]
    funext z w
    simp only [hJapp]
    rw [hPs z w]
    ring
  have h0 (Z : Config N) : particleTransportDerivative D.T (D.S N) (fun _ _ => 0) s Z = 0 := by
    simp [particleTransportDerivative]
  refine ⟨⟨integrable_zero _ _ _, ?_⟩, ?_⟩
  · simpa only [h0, zero_add, heq] using hi
  · unfold microCoulombError
    have hL₀ : configL1Norm (D.F N) s (fun _ : Config N => 0) = 0 := by simp [configL1Norm]
    simp only [h0, heq, hL₀, mul_zero, zero_add]
    have hN₀ : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    refine (mul_le_mul_of_nonneg_left hFirst (Real.rpow_nonneg hN₀.le _)).trans ?_
    have ha' := mul_le_mul_of_nonneg_left hRe
      (show 0 ≤ (N:ℝ)^(-coulombOmega)*(8*(L*X)*Real.sqrt E.toReal) from
        mul_nonneg (Real.rpow_nonneg hN₀.le _)
          (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hL hX)) (Real.sqrt_nonneg _)))
    refine (show (N:ℝ)^(-coulombOmega)*B =
      ((N:ℝ)^(-coulombOmega)*(8*(L*X)*Real.sqrt E.toReal))*R^(-(1:ℝ)/2) by
        rw [hBdef]; ring).le.trans (ha'.trans_eq ?_)
    have hcancel : (N:ℝ)^(-coulombOmega)*(N:ℝ)^coulombOmega = 1 := by
      rw [← Real.rpow_add hN₀, neg_add_cancel, Real.rpow_zero]
    calc
      _ = ((N:ℝ)^(-coulombOmega)*(N:ℝ)^coulombOmega) *
          (8*L*Real.sqrt E.toReal*Real.sqrt 2*X) := by
        ring
      _ = _ := by rw [hcancel, one_mul]

end RieszChaos.ProofsB
