module

public import VPFPChaos.Tracking.H4.Close.BJ6
public import VPFPChaos.Tracking.H4.Close.DBounds

/-!
# Source bound (item 5)

On the weight support the scalar source is bounded by a constant `K` (all `c_i` are bounded by `B`,
all pairs are separated so `‖A‖ ≤ N^8`, and `‖G‖ ≤ Gb`). Hence `S ≤ K · h_k` a.e.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

theorem trkH4b_sum_abs_le {ι : Type*} [Fintype ι] (f : ι → ℝ) (c : ℝ) (h : ∀ i, |f i| ≤ c) :
    |∑ i, f i| ≤ Fintype.card ι * c := by
  refine (Finset.abs_sum_le_sum_abs f Finset.univ).trans ?_
  refine (Finset.sum_le_sum fun i _ => h i).trans (le_of_eq ?_)
  simp [Finset.sum_const, nsmul_eq_mul]

/-- The constant bounding the absolute scalar source. -/
noncomputable def trkH4b_Kc (α ν B Gb : ℝ) (N n k : ℕ) : ℝ :=
  |α| * (k * (B * Gb)) + |α| * ((N : ℝ)⁻¹ * (n * (n * ((N : ℝ) ^ 8 * Gb))))
    + |ν| * α ^ 2 * (n * Gb ^ 2)

theorem trkH4b_combo (a c d x y z A1 A2 A3 : ℝ) (hx : |x| ≤ A1) (hy : |y| ≤ A2) (hz : |z| ≤ A3) :
    |-a * x + c * y + d * z| ≤ |a| * A1 + |c| * A2 + |d| * A3 := by
  calc |-a * x + c * y + d * z| ≤ |-a * x + c * y| + |d * z| := abs_add_le _ _
    _ ≤ (|-a * x| + |c * y|) + |d * z| := add_le_add (abs_add_le _ _) le_rfl
    _ = |a| * |x| + |c| * |y| + |d| * |z| := by rw [abs_mul, abs_mul, abs_mul, abs_neg]
    _ ≤ |a| * A1 + |c| * A2 + |d| * A3 := by gcongr

/-- Pointwise bound of the scalar source on the weight support. -/
theorem trkH4b_src_abs_le (φ : Pos → ℝ) (hφ : trkH2_Mollifier φ) {N : ℕ} (hN : 2 ≤ N)
    (b ν : ℝ) (E : ℝ → Pos → Pos) {n k : ℕ} (hk : k ≤ n) (α : ℝ) (u : ℝ → Phase → ℝ)
    (Gfun : ℝ → Phase → Pos) {Z : Config n × Noise n → ℝ → Config n} {s : ℝ}
    (ω : Config n × Noise n) {Gb : ℝ} (hGb0 : 0 ≤ Gb) (hB0 : 0 ≤ trkH2_B b N)
    (hGb : ∀ z, ‖Gfun s z‖ ≤ Gb)
    (hB : ∀ i, ‖trkH2_c φ (trkH2_a N) N E (Z ω) s i‖ ≤ trkH2_B b N)
    (hsep : ∀ i j, i ≠ j → (N : ℝ) ^ (-4 : ℝ) ≤ ‖(Z ω s i).1 - (Z ω s j).1‖) :
    |trkH2_source φ N ν E k hk α u Gfun Z s ω| ≤ trkH4b_Kc α ν (trkH2_B b N) Gb N n k := by
  unfold trkH2_source
  have hT1 : |∑ i : Fin k, inner ℝ (trkH2_c φ (trkH2_a N) N E (Z ω) s (Fin.castLE hk i))
      (Gfun s (Z ω s (Fin.castLE hk i)))| ≤ (k : ℝ) * (trkH2_B b N * Gb) := by
    have h := trkH4b_sum_abs_le (fun i : Fin k => inner ℝ
      (trkH2_c φ (trkH2_a N) N E (Z ω) s (Fin.castLE hk i)) (Gfun s (Z ω s (Fin.castLE hk i))))
      (trkH2_B b N * Gb) (fun i => by
        refine (abs_real_inner_le_norm _ _).trans ?_
        exact mul_le_mul (hB _) (hGb _) (norm_nonneg _) hB0)
    simpa using h
  have hterm : ∀ i j : Fin n, |(if i ≠ j then inner ℝ
      (trkH2_A φ (trkH2_a N) ((Z ω s j).1 - (Z ω s i).1)) (Gfun s (Z ω s j)) else 0)|
      ≤ (N : ℝ) ^ 8 * Gb := by
    intro i j
    split_ifs with hij
    · refine (abs_real_inner_le_norm _ _).trans ?_
      exact mul_le_mul (trkH4d_A_norm_le hφ hN _ (hsep j i (Ne.symm hij))) (hGb _) (norm_nonneg _)
        (by positivity)
    · rw [abs_zero]
      exact mul_nonneg (by positivity) hGb0
  have hpair : ∀ j : Fin n, |(if k ≤ (j : ℕ) then ∑ i : Fin n, (if i ≠ j then inner ℝ
      (trkH2_A φ (trkH2_a N) ((Z ω s j).1 - (Z ω s i).1)) (Gfun s (Z ω s j)) else 0) else 0)|
      ≤ (n : ℝ) * ((N : ℝ) ^ 8 * Gb) := by
    intro j
    split_ifs
    · have h := trkH4b_sum_abs_le (fun i : Fin n => (if i ≠ j then inner ℝ
        (trkH2_A φ (trkH2_a N) ((Z ω s j).1 - (Z ω s i).1)) (Gfun s (Z ω s j)) else 0))
        ((N : ℝ) ^ 8 * Gb) (fun i => hterm i j)
      simpa using h
    · rw [abs_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity) hGb0)
  have hT2 : |∑ j : Fin n, (if k ≤ (j : ℕ) then ∑ i : Fin n, (if i ≠ j then inner ℝ
      (trkH2_A φ (trkH2_a N) ((Z ω s j).1 - (Z ω s i).1)) (Gfun s (Z ω s j)) else 0) else 0)|
      ≤ (n : ℝ) * ((n : ℝ) * ((N : ℝ) ^ 8 * Gb)) := by
    have h := trkH4b_sum_abs_le _ _ hpair
    simpa using h
  have hq : ∀ j : Fin n, |(if k ≤ (j : ℕ) then ‖Gfun s (Z ω s j)‖ ^ 2 else 0)| ≤ Gb ^ 2 := by
    intro j
    split_ifs
    · rw [abs_of_nonneg (by positivity), sq, sq]
      exact mul_self_le_mul_self (norm_nonneg _) (hGb _)
    · rw [abs_zero]
      exact sq_nonneg Gb
  have hT3 : |∑ j : Fin n, (if k ≤ (j : ℕ) then ‖Gfun s (Z ω s j)‖ ^ 2 else 0)|
      ≤ (n : ℝ) * Gb ^ 2 := by
    have h := trkH4b_sum_abs_le _ _ hq
    simpa using h
  refine (trkH4b_combo _ _ _ _ _ _ _ _ _ hT1 hT2 hT3).trans (le_of_eq ?_)
  have e1 : |α / (N : ℝ)| = |α| * (N : ℝ)⁻¹ := by
    rw [abs_div, Nat.abs_cast, div_eq_mul_inv]
  have e2 : |ν * α ^ 2| = |ν| * α ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg α)]
  rw [e1, e2]
  unfold trkH4b_Kc
  ring

/-- Real integral of a nonnegative function is bounded by the toReal of its lintegral. -/
theorem trkH4b_integral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ}
    (h0 : 0 ≤ᵐ[μ] f) : ∫ a, f a ∂μ ≤ (∫⁻ a, ENNReal.ofReal (f a) ∂μ).toReal := by
  by_cases hm : AEStronglyMeasurable f μ
  · exact le_of_eq (integral_eq_lintegral_of_nonneg_ae h0 hm)
  · rw [integral_non_aestronglyMeasurable hm]
    exact ENNReal.toReal_nonneg

/-- Item 5: the absolute source density is dominated by `K` times the level-`k` density. -/
theorem trkH4b_S_ae (φ : Pos → ℝ) (hφ : trkH2_Mollifier φ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n k : ℕ} (hkn : k ≤ n) (hN : 2 ≤ N) (hB0 : 0 ≤ trkH2_B b N)
    (ν α : ℝ) (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} [IsProbabilityMeasure (initialMeasure fIn)]
    {Z : Config n × Noise n → ℝ → Config n} {t s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (htT : t ≤ T)
    {Gb : ℝ} (hGb0 : 0 ≤ Gb) (hGb : ∀ z : Phase, ‖Gfun s z‖ ≤ Gb)
    [IsFiniteMeasure (trkH4_hk φ m N b M0 T E k hkn α u Gfun mfun fIn W Z t s)] {D₀ : ℝ≥0∞}
    (hle0 : trkH4_hk φ m N b M0 T E k hkn α u Gfun mfun fIn W Z t s
      ≤ D₀ • (volume : Measure (Fin k → Phase)))
    (hZmAll : ∀ j : Fin n, AEMeasurable (fun ω => Z ω s j) (sampleLaw n fIn W))
    (hWm0 : AEMeasurable (fun ω => ENNReal.ofReal
      (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω)) (sampleLaw n fIn W))
    (S : (Fin k → Phase) → ℝ) {Mb : ℝ} (hSm : Measurable S) (hSb : ∀ z, |S z| ≤ Mb)
    (hSid : ∀ ψ : (Fin k → Phase) → ℝ, Continuous ψ → HasCompactSupport ψ → (∀ z, 0 ≤ ψ z) →
      ∫ z, S z * ψ z
        = trkH2_absSourcePair φ m N ν b M0 T E k hkn α u Gfun mfun fIn W Z t s ψ) :
    ∀ᵐ z ∂(volume : Measure (Fin k → Phase)),
      ENNReal.ofReal (S z) ≤ ENNReal.ofReal (trkH4b_Kc α ν (trkH2_B b N) Gb N n k)
        * ENNReal.ofReal (trkH4_hdens φ m N b M0 T E k hkn α u Gfun mfun fIn W Z t s z) := by
  have hs0 : 0 ≤ s := hs.1
  have hsT : s ≤ T := hs.2.trans htT
  set K := trkH4b_Kc α ν (trkH2_B b N) Gb N n k with hK
  have hK0 : 0 ≤ K := by
    rw [hK]
    unfold trkH4b_Kc
    have h1 : 0 ≤ trkH2_B b N * Gb := mul_nonneg hB0 hGb0
    have h2 : 0 ≤ (N : ℝ) ^ 8 * Gb := mul_nonneg (by positivity) hGb0
    have h3 : 0 ≤ (N : ℝ)⁻¹ := by positivity
    have t1 := mul_nonneg (abs_nonneg α) (mul_nonneg (by positivity : (0 : ℝ) ≤ k) h1)
    have t2 := mul_nonneg (abs_nonneg α)
      (mul_nonneg h3 (mul_nonneg (by positivity : (0 : ℝ) ≤ n) (mul_nonneg (by positivity : (0 : ℝ) ≤ n) h2)))
    have t3 := mul_nonneg (mul_nonneg (abs_nonneg ν) (sq_nonneg α))
      (mul_nonneg (by positivity : (0 : ℝ) ≤ n) (sq_nonneg Gb))
    linarith
  set h : (Fin k → Phase) → ℝ := fun z =>
    trkH4_hdens φ m N b M0 T E k hkn α u Gfun mfun fIn W Z t s z with hhdef
  have hhm : Measurable h :=
    ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv _ _)
  have hh0 : ∀ z, 0 ≤ h z := fun z => ENNReal.toReal_nonneg
  have hdlint : ∫⁻ z, ENNReal.ofReal (h z) ∂(volume : Measure (Fin k → Phase)) < ⊤ :=
    trkH4b_hdens_lint_lt_top φ m N b M0 T E hkn α u Gfun mfun Z t s hle0
  have hdint : Integrable h (volume : Measure (Fin k → Phase)) := by
    have h1 := integrable_toReal_of_lintegral_ne_top
      ((ENNReal.measurable_ofReal.comp hhm).aemeasurable) hdlint.ne
    exact h1.congr (ae_of_all _ fun z => ENNReal.toReal_ofReal (hh0 z))
  have hFloc : LocallyIntegrable (fun z => K * h z) (volume : Measure (Fin k → Phase)) :=
    (hdint.const_mul K).locallyIntegrable
  have hSloc : LocallyIntegrable S (volume : Measure (Fin k → Phase)) :=
    trkH4b_locInt_of_bdd volume hSm (M := Mb) fun z => hSb z
  have htest : ∀ ψ : (Fin k → Phase) → ℝ, Continuous ψ → HasCompactSupport ψ →
      (∀ z, 0 ≤ ψ z) → ∫ z, S z * ψ z ≤ ∫ z, (K * h z) * ψ z := by
    intro ψ hψc hψs hψ0
    have hψm : Measurable ψ := hψc.measurable
    have hIn : ∫⁻ z, ENNReal.ofReal (ψ z) * ENNReal.ofReal (h z) < ⊤ := by
      obtain ⟨C, hC⟩ := hψc.bounded_above_of_compact_support hψs
      have hle : ∫⁻ z, ENNReal.ofReal (ψ z) * ENNReal.ofReal (h z)
          ≤ ∫⁻ z, ENNReal.ofReal C * ENNReal.ofReal (h z) :=
        lintegral_mono fun z => mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal (le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hC z)))
          zero_le
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hle
      exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdlint)
    have hdid : ∫⁻ ω, ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω)
        * ENNReal.ofReal (ψ (fun i : Fin k => Z ω s (Fin.castLE hkn i)))
          ∂(sampleLaw n fIn W)
        = ∫⁻ z, ENNReal.ofReal (ψ z) * ENNReal.ofReal (h z) ∂(volume : Measure (Fin k → Phase)) :=
      trkH4b_density_id φ m N b M0 T E hkn α u Gfun mfun hle0 (fun i => hZmAll _) hWm0
        (fun z => ENNReal.ofReal (ψ z)) (ENNReal.measurable_ofReal.comp hψm)
    have hweq : ∀ ω, trkH2_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω
        = trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω := fun ω => by
      rw [trkH4b_weight_eq φ m N b M0 T E hkn α u Gfun mfun]
    have hpw : ∀ ω : Config n × Noise n,
        ENNReal.ofReal (trkH2_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω
          * |trkH2_source φ N ν E k hkn α u Gfun Z s ω|
          * ψ (fun i : Fin k => Z ω s (Fin.castLE hkn i)))
        ≤ ENNReal.ofReal K * (ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω)
          * ENNReal.ofReal (ψ (fun i : Fin k => Z ω s (Fin.castLE hkn i)))) := by
      intro ω
      by_cases hw : trkH2_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω = 0
      · rw [hw, zero_mul, zero_mul, ENNReal.ofReal_zero]
        exact zero_le
      · obtain ⟨hB, hsep⟩ := trkH4b_alive_pt hkn ω hs0 hsT hw
        have hsrc := trkH4b_src_abs_le φ hφ hN b ν E hkn α u Gfun ω hGb0 hB0 hGb hB hsep
        have hw4 : 0 ≤ trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω := by
          rw [← hweq ω]
          exact trkH4b_weight_nonneg hkn ω
        rw [hweq ω]
        calc ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω
              * |trkH2_source φ N ν E k hkn α u Gfun Z s ω|
              * ψ (fun i : Fin k => Z ω s (Fin.castLE hkn i)))
            ≤ ENNReal.ofReal (K * (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω
              * ψ (fun i : Fin k => Z ω s (Fin.castLE hkn i)))) := by
              apply ENNReal.ofReal_le_ofReal
              have h5 : trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω
                  * |trkH2_source φ N ν E k hkn α u Gfun Z s ω|
                  * ψ (fun i : Fin k => Z ω s (Fin.castLE hkn i))
                  ≤ (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω * K)
                    * ψ (fun i : Fin k => Z ω s (Fin.castLE hkn i)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsrc hw4) (hψ0 _)
              linarith [h5]
          _ = ENNReal.ofReal K * (ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω)
              * ENNReal.ofReal (ψ (fun i : Fin k => Z ω s (Fin.castLE hkn i)))) := by
              rw [ENNReal.ofReal_mul hK0, ENNReal.ofReal_mul hw4]
    have hL2 : ∫⁻ ω, ENNReal.ofReal (trkH2_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω
          * |trkH2_source φ N ν E k hkn α u Gfun Z s ω|
          * ψ (fun i : Fin k => Z ω s (Fin.castLE hkn i))) ∂(sampleLaw n fIn W)
        ≤ ENNReal.ofReal K * ∫⁻ ω, ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω)
          * ENNReal.ofReal (ψ (fun i : Fin k => Z ω s (Fin.castLE hkn i))) ∂(sampleLaw n fIn W) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono hpw
    have hnn : ∀ ω : Config n × Noise n, 0 ≤ trkH2_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω
        * |trkH2_source φ N ν E k hkn α u Gfun Z s ω|
        * ψ (fun i : Fin k => Z ω s (Fin.castLE hkn i)) := fun ω =>
      mul_nonneg (mul_nonneg (trkH4b_weight_nonneg hkn ω) (abs_nonneg _)) (hψ0 _)
    have habs : ∀ ω : Config n × Noise n,
        |ψ (fun i : Fin k => Z ω s (Fin.castLE hkn i))|
          = ψ (fun i : Fin k => Z ω s (Fin.castLE hkn i)) := fun ω => abs_of_nonneg (hψ0 _)
    have hR : ∫ z, (K * h z) * ψ z = (∫⁻ z, ENNReal.ofReal K * (ENNReal.ofReal (ψ z)
        * ENNReal.ofReal (h z)) ∂(volume : Measure (Fin k → Phase))).toReal := by
      have hnn' : ∀ z, 0 ≤ (K * h z) * ψ z := fun z =>
        mul_nonneg (mul_nonneg hK0 (hh0 z)) (hψ0 z)
      have hpt : ∀ z, ENNReal.ofReal ((K * h z) * ψ z)
          = ENNReal.ofReal K * (ENNReal.ofReal (ψ z) * ENNReal.ofReal (h z)) := by
        intro z
        rw [ENNReal.ofReal_mul (mul_nonneg hK0 (hh0 z)), ENNReal.ofReal_mul hK0]
        ring
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn')
        (((measurable_const.mul hhm).mul hψm).aestronglyMeasurable)]
      congr 1
      exact lintegral_congr fun z => hpt z
    have hne : ENNReal.ofReal K * ∫⁻ ω, ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω)
          * ENNReal.ofReal (ψ (fun i : Fin k => Z ω s (Fin.castLE hkn i))) ∂(sampleLaw n fIn W) ≠ ⊤ := by
      rw [hdid]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hIn.ne
    rw [hSid ψ hψc hψs hψ0, hR]
    unfold trkH2_absSourcePair
    simp only [habs]
    calc ∫ ω, trkH2_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω
            * |trkH2_source φ N ν E k hkn α u Gfun Z s ω|
            * ψ (fun i : Fin k => Z ω s (Fin.castLE hkn i)) ∂(sampleLaw n fIn W)
        ≤ (∫⁻ ω, ENNReal.ofReal (trkH2_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω
            * |trkH2_source φ N ν E k hkn α u Gfun Z s ω|
            * ψ (fun i : Fin k => Z ω s (Fin.castLE hkn i))) ∂(sampleLaw n fIn W)).toReal :=
          trkH4b_integral_le _ (ae_of_all _ hnn)
      _ ≤ (ENNReal.ofReal K * ∫⁻ ω, ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω)
          * ENNReal.ofReal (ψ (fun i : Fin k => Z ω s (Fin.castLE hkn i))) ∂(sampleLaw n fIn W)).toReal :=
          ENNReal.toReal_mono hne hL2
      _ = (ENNReal.ofReal K * ∫⁻ z, ENNReal.ofReal (ψ z) * ENNReal.ofReal (h z)
            ∂(volume : Measure (Fin k → Phase))).toReal := by rw [hdid]
      _ = (∫⁻ z, ENNReal.ofReal K * (ENNReal.ofReal (ψ z) * ENNReal.ofReal (h z))
            ∂(volume : Measure (Fin k → Phase))).toReal := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hd := trkH4b_dual (volume : Measure (Fin k → Phase)) (fun _ => (0 : Phase))
    hSloc hFloc htest
  filter_upwards [hd] with z hz
  calc ENNReal.ofReal (S z) ≤ ENNReal.ofReal (K * h z) := ENNReal.ofReal_le_ofReal hz
    _ = ENNReal.ofReal K * ENNReal.ofReal (h z) := ENNReal.ofReal_mul hK0

end VPFPChaos.Tracking.H4.Close
