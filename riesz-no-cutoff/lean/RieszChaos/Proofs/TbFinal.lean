module

public import RieszChaos.Proofs.TbFamily
public import RieszChaos.Proofs.TbGrid4
public import RieszChaos.Proofs.TbGrid2
public import RieszChaos.Proofs.TbGram
public import RieszChaos.Proofs.TbGram2
public import RieszChaos.Proofs.TbGrid
public import RieszChaos.Proofs.TbLink3
public import RieszChaos.Proofs.TbMeas
public import RieszChaos.Proofs.TbVol
public import RieszChaos.Proofs.TbThree
public import RieszChaos.ProofsB.SchattenClosure

/-!
# `lemma_tubes_proof`: the final assembly of `lemma_tubes` (brief Part B)

Inputs: `tb_family` (orthonormal centred family at the cube centres), `tb_frob`
(Frobenius lower bound `c t log m` for the `tbEntry` matrix), `tb_link` (matrix entries of
`J_t` in the normalised bumps), `tb_bumpSq_upper/lower` (denominators), `lemma_schatten_c2`
(Hilbert–Schmidt remainders `≤ C t²`), and `tb_three_restricted` (three-choice absorption).

Constants: `dp = (F+1) tbW²/64 + 1` bounds all denominators `tbDen`, `c1 = dp⁻² cF`,
`s = min 1 (c1 log 2 / (4 (C²+1)))`, `tStar = min (min t₁ T) s`, final constant `c1/4`.
-/

@[expose] public section

open MeasureTheory Filter Topology Metric Set
open scoped InnerProduct InnerProductSpace RealInnerProductSpace ENNReal
open scoped Classical

namespace RieszChaos

variable {T : ℝ} {f : ℝ → Phase → ℝ}

/-- The tube start time `m^{-1/2}` is at most `tS` once `m ≥ (1/tS)²`. -/
lemma tb_start_le {tS : ℝ} (hS : 0 < tS) {m : ℕ} (hm : (1 / tS) ^ 2 ≤ (m : ℝ)) :
    tubeStartTime m ≤ tS := by
  have hpos : 0 < 1 / tS := one_div_pos.2 hS
  have hm0 : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (pow_pos hpos 2) hm
  have hs : 1 / tS ≤ Real.sqrt (m : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hm
    rwa [Real.sqrt_sq hpos.le] at h1
  unfold tubeStartTime
  rw [Real.rpow_neg hm0.le, ← Real.sqrt_eq_rpow]
  calc (Real.sqrt (m : ℝ))⁻¹ ≤ (1 / tS)⁻¹ := inv_anti₀ hpos hs
    _ = tS := by rw [one_div, inv_inv]

/-- The tube start time is positive for `m ≥ 1`. -/
lemma tb_start_pos {m : ℕ} (hm : 1 ≤ m) : 0 < tubeStartTime m := by
  unfold tubeStartTime
  exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < m by omega)) _

/-- Lower bound on the entries of a matrix against the normalised denominators. -/
lemma tb_sq_div_le {dp da db E : ℝ} (hdp : 0 < dp) (hda : 0 < da) (hdb : 0 < db)
    (hda' : da ≤ dp) (hdb' : db ≤ dp) :
    (1 / dp ^ 2) * E ^ 2 ≤ ((Real.sqrt da)⁻¹ * (Real.sqrt db)⁻¹ * E) ^ 2 := by
  have e1 : ((Real.sqrt da)⁻¹ * (Real.sqrt db)⁻¹ * E) ^ 2 =
      (Real.sqrt da ^ 2)⁻¹ * (Real.sqrt db ^ 2)⁻¹ * E ^ 2 := by ring
  rw [e1, Real.sq_sqrt hda.le, Real.sq_sqrt hdb.le]
  have hA : dp⁻¹ ≤ da⁻¹ := inv_anti₀ hda hda'
  have hB : dp⁻¹ ≤ db⁻¹ := inv_anti₀ hdb hdb'
  have hAB : dp⁻¹ * dp⁻¹ ≤ da⁻¹ * db⁻¹ :=
    mul_le_mul hA hB (inv_nonneg.2 hdp.le) (inv_nonneg.2 hda.le)
  have hsq : 1 / dp ^ 2 = dp⁻¹ * dp⁻¹ := by rw [one_div, sq, mul_inv]
  rw [hsq]
  exact mul_le_mul_of_nonneg_right hAB (sq_nonneg E)

/-- Final assembly of `lemma_tubes`. -/
theorem lemma_tubes_proof {T : ℝ} {f : ℝ → Phase → ℝ}
    (hprofile : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    ∃ (m0 : ℕ) (c tStar C6 : ℝ) (Cj : ℕ → ℝ),
      2 ≤ m0 ∧ 0 < c ∧ 0 < tStar ∧ tStar ≤ T ∧
      tubeStartTime m0 ≤ tStar ∧ 0 < C6 ∧ (∀ j : ℕ, 0 < Cj j) ∧
      ∀ m : ℕ, m0 ≤ m →
        ∃ (l : ℕ) (φ : Fin l → Phase → ℝ)
          (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)),
          (l : ℝ) ≤ C6 * (m : ℝ) ^ 6 ∧
          Orthonormal ℝ
            (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)) ∧
          (∀ j : ℕ, ∀ a : Fin l,
            tubeCbNorm j (φ a) ≤ ENNReal.ofReal (Cj j * (m : ℝ) ^ (3 + j))) ∧
          ∀ (choice : TubeOperatorChoice) (t : ℝ),
            tubeStartTime m ≤ t → t ≤ tStar →
            c * t * Real.log (m : ℝ) ≤
              tubeMatrixSqSum (tubeOperator D.Tfam D.Ufam choice t)
                (fun a : Fin l =>
                  centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)) := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  obtain ⟨P⟩ := tb_data_exists D hprofile
  -- Frobenius lower bound and the family
  have hJm : ∀ t ∈ Ioc 0 P.t₁, AEStronglyMeasurable
      (fun p : Phase × Phase => J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    fun t ht => tb_hJm hprofile D t ⟨ht.1, ht.2.trans P.ht₁T⟩
  obtain ⟨R₀, hR₀, cF, hcF, m₂, hfrob⟩ := tb_frob hprofile P hJm
  obtain ⟨m0f, C6, Cj, hm0f, hC6, hCj, hfam⟩ := tb_family hprofile R₀ hR₀
  -- Hilbert–Schmidt remainders
  obtain ⟨-, hR, -, C, hC0, -, hRbound⟩ :=
    lemma_schatten_c2 (α := 2) (T := T) (f := f) (by norm_num) le_rfl hprofile.toC2 D
  -- denominators of the normalised bumps
  obtain ⟨F, hF0, hFd⟩ := tb_density_upper hprofile (2 * R₀ + 5) (by linarith)
  obtain ⟨lo, hlo, hlod⟩ := tb_dens_lower hprofile (2 * R₀ + 7) (by linarith)
  have hlo1 : ∀ q ∈ closedBall (0 : Phase) (2 * R₀ + 5), lo ≤ f 0 q :=
    fun q hq => hlod q (closedBall_subset_closedBall (by linarith) hq)
  obtain ⟨dp, hdp⟩ : ∃ x : ℝ, x = (F + 1) * tbW ^ 2 / 64 + 1 := ⟨_, rfl⟩
  have hdp0 : 0 < dp := by
    have : 0 ≤ (F + 1) * tbW ^ 2 / 64 :=
      div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by norm_num)
    rw [hdp]; linarith
  have hden_up : ∀ m : ℕ, 1 ≤ m → ∀ a ∈ tbCentres R₀ m,
      tbDen (vlasovMeasure f 0) m a ≤ dp := by
    intro m hm a ha
    have hdens : ∀ q ∈ closedBall (0 : Phase) (2 * R₀ + 5), f 0 q ≤ F + 1 :=
      fun q hq => (hFd q hq).trans (by linarith)
    have h1 := tb_bumpSq_upper hprofile hR₀ (hi := F + 1) (by linarith) hdens hm
      (tb_centres_mem_ball hR₀ hm ha)
    have h2 : tbDen (vlasovMeasure f 0) m a = ∫ z, bumpAt m a z ^ 2 ∂(vlasovMeasure f 0) := rfl
    rw [h2, hdp]
    linarith
  have hden_pos : ∀ m : ℕ, 1 ≤ m → ∀ a ∈ tbCentres R₀ m,
      0 < tbDen (vlasovMeasure f 0) m a := by
    intro m hm a ha
    have h1 := tb_bumpSq_lower hprofile hR₀ hlo hlo1 hm (tb_centres_mem_ball hR₀ hm ha)
    have h2 : 0 < lo * tbW ^ 2 / 4096 :=
      div_pos (mul_pos hlo (pow_pos tbW_pos 2)) (by norm_num)
    have h3 : tbDen (vlasovMeasure f 0) m a = ∫ z, bumpAt m a z ^ 2 ∂(vlasovMeasure f 0) := rfl
    rw [h3]
    linarith
  -- the lower bound of the matrix sum of `-J_t`
  have hlow : ∀ m : ℕ, 1 ≤ m → ∀ t : ℝ, 0 ≤ t → t ∈ profileTimeInterval T →
      (1 / dp ^ 2) * ∑ a ∈ tbCentres R₀ m, ∑ b ∈ tbCentres R₀ m, (tbEntry D m t a b) ^ 2 ≤
        ∑ a ∈ tbCentres R₀ m, ∑ b ∈ tbCentres R₀ m,
          (⟪tbNormLp (vlasovMeasure f 0) m a,
            tubeOperator D.Tfam D.Ufam TubeOperatorChoice.negJ t
              (tbNormLp (vlasovMeasure f 0) m b)⟫_ℝ) ^ 2 := by
    intro m hm t ht0 htI
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun a ha => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun b hb => ?_)
    have hnegJ : tubeOperator D.Tfam D.Ufam TubeOperatorChoice.negJ t = -J_t D.Tfam t := rfl
    have hnegApp : ∀ x, (-J_t D.Tfam t) x = -(J_t D.Tfam t x) := fun x => rfl
    rw [hnegJ, hnegApp, inner_neg_right, neg_sq,
      tb_link hprofile D htI ht0 (m := m) a b]
    exact tb_sq_div_le hdp0 (hden_pos m hm a ha) (hden_pos m hm b hb)
      (hden_up m hm a ha) (hden_up m hm b hb)
  -- constants
  obtain ⟨c1, hc1⟩ : ∃ x : ℝ, x = 1 / dp ^ 2 * cF := ⟨_, rfl⟩
  have hc1pos : 0 < c1 := by
    rw [hc1]; exact mul_pos (one_div_pos.2 (pow_pos hdp0 2)) hcF
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨s, hs⟩ : ∃ x : ℝ, x = min 1 (c1 * Real.log 2 / (4 * (C ^ 2 + 1))) := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hs]
    exact lt_min one_pos (div_pos (mul_pos hc1pos hlog2) (by positivity))
  have hs1 : s ≤ 1 := by rw [hs]; exact min_le_left _ _
  have hsC : s ≤ c1 * Real.log 2 / (4 * (C ^ 2 + 1)) := by rw [hs]; exact min_le_right _ _
  have hCs : C ^ 2 * s ≤ c1 * Real.log 2 / 4 := by
    have h1 : C ^ 2 * s ≤ C ^ 2 * (c1 * Real.log 2 / (4 * (C ^ 2 + 1))) :=
      mul_le_mul_of_nonneg_left hsC (sq_nonneg C)
    have hC1 : C ^ 2 + 1 ≠ 0 := by positivity
    have h2 : C ^ 2 * (c1 * Real.log 2 / (4 * (C ^ 2 + 1))) =
        (c1 * Real.log 2 / 4) * (C ^ 2 / (C ^ 2 + 1)) := by
      field_simp
    have h3 : C ^ 2 / (C ^ 2 + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have h4 : 0 ≤ c1 * Real.log 2 / 4 :=
      div_nonneg (mul_nonneg hc1pos.le hlog2.le) (by norm_num)
    rw [h2] at h1
    exact h1.trans (mul_le_of_le_one_right h4 h3)
  obtain ⟨tStar, htS⟩ : ∃ x : ℝ, x = min (min P.t₁ T) s := ⟨_, rfl⟩
  have hTpos : 0 < T := P.ht₁.trans_le P.ht₁T
  have hTS0 : 0 < tStar := by
    rw [htS]; exact lt_min (lt_min P.ht₁ hTpos) hs0
  have hleP : tStar ≤ P.t₁ := by rw [htS]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hleT : tStar ≤ T := by rw [htS]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hleS : tStar ≤ s := by rw [htS]; exact min_le_right _ _
  have htS1 : tStar ≤ 1 := hleS.trans hs1
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈(1 / tStar) ^ 2⌉₊ := ⟨_, rfl⟩
  have hMle : (1 / tStar) ^ 2 ≤ (M : ℝ) := by rw [hM]; exact Nat.le_ceil _
  obtain ⟨m0, hm0⟩ : ∃ m0 : ℕ, m0 = max (max m0f m₂) (max 2 M) := ⟨_, rfl⟩
  refine ⟨m0, c1 / 4, tStar, C6, Cj, by omega, div_pos hc1pos (by norm_num), hTS0, hleT, ?_, hC6, hCj, ?_⟩
  · apply tb_start_le hTS0
    have hMm : (M : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast (show M ≤ m0 by omega)
    linarith
  intro m hm
  have hm2 : 2 ≤ m := by omega
  obtain ⟨l, φ, hφ, hl, horth, hcb, hX⟩ := hfam m (by omega)
  refine ⟨l, φ, hφ, hl, horth, hcb, ?_⟩
  intro choice t ht0 htS'
  have htpos : 0 < t := lt_of_lt_of_le (tb_start_pos (by omega)) ht0
  have htT : t ≤ T := htS'.trans hleT
  have htP : t ≤ P.t₁ := htS'.trans hleP
  have ht1 : t ≤ 1 := htS'.trans htS1
  have htI : t ∈ profileTimeInterval T := by
    unfold profileTimeInterval; exact ⟨htpos.le, by linarith⟩
  have htIcc : t ∈ Set.Icc (0 : ℝ) T := ⟨htpos.le, htT⟩
  have hIcc : t ∈ Set.Icc ((m : ℝ) ^ (-(1 / 2 : ℝ))) P.t₁ := ⟨ht0, htP⟩
  -- lower bound for the `-J_t` matrix sum at time t
  have hJ' : c1 * t * Real.log (m : ℝ) ≤
      tubeMatrixSqSum (tubeOperator D.Tfam D.Ufam TubeOperatorChoice.negJ t)
        (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)) := by
    have h1 := hlow m (by omega) t htpos.le htI
    have h2 := hX (tubeOperator D.Tfam D.Ufam TubeOperatorChoice.negJ t)
    have h3 := hfrob m (by omega) t hIcc
    have hdp2 : 0 ≤ 1 / dp ^ 2 := by positivity
    calc c1 * t * Real.log (m : ℝ) = (1 / dp ^ 2) * (cF * t * Real.log (m : ℝ)) := by
          rw [hc1]; ring
      _ ≤ (1 / dp ^ 2) * ∑ a ∈ tbCentres R₀ m, ∑ b ∈ tbCentres R₀ m,
            (tbEntry D m t a b) ^ 2 := mul_le_mul_of_nonneg_left h3 hdp2
      _ ≤ _ := h1
      _ ≤ _ := h2
  -- absorption of the three choices at time t
  have hthr := tb_three_restricted D
    (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)) horth hm2 hc1pos
    htIcc hJ' (hR t htIcc).1 (hR t htIcc).2 C hC0 (hRbound t htIcc) choice
  -- the Hilbert–Schmidt error is absorbed: C² t⁴ ≤ (1/4) c1 t log m
  have hlogm : Real.log 2 ≤ Real.log (m : ℝ) :=
    Real.log_le_log two_pos (by exact_mod_cast hm2)
  have ht3 : t ^ 3 ≤ s := (pow_le_of_le_one htpos.le ht1 (by norm_num)).trans (htS'.trans hleS)
  have h3' : C ^ 2 * t ^ 3 ≤ c1 * Real.log (m : ℝ) / 4 := by
    have h5 : C ^ 2 * t ^ 3 ≤ C ^ 2 * s := mul_le_mul_of_nonneg_left ht3 (sq_nonneg C)
    have h6 : c1 * Real.log 2 ≤ c1 * Real.log (m : ℝ) :=
      mul_le_mul_of_nonneg_left hlogm hc1pos.le
    linarith [hCs]
  have hfin : C ^ 2 * t ^ 4 ≤ (1 / 4) * c1 * t * Real.log (m : ℝ) := by
    calc C ^ 2 * t ^ 4 = (C ^ 2 * t ^ 3) * t := by ring
      _ ≤ (c1 * Real.log (m : ℝ) / 4) * t := mul_le_mul_of_nonneg_right h3' htpos.le
      _ = (1 / 4) * c1 * t * Real.log (m : ℝ) := by ring
  have hkey : c1 / 4 * t * Real.log (m : ℝ) =
      (1 / 2) * c1 * t * Real.log (m : ℝ) - (1 / 4) * c1 * t * Real.log (m : ℝ) := by ring
  rw [hkey]
  linarith [hthr, hfin]

end RieszChaos
