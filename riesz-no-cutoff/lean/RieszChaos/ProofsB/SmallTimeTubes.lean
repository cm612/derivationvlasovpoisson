module

public import RieszChaos.Setting.PathLossProfile
public import RieszChaos.Setting.Linearised
public import RieszChaos.Proofs.TbGrid4
public import RieszChaos.Proofs.TbFinal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Small-time strengthening of the tube lower bound

The frozen `lemma_tubes` only covers times `t ≥ m^{-1/2}`.  The proof of the
path-loss theorem applies it with `m ≈ N^α` at `t ≈ (log N)^{-1}`, so a
weaker lower time threshold is needed.  The proof of `tb_frob` only uses the
time lower bound through `log t ≥ -(1/2) log m`; replacing it by
`log t ≥ -(1/4) log m` (and adjusting the constant threshold from `4` to `2`)
gives the same Frobenius lower bound for all `t ≥ m^{-1/4}`.  The final
assembly `lemma_tubes_smallTime_proof` is copied from `lemma_tubes_proof`
with exactly this change.

This file is a partial deliverable: it isolates and proves the small-time
strengthening needed by the Gaussian path-loss proof, without touching the
frozen statements.
-/

@[expose] public section

open MeasureTheory Filter Topology Metric Set
open scoped InnerProduct InnerProductSpace RealInnerProductSpace ENNReal
open scoped Classical

namespace RieszChaos

/-- The weaker tube time threshold `m^{-1/4}`. -/
noncomputable def smallTubeStart (m : ℕ) : ℝ :=
  (m : ℝ) ^ (-(1 / 4 : ℝ))

lemma smallTubeStart_pos {m : ℕ} (hm : 1 ≤ m) : 0 < smallTubeStart m := by
  unfold smallTubeStart
  exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < m by omega)) _

lemma smallTubeStart_le_of_fourth_le {tStar : ℝ} (htS : 0 < tStar) {m : ℕ}
    (hm : (1 / tStar) ^ 4 ≤ (m : ℝ)) : smallTubeStart m ≤ tStar := by
  have htpos : 0 < 1 / tStar := one_div_pos.2 htS
  have hxpos : 0 < (1 / tStar) ^ 4 := pow_pos htpos 4
  have hle : (m : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ((1 / tStar) ^ 4) ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hxpos hm (by norm_num)
  have hcalc : ((1 / tStar) ^ 4) ^ (-(1 / 4 : ℝ)) = tStar := by
    rw [← Real.rpow_natCast (1 / tStar) 4]
    rw [← Real.rpow_mul htpos.le]
    have hprod : ((4 : ℕ) : ℝ) * (-(1 / 4 : ℝ)) = (-1 : ℝ) := by norm_num
    rw [hprod, Real.rpow_neg htpos.le, Real.rpow_one]
    field_simp
  unfold smallTubeStart
  rw [hcalc] at hle
  exact hle

variable {T : ℝ} {f : ℝ → Phase → ℝ} {D : LinearisedPropagatorData 2 T f}

/-- The Frobenius lower bound (brief File 4, `tb_frob`). -/
theorem tb_frob_small (h : PathLossProfile T f) (P : TbData D)
    (hJm : ∀ t ∈ Ioc 0 P.t₁, AEStronglyMeasurable
      (fun p : Phase × Phase => J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∀ t ∈ Icc ((m : ℝ) ^ (-(1 / 4 : ℝ))) P.t₁,
        c * t * Real.log m ≤
          ∑ a ∈ tbCentres R₀ m, ∑ b ∈ tbCentres R₀ m, (tbEntry D m t a b) ^ 2 := by
  obtain ⟨R₀, hR₀, hsub⟩ := tb_tbS_subset h P
  obtain ⟨cs, hcs, hscale⟩ := tb_scale_sum h P hR₀ hsub hJm
  have hlog16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  set L : ℝ := min P.c₁ (1 / 64) with hL
  have hLpos : 0 < L := lt_min P.hc₁ (by norm_num)
  have hLc1 : L ≤ P.c₁ := min_le_left _ _
  have hL64 : L ≤ 1 / 64 := min_le_right _ _
  set K : ℝ := max (4 / P.c₂) 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have hKc : 4 / P.c₂ ≤ K := le_max_left _ _
  have hKpos : 0 < K := by linarith
  have hc2K : 4 ≤ P.c₂ * K := by
    have e : P.c₂ * (4 / P.c₂) = 4 := by have := P.hc₂.ne'; field_simp
    have := mul_le_mul_of_nonneg_left hKc P.hc₂.le
    linarith
  set Yc : ℝ := 2 * (|Real.log K| + |Real.log L| + Real.log 16) with hYc
  refine ⟨R₀, hR₀, cs / (4 * Real.log 16),
    div_pos hcs (mul_pos (by norm_num) hlog16), ⌈Real.exp Yc⌉₊ + 1, ?_⟩
  intro m hm t ht
  have hm1 : 1 ≤ m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmexp : Real.exp Yc ≤ m := by
    have h1 : (⌈Real.exp Yc⌉₊ : ℝ) + 1 ≤ m := by exact_mod_cast hm
    have h2 := Nat.le_ceil (Real.exp Yc)
    linarith
  have hlogm : Yc ≤ Real.log m := by
    rw [← Real.log_exp Yc]; exact Real.log_le_log (Real.exp_pos _) hmexp
  have ht0 : 0 < t := lt_of_lt_of_le (Real.rpow_pos_of_pos hmR _) ht.1
  have ht_mem : t ∈ Ioc 0 P.t₁ := ⟨ht0, ht.2⟩
  have hlogt : -(1 / 4 : ℝ) * Real.log m ≤ Real.log t := by
    have e := Real.log_rpow hmR (-(1 / 4 : ℝ))
    rw [← e]
    exact Real.log_le_log (Real.rpow_pos_of_pos hmR _) ht.1
  set r0 : ℝ := K / m with hr0
  have hr0pos : 0 < r0 := div_pos hKpos hmR
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌊L * t / r0⌋₊ := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = Nat.log 16 N := ⟨_, rfl⟩
  have hxN : (N : ℝ) ≤ L * t / r0 := by rw [hN]; exact Nat.floor_le (by positivity)
  have hxN' : L * t / r0 < (N : ℝ) + 1 := by rw [hN]; exact Nat.lt_floor_add_one _
  -- admissibility of the scales `r_j = 16^j r0`, `j < J`
  have hadm : ∀ j < J, 0 < (16 : ℝ) ^ j * r0 ∧ (16 : ℝ) ^ j * r0 ≤ P.c₁ * t ∧
      (16 : ℝ) ^ j * r0 ≤ t / 64 ∧ 2 / (m : ℝ) ≤ P.c₂ * ((16 : ℝ) ^ j * r0) := by
    intro j hj
    have hNne : N ≠ 0 := by
      intro h0
      have : J = 0 := by rw [hJ, h0, Nat.log_zero_right]
      omega
    have hpow : 16 ^ (j + 1) ≤ N := by
      have h1 : 16 ^ (j + 1) ≤ 16 ^ J := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact le_trans h1 (by rw [hJ]; exact Nat.pow_log_le_self 16 hNne)
    have hpowR : (16 : ℝ) ^ (j + 1) ≤ N := by exact_mod_cast hpow
    have hNr : (N : ℝ) * r0 ≤ L * t := by
      have := mul_le_mul_of_nonneg_right hxN hr0pos.le
      rwa [div_mul_cancel₀ _ hr0pos.ne'] at this
    have hjr : (16 : ℝ) ^ j * r0 * 16 ≤ L * t := by
      have := mul_le_mul_of_nonneg_right hpowR hr0pos.le
      rw [pow_succ] at this
      nlinarith
    have hpos : 0 < (16 : ℝ) ^ j * r0 := by positivity
    have ht' : 0 < t := ht0
    have hLt1 : L * t ≤ P.c₁ * t := mul_le_mul_of_nonneg_right hLc1 ht0.le
    have hLt2 : L * t ≤ 1 / 64 * t := mul_le_mul_of_nonneg_right hL64 ht0.le
    refine ⟨hpos, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · have h1 : r0 ≤ (16 : ℝ) ^ j * r0 :=
        le_mul_of_one_le_left hr0pos.le (one_le_pow₀ (by norm_num))
      have h2 : 4 / (m : ℝ) ≤ P.c₂ * r0 := by
        rw [hr0, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hc2K hmR.le
      have h3 : 2 / (m : ℝ) ≤ 4 / (m : ℝ) := by gcongr; norm_num
      have h4 : P.c₂ * r0 ≤ P.c₂ * ((16 : ℝ) ^ j * r0) := mul_le_mul_of_nonneg_left h1 P.hc₂.le
      linarith
  have hdisj : ((Finset.range J : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun j => tbScaleSet R₀ P m t ((16 : ℝ) ^ j * r0)) := by
    have key : ∀ a b : ℕ, a < b → b < J →
        Disjoint (tbScaleSet R₀ P m t ((16 : ℝ) ^ a * r0))
          (tbScaleSet R₀ P m t ((16 : ℝ) ^ b * r0)) := by
      intro a b hab hbJ
      obtain ⟨ha1, ha2, ha3, ha4⟩ := hadm a (lt_trans hab hbJ)
      obtain ⟨hb1, hb2, hb3, hb4⟩ := hadm b hbJ
      have hpow : (16 : ℝ) ^ (a + 1) ≤ 16 ^ b := pow_le_pow_right₀ (by norm_num) hab
      have e : (16 : ℝ) ^ (a + 1) = 16 * 16 ^ a := by ring
      have hp16 : 0 < (16 : ℝ) ^ a * r0 := by positivity
      have e2 : (16 : ℝ) ^ (a + 1) * r0 = 16 * ((16 : ℝ) ^ a * r0) := by rw [e]; ring
      have e3 := mul_le_mul_of_nonneg_right hpow hr0pos.le
      exact tb_scale_disjoint R₀ P hm1 ht_mem ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ha4 hb4
        (by linarith)
    intro i hi j hj hij
    have hi' : i < J := Finset.mem_range.mp hi
    have hj' : j < J := Finset.mem_range.mp hj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact key i j hlt hj'
    · exact (key j i hlt hi').symm
  have hsub_prod : (Finset.range J).biUnion (fun j => tbScaleSet R₀ P m t ((16 : ℝ) ^ j * r0))
      ⊆ tbCentres R₀ m ×ˢ tbCentres R₀ m := by
    intro ab hab
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hab
    unfold tbScaleSet tbCountSet at hj
    exact (Finset.filter_subset _ _) hj
  have hbi : ∑ ab ∈ (Finset.range J).biUnion (fun j => tbScaleSet R₀ P m t ((16 : ℝ) ^ j * r0)),
      (tbEntry D m t ab.1 ab.2) ^ 2 =
      ∑ j ∈ Finset.range J, ∑ ab ∈ tbScaleSet R₀ P m t ((16 : ℝ) ^ j * r0),
        (tbEntry D m t ab.1 ab.2) ^ 2 := Finset.sum_biUnion hdisj
  have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_prod
    (f := fun ab : Phase × Phase => (tbEntry D m t ab.1 ab.2) ^ 2) (fun _ _ _ => sq_nonneg _)
  have hprod : ∑ a ∈ tbCentres R₀ m, ∑ b ∈ tbCentres R₀ m, (tbEntry D m t a b) ^ 2 =
      ∑ ab ∈ tbCentres R₀ m ×ˢ tbCentres R₀ m, (tbEntry D m t ab.1 ab.2) ^ 2 := by
    rw [Finset.sum_product]
  have hJsum : ∑ j ∈ Finset.range J, cs * t ≤
      ∑ j ∈ Finset.range J, ∑ ab ∈ tbScaleSet R₀ P m t ((16 : ℝ) ^ j * r0),
        (tbEntry D m t ab.1 ab.2) ^ 2 :=
    Finset.sum_le_sum fun j hj => by
      obtain ⟨ha1, ha2, ha3, ha4⟩ := hadm j (Finset.mem_range.mp hj)
      exact hscale m hm1 t ht_mem _ ha1 ha2 ha3 ha4
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hJsum
  -- the logarithmic count of scales
  have hLt : 0 < L * t := mul_pos hLpos ht0
  have hlt16 : L * t / r0 < (16 : ℝ) ^ (J + 1) := by
    have h1 : N < 16 ^ (Nat.log 16 N).succ := Nat.lt_pow_succ_log_self (by norm_num) N
    rw [← hJ] at h1
    have h2 : (N : ℝ) + 1 ≤ (16 : ℝ) ^ (J + 1) := by
      have : N + 1 ≤ 16 ^ (J + 1) := h1
      exact_mod_cast this
    linarith [hxN']
  have hlog1 : Real.log (L * t / r0) < ((J : ℝ) + 1) * Real.log 16 := by
    have := Real.log_lt_log (div_pos hLt hr0pos) hlt16
    rw [Real.log_pow] at this
    push_cast at this
    exact this
  have hlog2 : Real.log (L * t / r0) = Real.log L + Real.log t + Real.log m - Real.log K := by
    have e : L * t / r0 = L * t * m / K := by
      rw [hr0]; field_simp
    have hLtm : L * t * m ≠ 0 := (mul_pos hLt hmR).ne'
    rw [e, Real.log_div hLtm hKpos.ne', Real.log_mul hLt.ne' hmR.ne',
      Real.log_mul hLpos.ne' ht0.ne']
  have hlogsum : (1 / 4 : ℝ) * Real.log m ≤ (J : ℝ) * Real.log 16 := by
    have h1 := hlog1
    rw [hlog2] at h1
    have hA := le_abs_self (Real.log K)
    have hB := neg_le_abs (Real.log L)
    have hC : |Real.log K| + |Real.log L| + Real.log 16 ≤ (1 / 2 : ℝ) * Real.log m := by
      have : Yc ≤ Real.log m := hlogm
      rw [hYc] at this
      linarith
    linarith [hlogt, hA, hB, hC, h1]
  have hlogm4 : Real.log m ≤ 4 * ((J : ℝ) * Real.log 16) := by linarith [hlogsum]
  have hcoef : 0 ≤ cs / (4 * Real.log 16) * t :=
    mul_nonneg (div_nonneg hcs.le (mul_pos (by norm_num) hlog16).le) ht0.le
  calc cs / (4 * Real.log 16) * t * Real.log m
      ≤ cs / (4 * Real.log 16) * t * (4 * ((J : ℝ) * Real.log 16)) :=
        mul_le_mul_of_nonneg_left hlogm4 hcoef
    _ = (J : ℝ) * (cs * t) := by
        have := hlog16.ne'
        field_simp
    _ ≤ ∑ j ∈ Finset.range J, ∑ ab ∈ tbScaleSet R₀ P m t ((16 : ℝ) ^ j * r0),
        (tbEntry D m t ab.1 ab.2) ^ 2 := hJsum
    _ = ∑ ab ∈ (Finset.range J).biUnion (fun j => tbScaleSet R₀ P m t ((16 : ℝ) ^ j * r0)),
        (tbEntry D m t ab.1 ab.2) ^ 2 := hbi.symm
    _ ≤ ∑ ab ∈ tbCentres R₀ m ×ˢ tbCentres R₀ m, (tbEntry D m t ab.1 ab.2) ^ 2 := hle1
    _ = ∑ a ∈ tbCentres R₀ m, ∑ b ∈ tbCentres R₀ m, (tbEntry D m t a b) ^ 2 := hprod.symm

/-- Final assembly of `lemma_tubes`. -/
theorem lemma_tubes_smallTime_proof {T : ℝ} {f : ℝ → Phase → ℝ}
    (hprofile : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    ∃ (m0 : ℕ) (c tStar C6 : ℝ) (Cj : ℕ → ℝ),
      2 ≤ m0 ∧ 0 < c ∧ 0 < tStar ∧ tStar ≤ T ∧
      smallTubeStart m0 ≤ tStar ∧ 0 < C6 ∧ (∀ j : ℕ, 0 < Cj j) ∧
      ∀ m : ℕ, m0 ≤ m →
        ∃ (l : ℕ) (φ : Fin l → Phase → ℝ)
          (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)),
          (l : ℝ) ≤ C6 * (m : ℝ) ^ 6 ∧
          Orthonormal ℝ
            (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)) ∧
          (∀ j : ℕ, ∀ a : Fin l,
            tubeCbNorm j (φ a) ≤ ENNReal.ofReal (Cj j * (m : ℝ) ^ (3 + j))) ∧
          ∀ (choice : TubeOperatorChoice) (t : ℝ),
            smallTubeStart m ≤ t → t ≤ tStar →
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
  obtain ⟨R₀, hR₀, cF, hcF, m₂, hfrob_small⟩ := tb_frob_small hprofile P hJm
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
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈(1 / tStar) ^ 4⌉₊ := ⟨_, rfl⟩
  have hMle : (1 / tStar) ^ 4 ≤ (M : ℝ) := by rw [hM]; exact Nat.le_ceil _
  obtain ⟨m0, hm0⟩ : ∃ m0 : ℕ, m0 = max (max m0f m₂) (max 2 M) := ⟨_, rfl⟩
  refine ⟨m0, c1 / 4, tStar, C6, Cj, by omega, div_pos hc1pos (by norm_num), hTS0, hleT, ?_, hC6, hCj, ?_⟩
  · have hMm : (M : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast (show M ≤ m0 by omega)
    exact smallTubeStart_le_of_fourth_le hTS0 (le_trans hMle hMm)
  intro m hm
  have hm2 : 2 ≤ m := by omega
  obtain ⟨l, φ, hφ, hl, horth, hcb, hX⟩ := hfam m (by omega)
  refine ⟨l, φ, hφ, hl, horth, hcb, ?_⟩
  intro choice t ht0 htS'
  have htpos : 0 < t := lt_of_lt_of_le (smallTubeStart_pos (by omega)) ht0
  have htT : t ≤ T := htS'.trans hleT
  have htP : t ≤ P.t₁ := htS'.trans hleP
  have ht1 : t ≤ 1 := htS'.trans htS1
  have htI : t ∈ profileTimeInterval T := by
    unfold profileTimeInterval; exact ⟨htpos.le, by linarith⟩
  have htIcc : t ∈ Set.Icc (0 : ℝ) T := ⟨htpos.le, htT⟩
  have hIcc : t ∈ Set.Icc ((m : ℝ) ^ (-(1 / 4 : ℝ))) P.t₁ := ⟨ht0, htP⟩
  -- lower bound for the `-J_t` matrix sum at time t
  have hJ' : c1 * t * Real.log (m : ℝ) ≤
      tubeMatrixSqSum (tubeOperator D.Tfam D.Ufam TubeOperatorChoice.negJ t)
        (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)) := by
    have h1 := hlow m (by omega) t htpos.le htI
    have h2 := hX (tubeOperator D.Tfam D.Ufam TubeOperatorChoice.negJ t)
    have h3 := hfrob_small m (by omega) t hIcc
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
