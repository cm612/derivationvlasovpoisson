module

public import ChaosF.Gen.KernelRows
public import RepulsiveChaos.Likelihood.ProductTestProof

/-! # Part F, general velocity field: the piece kernels (`pc_*`)

General-`s` version of the piece-kernel part of `RepulsiveChaos/Likelihood/ProductTestProof.lean`.  `gen_pc_moment` results are
obtained from `pcCg_glz` as before. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Finset RepulsiveChaos

variable {T pad C c Cs : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ → Phase → Pos}

/-- Linearity of the centred kernel in a finite sum of forces. -/
theorem gen_centredS_sum (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {S : Finset ℕ} {K : Pos → Pos} {P : ℕ → Pos → Pos}
    (hK : ∀ x, K x = ∑ j ∈ S, P j x) (hP : ∀ j ∈ S, Continuous (P j))
    (hPodd : ∀ j ∈ S, ∀ x, P j (-x) = -P j x)
    (hPb : ∀ j ∈ S, ∃ M : ℝ, ∀ x, ‖P j x‖ ≤ M) (z z' : Phase) :
    centredS s f K t z z' = ∑ j ∈ S, centredS s f (P j) t z z' := by
  have hKo : ∀ x, K (-x) = -K x := fun x => by
    rw [hK, hK, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj => hPodd j hj x
  have hpair (a b : Phase) : pairS s K t a b = ∑ j ∈ S, pairS s (P j) t a b := by
    unfold pairS
    rw [hK, inner_sum]
  have hI (j : ℕ) (hj : j ∈ S) (a : Phase) : Integrable (fun b => pairS s (P j) t a b) (markLaw f t) := by
    obtain ⟨M, hM⟩ := hPb j hj
    exact gen_pair_integrable_right hf hs ht (P j) (hP j hj).measurable M hM a
  have hproj (a : Phase) : projS s f K t a = ∑ j ∈ S, projS s f (P j) t a := by
    unfold projS
    simp_rw [hpair]
    exact integral_finsetSum S fun j hj => hI j hj a
  have hmean : projMeanS s f K t = ∑ j ∈ S, projMeanS s f (P j) t := by
    unfold projMeanS
    simp_rw [hproj]
    refine integral_finsetSum S fun j hj => ?_
    obtain ⟨M, hM⟩ := hPb j hj
    exact gen_projS_integrable hf hs ht (P j) (hP j hj).measurable M hM
  rw [gen_centred_eq_pieces s f K hKo, hpair, hproj, hproj, hmean, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j hj => (gen_centred_eq_pieces s f (P j) (hPodd j hj) t z z').symm

/-- Replaces `pc_time_integral_sum`. -/
theorem gen_pc_time_integral_sum (hf : DensData T pad C c f) (hs : VelData T pad Cs s)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ) {t τ : ℝ}
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + τ) ⊆ paddedWindow T pad)
    {S : Finset ℕ} {K : Pos → Pos} {P : ℕ → Pos → Pos}
    (hK : ∀ x, K x = ∑ j ∈ S, P j x) (hP : ∀ j ∈ S, Continuous (P j))
    (hPodd : ∀ j ∈ S, ∀ x, P j (-x) = -P j x)
    (hPb : ∀ j ∈ S, ∃ M : ℝ, ∀ x, ‖P j x‖ ≤ M) {w : ℝ → ℝ} (hw : Continuous w) (z z' : Phase) :
    ∫ u in Icc (0:ℝ) τ, w u * centredS s f K (t + u) (φ (t + u) t z) (φ (t + u) t z') =
      ∑ j ∈ S, ∫ u in Icc (0:ℝ) τ,
        w u * centredS s f (P j) (t + u) (φ (t + u) t z) (φ (t + u) t z') := by
  have hW : ∀ u ∈ Icc (0:ℝ) τ, t + u ∈ paddedWindow T pad := fun u hu =>
    hcov ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hmap : MapsTo (fun u => t + u) (Icc (0:ℝ) τ) (paddedWindow T pad) := hW
  have hI (j : ℕ) (hj : j ∈ S) : IntegrableOn (fun u => w u *
      centredS s f (P j) (t + u) (φ (t + u) t z) (φ (t + u) t z')) (Icc (0:ℝ) τ) := by
    obtain ⟨M, hM⟩ := hPb j hj
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    have hG := gen_G_continuousOn hf hs (hP j hj) (hPodd j hj) hM hM0 hflow ht z z'
    exact (hw.continuousOn.mul (hG.comp (continuous_const.add continuous_id).continuousOn hmap)).integrableOn_Icc
  rw [← integral_finsetSum S hI]
  refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
  rw [gen_centredS_sum hf hs (hW u hu) hK hP hPodd hPb, Finset.mul_sum]

theorem gen_pc_shell_bound {T pad C c Cball CK r τ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) (hs : VelData T pad Cs s) (hb : 0 ≤ Cball) (hr : 0 < r) (hCK : 0 ≤ CK)
    {K : Pos → Pos} (hKc : Continuous K) (hKodd : ∀ x, K (-x) = -K x) (hKb : ∀ x, ‖K x‖ ≤ CK / r ^ 2)
    (hKs : ∀ x, Cball * r < ‖x‖ → K x = 0)
    {φ : ℝ → ℝ → Phase → Phase} {t : ℝ} (hcl : ∀ u : ℝ, t + tpClamp τ u ∈ paddedWindow T pad)
    (z : Phase) (q : Phase × ℝ) :
    ‖gen_shellFc s f K φ t τ z q‖ ≤
      2 * Cs * (1 + Cball) * (CK / r ^ 2) * 1 + 3 * gen_shellD Cs C c Cball CK r := by
  have h := gen_shell_centred_pt hf hs hb hr hCK hKc.measurable hKodd hKb hKs (hcl q.2)
    (φ (t + tpClamp τ q.2) t z) (φ (t + tpClamp τ q.2) t q.1)
  have hK0 : 0 ≤ 2 * Cs * (1 + Cball) * (CK / r ^ 2) := by
    have hC : 0 ≤ Cs := hs.C_nonneg (show t + tpClamp τ 0 ∈ paddedWindow T pad from hcl 0)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) (by linarith))
      (div_nonneg hCK (sq_nonneg r))
  have hite : (if ‖(φ (t + tpClamp τ q.2) t z).1 - (φ (t + tpClamp τ q.2) t q.1).1‖ ≤ Cball * r
      then min 1 (r + ‖(φ (t + tpClamp τ q.2) t z).2 - (φ (t + tpClamp τ q.2) t q.1).2‖)
      else 0) ≤ 1 := by
    split_ifs
    · exact min_le_left _ _
    · exact zero_le_one
  unfold gen_shellFc
  refine h.trans ?_
  have := mul_le_mul_of_nonneg_left hite hK0
  linarith

/-- The clamped, weighted kernel is jointly continuous and bounded. -/
theorem gen_pc_wshell_props {T pad C c Cball CK r τ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) (hs : VelData T pad Cs s) (hb : 0 ≤ Cball) (hr : 0 < r) (hCK : 0 ≤ CK)
    {K : Pos → Pos} (hKc : Continuous K) (hKodd : ∀ x, K (-x) = -K x)
    (hKb : ∀ x, ‖K x‖ ≤ CK / r ^ 2) (hKs : ∀ x, Cball * r < ‖x‖ → K x = 0)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ) {t : ℝ} (hτ : 0 < τ)
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + τ) ⊆ paddedWindow T pad)
    {w : ℝ → ℝ} (hw : Continuous w) (z : Phase) :
    Continuous (fun q : Phase × ℝ => w (tpClamp τ q.2) * gen_shellFc s f K φ t τ z q) ∧
    ∃ Bd : ℝ, ∀ q : Phase × ℝ, |w (tpClamp τ q.2) * gen_shellFc s f K φ t τ z q| ≤ Bd := by
  have hcl : ∀ u : ℝ, t + tpClamp τ u ∈ paddedWindow T pad := fun u =>
    hcov ⟨by linarith [(tpClamp_mem hτ.le u).1], by linarith [(tpClamp_mem hτ.le u).2]⟩
  have hM0 : 0 ≤ CK / r ^ 2 := div_nonneg hCK (sq_nonneg r)
  have hcont : Continuous (fun q : Phase × ℝ => w (tpClamp τ q.2)) :=
    hw.comp ((tpClamp_continuous τ).comp continuous_snd)
  refine ⟨hcont.mul (gen_shellFc_continuous hf hs hKc hKodd hKb hM0 hflow hτ ht hcov z), ?_⟩
  obtain ⟨Bw, hBw⟩ := (isCompact_Icc (a := (0:ℝ)) (b := τ)).exists_bound_of_continuousOn
    hw.continuousOn
  refine ⟨|Bw| * (2 * Cs * (1 + Cball) * (CK / r ^ 2) * 1 + 3 * gen_shellD Cs C c Cball CK r),
    fun q => ?_⟩
  have hclamp : tpClamp τ q.2 ∈ Icc (0:ℝ) τ := tpClamp_mem hτ.le q.2
  have hw1 : |w (tpClamp τ q.2)| ≤ |Bw| := by
    have h := hBw _ hclamp
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_abs_self Bw)
  have hs1 := gen_pc_shell_bound (φ := φ) hf hs hb hr hCK hKc hKodd hKb hKs hcl z q
  rw [Real.norm_eq_abs] at hs1
  rw [abs_mul]
  exact mul_le_mul hw1 hs1 (abs_nonneg _) (abs_nonneg _)

/-- Mean-zero of the weighted time integral: `∫ z' H z z' dμ_t = 0` for each `z`. -/
theorem gen_pc_centred_zero {T pad C c Cball CK r τ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) (hs : VelData T pad Cs s) (hb : 0 ≤ Cball) (hr : 0 < r) (hCK : 0 ≤ CK)
    {K : Pos → Pos} (hKc : Continuous K) (hKodd : ∀ x, K (-x) = -K x)
    (hKb : ∀ x, ‖K x‖ ≤ CK / r ^ 2) (hKs : ∀ x, Cball * r < ‖x‖ → K x = 0)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ) {t : ℝ} (hτ : 0 < τ)
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + τ) ⊆ paddedWindow T pad)
    (hmap : ∀ v ∈ paddedWindow T pad, (markLaw f t).map (φ v t) = markLaw f v)
    {w : ℝ → ℝ} (hw : Continuous w) (z : Phase) :
    ∫ z', (∫ u in Icc (0:ℝ) τ, w u * centredS s f K (t + u) (φ (t + u) t z)
      (φ (t + u) t z')) ∂(markLaw f t) = 0 := by
  haveI : IsProbabilityMeasure (markLaw f t) := gen_markLaw_prob hf ht
  haveI : IsFiniteMeasure (volume.restrict (Icc (0:ℝ) τ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  obtain ⟨hcont, Bd, hBd⟩ := gen_pc_wshell_props hf hs hb hr hCK hKc hKodd hKb hKs hflow hτ ht hcov hw z
  have hint : Integrable (fun q : Phase × ℝ => w (tpClamp τ q.2) * gen_shellFc s f K φ t τ z q)
      ((markLaw f t).prod (volume.restrict (Icc (0:ℝ) τ))) :=
    Integrable.mono' (integrable_const Bd) hcont.aestronglyMeasurable
      (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hBd q)
  have hfc : ∀ (z' : Phase) (u : ℝ), u ∈ Icc (0:ℝ) τ →
      w (tpClamp τ u) * gen_shellFc s f K φ t τ z (z', u) =
        w u * centredS s f K (t + u) (φ (t + u) t z) (φ (t + u) t z') := by
    intro z' u hu
    dsimp only [gen_shellFc]
    rw [tpClamp_of_mem hu]
  have hinner : ∀ u ∈ Icc (0:ℝ) τ,
      ∫ z', (w (tpClamp τ u) * gen_shellFc s f K φ t τ z (z', u)) ∂(markLaw f t) = 0 := by
    intro u hu
    have hvW : t + u ∈ paddedWindow T pad := hcov ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hfun : (fun z' : Phase => w (tpClamp τ u) * gen_shellFc s f K φ t τ z (z', u)) =
        fun z' : Phase => w u * centredS s f K (t + u) (φ (t + u) t z) (φ (t + u) t z') :=
      funext fun z' => hfc z' u hu
    rw [hfun, integral_const_mul,
      gen_centred_transport_zero hf hs hKc hKodd (B := CK / r ^ 2) (div_nonneg hCK (sq_nonneg r))
        hKb hflow ht hvW (hmap (t + u) hvW) (φ (t + u) t z), mul_zero]
  have hsw : ∀ z' : Phase, ∫ u in Icc (0:ℝ) τ, w u * centredS s f K (t + u) (φ (t + u) t z)
      (φ (t + u) t z') = ∫ u in Icc (0:ℝ) τ, w (tpClamp τ u) * gen_shellFc s f K φ t τ z (z', u) := by
    intro z'
    exact setIntegral_congr_fun measurableSet_Icc (fun u hu => (hfc z' u hu).symm)
  calc ∫ z', (∫ u in Icc (0:ℝ) τ, w u * centredS s f K (t + u) (φ (t + u) t z)
        (φ (t + u) t z')) ∂(markLaw f t)
      = ∫ z', (∫ u in Icc (0:ℝ) τ, w (tpClamp τ u) * gen_shellFc s f K φ t τ z (z', u))
          ∂(markLaw f t) := integral_congr_ae (ae_of_all _ hsw)
    _ = ∫ u, (∫ z', (w (tpClamp τ u) * gen_shellFc s f K φ t τ z (z', u)) ∂(markLaw f t))
          ∂(volume.restrict (Icc (0:ℝ) τ)) := integral_integral_swap hint
    _ = ∫ u, (0:ℝ) ∂(volume.restrict (Icc (0:ℝ) τ)) := integral_congr_ae
          (ae_restrict_of_forall_mem measurableSet_Icc fun u hu => hinner u hu)
    _ = 0 := by simp

/-- The weighted time integral of the centred score of one piece (no charge factor). -/
noncomputable def gen_pcI (s : ℝ → Phase → Pos) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (P : Pos → Pos)
    (t τ : ℝ) (w : ℝ → ℝ) (z z' : Phase) : ℝ :=
  ∫ u in Icc (0:ℝ) τ, w u * centredS s f P (t + u) (φ (t + u) t z) (φ (t + u) t z')

/-- The constant of the shell estimate for the pieces (`Cball = 8`, `CK = 1`). -/
noncomputable def gen_pcB (Cs C c Cvis : ℝ) : ℝ :=
  2 * |Cs| * (1 + 8) * 1 * Cvis + 7 * gen_shellK2 Cs C c 8 1 + 1

theorem gen_pc_piece_bounds {T pad C c Cvis τ r t : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {P : Pos → Pos} (hPc : Continuous P)
    (hPodd : ∀ x, P (-x) = -P x) (hPb : ∀ x, ‖P x‖ ≤ 1 / r ^ 2)
    (hPs : ∀ x, 8 * r < ‖x‖ → P x = 0)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ)
    (hmap : ∀ v ∈ paddedWindow T pad, (markLaw f t).map (φ v t) = markLaw f v)
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + τ) ⊆ paddedWindow T pad)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hr : 0 < r) (hrτ : r ≤ τ) (hCvis : 0 < Cvis)
    (hV : ∀ z z' : Phase, (∫ u in Icc 0 τ, (if ‖(φ (t + u) t z).1 - (φ (t + u) t z').1‖ ≤ 8 * r
        then min 1 (r + ‖(φ (t + u) t z).2 - (φ (t + u) t z').2‖) else 0)) ≤ Cvis * r)
    (N : ℕ) (hN : 1 ≤ N) {w : ℝ → ℝ} (hw : Continuous w) (hw1 : ∀ u ∈ Icc (0:ℝ) τ, |w u| ≤ 1) :
    Measurable (Function.uncurry (gen_pcI s f φ P t τ w)) ∧
    (∀ z z', gen_pcI s f φ P t τ w z z' = gen_pcI s f φ P t τ w z' z) ∧
    (∀ z, ∫ z', gen_pcI s f φ P t τ w z z' ∂(markLaw f t) = 0) ∧
    (∀ z z', |gen_pcI s f φ P t τ w z z'| ≤ gen_pcB Cs C c Cvis / r) ∧
    (∀ z, ∫ z', |gen_pcI s f φ P t τ w z z'| ∂(markLaw f t) ≤ gen_pcB Cs C c Cvis * τ * r) ∧
    (∀ z', ∫ z, |gen_pcI s f φ P t τ w z z'| ∂(markLaw f t) ≤ gen_pcB Cs C c Cvis * τ * r) := by
  haveI : IsProbabilityMeasure (markLaw f t) := gen_markLaw_prob hf ht
  have hKb1 : ∀ x, ‖P x‖ ≤ (1:ℝ) / r ^ 2 := hPb
  have hN' : (0:ℝ) < N := by
    have h0 : 0 < N := hN
    exact_mod_cast h0
  have hch : 0 < charge N := by
    unfold charge
    exact inv_pos.mpr hN'
  have hsf := gen_shell_final hf hs (by norm_num : (0:ℝ) < 8) (by norm_num : (0:ℝ) < 1) hCvis hflow hmap
    ht hcov hτ hτ1 hr hrτ hPc hPodd hPs hPb hV N w hw hw1
  have hpt : ∀ z z', |gen_pcI s f φ P t τ w z z'| ≤ gen_pcB Cs C c Cvis / r := by
    intro z z'
    have h : |charge N * gen_pcI s f φ P t τ w z z'| ≤
        (2 * |Cs| * (1 + 8) * 1 * Cvis + 7 * gen_shellK2 Cs C c 8 1 + 1) * charge N / r :=
      (hsf.1 z z')
    rw [abs_mul, abs_of_pos hch] at h
    have e : (2 * |Cs| * (1 + 8) * 1 * Cvis + 7 * gen_shellK2 Cs C c 8 1 + 1) * charge N / r
        = charge N * ((2 * |Cs| * (1 + 8) * 1 * Cvis + 7 * gen_shellK2 Cs C c 8 1 + 1) / r) := by ring
    rw [e] at h
    exact le_of_mul_le_mul_left h hch
  have hint : ∀ z, ∫ z', |gen_pcI s f φ P t τ w z z'| ∂(markLaw f t) ≤ gen_pcB Cs C c Cvis * τ * r := by
    intro z
    have h : ∫ z', |charge N * gen_pcI s f φ P t τ w z z'| ∂(markLaw f t) ≤
        (2 * |Cs| * (1 + 8) * 1 * Cvis + 7 * gen_shellK2 Cs C c 8 1 + 1) * charge N * τ * r :=
      (hsf.2 z).2
    simp only [abs_mul, abs_of_pos hch] at h
    rw [integral_const_mul] at h
    have e : (2 * |Cs| * (1 + 8) * 1 * Cvis + 7 * gen_shellK2 Cs C c 8 1 + 1) * charge N * τ * r
        = charge N * ((2 * |Cs| * (1 + 8) * 1 * Cvis + 7 * gen_shellK2 Cs C c 8 1 + 1) * τ * r) := by
      ring
    rw [e] at h
    exact le_of_mul_le_mul_left h hch
  have hsym : ∀ z z', gen_pcI s f φ P t τ w z z' = gen_pcI s f φ P t τ w z' z := by
    intro z z'
    unfold gen_pcI
    refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
    have hv : t + u ∈ paddedWindow T pad := hcov ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [gen_centred_symm s f _ hPodd]
  refine ⟨?_, hsym, ?_, hpt, hint, ?_⟩
  · exact gen_prim_measurable hf hs hPc hPodd (M := 1 / r ^ 2) hKb1 (by positivity) hflow hτ ht hcov hw
  · intro z
    exact gen_pc_centred_zero hf hs (by norm_num) hr (by norm_num) hPc hPodd hKb1 hPs hflow hτ ht hcov
      hmap hw z
  · intro z'
    have hcongr : ∫ z, |gen_pcI s f φ P t τ w z z'| ∂(markLaw f t) =
        ∫ z, |gen_pcI s f φ P t τ w z' z| ∂(markLaw f t) :=
      integral_congr_ae (ae_of_all _ fun z => by simp only [hsym z z'])
    rw [hcongr]
    exact hint z'

theorem gen_pc_pairSum_pieces {T pad C c τ t : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad C c f) (hs : VelData T pad Cs s)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ)
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + τ) ⊆ paddedWindow T pad)
    (hτ : 0 < τ) {N : ℕ} {K : Pos → Pos} {S : Finset ℕ} {P : ℕ → Pos → Pos}
    (hK : ∀ x, K x = ∑ j ∈ S, P j x) (hP : ∀ j ∈ S, Continuous (P j))
    (hPodd : ∀ j ∈ S, ∀ x, P j (-x) = -P j x)
    (hPb : ∀ j ∈ S, ∃ M : ℝ, ∀ x, ‖P j x‖ ≤ M) {w : ℝ → ℝ} (hw : Continuous w) (Z : Fin N → Phase) :
    pairSum Finset.univ
        (fun z z' => charge N * ∫ u in Icc (0:ℝ) τ,
          w u * centredS s f K (t + u) (φ (t + u) t z) (φ (t + u) t z')) Z =
      ∑ j ∈ S, (N : ℝ)⁻¹ * ∑ i, ∑ j' ∈ Finset.Ioi i, gen_pcI s f φ (P j) t τ w (Z i) (Z j') := by
  have h1 : ∀ z z' : Phase, charge N * (∫ u in Icc (0:ℝ) τ,
      w u * centredS s f K (t + u) (φ (t + u) t z) (φ (t + u) t z')) =
      ∑ j ∈ S, charge N * gen_pcI s f φ (P j) t τ w z z' := by
    intro z z'
    rw [gen_pc_time_integral_sum hf hs hflow ht hcov hK hP hPodd hPb hw z z', Finset.mul_sum]
    rfl
  unfold pairSum
  simp only [Finset.filter_lt_eq_Ioi, h1]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold charge
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

end ChaosF
