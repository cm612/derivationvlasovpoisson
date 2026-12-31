module

public import RieszChaos.ProofsB.Cut.MixSymbolKernel
public import RieszChaos.ProofsB.Cut.MixJetShellField

/-! # Jets of the shell kernel of a mixture trial with a general symbol -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter RieszChaos.Proofs
open scoped InnerProductSpace ContDiff

/-- The bounds of the symbol which the kernel estimates use. -/
def cut_mix_symbol_jets (D : CutTrial) (η : ℝ) : Prop :=
  ∃ S ≥ 0, ∀ N ≥ 2, ∀ t ∈ profileTimeInterval D.T,
    ContDiff ℝ 3 (D.a N t) ∧ ∀ m ≤ 3, ∀ z, ‖iteratedFDeriv ℝ m (D.a N t) z‖ ≤ S*(N:ℝ)^η

/-- The coordinate projection has norm at most one. -/
theorem cut_proj_norm_le (j : Fin 3) : ‖EuclideanSpace.proj (𝕜 := ℝ) j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
  have e : EuclideanSpace.proj (𝕜 := ℝ) j x = x j := by simp
  rw [e, one_mul, Real.norm_eq_abs]
  exact (PiLp.norm_apply_le x j).trans' (le_of_eq rfl)

theorem cut_coord_le (j : Fin 3) (x : Pos) : ‖x j‖ ≤ ‖x‖ := PiLp.norm_apply_le x j

/-- Bounded-by-bracket integrability and the spatial marginal of a signed density. -/
theorem cut_spatial_of_bracket {A : ℝ} (hA : 0 ≤ A) :
    ∃ B ≥ 0, ∀ h : Phase → ℝ, Measurable h →
      (∀ z, |h z| ≤ A * japaneseBracket z ^ (-(8:ℝ))) →
      Integrable h ∧ Integrable (fun x : Pos => ∫ v : Pos, h (x, v)) ∧
        ∀ x : Pos, ‖∫ v : Pos, h (x, v)‖ ≤ B := by
  let W := fun v : Pos => A * (1 + ‖v‖ ^ 2) ^ (-(4:ℝ))
  have hW : Integrable W := s2_integrable_vel_majorant.const_mul A
  refine ⟨∫ v, W v, integral_nonneg (fun v => by dsimp [W]; positivity), ?_⟩
  intro h hm hb
  have hint : Integrable h := by
    refine ((pr_jb_rpow_integrable (r := 8) (by norm_num)).const_mul A).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    exact hb z
  have hs : Integrable (fun x : Pos => ∫ v : Pos, h (x, v)) := by
    rw [Measure.volume_eq_prod] at hint
    exact hint.integral_prod_left
  refine ⟨hint, hs, fun x => norm_integral_le_of_norm_le hW (ae_of_all _ fun v => ?_)⟩
  rw [Real.norm_eq_abs]
  apply cut_symbol_decay_velocity (x := x) (v := v) hA
  have h8 := hb (x, v)
  have hp := japaneseBracket_pos (x, v)
  have e : japaneseBracket (x, v) ^ (-(8:ℝ)) = (japaneseBracket (x, v) ^ 8)⁻¹ := by
    rw [Real.rpow_neg hp.le, show (8:ℝ) = ((8:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  rw [e, ← div_eq_mul_inv] at h8
  simpa only [mul_comm] using (le_div_iff₀ (pow_pos hp 8)).mp h8

/-- The integral against the density of a real function of the phase point. -/
theorem cut_slice_real {f : ℝ → Phase → ℝ} {s : ℝ}
    (hf : Measurable (f s)) (hn : ∀ z, 0 ≤ f s z) (g : Phase → ℝ) :
    ∫ z, g z ∂vlasovMeasure f s = ∫ z, f s z • g z := by
  unfold vlasovMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g]
  simp_rw [ENNReal.toReal_ofReal (hn _)]

/-- Fubini for a signed density against a bounded function of the position. -/
theorem cut_fubini_signed (h : Phase → ℝ) (hm : Measurable h) (hh : Integrable h)
    {G : Pos → ℝ} (hG : Continuous G) {M : ℝ} (hM : ∀ y, ‖G y‖ ≤ M) :
    ∫ z : Phase, h z * G (position z) = ∫ y : Pos, (∫ v : Pos, h (y, v)) * G y := by
  have hint : Integrable (fun z : Phase => h z * G (position z)) volume := by
    refine (hh.norm.mul_const M).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (hm.mul (hG.measurable.comp measurable_fst)).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod _ hint]
  congr 1
  funext y
  show ∫ v : Pos, h (y, v) * G y = _
  rw [integral_mul_const]

/-- One coordinate of the symbol times the density, normalised by `(N^η)⁻¹`; zero for `N < 2`. -/
noncomputable def cut_mix_fj (D : CutTrial) (η : ℝ) (j : Fin 3) (N : ℕ) (t : ℝ) (z : Phase) : ℝ :=
  if 2 ≤ N then ((N:ℝ)^η)⁻¹ * (D.a N t z) j * D.F N t z else 0

theorem cut_mix_fj_bound (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {η : ℝ}
    (hs : cut_mix_symbol_jets D η) :
    ∃ A ≥ 0, ∀ N : ℕ, ∀ t ∈ profileTimeInterval D.T, ∀ j : Fin 3, ∀ z : Phase,
      |cut_mix_fj D η j N t z| ≤ A * japaneseBracket z ^ (-(8:ℝ)) := by
  obtain ⟨S, hS0, hSb⟩ := id hs
  obtain ⟨C', hC'0, hC'⟩ := cut_mix_density_bracket D hm 8
  refine ⟨S * C', mul_nonneg hS0 hC'0, fun N t ht j z => ?_⟩
  have hb : 0 ≤ japaneseBracket z ^ (-(8:ℝ)) := Real.rpow_nonneg (japaneseBracket_pos z).le _
  by_cases hN : 2 ≤ N
  · have h2 : (2:ℝ) ≤ N := by exact_mod_cast hN
    have hp : 0 < (N:ℝ)^η := Real.rpow_pos_of_pos (by linarith) η
    have ha : ‖D.a N t z‖ ≤ S * (N:ℝ)^η := by
      have := (hSb N hN t ht).2 0 (by norm_num) z
      rwa [norm_iteratedFDeriv_zero] at this
    have hcoord : |D.a N t z j| ≤ S * (N:ℝ)^η := by
      have := cut_coord_le j (D.a N t z)
      rw [Real.norm_eq_abs] at this
      linarith
    have hF := hC' N t ht z
    have hF8 : D.F N t z ≤ C' * japaneseBracket z ^ (-(8:ℝ)) := by
      simpa only [Nat.cast_ofNat] using hF.2
    unfold cut_mix_fj
    rw [if_pos hN, abs_mul, abs_mul, abs_inv, abs_of_pos hp, abs_of_nonneg hF.1]
    have h1 : ((N:ℝ)^η)⁻¹ * |D.a N t z j| ≤ S := by
      rw [inv_mul_le_iff₀ hp, mul_comm]
      exact hcoord
    calc ((N:ℝ)^η)⁻¹ * |D.a N t z j| * D.F N t z ≤ S * (C' * japaneseBracket z ^ (-(8:ℝ))) :=
          mul_le_mul h1 hF8 hF.1 hS0
      _ = S * C' * japaneseBracket z ^ (-(8:ℝ)) := by ring
  · unfold cut_mix_fj
    rw [if_neg hN, abs_zero]
    positivity

theorem cut_mix_fj_measurable (D : CutTrial) {η : ℝ} (hs : cut_mix_symbol_jets D η) (j : Fin 3)
    (N : ℕ) (t : ℝ) (ht : t ∈ profileTimeInterval D.T) : Measurable (cut_mix_fj D η j N t) := by
  by_cases hN : 2 ≤ N
  · obtain ⟨S, -, hSb⟩ := id hs
    have hac : Continuous (D.a N t) := (hSb N hN t ht).1.continuous
    have hF : Measurable (D.F N t) := D.meas N (by omega) t ht
    have hc : Measurable (fun z : Phase => D.a N t z j) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hac).measurable
    unfold cut_mix_fj
    simp only [if_pos hN]
    exact (measurable_const.mul hc).mul hF
  · unfold cut_mix_fj
    simp only [if_neg hN]
    exact measurable_const

theorem cut_mix_G_field (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {η : ℝ}
    (hs : cut_mix_symbol_jets D η) {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : t ∈ profileTimeInterval D.T) (x : Pos) :
    cut_mix_G D r N t x = ∑ j : Fin 3, (-((N:ℝ)^η)) *
      (shellRieszField D.α D.χ r (cut_mix_fj D η j N) t x) j := by
  obtain ⟨A, hA0, hAb⟩ := cut_mix_fj_bound D hm hs
  obtain ⟨S, hS0, hSb⟩ := id hs
  obtain ⟨C', hC'0, hC'⟩ := cut_mix_density_bracket D hm 8
  have hN1 : 1 ≤ N := by omega
  have hac : Continuous (D.a N t) := (hSb N hN t ht).1.continuous
  have hFm : Measurable (D.F N t) := D.meas N hN1 t ht
  have hFn : ∀ z, 0 ≤ D.F N t z := fun z => (hC' N t ht z).1
  have h2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < (N:ℝ)^η := Real.rpow_pos_of_pos (by linarith) η
  obtain ⟨CK, hCK0, hCK⟩ := mthree_kernel_jet_bounds (α := D.α) D.hχ 0
  have hKb : ∀ y : Pos, ‖shellRieszKernel D.α D.χ r y‖ ≤ CK * r ^ (-D.α - ((0:ℕ):ℝ)) := by
    intro y
    have h := hCK r hr 0 le_rfl y
    rw [norm_iteratedFDeriv_zero] at h
    refine h.trans ?_
    have h01 : (if ‖y‖ ≤ 2 * r then (1:ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    calc CK * r ^ (-D.α - ((0:ℕ):ℝ)) * (if ‖y‖ ≤ 2 * r then (1:ℝ) else 0)
        ≤ CK * r ^ (-D.α - ((0:ℕ):ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left h01 (mul_nonneg hCK0 (Real.rpow_nonneg hr.le _))
      _ = _ := mul_one _
  obtain ⟨Kb, hKb0, hKb'⟩ : ∃ Kb : ℝ, 0 ≤ Kb ∧ ∀ y : Pos, ‖shellRieszKernel D.α D.χ r y‖ ≤ Kb :=
    ⟨_, mul_nonneg hCK0 (Real.rpow_nonneg hr.le _), hKb⟩
  have hKc : Continuous (shellRieszKernel D.α D.χ r) :=
    (mthree_kernel_smooth (α := D.α) D.hχ hr).continuous
  have hinner : ∀ a v : Pos, ⟪a, v⟫_ℝ = ∑ j, a j * v j := fun a v => by
    simp [PiLp.inner_apply, mul_comm]
  have hexp : ∀ w : Phase, D.F N t w • ⟪D.a N t w, shellRieszKernel D.α D.χ r (position w - x)⟫_ℝ =
      ∑ j : Fin 3, (N:ℝ)^η * (cut_mix_fj D η j N t w *
        shellRieszKernel D.α D.χ r (position w - x) j) := by
    intro w
    rw [hinner, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold cut_mix_fj
    rw [if_pos hN]
    field_simp
  obtain ⟨B, hB0, hgen⟩ := cut_spatial_of_bracket hA0
  have hfint : ∀ j : Fin 3, Integrable (cut_mix_fj D η j N t) := fun j =>
    (hgen _ (cut_mix_fj_measurable D hs j N t ht) (fun z => hAb N t ht j z)).1
  have hKj : ∀ j : Fin 3, Measurable (fun w : Phase =>
      shellRieszKernel D.α D.χ r (position w - x) j) := fun j =>
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
      (hKc.comp (continuous_fst.sub continuous_const))).measurable
  have hG : ∀ j : Fin 3, Integrable (fun w : Phase =>
      cut_mix_fj D η j N t w * shellRieszKernel D.α D.χ r (position w - x) j) := by
    intro j
    refine ((hfint j).norm.mul_const Kb).mono' ?_ (ae_of_all _ fun w => ?_)
    · exact ((cut_mix_fj_measurable D hs j N t ht).mul (hKj j)).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((cut_coord_le j _).trans (hKb' _)) (norm_nonneg _)
  have hGc : ∀ j : Fin 3, Continuous (fun y : Pos => shellRieszKernel D.α D.χ r (y - x) j) :=
    fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
      (hKc.comp (continuous_id.sub continuous_const))
  have hGb : ∀ j : Fin 3, ∀ y : Pos, ‖shellRieszKernel D.α D.χ r (y - x) j‖ ≤ Kb := fun j y =>
    (cut_coord_le j _).trans (hKb' _)
  have hmain : cut_mix_G D r N t x = ∑ j : Fin 3, (N:ℝ)^η * ∫ y : Pos,
      (∫ v : Pos, cut_mix_fj D η j N t (y, v)) * shellRieszKernel D.α D.χ r (y - x) j := by
    rw [cut_mix_G, cut_slice_real hFm hFn]
    simp_rw [hexp]
    rw [integral_finsetSum _ (fun j _ => (hG j).const_mul _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
    congr 1
    have hfub := cut_fubini_signed (cut_mix_fj D η j N t) (cut_mix_fj_measurable D hs j N t ht)
      (hfint j) (G := fun y : Pos => shellRieszKernel D.α D.χ r (y - x) j) (hGc j) (M := Kb) (hGb j)
    beta_reduce at hfub
    exact hfub
  rw [hmain]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hρ := (hgen _ (cut_mix_fj_measurable D hs j N t ht) (fun z => hAb N t ht j z)).2.1
  have hint : Integrable (fun y : Pos =>
      (∫ v : Pos, cut_mix_fj D η j N t (y, v)) • shellRieszKernel D.α D.χ r (x - y)) := by
    refine (hρ.norm.mul_const Kb).mono' ?_ (ae_of_all _ fun y => ?_)
    · exact hρ.aestronglyMeasurable.smul
        (hKc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hKb' _) (norm_nonneg _)
  have e : ∀ v : Pos, EuclideanSpace.proj (𝕜 := ℝ) j v = v j := fun v => by simp
  have hsf : (shellRieszField D.α D.χ r (cut_mix_fj D η j N) t x) j =
      ∫ y : Pos, (∫ v : Pos, cut_mix_fj D η j N t (y, v)) *
        shellRieszKernel D.α D.χ r (x - y) j := by
    have h := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) j) hint
    calc (shellRieszField D.α D.χ r (cut_mix_fj D η j N) t x) j
        = EuclideanSpace.proj (𝕜 := ℝ) j (∫ y : Pos, spatialDensity (cut_mix_fj D η j N) t y •
            shellRieszKernel D.α D.χ r (x - y)) := by rw [e]; rfl
      _ = ∫ y : Pos, EuclideanSpace.proj (𝕜 := ℝ) j ((∫ v : Pos, cut_mix_fj D η j N t (y, v)) •
            shellRieszKernel D.α D.χ r (x - y)) := h.symm
      _ = _ := rfl
  rw [hsf]
  have hodd : ∀ y : Pos, shellRieszKernel D.α D.χ r (x - y) j =
      -shellRieszKernel D.α D.χ r (y - x) j := by
    intro y
    rw [← neg_sub x y, shl_shellRieszKernel_neg]
    simp
  have hneg : ∫ y : Pos, (∫ v : Pos, cut_mix_fj D η j N t (y, v)) *
      shellRieszKernel D.α D.χ r (x - y) j = -∫ y : Pos,
      (∫ v : Pos, cut_mix_fj D η j N t (y, v)) * shellRieszKernel D.α D.χ r (y - x) j := by
    rw [← integral_neg]
    congr 1
    funext y
    rw [hodd y]
    ring
  rw [hneg]
  ring

/-- The field term has the jets of a shell field. -/
theorem cut_mix_G_jets (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {η : ℝ}
    (hs : cut_mix_symbol_jets D η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N ≥ 2, ∀ r : ℝ, 0 < r → ∀ t ∈ profileTimeInterval D.T,
      ContDiff ℝ 4 (cut_mix_G D r N t) ∧ ∀ m : ℕ, m ≤ 3 → ∀ x : Pos,
        ‖iteratedFDeriv ℝ m (cut_mix_G D r N t) x‖ ≤ C*(N:ℝ)^η * r ^ (3 - D.α - (m : ℝ)) := by
  obtain ⟨A, hA0, hAb⟩ := cut_mix_fj_bound D hm hs
  obtain ⟨B, hB0, hgen⟩ := cut_spatial_of_bracket hA0
  have hjet : ∀ j : Fin 3, ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ r : ℝ, 0 < r →
      ∀ t ∈ profileTimeInterval D.T,
      ContDiff ℝ 4 (shellRieszField D.α D.χ r (cut_mix_fj D η j N) t) ∧ ∀ m : ℕ, m ≤ 3 →
        ∀ x : Pos, ‖iteratedFDeriv ℝ m (shellRieszField D.α D.χ r (cut_mix_fj D η j N) t) x‖ ≤
          C * r ^ (3 - D.α - (m : ℝ)) := fun j =>
    cut_mix_shell_field_jets_of_spatial hB0
      (fun N hN t ht => ⟨(hgen _ (cut_mix_fj_measurable D hs j N t ht)
        (fun z => hAb N t ht j z)).2.1,
        (hgen _ (cut_mix_fj_measurable D hs j N t ht) (fun z => hAb N t ht j z)).2.2⟩) D.hχ
  choose Cj hCj0 hCj using hjet
  refine ⟨∑ j, Cj j, Finset.sum_nonneg (fun j _ => hCj0 j), fun N hN r hr t ht => ?_⟩
  have h2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < (N:ℝ)^η := Real.rpow_pos_of_pos (by linarith) η
  let Lj : Fin 3 → (Pos →L[ℝ] ℝ) := fun j => (-((N:ℝ)^η)) • EuclideanSpace.proj (𝕜 := ℝ) j
  have hLn : ∀ j, ‖Lj j‖ ≤ (N:ℝ)^η := by
    intro j
    simp only [Lj]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le (cut_proj_norm_le j)
  have hsum : cut_mix_G D r N t = fun x => ∑ j : Fin 3,
      Lj j (shellRieszField D.α D.χ r (cut_mix_fj D η j N) t x) := by
    funext x
    rw [cut_mix_G_field D hm hs hN hr ht x]
    simp [Lj]
  have hfs : (fun x : Pos => ∑ j : Fin 3,
      Lj j (shellRieszField D.α D.χ r (cut_mix_fj D η j N) t x)) =
      ∑ j : Fin 3, (fun x : Pos => Lj j (shellRieszField D.α D.χ r (cut_mix_fj D η j N) t x)) := by
    funext x
    simp [Finset.sum_apply]
  rw [hsum]
  refine ⟨?_, fun m hm x => ?_⟩
  · exact ContDiff.sum (fun j _ => (Lj j).contDiff.comp (hCj j N (by omega) r hr t ht).1)
  · have hm4 : (m : WithTop ℕ∞) ≤ 4 := by exact_mod_cast (show m ≤ 4 by omega)
    rw [hfs, iteratedFDeriv_sum_apply (f := fun j x => Lj j
      (shellRieszField D.α D.χ r (cut_mix_fj D η j N) t x)) (fun j _ =>
      (((Lj j).contDiff.comp (hCj j N (by omega) r hr t ht).1).of_le (by exact_mod_cast
        (show m ≤ 4 by omega))).contDiffAt)]
    calc _ ≤ ∑ j : Fin 3, ‖iteratedFDeriv ℝ m
          (fun x => Lj j (shellRieszField D.α D.χ r (cut_mix_fj D η j N) t x)) x‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j : Fin 3, (N:ℝ)^η * (Cj j * r ^ (3 - D.α - (m : ℝ))) := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left (Lj j)
            (hCj j N (by omega) r hr t ht).1.contDiffAt hm4).trans ?_
          exact mul_le_mul (hLn j) ((hCj j N (by omega) r hr t ht).2 m hm x) (norm_nonneg _) hp.le
      _ = (∑ j : Fin 3, Cj j) * (N:ℝ)^η * r ^ (3 - D.α - (m : ℝ)) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]
          ring

/-- The constant term. -/
theorem cut_mix_c_bound (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {η : ℝ}
    (hs : cut_mix_symbol_jets D η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N ≥ 2, ∀ r : ℝ, 0 < r → ∀ t ∈ profileTimeInterval D.T,
      |cut_mix_c D r N t| ≤ C*(N:ℝ)^η * r ^ (3 - D.α) := by
  obtain ⟨S, hS0, hSb⟩ := id hs
  obtain ⟨Cf, hCf0, hCf⟩ := cut_mix_shell_field_jets D hm
  refine ⟨S * Cf, mul_nonneg hS0 hCf0, fun N hN r hr t ht => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have := D.prob N hN1 t ht
  have h2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < (N:ℝ)^η := Real.rpow_pos_of_pos (by linarith) η
  have hbd : ∀ w : Phase, ‖⟪D.a N t w, shellRieszField D.α D.χ r (D.F N) t (position w)⟫_ℝ‖ ≤
      (S * (N:ℝ)^η) * (Cf * r ^ (3 - D.α)) := by
    intro w
    have ha : ‖D.a N t w‖ ≤ S * (N:ℝ)^η := by
      have := (hSb N hN t ht).2 0 (by norm_num) w
      rwa [norm_iteratedFDeriv_zero] at this
    have he : ‖shellRieszField D.α D.χ r (D.F N) t (position w)‖ ≤ Cf * r ^ (3 - D.α) := by
      have := (hCf N hN1 r hr t ht).2 0 (by norm_num) (position w)
      rw [norm_iteratedFDeriv_zero] at this
      simpa only [Nat.cast_zero, sub_zero] using this
    refine (norm_inner_le_norm _ _).trans ?_
    exact mul_le_mul ha he (norm_nonneg _) (mul_nonneg hS0 hp.le)
  unfold cut_mix_c
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hbd)).trans ?_
  rw [probReal_univ, mul_one]
  exact le_of_eq (by ring)

end RieszChaos.ProofsB
