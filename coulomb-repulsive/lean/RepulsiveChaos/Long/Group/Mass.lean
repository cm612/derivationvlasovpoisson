module
public import RepulsiveChaos.Long.Group.Pair

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical

theorem localCountM_nonneg' {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i : Fin n) :
    0 ≤ localCountM a H τ i :=
  Finset.sum_nonneg fun j _ => Real.rpow_nonneg (by linarith [scaledR_nonneg a H τ i j]) _

theorem tentLocal_int {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s : ℝ) (hspeed : speedScale p H) (hs : s ∈ Icc 0 p.T) (t : ℝ) (i : Fin n) :
    Integrable (fun u => tent t (tentHeight p a H s t i) u * prefixLocalM a H s u i) := by
  have hH0 : 0 < H := speed_pos hspeed
  exact tentK_int (fun u => prefixLocalM a H s u i) n (prefixLocalM_aesm p a ha H s hH0 hs i)
    (fun u => by
      rw [abs_of_nonneg (prefixLocalM_nonneg a H s u i)]
      exact prefixLocalM_le a H s u i) t _ _ (tentHeight_pos p a ha H s hspeed hs t i).le le_rfl

theorem tent_budget_local {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s : ℝ) (hspeed : speedScale p H) (hs : s ∈ Icc 0 p.T) (t : ℝ) (i : Fin n) :
    ell p H * (∫ u, tent t (tentHeight p a H s t i) u * prefixLocalM a H s u i) ≤ tentEta p :=
  ((tent_height_facts p a ha H s hspeed hs i).2 t).2.2.1

theorem ell_U2_le {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s : ℝ) (hspeed : speedScale p H) (hs : s ∈ Icc 0 p.T) (t U : ℝ) (i : Fin n)
    (hU : 0 < U) (hh : 9 * U / 10 ≤ tentHeight p a H s t i) :
    ell p H * U ^ 2 ≤ 2 * tentEta p := by
  have hE := ((tent_height_facts p a ha H s hspeed hs i).2 t).2.1
  have hl : 0 < ell p H := ell_pos ha H (speed_pos hspeed)
  have hh0 : 0 < 9 * U / 10 := by linarith
  have hsq : U ^ 2 ≤ (100 / 81) * (tentHeight p a H s t i) ^ 2 := by
    nlinarith
  have h1 : ell p H * U ^ 2 ≤ (100 / 81) * (ell p H * (tentHeight p a H s t i) ^ 2) := by
    nlinarith
  have h2 : 0 ≤ ell p H * (tentHeight p a H s t i) ^ 2 := by positivity
  nlinarith

/-- Mass bound on one half of a group base, comparing each label with the extreme anchor `q`. -/
theorem half_mass {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) (H s : ℝ)
    (hspeed : speedScale p H) (hs : s ∈ Icc 0 p.T) (i q : Fin n) (c B U tt Cp : ℝ) (d : ℝ → ℝ)
    (hCp : 0 ≤ Cp) (hcB : c ≤ B) (hlen : B - c ≤ 3 * U) (hU : 0 < U)
    (hsub : Icc c B ⊆ Icc 0 (H * s))
    (hdc : ContinuousOn d (Icc c B)) (hd0 : ∀ u ∈ Icc c B, 0 ≤ d u)
    (hdU : ∀ u ∈ Icc c B, d u ≤ 3 * U)
    (hdt : ∀ u ∈ Icc c B, d u ≤ 4 * tent tt (tentHeight p a H s tt q) u)
    (hb : ell p H * (∫ u, tent tt (tentHeight p a H s tt q) u * prefixLocalM a H s u q)
      ≤ tentEta p)
    (hcmp : ∀ u ∈ Icc c B, localCountM a H u i ≤ (1 + Cp) ^ 3 * (localCountM a H u q + 1))
    (hU2 : ell p H * U ^ 2 ≤ 2 * tentEta p) :
    ell p H * (∫ u in Icc c B, d u * (1 + localCountM a H u i)) ≤
      22 * (1 + (1 + Cp) ^ 3) * tentEta p := by
  have hH0 : 0 < H := speed_pos hspeed
  have hL : 0 < ell p H := ell_pos ha H hH0
  have hE : 0 ≤ tentEta p := by
    have := mul_pos hL (pow_pos hU 2)
    linarith
  have hC3 : 0 ≤ (1 + Cp) ^ 3 := by positivity
  have hcM : ContinuousOn (fun u => localCountM a H u i) (Icc c B) :=
    (localCountM_continuousOn p a ha H s hH0 hs i).mono hsub
  have hcQ : ContinuousOn (fun u => localCountM a H u q) (Icc c B) :=
    (localCountM_continuousOn p a ha H s hH0 hs q).mono hsub
  have htc : ContinuousOn (fun u => tent tt (tentHeight p a H s tt q) u) (Icc c B) :=
    (by fun_prop : Continuous fun u => max 0 (tentHeight p a H s tt q - |u - tt|)).continuousOn
  have hpt : ∀ u ∈ Icc c B, d u * (1 + localCountM a H u i) ≤
      (1 + (1 + Cp) ^ 3) * d u + (1 + Cp) ^ 3 * (d u * localCountM a H u q) := by
    intro u hu
    have h1 := mul_le_mul_of_nonneg_left (hcmp u hu) (hd0 u hu)
    nlinarith [h1]
  have hId : IntegrableOn (fun u => d u) (Icc c B) := hdc.integrableOn_Icc
  have hIdM : IntegrableOn (fun u => d u * localCountM a H u q) (Icc c B) :=
    (hdc.mul hcQ).integrableOn_Icc
  have hint1 : IntegrableOn (fun u => d u * (1 + localCountM a H u i)) (Icc c B) :=
    (hdc.mul (continuousOn_const.add hcM)).integrableOn_Icc
  have hint2 : IntegrableOn (fun u => (1 + (1 + Cp) ^ 3) * d u +
      (1 + Cp) ^ 3 * (d u * localCountM a H u q)) (Icc c B) :=
    (((continuousOn_const.mul hdc).add (continuousOn_const.mul (hdc.mul hcQ)))).integrableOn_Icc
  have hmono := setIntegral_mono_on hint1 hint2 measurableSet_Icc (fun u hu => hpt u hu)
  have hAdd : ∫ u in Icc c B, ((1 + (1 + Cp) ^ 3) * d u + (1 + Cp) ^ 3 * (d u * localCountM a H u q))
      = (∫ u in Icc c B, (1 + (1 + Cp) ^ 3) * d u) + ∫ u in Icc c B, (1 + Cp) ^ 3 * (d u * localCountM a H u q) :=
    integral_add (hId.const_mul _) (hIdM.const_mul _)
  have hK1 : ∫ u in Icc c B, (1 + (1 + Cp) ^ 3) * d u = (1 + (1 + Cp) ^ 3) * ∫ u in Icc c B, d u :=
    integral_const_mul _ _
  have hK2 : ∫ u in Icc c B, (1 + Cp) ^ 3 * (d u * localCountM a H u q)
      = (1 + Cp) ^ 3 * ∫ u in Icc c B, d u * localCountM a H u q :=
    integral_const_mul _ _
  have hmono' : ∫ u in Icc c B, d u * (1 + localCountM a H u i) ≤
      ∫ u in Icc c B, ((1 + (1 + Cp) ^ 3) * d u + (1 + Cp) ^ 3 * (d u * localCountM a H u q)) :=
    hmono
  rw [hAdd, hK1, hK2] at hmono'
  have hIdle : ∫ u in Icc c B, d u ≤ 9 * U ^ 2 := by
    have h := setIntegral_mono_on hId (continuousOn_const.integrableOn_Icc) measurableSet_Icc
      (fun u hu => hdU u hu)
    rw [setIntegral_const, Real.volume_real_Icc_of_le hcB, smul_eq_mul] at h
    nlinarith [mul_le_mul_of_nonneg_right hlen (by linarith : (0:ℝ) ≤ 3 * U)]
  have hIdM_bd : ∫ u in Icc c B, d u * localCountM a H u q ≤
      4 * ∫ u, tent tt (tentHeight p a H s tt q) u * prefixLocalM a H s u q := by
    have hA : ∫ u in Icc c B, d u * localCountM a H u q ≤
        ∫ u in Icc c B, 4 * (tent tt (tentHeight p a H s tt q) u * localCountM a H u q) :=
      setIntegral_mono_on hIdM ((continuousOn_const.mul (htc.mul hcQ))).integrableOn_Icc
        measurableSet_Icc (fun u hu => by
          have := mul_le_mul_of_nonneg_right (hdt u hu) (localCountM_nonneg' a H u q)
          linarith [this])
    rw [integral_const_mul] at hA
    have hB : ∫ u in Icc c B, tent tt (tentHeight p a H s tt q) u * localCountM a H u q =
        ∫ u in Icc c B, tent tt (tentHeight p a H s tt q) u * prefixLocalM a H s u q :=
      setIntegral_congr_fun measurableSet_Icc (fun u hu => by
        unfold prefixLocalM
        rw [ite_eq_left (hsub hu)])
    have hC : ∫ u in Icc c B, tent tt (tentHeight p a H s tt q) u * prefixLocalM a H s u q ≤
        ∫ u, tent tt (tentHeight p a H s tt q) u * prefixLocalM a H s u q :=
      setIntegral_le_integral (tentLocal_int p a ha H s hspeed hs tt q)
        (Eventually.of_forall fun u => mul_nonneg (by unfold tent; exact le_max_left _ _)
          (prefixLocalM_nonneg a H s u q))
    linarith
  have hX : ell p H * ∫ u in Icc c B, d u ≤ 18 * tentEta p := by
    have := mul_le_mul_of_nonneg_left hIdle hL.le
    nlinarith
  have hY : ell p H * ∫ u in Icc c B, d u * localCountM a H u q ≤ 4 * tentEta p := by
    have := mul_le_mul_of_nonneg_left hIdM_bd hL.le
    nlinarith
  have hZ := mul_le_mul_of_nonneg_left hmono' hL.le
  have k1 := mul_le_mul_of_nonneg_left hX (by positivity : (0:ℝ) ≤ 1 + (1 + Cp) ^ 3)
  have k2 := mul_le_mul_of_nonneg_left hY hC3
  calc ell p H * (∫ u in Icc c B, d u * (1 + localCountM a H u i))
      ≤ ell p H * ((1 + (1 + Cp) ^ 3) * (∫ u in Icc c B, d u) +
          (1 + Cp) ^ 3 * (∫ u in Icc c B, d u * localCountM a H u q)) := hZ
    _ = (1 + (1 + Cp) ^ 3) * (ell p H * (∫ u in Icc c B, d u)) +
          (1 + Cp) ^ 3 * (ell p H * (∫ u in Icc c B, d u * localCountM a H u q)) := by ring
    _ ≤ (1 + (1 + Cp) ^ 3) * (18 * tentEta p) + (1 + Cp) ^ 3 * (4 * tentEta p) := add_le_add k1 k2
    _ ≤ 22 * (1 + (1 + Cp) ^ 3) * tentEta p := by nlinarith [hE]

theorem local_count_lower {n : ℕ} (a : StressPaths n) (H τ C : ℝ) (hC : 0 ≤ C)
    (labels : Finset (Fin n)) (i : Fin n) (hi : i ∈ labels)
    (hij : ∀ j ∈ labels, scaledR a H τ i j ≤ C) :
    (1 + C) ^ (-3:ℝ) * (labels.card : ℝ) ≤ 1 + localCountM a H τ i := by
  have hx : (0:ℝ) < 1 + C := by linarith
  have hκ1 : (1 + C) ^ (-3:ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hterm : ∀ j ∈ labels.erase i, (1 + C) ^ (-3:ℝ) ≤ (1 + scaledR a H τ i j) ^ (-3:ℝ) := by
    intro j hj
    have hjl : j ∈ labels := Finset.mem_of_mem_erase hj
    exact Real.rpow_le_rpow_of_nonpos (by linarith [scaledR_nonneg a H τ i j])
      (by linarith [hij j hjl]) (by norm_num)
  have hsub : labels.erase i ⊆ Finset.univ.filter (fun j => i ≠ j) := by
    intro j hj
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (Finset.ne_of_mem_erase hj).symm⟩
  have hsum : ∑ j ∈ labels.erase i, (1 + C) ^ (-3:ℝ)
      ≤ ∑ j ∈ labels.erase i, (1 + scaledR a H τ i j) ^ (-3:ℝ) :=
    Finset.sum_le_sum hterm
  have hle : ∑ j ∈ labels.erase i, (1 + scaledR a H τ i j) ^ (-3:ℝ) ≤ localCountM a H τ i := by
    unfold localCountM
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => Real.rpow_nonneg (by linarith [scaledR_nonneg a H τ i j]) _)
  rw [Finset.sum_const, Finset.card_erase_of_mem hi, nsmul_eq_mul] at hsum
  have hc1 : 1 ≤ labels.card := Finset.card_pos.2 ⟨i, hi⟩
  rw [Nat.cast_sub hc1, Nat.cast_one] at hsum
  nlinarith

theorem rpow_three_inv_mul (C : ℝ) (hC : 0 ≤ C) : (1 + C) ^ (-3:ℝ) * (1 + C) ^ 3 = 1 := by
  have hx : (0:ℝ) < 1 + C := by linarith
  rw [Real.rpow_neg hx.le, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  exact inv_mul_cancel₀ (pow_ne_zero 3 hx.ne')

/-- Prelude: base is the interval `[lo, hi]` and its endpoints sit at distance `≥ 3U/4` from
the cell midpoint, inside `[t-3U, t+3U]` and inside `[0, H s]`. -/
theorem group_base_bounds {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (fam : CentreFamily n)
    (hfam : fam.Valid p a H s rho) (K : GroupKey) (hK : K ∈ groupKeys p a H s fam) :
    groupBase p a H s fam K = Icc (groupLo p a H s fam K) (groupHi p a H s fam K) ∧
    groupLo p a H s fam K ≤ longCellMid (heightUnit K.scale) K.cell - 3 * heightUnit K.scale / 4 ∧
    longCellMid (heightUnit K.scale) K.cell + 3 * heightUnit K.scale / 4 ≤ groupHi p a H s fam K ∧
    longCellMid (heightUnit K.scale) K.cell - 3 * heightUnit K.scale ≤ groupLo p a H s fam K ∧
    groupHi p a H s fam K ≤ longCellMid (heightUnit K.scale) K.cell + 3 * heightUnit K.scale ∧
    Icc (groupLo p a H s fam K) (groupHi p a H s fam K) ⊆ Icc 0 (H * s) := by
  obtain ⟨hbase, hin, hb3, hb4⟩ := group_base_geometry_core p a ha H s rho hH hs fam hfam K hK
  have hU0 : 0 < heightUnit K.scale := by unfold heightUnit; positivity
  have hin' := hin
  rw [hbase] at hin' hb3 hb4
  have hlo_le : groupLo p a H s fam K ≤ longCellMid (heightUnit K.scale) K.cell - 3 * heightUnit K.scale / 4 :=
    (hin' (show longCellMid (heightUnit K.scale) K.cell - 3 * heightUnit K.scale / 4 ∈
      Icc (longCellMid (heightUnit K.scale) K.cell - 3 * heightUnit K.scale / 4)
        (longCellMid (heightUnit K.scale) K.cell + 3 * heightUnit K.scale / 4) from
      ⟨le_refl _, by linarith⟩)).1
  have hhi_ge : longCellMid (heightUnit K.scale) K.cell + 3 * heightUnit K.scale / 4 ≤ groupHi p a H s fam K :=
    (hin' (show longCellMid (heightUnit K.scale) K.cell + 3 * heightUnit K.scale / 4 ∈
      Icc (longCellMid (heightUnit K.scale) K.cell - 3 * heightUnit K.scale / 4)
        (longCellMid (heightUnit K.scale) K.cell + 3 * heightUnit K.scale / 4) from
      ⟨by linarith, le_refl _⟩)).2
  have hlo_ge : longCellMid (heightUnit K.scale) K.cell - 3 * heightUnit K.scale ≤ groupLo p a H s fam K :=
    (hb3 (show groupLo p a H s fam K ∈ Icc (groupLo p a H s fam K) (groupHi p a H s fam K) from
      ⟨le_refl _, by linarith⟩)).1
  have hhi_le : groupHi p a H s fam K ≤ longCellMid (heightUnit K.scale) K.cell + 3 * heightUnit K.scale :=
    (hb3 (show groupHi p a H s fam K ∈ Icc (groupLo p a H s fam K) (groupHi p a H s fam K) from
      ⟨by linarith, le_refl _⟩)).2
  exact ⟨hbase, hlo_le, hhi_ge, hlo_ge, hhi_le, hb4⟩

/-- Depth is nonnegative on the base and equals the distance to the nearer endpoint. -/
theorem groupDepth_eq_min {n : ℕ} (p : StressParams) (a : StressPaths n) (H s : ℝ)
    (fam : CentreFamily n) (K : GroupKey) (u : ℝ) :
    groupDepth p a H s fam K u =
      min (u - groupLo p a H s fam K) (groupHi p a H s fam K - u) := rfl

/-- Per-label mass bound on the whole base, from the two half-interval bounds. -/
theorem group_mass_core {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (fam : CentreFamily n)
    (hfam : fam.Valid p a H s rho) (K : GroupKey) (hK : K ∈ groupKeys p a H s fam)
    (C : ℝ) (hC : 0 ≤ C)
    (hpair : ∀ i ∈ groupLabels p a H s fam K, ∀ j ∈ groupLabels p a H s fam K,
      ∀ u ∈ groupBase p a H s fam K,
      scaledR a H u i j + groupDepth p a H s fam K u * ‖scaledW a H u i j‖ ≤ C)
    (i : Fin n) (hi : i ∈ groupLabels p a H s fam K) :
    ell p H * (∫ u in groupBase p a H s fam K,
      groupDepth p a H s fam K u * (1 + localCountM a H u i)) ≤
      44 * (1 + (1 + C) ^ 3) * tentEta p := by
  have hH0 : 0 < H := speed_pos hH
  have hL : 0 < ell p H := ell_pos ha H hH0
  obtain ⟨hbase, hlo_le, hhi_ge, hlo_ge, hhi_le, hsub0⟩ :=
    group_base_bounds p a ha H s rho hH hs fam hfam K hK
  obtain ⟨hR, hLo⟩ := group_hull_extremes p a ha H s rho hH hs fam hfam K hK
  obtain ⟨zR, hzR, hzRhi⟩ := hR
  obtain ⟨zL, hzL, hzLlo⟩ := hLo
  obtain ⟨hzRb1, hzRb2, -⟩ := group_tent_point_bounds p a ha H s rho hH hs fam hfam K zR hzR
  obtain ⟨hzLb1, hzLb2, -⟩ := group_tent_point_bounds p a ha H s rho hH hs fam hfam K zL hzL
  have hzRl := tent_anchor_label p a H s fam K zR hzR
  have hzLl := tent_anchor_label p a H s fam K zL hzL
  generalize hUg : heightUnit K.scale = U at hlo_le hhi_ge hlo_ge hhi_le hzRb1 hzRb2 hzLb1 hzLb2
  generalize htg : longCellMid U K.cell = t at hlo_le hhi_ge hlo_ge hhi_le hzRb1 hzLb1
  have hU : 0 < U := by rw [← hUg]; unfold heightUnit; positivity
  have hdcont : Continuous (groupDepth p a H s fam K) := by
    have : groupDepth p a H s fam K = fun u => min (u - groupLo p a H s fam K)
        (groupHi p a H s fam K - u) := funext (groupDepth_eq_min p a H s fam K)
    rw [this]; fun_prop
  have hdnn : ∀ u ∈ Icc (groupLo p a H s fam K) (groupHi p a H s fam K),
      0 ≤ groupDepth p a H s fam K u :=
    fun u hu => by
      rw [groupDepth_eq_min]; exact le_min (by linarith [hu.1]) (by linarith [hu.2])
  have hmem : ∀ u ∈ Icc (groupLo p a H s fam K) (groupHi p a H s fam K),
      u ∈ groupBase p a H s fam K := fun u hu => by rw [hbase]; exact hu
  have hCR : ∀ u ∈ Icc (groupLo p a H s fam K) (groupHi p a H s fam K),
      scaledR a H u zR.1 i ≤ C := by
    intro u hu
    have h := hpair zR.1 hzRl i hi u (hmem u hu)
    have h2 : 0 ≤ groupDepth p a H s fam K u * ‖scaledW a H u zR.1 i‖ :=
      mul_nonneg (hdnn u hu) (norm_nonneg _)
    linarith
  have hCL : ∀ u ∈ Icc (groupLo p a H s fam K) (groupHi p a H s fam K),
      scaledR a H u zL.1 i ≤ C := by
    intro u hu
    have h := hpair zL.1 hzLl i hi u (hmem u hu)
    have h2 : 0 ≤ groupDepth p a H s fam K u * ‖scaledW a H u zL.1 i‖ :=
      mul_nonneg (hdnn u hu) (norm_nonneg _)
    linarith
  have hMc : ContinuousOn (fun u => localCountM a H u i)
      (Icc (groupLo p a H s fam K) (groupHi p a H s fam K)) :=
    (localCountM_continuousOn p a ha H s hH0 hs i).mono hsub0
  have hFc : ContinuousOn (fun u => groupDepth p a H s fam K u * (1 + localCountM a H u i))
      (Icc (groupLo p a H s fam K) (groupHi p a H s fam K)) :=
    hdcont.continuousOn.mul (continuousOn_const.add hMc)
  have hlo_t : groupLo p a H s fam K ≤ t := by linarith
  have hthi : t ≤ groupHi p a H s fam K := by linarith
  have hdc : ContinuousOn (groupDepth p a H s fam K) (Icc (groupLo p a H s fam K) (groupHi p a H s fam K)) :=
    hdcont.continuousOn
  -- right half, anchored at the right extreme tent point
  have hdtR : ∀ u ∈ Icc t (groupHi p a H s fam K),
      groupDepth p a H s fam K u ≤ 4 * tent zR.2 (tentHeight p a H s zR.2 zR.1) u := by
    intro u hu
    have hB : zR.2 + tentHeight p a H s zR.2 zR.1 ≤ t + 3 * U := by rw [hzRhi]; exact hhi_le
    have hσB : u ≤ zR.2 + tentHeight p a H s zR.2 zR.1 := by rw [hzRhi]; exact hu.2
    have h := (tent_dom_right hU hzRb1 hzRb2 hB hu.1 hσB).1
    rw [groupDepth_eq_min]
    exact le_trans (min_le_right _ _) (by linarith [h, hzRhi])
  have hRight := half_mass p a ha H s hH hs i zR.1 t (groupHi p a H s fam K) U zR.2 C
    (groupDepth p a H s fam K) hC hthi (by linarith) hU
    ((Set.Icc_subset_Icc hlo_t le_rfl).trans hsub0) (hdc.mono (Set.Icc_subset_Icc hlo_t le_rfl))
    (fun u hu => hdnn u ⟨by linarith [hu.1], hu.2⟩)
    (fun u hu => by
      rw [groupDepth_eq_min]
      exact le_trans (min_le_right _ _) (by linarith [hu.1]))
    hdtR
    (tent_budget_local p a ha H s hH hs zR.2 zR.1)
    (fun u hu => localCount_comparison a H u C hC zR.1 i (hCR u ⟨by linarith [hu.1], hu.2⟩))
    (ell_U2_le p a ha H s hH hs zR.2 U zR.1 hU hzRb2)
  -- left half, anchored at the left extreme tent point
  have hdtL : ∀ u ∈ Icc (groupLo p a H s fam K) t,
      groupDepth p a H s fam K u ≤ 4 * tent zL.2 (tentHeight p a H s zL.2 zL.1) u := by
    intro u hu
    have hA : t - 3 * U ≤ zL.2 - tentHeight p a H s zL.2 zL.1 := by rw [hzLlo]; exact hlo_ge
    have hσA : zL.2 - tentHeight p a H s zL.2 zL.1 ≤ u := by rw [hzLlo]; exact hu.1
    have h := (tent_dom_left hU hzLb1 hzLb2 hA hu.2 hσA).1
    rw [groupDepth_eq_min]
    exact le_trans (min_le_left _ _) (by linarith [h, hzLlo])
  have hLeft := half_mass p a ha H s hH hs i zL.1 (groupLo p a H s fam K) t U zL.2 C
    (groupDepth p a H s fam K) hC hlo_t (by linarith) hU
    ((Set.Icc_subset_Icc le_rfl hthi).trans hsub0) (hdc.mono (Set.Icc_subset_Icc le_rfl hthi))
    (fun u hu => hdnn u ⟨hu.1, by linarith [hu.2]⟩)
    (fun u hu => by
      rw [groupDepth_eq_min]
      exact le_trans (min_le_left _ _) (by linarith [hu.2]))
    hdtL
    (tent_budget_local p a ha H s hH hs zL.2 zL.1)
    (fun u hu => localCount_comparison a H u C hC zL.1 i (hCL u ⟨hu.1, by linarith [hu.2]⟩))
    (ell_U2_le p a ha H s hH hs zL.2 U zL.1 hU hzLb2)
  -- split the base at the cell midpoint
  have hsplit : (∫ u in Icc (groupLo p a H s fam K) (groupHi p a H s fam K),
      groupDepth p a H s fam K u * (1 + localCountM a H u i)) =
      (∫ u in Icc (groupLo p a H s fam K) t, groupDepth p a H s fam K u * (1 + localCountM a H u i)) +
      ∫ u in Icc t (groupHi p a H s fam K), groupDepth p a H s fam K u * (1 + localCountM a H u i) := by
    rw [← Set.Icc_union_Ioc_eq_Icc hlo_t hthi,
      setIntegral_union ?_ measurableSet_Ioc ?_ ?_, ← integral_Icc_eq_integral_Ioc]
    · exact Set.disjoint_left.2 fun x hx hx' => (not_le.2 hx'.1) hx.2
    · exact (hFc.mono (Set.Icc_subset_Icc le_rfl hthi)).integrableOn_Icc
    · exact ((hFc.mono (Set.Icc_subset_Icc hlo_t le_rfl)).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
  rw [hbase, hsplit, mul_add]
  linarith [hRight, hLeft]

/-- Card bound for conjunct 8: the mass bound on the base, restricted to the middle window
`[t-U/2, t+U/2]` where the depth is at least `U/4`, forces `ell U^2 * #labels` to be small. -/
theorem mass_card_pure {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s : ℝ) (hH0 : 0 < H) (hs : s ∈ Icc 0 p.T) (lo hiB t U X C : ℝ) (hU : 0 < U)
    (hlo_le : lo ≤ t - 3 * U / 4) (hhi_ge : t + 3 * U / 4 ≤ hiB)
    (hsub0 : Icc lo hiB ⊆ Icc 0 (H * s)) (hC : 0 ≤ C) (hE : 0 ≤ tentEta p)
    (L : Finset (Fin n)) (i : Fin n) (hiL : i ∈ L)
    (hpairI : ∀ j ∈ L, ∀ u ∈ Icc lo hiB, scaledR a H u i j ≤ C)
    (hcore : ell p H * (∫ u in Icc lo hiB, min (u - lo) (hiB - u) * (1 + localCountM a H u i))
      ≤ X * tentEta p) :
    ell p H * U ^ 2 * (L.card : ℝ) ≤ 4 * (1 + C) ^ 3 * X * tentEta p := by
  have hL : 0 < ell p H := ell_pos ha H hH0
  have hx : (0:ℝ) < 1 + C := by linarith
  have hκ := rpow_three_inv_mul C hC
  have hκnn : 0 ≤ (1 + C) ^ (-3:ℝ) := Real.rpow_nonneg hx.le _
  have hcard : (0:ℝ) ≤ L.card := Nat.cast_nonneg _
  have hIsub : Icc (t - U / 2) (t + U / 2) ⊆ Icc lo hiB :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hcont : ContinuousOn (fun u => min (u - lo) (hiB - u) * (1 + localCountM a H u i))
      (Icc lo hiB) := by
    have hdc : ContinuousOn (fun u : ℝ => min (u - lo) (hiB - u)) (Icc lo hiB) :=
      (by fun_prop : Continuous fun u : ℝ => min (u - lo) (hiB - u)).continuousOn
    exact hdc.mul (continuousOn_const.add
      ((localCountM_continuousOn p a ha H s hH0 hs i).mono hsub0))
  have hpt : ∀ u ∈ Icc (t - U / 2) (t + U / 2),
      (U / 4) * ((1 + C) ^ (-3:ℝ) * (L.card : ℝ)) ≤
        min (u - lo) (hiB - u) * (1 + localCountM a H u i) := by
    intro u hu
    have hd : U / 4 ≤ min (u - lo) (hiB - u) :=
      le_min (by linarith [hu.1]) (by linarith [hu.2])
    have hM := local_count_lower a H u C hC L i hiL (fun j hj => hpairI j hj u (hIsub hu))
    exact mul_le_mul hd hM (mul_nonneg hκnn hcard) (le_trans (by linarith) hd)
  have hlow : ∫ u in Icc (t - U / 2) (t + U / 2), (U / 4) * ((1 + C) ^ (-3:ℝ) * (L.card : ℝ))
      ≤ ∫ u in Icc (t - U / 2) (t + U / 2), min (u - lo) (hiB - u) * (1 + localCountM a H u i) :=
    setIntegral_mono_on continuousOn_const.integrableOn_Icc
      ((hcont.mono hIsub).integrableOn_Icc) measurableSet_Icc hpt
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith : t - U / 2 ≤ t + U / 2),
    smul_eq_mul] at hlow
  have e : t + U / 2 - (t - U / 2) = U := by ring
  rw [e] at hlow
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[MeasureTheory.volume.restrict (Icc lo hiB)]
      (fun u => min (u - lo) (hiB - u) * (1 + localCountM a H u i)) :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun u hu => by
      have hd : 0 ≤ min (u - lo) (hiB - u) :=
        le_min (by linarith [hu.1]) (by linarith [hu.2])
      exact mul_nonneg hd (by linarith [localCountM_nonneg' a H u i]))
  have hmono : (∫ u in Icc (t - U / 2) (t + U / 2),
      min (u - lo) (hiB - u) * (1 + localCountM a H u i)) ≤
      ∫ u in Icc lo hiB, min (u - lo) (hiB - u) * (1 + localCountM a H u i) :=
    MeasureTheory.setIntegral_mono_set (hcont.integrableOn_Icc) hnn
      (Filter.Eventually.of_forall fun u => fun hu => hIsub hu)
  have h1 : U * ((U / 4) * ((1 + C) ^ (-3:ℝ) * (L.card : ℝ)))
      ≤ ∫ u in Icc lo hiB, min (u - lo) (hiB - u) * (1 + localCountM a H u i) :=
    le_trans hlow hmono
  have h2 := mul_le_mul_of_nonneg_left h1 hL.le
  have h3 := mul_le_mul_of_nonneg_left (h2.trans hcore) (pow_nonneg hx.le 3)
  have h4 : (1 + C) ^ 3 * (ell p H * (U * ((U / 4) * ((1 + C) ^ (-3:ℝ) * (L.card : ℝ)))))
      = ell p H * U ^ 2 * (L.card : ℝ) / 4 := by
    linear_combination (ell p H * U ^ 2 * (L.card : ℝ) / 4) * hκ
  nlinarith [h3, h4]

/-- Conjuncts 7 and 8 of the group tent facts, with an explicit constant. -/
theorem group_mass_facts (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, full.Valid p a → ∀ H s rho, speedScale p H →
    s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → negativeTentBudget p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ K ∈ groupKeys p a H s fam,
      (∀ i ∈ groupLabels p a H s fam K,
        ell p H * (∫ u in groupBase p a H s fam K,
          groupDepth p a H s fam K u * (1 + localCountM a H u i)) ≤ C * tentEta p) ∧
      ell p H * (heightUnit K.scale) ^ 2 * (groupLabels p a H s fam K).card ≤ C * tentEta p := by
  obtain ⟨C0, hC0, N0, hpair⟩ := group_pair_comparison D Delta sigma B hD hDelta hσ hσ' hB
  have hKpos : 0 < (1 + C0) ^ 3 := pow_pos (by linarith) 3
  refine ⟨176 * (1 + C0) ^ 3 * (1 + (1 + C0) ^ 3),
    mul_pos (mul_pos (by norm_num) hKpos) (by linarith), N0, ?_⟩
  intro n p a hfix hN hdat full hfull H s rho hspeed hs hrho hNTB fam hfam K hK
  have hpK := hpair p a hfix hN hdat full hfull H s rho hspeed hs hrho hNTB fam hfam K hK
  have hH0 : 0 < H := speed_pos hspeed
  have hE : 0 ≤ tentEta p := (tentEta_pos hdat).le
  obtain ⟨hbase, hlo_le, hhi_ge, -, -, hsub0⟩ :=
    group_base_bounds p a hdat H s rho hspeed hs fam hfam K hK
  have hK1 : (1:ℝ) ≤ (1 + C0) ^ 3 := one_le_pow₀ (by linarith)
  have hCle : 44 * (1 + (1 + C0) ^ 3) ≤ 176 * (1 + C0) ^ 3 * (1 + (1 + C0) ^ 3) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hK1) (by linarith : (0:ℝ) ≤ 1 + (1 + C0) ^ 3)]
  constructor
  · intro i hi
    have hc := group_mass_core p a hdat H s rho hspeed hs fam hfam K hK C0 hC0.le hpK i hi
    exact hc.trans (mul_le_mul_of_nonneg_right hCle hE)
  · rcases (groupLabels p a H s fam K).eq_empty_or_nonempty with hemp | ⟨i, hi⟩
    · rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]
      exact mul_nonneg (by linarith) hE
    · have hcore := group_mass_core p a hdat H s rho hspeed hs fam hfam K hK C0 hC0.le hpK i hi
      have hcore' : ell p H * (∫ u in Icc (groupLo p a H s fam K) (groupHi p a H s fam K),
          min (u - groupLo p a H s fam K) (groupHi p a H s fam K - u) * (1 + localCountM a H u i))
          ≤ (44 * (1 + (1 + C0) ^ 3)) * tentEta p := by
        rw [hbase] at hcore
        simpa only [groupDepth_eq_min] using hcore
      have hpI : ∀ j ∈ groupLabels p a H s fam K, ∀ u ∈ Icc (groupLo p a H s fam K) (groupHi p a H s fam K),
          scaledR a H u i j ≤ C0 := by
        intro j hj u hu
        have h := hpK i hi j hj u (by rw [hbase]; exact hu)
        have h2 : 0 ≤ groupDepth p a H s fam K u * ‖scaledW a H u i j‖ :=
          mul_nonneg (by
            rw [groupDepth_eq_min]
            exact le_min (by linarith [hu.1]) (by linarith [hu.2])) (norm_nonneg _)
        linarith
      have hmc := mass_card_pure p a hdat H s hH0 hs (groupLo p a H s fam K) (groupHi p a H s fam K)
        (longCellMid (heightUnit K.scale) K.cell) (heightUnit K.scale) (44 * (1 + (1 + C0) ^ 3)) C0
        (by unfold heightUnit; positivity) hlo_le hhi_ge hsub0 hC0.le hE
        (groupLabels p a H s fam K) i hi hpI hcore'
      have e2 : 4 * (1 + C0) ^ 3 * (44 * (1 + (1 + C0) ^ 3)) * tentEta p
          = (176 * (1 + C0) ^ 3 * (1 + (1 + C0) ^ 3)) * tentEta p := by ring
      linarith [hmc, e2]

end RepulsiveChaos
