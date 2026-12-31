module

public import RieszChaos.ProofsB.SignCore.Sgt4B7
public import RieszChaos.ProofsB.SignCore.Sgt4A
public import RieszChaos.ProofsB.SignCore.Sgt4CMarks
public import RieszChaos.ProofsB.SignCore.Sgt4CTon
public import RieszChaos.ProofsB.SignCore.Sgt4CH
public import RieszChaos.ProofsB.SignCore.Sgt4CP
public import RieszChaos.ProofsB.SignCore.Sgt4CK
public import RieszChaos.ProofsB.SignCore.Sgt4CW2
public import RieszChaos.ProofsB.Cut.ForestJoint
public import RieszChaos.ProofsB.Cut.TreeJoint

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

theorem sgt4c_ok (row : ScalesRow) (N : ℕ) (k : SgtKind) (x : ℝ) (hh : 0 ≤ signH row N)
    (hk : ∀ t S, k = SgtKind.potential t S → t ∈ Icc 0 (signH row N)) :
    (sgt4c_pl row N k x).ok (signH row N) := by
  cases k with
  | visit => exact trivial
  | potential t S => exact hk t S rfl
  | link => exact ⟨le_max_left _ _, max_le hh (min_le_left _ _)⟩

theorem sgt4c_c_ne_top {h : ℝ} (hh : 0 < h) (k : SgtKind) : sgt4c_c h k ≠ ⊤ := by
  cases k with
  | link => exact ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hh).ne'
  | visit => exact ENNReal.one_ne_top
  | potential t S => exact ENNReal.one_ne_top

theorem sgt_forest (D : CutTrial)
    (ν : Measure Pos) [IsFiniteMeasure ν] (c₀ : ℝ≥0∞) (hc₀ : c₀ ≠ ⊤)
    (hν : ν ≤ c₀ • (volume : Measure Pos))
    (hμ : ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Icc 0 D.T, vlasovMeasure (D.F N) s ≤ volume.prod ν)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧ ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ m : ℕ, ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n → ∀ (ι : Type) [Fintype ι] (F : CutForest (N := N) ι m)
        (κ : ι → SgtKind),
        (∀ a t S, κ a = .potential t S → t ∈ Icc 0 (signH D.row N) ∧ Measurable S) →
        (∫⁻ Z in cut_tri_good_marks D s N δ,
            ∏ a, sgtVal D n N s (F.child a) (F.parent (F.child a)) Z (κ a)
              ∂productLaw (D.F N) s N) ≤
          (4 : ℝ≥0∞) ^ ((m + 1) * 3 * Fintype.card ι) *
            ∏ a, (A * ENNReal.ofReal ((N : ℝ) ^ η) * sgtCost D.row N (κ a)) := by
  obtain ⟨δ₀, hδ₀, hlink⟩ := sgt_link D hη
  have hδpos : 0 < min δ₀ η := lt_min hδ₀ hη
  obtain ⟨Kl, hKl0, hKN⟩ := hlink (min δ₀ η) ⟨hδpos, min_le_left _ _⟩
  obtain ⟨Av, hAvne, hAv⟩ := sgt4c_visit_cost D.row c₀ (ν univ) hc₀ (measure_ne_top ν univ)
  refine ⟨min δ₀ η, hδpos, min_le_right _ _, Av + (ν univ + ν univ * ENNReal.ofReal Kl), ?_, fun m => ?_⟩
  · exact ENNReal.add_ne_top.2 ⟨hAvne, ENNReal.add_ne_top.2 ⟨measure_ne_top ν univ,
      ENNReal.mul_ne_top (measure_ne_top ν univ) ENNReal.ofReal_ne_top⟩⟩
  filter_upwards [hKN, sgt_chart D m, eventually_ge_atTop 1] with N hLN hchart hN1
  intro s hs n hn ι _ T κ hκ
  obtain ⟨L, hLm, hLint, hLpt⟩ := hLN
  have hN1' : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN1
  have hx : 1 ≤ (N:ℝ) ^ η := Real.one_le_rpow hN1' hη.le
  have hδx : (N:ℝ) ^ (min δ₀ η) ≤ (N:ℝ) ^ η :=
    Real.rpow_le_rpow_of_exponent_le hN1' (min_le_right _ _)
  have hh : 0 < signH D.row N := lengthScale_pos _ hN1
  have hΦ : Measurable (fun p : (ℝ × ℝ) × Phase => D.flow.Φ p.1.1 p.1.2 p.2) := D.flow.measurable
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1, hs.2.trans (by linarith)⟩
  haveI := D.prob N hN1 s hs'
  have hPprob : IsProbabilityMeasure (productLaw (D.F N) s N) := by
    unfold productLaw productMeasure
    haveI : IsProbabilityMeasure (oneParticleMeasure ((D.F N) s)) := D.prob N hN1 s hs'
    infer_instance
  have hGm : MeasurableSet (cut_tri_good_marks D s N (min δ₀ η)) :=
    sgt4c_marks_measurable D (cut_path_trial D) s hs N _
  have hGsub : cut_tri_good_marks D s N (min δ₀ η) ⊆ cut_chart_good D s N := fun Z hZ => hZ.1
  have hvel : ∀ Z ∈ cut_tri_good_marks D s N (min δ₀ η), ∀ i j : Fin N,
      ‖velocity (Z i) - velocity (Z j)‖ ≤ 2 * (N:ℝ) ^ η := by
    intro Z hZ i j
    have h1 := sgt4c_velocity_le D s hZ i
    have h2 := sgt4c_velocity_le D s hZ j
    have h3 := norm_sub_le (velocity (Z i)) (velocity (Z j))
    linarith
  set x : ℝ := (N:ℝ) ^ η with hxdef
  set Wl : ℝ≥0∞ := ENNReal.ofReal (Kl * x * (G.linkD D.row N * signH D.row N ^ 2 / N)) with hWl
  set h := signH D.row N with hhdef
  have hsM : 0 ≤ signM D.row N := by
    unfold signM
    exact mul_nonneg (signm_pos D.row hN1).le (sq_nonneg _)
  have hXn : 0 ≤ G.linkD D.row N * signH D.row N ^ 2 / N :=
    div_nonneg (mul_nonneg (G.linkD_pos D.row hN1).le (sq_nonneg _)) (Nat.cast_nonneg N)
  have hLW : ∫⁻ y, L y ≤ Wl := hLint
  have hstep : ∀ τ : ι → ℝ,
      (∫⁻ Z in cut_tri_good_marks D s N (min δ₀ η),
        ∏ a, sgt4c_G D n N s L (T.child a) (T.parent (T.child a)) (κ a) (τ a) Z
          ∂productLaw (D.F N) s N) ≤
        ((2 * 4 ^ m : ℝ≥0∞) ^ Module.finrank ℝ (ι → Pos)) *
          ∏ a, sgt4c_Kk D.row N (2 * x) ν c₀ Wl (κ a) := by
    intro τ
    have hU : ∀ a, (sgt4c_pl D.row N (κ a) (τ a)).ok h := fun a =>
      sgt4c_ok D.row N (κ a) (τ a) hh.le (fun t S e => (hκ a t S e).1)
    have hchartτ : ∀ (Z : Config N) (v : ι → Pos), let A := cut_forest_section T Z v
        Measure.map ((fun (Z : Config N) (a : ι) => sgtEdge D n N s (T.child a) (T.parent (T.child a))
            Z (sgt4c_pl D.row N (κ a) (τ a))) ∘ A)
          (volume.restrict (A ⁻¹' cut_tri_good_marks D s N (min δ₀ η)))
          ≤ ((2 * 4 ^ m : ℝ≥0∞) ^ Module.finrank ℝ (ι → Pos)) • (volume : Measure (ι → Pos)) :=
      fun Z v => (hchart s hs n hn ι T Z v (fun a => sgt4c_pl D.row N (κ a) (τ a)) hU _ hGsub).2
    have hY : Measurable (fun (Z : Config N) (a : ι) => sgtEdge D n N s (T.child a)
        (T.parent (T.child a)) Z (sgt4c_pl D.row N (κ a) (τ a))) :=
      measurable_pi_iff.mpr fun a => sgt4c_edge_meas D n N s hΦ _ _ _
    have hwm : ∀ a u v, Measurable (sgt4c_w D.row N (2 * x) L (κ a) u v) := fun a u v =>
      sgt4c_w_meas D.row hN1 (2 * x) L hLm (κ a) (fun t S e => (hκ a t S e).2) u v
    have hdom : ∀ z ∈ cut_tri_good_marks D s N (min δ₀ η),
        (∏ a, sgt4c_G D n N s L (T.child a) (T.parent (T.child a)) (κ a) (τ a) z) ≤
          ∏ a, sgt4c_w D.row N (2 * x) L (κ a) (velocity (z (T.parent (T.child a))))
            (velocity (z (T.child a)))
            (sgtEdge D n N s (T.child a) (T.parent (T.child a)) z (sgt4c_pl D.row N (κ a) (τ a))) := by
      intro z hz
      apply le_of_eq
      refine Finset.prod_congr rfl fun a _ => ?_
      exact sgt4c_factor D n N s L (2 * x) (T.child a) (T.parent (T.child a)) (κ a) (τ a) z
        (hvel z hz _ _)
    have hΦZ : Measurable (fun Z : Config N =>
        ∏ a, sgt4c_G D n N s L (T.child a) (T.parent (T.child a)) (κ a) (τ a) Z) :=
      Finset.measurable_fun_prod _ fun a _ =>
        (sgt4c_G_joint D n N s hN1 hΦ L hLm _ _ (κ a) (fun t S e => (hκ a t S e).2)).comp
          (measurable_id.prodMk measurable_const)
    have hwW : ∀ a, Measurable (Function.uncurry (sgt4c_W D.row N (2 * x) Wl (κ a))) := fun a =>
      sgt4c_W_meas D.row N (2 * x) Wl (κ a)
    have hle : ∀ a u v, (∫⁻ y, sgt4c_w D.row N (2 * x) L (κ a) u v y) ≤
        sgt4c_W D.row N (2 * x) Wl (κ a) u v := fun a u v =>
      sgt4c_hle D.hrow hN1 (2 * x) L Wl hLW (κ a) u v
    have hK : ∀ a u, (∫⁻ v, sgt4c_W D.row N (2 * x) Wl (κ a) u v ∂ν) ≤
        sgt4c_Kk D.row N (2 * x) ν c₀ Wl (κ a) := fun a u =>
      sgt4c_hK D.hrow hN1 (by linarith) ν hν Wl (κ a) u
    exact cut_forest_joint T (hμ N hN1 s hs) hΦZ hGm hY hchartτ
      (fun a => sgt4c_w D.row N (2 * x) L (κ a)) hwm hdom
      (fun a => sgt4c_W D.row N (2 * x) Wl (κ a)) hwW hle
      (fun a => sgt4c_Kk D.row N (2 * x) ν c₀ Wl (κ a)) hK
  have hcne : ∏ a, sgt4c_c h (κ a) ≠ ⊤ :=
    ENNReal.prod_ne_top fun a _ => sgt4c_c_ne_top hh (κ a)
  have hone : Measure.pi (fun a => sgt4c_mu h (κ a)) univ * ∏ a, sgt4c_c h (κ a) = 1 := by
    rw [Measure.pi_univ, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun a _ => by rw [mul_comm]; exact sgt4c_mu_univ hh (κ a)
  have hpt : ∀ Z ∈ cut_tri_good_marks D s N (min δ₀ η),
      (∏ a, sgtVal D n N s (T.child a) (T.parent (T.child a)) Z (κ a)) ≤
        (∏ a, sgt4c_c h (κ a)) * ∫⁻ τ, ∏ a, sgt4c_G D n N s L (T.child a)
          (T.parent (T.child a)) (κ a) (τ a) Z ∂Measure.pi (fun a => sgt4c_mu h (κ a)) := by
    intro Z hZ
    calc (∏ a, sgtVal D n N s (T.child a) (T.parent (T.child a)) Z (κ a))
        ≤ ∏ a, (sgt4c_c h (κ a) * ∫⁻ x, sgt4c_G D n N s L (T.child a) (T.parent (T.child a))
            (κ a) x Z ∂sgt4c_mu h (κ a)) :=
          Finset.prod_le_prod (fun a _ =>
            sgt4c_point D n N s L (T.child a) (T.parent (T.child a)) (κ a) Z
              (fun i j => hLpt s hs Z hZ i j))
      _ = (∏ a, sgt4c_c h (κ a)) * ∏ a, ∫⁻ x, sgt4c_G D n N s L (T.child a)
            (T.parent (T.child a)) (κ a) x Z ∂sgt4c_mu h (κ a) := Finset.prod_mul_distrib
      _ = (∏ a, sgt4c_c h (κ a)) * ∫⁻ τ, ∏ a, sgt4c_G D n N s L (T.child a)
            (T.parent (T.child a)) (κ a) (τ a) Z ∂Measure.pi (fun a => sgt4c_mu h (κ a)) := by
          congr 1
          exact (cut_lintegral_pi_prod (fun a => sgt4c_mu h (κ a))
            (fun a x => sgt4c_G D n N s L (T.child a) (T.parent (T.child a)) (κ a) x Z)
            (fun a => sgt4c_G_meas_x D n N s hΦ L hLm _ _ (κ a) Z)).symm
  have hLHS : (∫⁻ Z in cut_tri_good_marks D s N (min δ₀ η),
      ∏ a, sgtVal D n N s (T.child a) (T.parent (T.child a)) Z (κ a)
        ∂productLaw (D.F N) s N) ≤
      ∫⁻ Z in cut_tri_good_marks D s N (min δ₀ η), ∫⁻ τ,
        (∏ a, sgt4c_c h (κ a)) * ∏ a, sgt4c_G D n N s L (T.child a) (T.parent (T.child a))
          (κ a) (τ a) Z ∂Measure.pi (fun a => sgt4c_mu h (κ a)) ∂productLaw (D.F N) s N := by
    apply setLIntegral_mono' hGm
    intro Z hZ
    rw [lintegral_const_mul' _ _ hcne]
    exact hpt Z hZ
  have hΦ' : Measurable (fun p : Config N × (ι → ℝ) => (∏ a, sgt4c_c h (κ a)) *
      ∏ a, sgt4c_G D n N s L (T.child a) (T.parent (T.child a)) (κ a) (p.2 a) p.1) := by
    refine measurable_const.mul (Finset.measurable_fun_prod _ fun a _ => ?_)
    exact (sgt4c_G_joint D n N s hN1 hΦ L hLm _ _ (κ a)
      (fun t S e => (hκ a t S e).2)).comp (measurable_fst.prodMk
        ((measurable_pi_apply a).comp measurable_snd))
  have hT := sgt4c_tonelli (productLaw (D.F N) s N) hGm (fun a => sgt4c_mu h (κ a))
    (Φ := fun Z τ => (∏ a, sgt4c_c h (κ a)) *
      ∏ a, sgt4c_G D n N s L (T.child a) (T.parent (T.child a)) (κ a) (τ a) Z) hΦ'
    (B := (∏ a, sgt4c_c h (κ a)) * (((2 * 4 ^ m : ℝ≥0∞) ^ Module.finrank ℝ (ι → Pos)) *
      ∏ a, sgt4c_Kk D.row N (2 * x) ν c₀ Wl (κ a))) (fun τ => by
        show (∫⁻ Z in cut_tri_good_marks D s N (min δ₀ η), (∏ a, sgt4c_c h (κ a)) *
          ∏ a, sgt4c_G D n N s L (T.child a) (T.parent (T.child a)) (κ a) (τ a) Z
            ∂productLaw (D.F N) s N) ≤ _
        rw [lintegral_const_mul' _ _ hcne]
        exact mul_le_mul_of_nonneg_left (hstep τ) bot_le)
  have hfin := hLHS.trans hT
  have hB' : Measure.pi (fun a => sgt4c_mu h (κ a)) univ *
      ((∏ a, sgt4c_c h (κ a)) * (((2 * 4 ^ m : ℝ≥0∞) ^ Module.finrank ℝ (ι → Pos)) *
        ∏ a, sgt4c_Kk D.row N (2 * x) ν c₀ Wl (κ a))) =
      ((2 * 4 ^ m : ℝ≥0∞) ^ Module.finrank ℝ (ι → Pos)) *
        ∏ a, sgt4c_Kk D.row N (2 * x) ν c₀ Wl (κ a) := by
    rw [← mul_assoc, hone, one_mul]
  rw [hB'] at hfin
  refine hfin.trans ?_
  have hfr : Module.finrank ℝ (ι → Pos) = 3 * Fintype.card ι := by
    rw [Module.finrank_pi_fintype]
    simp [Pos, Finset.sum_const, Finset.card_univ, mul_comm]
  have h2 : (2 : ℝ≥0∞) * 4 ^ m ≤ 4 ^ (m + 1) := by
    rw [pow_succ, mul_comm]
    gcongr
    norm_num
  have hCle : ((2 * 4 ^ m : ℝ≥0∞) ^ Module.finrank ℝ (ι → Pos)) ≤
      (4 : ℝ≥0∞) ^ ((m + 1) * 3 * Fintype.card ι) := by
    rw [hfr]
    calc ((2 * 4 ^ m : ℝ≥0∞)) ^ (3 * Fintype.card ι) ≤ (4 ^ (m + 1)) ^ (3 * Fintype.card ι) :=
          pow_le_pow_left₀ bot_le h2 _
      _ = (4 : ℝ≥0∞) ^ ((m + 1) * 3 * Fintype.card ι) := by
          rw [← pow_mul]
          congr 1
          ring
  have hKle : ∏ a, sgt4c_Kk D.row N (2 * x) ν c₀ Wl (κ a) ≤
      ∏ a, (((Av + (ν univ + ν univ * ENNReal.ofReal Kl))) * ENNReal.ofReal x *
        sgtCost D.row N (κ a)) :=
    Finset.prod_le_prod fun a _ =>
      sgt4c_Kk_le D.row N x hx ν c₀ Wl hsM Av (hAv x hx N hsM) Kl hKl0 hXn hWl
        (Av + (ν univ + ν univ * ENNReal.ofReal Kl)) le_self_add
        (le_trans le_self_add le_add_self) (le_trans le_add_self le_add_self) (κ a)
  exact mul_le_mul' hCle hKle

end RieszChaos.ProofsB
