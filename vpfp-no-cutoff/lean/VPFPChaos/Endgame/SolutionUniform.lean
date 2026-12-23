module

public import VPFPChaos.Limit.TransBound
public import VPFPChaos.Limit.LipBound
public import VPFPChaos.Limit.EquationPart
public import VPFPChaos.Endgame.DefsForce

/-!
# Uniform versions of the translation and Lipschitz bounds (ENDGAME, `solution_data`)

The originals (`translate_key_ineq`, `translation_bound`, `step_time`, `lip_bound`) state their
constants as `∃` after the solution data. `solution_data` needs constants depending only on the
parameters `(I, Bd, B0)`. This file restates them with the constants chosen first; the bodies are the
originals, with the witnesses made explicit (`K = CN * Bp * Bp` from `g_bound`, `Bp = max Bd 0`).
The originals are not edited.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-- Uniform translation bound: the constants `CS, CN, Cm` depend on `I` only; `Cg` and `K` are
explicit functions of `Bd`. -/
theorem translate_key_ineq_u (I : Interaction) : ∃ CS CN Cm : ℝ, 0 ≤ CS ∧ 0 ≤ CN ∧ 0 ≤ Cm ∧
    ∀ {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1) {fIn : Phase → ℝ} (hfm : Measurable fIn)
    (hper : ∀ y ∈ I.geom.periods, ∀ z : Phase, fIn (z.1 + y, z.2) = fIn z)
    {Bd : ℝ} {h : ℝ → Phase → ℝ} (hh : BSolution I.geom T h Bd)
    (hdu : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict I.geom.domain),
      h t z = duhamel I.σ fIn (fieldOf I h) h t z),
    ∀ t ∈ Ioc (0 : ℝ) T, ∀ ξ : Pos,
      normB I.geom (fun z => h t (z.1 + ξ, z.2) - h t z)
        ≤ ENNReal.ofReal (CS * ‖ξ‖ * t ^ (-(3 / 2 : ℝ))) * normB I.geom fIn
          + ENNReal.ofReal (2 * CS * (CN * max Bd 0 * max Bd 0) * ‖ξ‖ * t⁻¹)
          + ENNReal.ofReal (CS * (Cm * (max Bd 0 + max Bd 0))) * ∫⁻ s in Set.Ioc (t / 2) t,
              ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ)))
                * normB I.geom (fun z => h s (z.1 + ξ, z.2) - h s z) := by
  obtain ⟨CS, hCS0, hSE⟩ := S_estimates I.geom I.σ I.σ_pos
  obtain ⟨Cs, hCs0, hfs⟩ := field_shift_bound I
  obtain ⟨CN, hCN0, hfb, _⟩ := field_const I
  set Cm : ℝ := max CN Cs with hCm
  have hCm0 : 0 ≤ Cm := le_trans hCN0 (le_max_left _ _)
  refine ⟨CS, CN, Cm, hCS0, hCN0, hCm0, ?_⟩
  intro T hT fIn hfm hper Bd h hh hdu
  set Bp : ℝ := max Bd 0 with hBp
  have hBp0 : 0 ≤ Bp := le_max_right _ _
  have hK0 : (0 : ℝ) ≤ CN * Bp * Bp := mul_nonneg (mul_nonneg hCN0 hBp0) hBp0
  have hKb : ∀ s ∈ Icc (0 : ℝ) T, normB I.geom (fun w : Phase => h s w • fieldOf I h s w.1)
      ≤ ENNReal.ofReal (CN * Bp * Bp) := by
    intro s hs
    have hEb : ∀ x, ‖fieldOf I h s x‖ ≤ CN * Bp := fun x =>
      hfb h s Bp hBp0 (measurable_slice_of hh.meas s) (hh.periodic s)
        ((hh.bound s hs).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) x
    have hbB : normB I.geom (h s) ≤ ENNReal.ofReal Bp :=
      (hh.bound s hs).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    refine (prod_slice_normB_le I.geom hh.meas (measurable_fieldOf_joint I hh.meas)
      (mul_nonneg hCN0 hBp0) hEb).trans ?_
    calc ENNReal.ofReal (CN * Bp) * normB I.geom (h s)
        ≤ ENNReal.ofReal (CN * Bp) * ENNReal.ofReal Bp :=
          mul_le_mul_of_nonneg_left hbB zero_le
      _ = ENNReal.ofReal (CN * Bp * Bp) := (ENNReal.ofReal_mul (mul_nonneg hCN0 hBp0)).symm
  intro t ht ξ
  have htT : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
  have ht0 : 0 < t := ht.1
  have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hT.2⟩
  have hSt := hSE t ht1
  obtain ⟨K', hK'0, hK'b⟩ := g_shift_bound I hh ξ
  have hbfin : ∀ s ∈ Icc (0 : ℝ) T,
      normB I.geom (fun z => h s (z.1 + ξ, z.2) - h s z) < ⊤ := by
    intro s hs
    refine lt_of_le_of_lt (normB_sub_le I.geom (fun z : Phase => h s (z.1 + ξ, z.2)) (fun z => h s z)) ?_
    rw [normB_shift I.geom (measurable_slice_of hh.meas s) (hh.periodic s) ξ]
    exact ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt (hh.bound s hs) ENNReal.ofReal_lt_top,
      lt_of_le_of_lt (hh.bound s hs) ENNReal.ofReal_lt_top⟩
  have hgb : ∀ s ∈ Icc (0 : ℝ) T, normB I.geom (fun w : Phase =>
      h s (w.1 + ξ, w.2) • fieldOf I h s (w.1 + ξ) - h s w • fieldOf I h s w.1)
        ≤ ENNReal.ofReal (Cm * (Bp + Bp)) * normB I.geom (fun z => h s (z.1 + ξ, z.2) - h s z) := by
    intro s hs
    have hfinb : normB I.geom (h s) < ⊤ := lt_of_le_of_lt (hh.bound s hs) ENNReal.ofReal_lt_top
    have hEb : ∀ x, ‖fieldOf I h s (x + ξ)‖ ≤ Cm * Bp := fun x =>
      (hfb h s Bp hBp0 (measurable_slice_of hh.meas s) (hh.periodic s)
        ((hh.bound s hs).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) (x + ξ)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hBp0)
    have hLip : ∀ x, ‖fieldOf I h s (x + ξ) - fieldOf I h s x‖
        ≤ Cm * (normB I.geom (fun z => h s (z.1 + ξ, z.2) - h s z)).toReal := fun x =>
      (hfs h ξ s (measurable_slice_of hh.meas s) (hh.periodic s) hfinb x).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg)
    have hE1m : Measurable (fun x : Pos => fieldOf I h s (x + ξ)) :=
      (measurable_slice_pos (measurable_fieldOf_joint I hh.meas) s).comp (measurable_id.add_const ξ)
    have hE2m : Measurable (fieldOf I h s) := measurable_slice_pos (measurable_fieldOf_joint I hh.meas) s
    have hm1 : Measurable (fun w : Phase => h s (w.1 + ξ, w.2)) :=
      (measurable_slice_of hh.meas s).comp ((measurable_fst.add_const ξ).prodMk measurable_snd)
    exact prod_normB_le I.geom (h1 := fun w : Phase => h s (w.1 + ξ, w.2)) (h2 := h s)
      (E1 := fun x : Pos => fieldOf I h s (x + ξ)) (E2 := fieldOf I h s) (CN := Cm) (Bd1 := Bp)
      (Bd2 := Bp) hm1 (measurable_slice_of hh.meas s) hE1m hE2m hCm0 hBp0 hBp0
      ((hh.bound s hs).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) hEb hLip (hbfin s hs)
  have hFm : Measurable fun p : ℝ × Phase => (fun s w => h s w • fieldOf I h s w.1) p.1 p.2 :=
    hh.meas.smul (measurable_field_fst (measurable_fieldOf_joint I hh.meas))
  have hFper : ∀ s, ∀ y ∈ I.geom.periods, ∀ z : Phase,
      (fun w => h s w • fieldOf I h s w.1) (z.1 + y, z.2) = (fun w => h s w • fieldOf I h s w.1) z :=
    fun s y hy z => field_periodic I.geom (fun t => fieldOf_periodic I h t) hh.periodic s y hy z
  have hFK : ∀ s ∈ Icc (0 : ℝ) t, normB I.geom (fun w : Phase => h s w • fieldOf I h s w.1)
      ≤ ENNReal.ofReal (CN * Bp * Bp) := fun s hs => hKb s ⟨hs.1, hs.2.trans htT.2⟩
  have hFfin : ∀ s ∈ Icc (0 : ℝ) t, normB I.geom (fun w : Phase => h s w • fieldOf I h s w.1) < ⊤ :=
    fun s hs => lt_of_le_of_lt (hFK s hs) ENNReal.ofReal_lt_top
  have hF'fin : ∀ s ∈ Icc (0 : ℝ) t, normB I.geom
      (fun w : Phase => (fun w' : Phase => h s w' • fieldOf I h s w'.1) (w.1 + ξ, w.2)) < ⊤ :=
    fun s hs => lt_of_le_of_lt (hK'b s ⟨hs.1, hs.2.trans htT.2⟩) ENNReal.ofReal_lt_top
  have hE4 : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ (g : Phase → Pos) (ξ' : Pos), Measurable g →
      (∀ y ∈ I.geom.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) →
      normB I.geom (fun z => SdivV I.σ τ g (z.1 + ξ', z.2) - SdivV I.σ τ g z)
        ≤ ENNReal.ofReal (CS * ‖ξ'‖ * τ ^ (-(2 : ℝ))) * normB I.geom g :=
    fun τ hτ g ξ' hg hpg => (hSE τ hτ).2.2.2 g ξ' hg hpg
  have hE2 : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ g : Phase → Pos, Measurable g →
      (∀ y ∈ I.geom.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) →
      normB I.geom (SdivV I.σ τ g) ≤ ENNReal.ofReal (CS * τ ^ (-(1 / 2 : ℝ))) * normB I.geom g :=
    fun τ hτ g hg hpg => (hSE τ hτ).2.1 g hg hpg
  have hnear := near_piece I.geom I.σ hCS0 hK0 hE4 ht1 (ξ := ξ) (F := fun s w => h s w • fieldOf I h s w.1)
    hFm hFper hFK
  have hfar := far_piece I.geom I.σ I.σ_pos hCS0 hE2 ht1 (ξ := ξ) (F := fun s w => h s w • fieldOf I h s w.1)
    hFm hFper hFfin hF'fin (Cg := Cm * (Bp + Bp)) (mul_nonneg hCm0 (by linarith))
    (B := fun s => normB I.geom (fun z => h s (z.1 + ξ, z.2) - h s z))
    (fun s hs => hgb s ⟨hs.1, hs.2.trans htT.2⟩)
  obtain ⟨hI1, hI2⟩ := shift_integrable_ae I hT hh ξ htT
  have hae := duhamel_shift_ae I hT hfm hper hh hdu ξ htT
  have hsplit : (fun z : Phase => ∫ s in (0 : ℝ)..t,
      (SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) (z.1 + ξ, z.2)
        - SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) z))
      =ᵐ[volume.restrict I.geom.domain] (fun z : Phase =>
        (∫ s in (0 : ℝ)..(t / 2), (SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) (z.1 + ξ, z.2)
          - SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) z))
        + ∫ s in (t / 2)..t, (SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) (z.1 + ξ, z.2)
          - SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) z)) := by
    filter_upwards [hI1, hI2] with z h1 h2
    have hD : IntervalIntegrable (fun s => SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) (z.1 + ξ, z.2)
        - SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) z) volume 0 t :=
      h2.sub h1
    have hsub1 : Set.uIcc (0 : ℝ) (t / 2) ⊆ Set.uIcc 0 t :=
      Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; left; constructor <;> linarith)
        (by rw [Set.mem_uIcc]; left; constructor <;> linarith)
    have hsub2 : Set.uIcc (t / 2) t ⊆ Set.uIcc 0 t :=
      Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; left; constructor <;> linarith)
        (by rw [Set.mem_uIcc]; left; constructor <;> linarith)
    exact (intervalIntegral.integral_add_adjacent_intervals (hD.mono_set hsub1)
      (hD.mono_set hsub2)).symm
  have hsplitN : normB I.geom (fun z : Phase => ∫ s in (0 : ℝ)..t,
      (SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) (z.1 + ξ, z.2)
        - SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) z))
      ≤ normB I.geom (fun z : Phase => ∫ s in (0 : ℝ)..(t / 2), (SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) (z.1 + ξ, z.2)
          - SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) z))
        + normB I.geom (fun z : Phase => ∫ s in (t / 2)..t, (SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) (z.1 + ξ, z.2)
          - SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) z)) := by
    rw [normB_congr_ae I.geom hsplit]
    exact normB_add_le' I.geom _ _
  have hfirst : normB I.geom (fun z : Phase => h t (z.1 + ξ, z.2) - h t z)
      ≤ normB I.geom (fun z : Phase => (Sfree I.σ t fIn (z.1 + ξ, z.2) - Sfree I.σ t fIn z))
        + normB I.geom (fun z : Phase => ∫ s in (0 : ℝ)..t,
          (SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) (z.1 + ξ, z.2)
            - SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) z)) := by
    rw [normB_congr_ae I.geom hae]
    exact normB_sub_le I.geom _ _
  have hE3 := hSt.2.2.1 fIn ξ hfm hper
  refine hfirst.trans ((add_le_add hE3 hsplitN).trans ?_)
  rw [add_assoc]
  exact add_le_add le_rfl (add_le_add hnear hfar)

/-- Uniform translation bound: the constant depends only on `(B0, Bd)` (through `translate_key_ineq_u`
and `weighted_gronwall`), not on `fIn`, `h` or `T`; `normB fIn ≤ B0` replaces the exact mass. -/
theorem translation_bound_u (I : Interaction) : ∀ (B0 : ℝ), 0 ≤ B0 → ∀ (Bd : ℝ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1) {fIn : Phase → ℝ} {h : ℝ → Phase → ℝ} (hh : BSolution I.geom T h Bd)
    (hdu : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict I.geom.domain),
      h t z = duhamel I.σ fIn (fieldOf I h) h t z)
    (hfm : Measurable fIn) (hper : ∀ y ∈ I.geom.periods, ∀ z : Phase, fIn (z.1 + y, z.2) = fIn z)
    (hfin : normB I.geom fIn ≤ ENNReal.ofReal B0),
    ∀ t ∈ Ioc (0 : ℝ) T, ∀ ξ : Pos,
      normB I.geom (fun z => h t (z.1 + ξ, z.2) - h t z) ≤ ENNReal.ofReal (C * ‖ξ‖ * t ^ (-(3 / 2 : ℝ))) := by
  intro B0 hB0 Bd
  obtain ⟨CS, CN, Cm, hCS0, hCN0, hCm0, hkeyU⟩ := translate_key_ineq_u I
  obtain ⟨Cgr, hgr⟩ := weighted_gronwall (Real.toNNReal (CS * (Cm * (max Bd 0 + max Bd 0)) * (2 : ℝ) ^ (3 / 2 : ℝ)))
  have hD0 : (0 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have hBp0 : 0 ≤ max Bd 0 := le_max_right _ _
  have hK0 : (0 : ℝ) ≤ CN * max Bd 0 * max Bd 0 := mul_nonneg (mul_nonneg hCN0 hBp0) hBp0
  have hCg0 : (0 : ℝ) ≤ Cm * (max Bd 0 + max Bd 0) := mul_nonneg hCm0 (by linarith)
  refine ⟨(Cgr : ℝ) * (CS * B0 + 2 * CS * (CN * max Bd 0 * max Bd 0)), mul_nonneg (NNReal.coe_nonneg _)
    (add_nonneg (mul_nonneg hCS0 hB0) (mul_nonneg (mul_nonneg (by norm_num) hCS0) hK0)), ?_⟩
  intro T hT fIn h hh hdu hfm hper hfin
  have hkey := hkeyU hT hfm hper hh hdu
  intro t ht ξ
  have hξ0 : 0 ≤ ‖ξ‖ := norm_nonneg _
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ≥0∞, ∀ s, u s = ENNReal.ofReal (s ^ (3 / 2 : ℝ)) *
      normB I.geom (fun z => h s (z.1 + ξ, z.2) - h s z) := ⟨_, fun s => rfl⟩
  have hshift : Measurable fun p : ℝ × Phase => h p.1 (p.2.1 + ξ, p.2.2) :=
    hh.meas.comp (measurable_fst.prodMk (((measurable_fst.comp measurable_snd).add_const ξ).prodMk
      (measurable_snd.comp measurable_snd)))
  have hδm : Measurable fun p : ℝ × Phase => h p.1 (p.2.1 + ξ, p.2.2) - h p.1 p.2 :=
    hshift.sub hh.meas
  have hBm : Measurable fun s : ℝ => normB I.geom (fun z => h s (z.1 + ξ, z.2) - h s z) :=
    measurable_normB_time I.geom hδm
  have hum : Measurable u := by
    have hu_eq : u = fun s : ℝ => ENNReal.ofReal (s ^ (3 / 2 : ℝ)) *
        normB I.geom (fun z => h s (z.1 + ξ, z.2) - h s z) := funext hu
    rw [hu_eq]
    exact (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul hBm
  have hbd : ∀ s ∈ Icc (0 : ℝ) T,
      normB I.geom (fun z => h s (z.1 + ξ, z.2) - h s z) ≤ ENNReal.ofReal (max Bd 0 + max Bd 0) := by
    intro s hs
    have hb1 : normB I.geom (h s) ≤ ENNReal.ofReal (max Bd 0) :=
      (hh.bound s hs).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    refine (normB_sub_le I.geom (fun z : Phase => h s (z.1 + ξ, z.2)) (fun z : Phase => h s z)).trans ?_
    rw [normB_shift I.geom (measurable_slice_of hh.meas s) (hh.periodic s) ξ]
    calc normB I.geom (h s) + normB I.geom (h s)
        ≤ ENNReal.ofReal (max Bd 0) + ENNReal.ofReal (max Bd 0) := add_le_add hb1 hb1
      _ = ENNReal.ofReal (max Bd 0 + max Bd 0) := (ENNReal.ofReal_add hBp0 hBp0).symm
  have hbdK : ∃ K' : ℝ≥0, ∀ s ∈ Icc (0 : ℝ) T, u s ≤ K' :=
    ⟨Real.toNNReal (max Bd 0 + max Bd 0), fun s hs => by
      rw [hu s]
      calc ENNReal.ofReal (s ^ (3 / 2 : ℝ)) * normB I.geom (fun z => h s (z.1 + ξ, z.2) - h s z)
          ≤ 1 * normB I.geom (fun z => h s (z.1 + ξ, z.2) - h s z) :=
            mul_le_mul_of_nonneg_right ((ENNReal.ofReal_le_ofReal
              (Real.rpow_le_one hs.1 (hs.2.trans hT.2) (by norm_num))).trans ENNReal.ofReal_one.le) zero_le
        _ ≤ ENNReal.ofReal (max Bd 0 + max Bd 0) := by rw [one_mul]; exact hbd s hs⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0∞, A = ENNReal.ofReal (CS * ‖ξ‖) * normB I.geom fIn +
      ENNReal.ofReal (2 * CS * (CN * max Bd 0 * max Bd 0) * ‖ξ‖) := ⟨_, rfl⟩
  have hstep : ∀ s ∈ Icc (0 : ℝ) T, u s ≤ A + ENNReal.ofReal (CS * (Cm * (max Bd 0 + max Bd 0)) * (2 : ℝ) ^ (3 / 2 : ℝ)) *
      ∫⁻ r in Ioc 0 s, ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) * u r := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h0 | hpos
    · rw [← h0, hu 0, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), ENNReal.ofReal_zero, zero_mul]
      exact zero_le
    · have hsT : s ≤ 1 := hs.2.trans hT.2
      have hs32 : 0 < s ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hpos _
      have hid : s ^ (3 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ)) = 1 := by
        rw [Real.rpow_neg hpos.le, mul_inv_cancel₀ hs32.ne']
      have hle1 : s ^ (3 / 2 : ℝ) * s⁻¹ ≤ 1 := by
        have h32 : s ^ (3 / 2 : ℝ) = s * s ^ (1 / 2 : ℝ) := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one]
        rw [h32, mul_assoc, mul_comm (s ^ (1 / 2 : ℝ)) s⁻¹, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
        exact Real.rpow_le_one hpos.le hsT (by norm_num)
      have hc0 : 0 ≤ 2 * CS * (CN * max Bd 0 * max Bd 0) * ‖ξ‖ := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCS0) hK0) hξ0
      have e1 : ENNReal.ofReal (s ^ (3 / 2 : ℝ)) * ENNReal.ofReal (CS * ‖ξ‖ * s ^ (-(3 / 2 : ℝ)))
          = ENNReal.ofReal (CS * ‖ξ‖) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _)]
        congr 1
        linear_combination (CS * ‖ξ‖) * hid
      have T1 : ENNReal.ofReal (s ^ (3 / 2 : ℝ)) *
          (ENNReal.ofReal (CS * ‖ξ‖ * s ^ (-(3 / 2 : ℝ))) * normB I.geom fIn)
          ≤ ENNReal.ofReal (CS * ‖ξ‖) * normB I.geom fIn :=
        le_of_eq (by rw [← mul_assoc, e1])
      have T2 : ENNReal.ofReal (s ^ (3 / 2 : ℝ)) * ENNReal.ofReal (2 * CS * (CN * max Bd 0 * max Bd 0) * ‖ξ‖ * s⁻¹)
          ≤ ENNReal.ofReal (2 * CS * (CN * max Bd 0 * max Bd 0) * ‖ξ‖) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc s ^ (3 / 2 : ℝ) * (2 * CS * (CN * max Bd 0 * max Bd 0) * ‖ξ‖ * s⁻¹)
            = (2 * CS * (CN * max Bd 0 * max Bd 0) * ‖ξ‖) * (s ^ (3 / 2 : ℝ) * s⁻¹) := by ring
          _ ≤ (2 * CS * (CN * max Bd 0 * max Bd 0) * ‖ξ‖) * 1 := mul_le_mul_of_nonneg_left hle1 hc0
          _ = 2 * CS * (CN * max Bd 0 * max Bd 0) * ‖ξ‖ := mul_one _
      have hpt : ∀ r ∈ Set.Ioc (s / 2) s,
          ENNReal.ofReal (s ^ (3 / 2 : ℝ)) * (ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) *
            normB I.geom (fun z => h r (z.1 + ξ, z.2) - h r z))
          ≤ ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ)) * (ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) * u r) := by
        intro r hr
        have hr0 : 0 < r := by linarith [hr.1]
        have hle : s ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * r ^ (3 / 2 : ℝ) := by
          calc s ^ (3 / 2 : ℝ) ≤ (2 * r) ^ (3 / 2 : ℝ) :=
                Real.rpow_le_rpow hpos.le (by linarith [hr.1]) (by norm_num)
            _ = (2 : ℝ) ^ (3 / 2 : ℝ) * r ^ (3 / 2 : ℝ) := Real.mul_rpow (by norm_num) hr0.le
        have key2 : ENNReal.ofReal (s ^ (3 / 2 : ℝ)) * normB I.geom (fun z => h r (z.1 + ξ, z.2) - h r z)
            ≤ ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ)) * u r := by
          calc ENNReal.ofReal (s ^ (3 / 2 : ℝ)) * normB I.geom (fun z => h r (z.1 + ξ, z.2) - h r z)
              ≤ ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ) * r ^ (3 / 2 : ℝ)) *
                  normB I.geom (fun z => h r (z.1 + ξ, z.2) - h r z) :=
                mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hle) zero_le
            _ = ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ)) * u r := by
                rw [hu r, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ))]; ring
        calc ENNReal.ofReal (s ^ (3 / 2 : ℝ)) * (ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) *
              normB I.geom (fun z => h r (z.1 + ξ, z.2) - h r z))
            = ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) * (ENNReal.ofReal (s ^ (3 / 2 : ℝ)) *
                normB I.geom (fun z => h r (z.1 + ξ, z.2) - h r z)) := by ring
          _ ≤ ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) * (ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ)) * u r) :=
                mul_le_mul_of_nonneg_left key2 zero_le
          _ = ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ)) * (ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) * u r) := by
                ring
      have T3 : ENNReal.ofReal (s ^ (3 / 2 : ℝ)) * (ENNReal.ofReal (CS * (Cm * (max Bd 0 + max Bd 0))) *
            ∫⁻ r in Set.Ioc (s / 2) s, ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) *
              normB I.geom (fun z => h r (z.1 + ξ, z.2) - h r z))
          ≤ ENNReal.ofReal (CS * (Cm * (max Bd 0 + max Bd 0)) * (2 : ℝ) ^ (3 / 2 : ℝ)) *
              ∫⁻ r in Set.Ioc 0 s, ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) * u r := by
        calc ENNReal.ofReal (s ^ (3 / 2 : ℝ)) * (ENNReal.ofReal (CS * (Cm * (max Bd 0 + max Bd 0))) *
              ∫⁻ r in Set.Ioc (s / 2) s, ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) *
                normB I.geom (fun z => h r (z.1 + ξ, z.2) - h r z))
            = ENNReal.ofReal (CS * (Cm * (max Bd 0 + max Bd 0))) * ∫⁻ r in Set.Ioc (s / 2) s,
                ENNReal.ofReal (s ^ (3 / 2 : ℝ)) * (ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) *
                  normB I.geom (fun z => h r (z.1 + ξ, z.2) - h r z)) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; ring
          _ ≤ ENNReal.ofReal (CS * (Cm * (max Bd 0 + max Bd 0))) * ∫⁻ r in Set.Ioc (s / 2) s,
                ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ)) * (ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) * u r) :=
              mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioc (fun r hr => hpt r hr)) zero_le
          _ = ENNReal.ofReal (CS * (Cm * (max Bd 0 + max Bd 0))) * ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ)) * ∫⁻ r in Set.Ioc (s / 2) s,
                ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) * u r := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; ring
          _ ≤ ENNReal.ofReal (CS * (Cm * (max Bd 0 + max Bd 0))) * ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ)) * ∫⁻ r in Set.Ioc 0 s,
                ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) * u r :=
              mul_le_mul_of_nonneg_left (lintegral_mono_set (Set.Ioc_subset_Ioc_left (by linarith))) zero_le
          _ = ENNReal.ofReal (CS * (Cm * (max Bd 0 + max Bd 0)) * (2 : ℝ) ^ (3 / 2 : ℝ)) * ∫⁻ r in Set.Ioc 0 s,
                ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) * u r := by
              rw [ENNReal.ofReal_mul (mul_nonneg hCS0 hCg0)]
      have hsx := hkey s ⟨hpos, hs.2⟩ ξ
      have hmain := mul_le_mul_of_nonneg_left hsx (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (s ^ (3 / 2 : ℝ)))
      rw [mul_add, mul_add] at hmain
      rw [hu s, hA]
      exact hmain.trans (add_le_add (add_le_add T1 T2) T3)
  have hgron := hgr T hT u A hum hbdK hstep t ⟨ht.1.le, ht.2⟩
  have hpa : 0 ≤ CS * ‖ξ‖ := mul_nonneg hCS0 hξ0
  have hqa : 0 ≤ 2 * CS * (CN * max Bd 0 * max Bd 0) * ‖ξ‖ := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCS0) hK0) hξ0
  have hA' : A ≤ ENNReal.ofReal ((CS * B0 + 2 * CS * (CN * max Bd 0 * max Bd 0)) * ‖ξ‖) := by
    have h1 : ENNReal.ofReal (CS * ‖ξ‖) * normB I.geom fIn ≤ ENNReal.ofReal (CS * ‖ξ‖ * B0) := by
      rw [ENNReal.ofReal_mul hpa]
      exact mul_le_mul_of_nonneg_left hfin zero_le
    rw [hA]
    calc ENNReal.ofReal (CS * ‖ξ‖) * normB I.geom fIn + ENNReal.ofReal (2 * CS * (CN * max Bd 0 * max Bd 0) * ‖ξ‖)
        ≤ ENNReal.ofReal (CS * ‖ξ‖ * B0) + ENNReal.ofReal (2 * CS * (CN * max Bd 0 * max Bd 0) * ‖ξ‖) :=
          add_le_add h1 le_rfl
      _ = ENNReal.ofReal ((CS * B0 + 2 * CS * (CN * max Bd 0 * max Bd 0)) * ‖ξ‖) := by
        rw [← ENNReal.ofReal_add (mul_nonneg hpa hB0) hqa]; congr 1; ring
  have hinv : ENNReal.ofReal (t ^ (-(3 / 2 : ℝ))) * ENNReal.ofReal (t ^ (3 / 2 : ℝ)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), Real.rpow_neg ht.1.le,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos ht.1 _).ne', ENNReal.ofReal_one]
  have hCgr : (Cgr : ℝ≥0∞) = ENNReal.ofReal (Cgr : ℝ) := ENNReal.ofReal_coe_nnreal.symm
  calc normB I.geom (fun z => h t (z.1 + ξ, z.2) - h t z)
      = (ENNReal.ofReal (t ^ (-(3 / 2 : ℝ))) * ENNReal.ofReal (t ^ (3 / 2 : ℝ))) *
          normB I.geom (fun z => h t (z.1 + ξ, z.2) - h t z) := by rw [hinv, one_mul]
    _ = ENNReal.ofReal (t ^ (-(3 / 2 : ℝ))) * u t := by rw [hu t]; ring
    _ ≤ ENNReal.ofReal (t ^ (-(3 / 2 : ℝ))) * ((Cgr : ℝ≥0∞) * A) :=
        mul_le_mul_of_nonneg_left hgron zero_le
    _ ≤ ENNReal.ofReal (t ^ (-(3 / 2 : ℝ))) * (ENNReal.ofReal (Cgr : ℝ) *
          ENNReal.ofReal ((CS * B0 + 2 * CS * (CN * max Bd 0 * max Bd 0)) * ‖ξ‖)) := by
        rw [hCgr]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA' zero_le) zero_le
    _ = ENNReal.ofReal ((Cgr : ℝ) * (CS * B0 + 2 * CS * (CN * max Bd 0 * max Bd 0)) * ‖ξ‖ * t ^ (-(3 / 2 : ℝ))) := by
        rw [← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
        congr 1; ring
/-- Uniform step bound: for all `C1, Bd` there is `K0` (an explicit function of `C1, Bd` and the universal
constants of `step_abstract` and `rho_bounds`), valid for every solution `h` with these data. -/
theorem step_time_u (I : Interaction) : ∀ (C1 Bd : ℝ), ∃ K0 : ℝ, 0 ≤ K0 ∧
    ∀ {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1) {h : ℝ → Phase → ℝ} (hh : BSolution I.geom T h Bd)
    (htr : ∀ t ∈ Ioc (0 : ℝ) T, ∀ ξ : Pos,
      normB I.geom (fun z => h t (z.1 + ξ, z.2) - h t z) ≤
        ENNReal.ofReal (C1 * ‖ξ‖ * t ^ (-(3 / 2 : ℝ)))),
    ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ξ : Pos, 4 * ‖ξ‖ ≤ t ^ (3 / 2 : ℝ) / 8 →
      ‖fieldOf I h t (x + ξ) - fieldOf I h t x‖ ≤ K0 * t ^ (-(9 / (2 * 256) : ℝ)) * ‖ξ‖ := by
  intro C1 Bd
  obtain ⟨Cn, Cf, hCn, hCf, hS⟩ := step_abstract I
  obtain ⟨Cρ, hCρ, hρb⟩ := rho_bounds I.geom
  have hC1'0 : 0 ≤ max C1 0 := le_max_right _ _
  have hBp0 : 0 ≤ max Bd 0 := le_max_right _ _
  have hc1n : 0 ≤ (1 / 4 : ℝ) ^ (1 - 3 / (256 : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have hc2n : 0 ≤ (1 / 8 : ℝ) ^ (-(3 / 256 : ℝ)) := Real.rpow_nonneg (by norm_num) _
  refine ⟨Cn * (1 / 4 : ℝ) ^ (1 - 3 / (256 : ℝ)) * Cρ * max C1 0 +
      Cf * (1 / 8 : ℝ) ^ (-(3 / 256 : ℝ)) * Cρ * max Bd 0,
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCn hc1n) hCρ) hC1'0)
      (mul_nonneg (mul_nonneg (mul_nonneg hCf hc2n) hCρ) hBp0), ?_⟩
  intro T hT h hh htr
  have hT1 : T ≤ 1 := hT.2
  intro t ht x ξ hξ
  have ht0 : 0 < t := ht.1
  have htT : t ≤ 1 := le_trans ht.2 hT1
  have hm : ∀ s : ℝ, Measurable (h s) := fun s =>
    hh.meas.comp (measurable_const.prodMk measurable_id)
  have hper : ∀ s : ℝ, ∀ y ∈ I.geom.periods, ∀ z : Phase, h s (z.1 + y, z.2) = h s z := hh.periodic
  have hmt : Measurable (fun z : Phase => h t (z.1 + ξ, z.2)) :=
    (hm t).comp ((measurable_fst.add_const ξ).prodMk measurable_snd)
  have hgper : ∀ y ∈ I.geom.periods, ∀ z : Phase, h t (z.1 + y + ξ, z.2) = h t (z.1 + ξ, z.2) := by
    intro y hy z
    rw [show z.1 + y + ξ = (z.1 + ξ) + y by abel]
    exact hper t y hy (z.1 + ξ, z.2)
  have hDper : ∀ y ∈ I.geom.periods, ∀ z : Phase,
      h t ((z.1 + y) + ξ, z.2) - h t (z.1 + y, z.2) = h t (z.1 + ξ, z.2) - h t z := by
    intro y hy z
    rw [hgper y hy z, hper t y hy z]
  have hDm : Measurable (fun z : Phase => h t (z.1 + ξ, z.2) - h t z) := hmt.sub (hm t)
  have hnB : normB I.geom (h t) ≤ ENNReal.ofReal Bd := hh.bound t ⟨ht.1.le, ht.2⟩
  have hnB' : normB I.geom (h t) ≤ ENNReal.ofReal (max Bd 0) :=
    hnB.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hnBfin : normB I.geom (h t) < ⊤ := lt_of_le_of_lt hnB' ENNReal.ofReal_lt_top
  have hnBtr : normB I.geom (fun z => h t (z.1 + ξ, z.2)) < ⊤ := by
    rw [normB_shift I.geom (hm t) (hper t) ξ]
    exact hnBfin
  have hDB : normB I.geom (fun z => h t (z.1 + ξ, z.2) - h t z) ≤
      ENNReal.ofReal (max C1 0 * ‖ξ‖ * t ^ (-(3 / 2 : ℝ))) := by
    refine (htr t ht ξ).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      (Real.rpow_nonneg ht0.le _)
  -- density bounds for the translated difference and for the density itself
  have hρ := hρb (hm t) (hper t)
  have hρfin : eLpNorm (rhoOf (h t)) 256 (volume.restrict I.geom.cell) ≤
      ENNReal.ofReal (Cρ * max Bd 0) := by
    refine le_add_self.trans (hρ.trans ?_)
    rw [ENNReal.ofReal_mul hCρ]
    gcongr
  have hρ1fin : eLpNorm (rhoOf (h t)) 1 (volume.restrict I.geom.cell) < ⊤ :=
    (le_self_add.trans_lt (hρ.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hnBfin)))
  have hρ256fin : eLpNorm (rhoOf (h t)) 256 (volume.restrict I.geom.cell) < ⊤ :=
    lt_of_le_of_lt hρfin ENNReal.ofReal_lt_top
  have hρ256R : (eLpNorm (rhoOf (h t)) 256 (volume.restrict I.geom.cell)).toReal ≤ Cρ * max Bd 0 :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hCρ hBp0) hρfin
  have hΔ := hρb hDm hDper
  have hΔsum : eLpNorm (rhoOf (fun z => h t (z.1 + ξ, z.2) - h t z)) 1 (volume.restrict I.geom.cell) +
      eLpNorm (rhoOf (fun z => h t (z.1 + ξ, z.2) - h t z)) 256 (volume.restrict I.geom.cell) ≤
      ENNReal.ofReal (Cρ * (max C1 0 * ‖ξ‖ * t ^ (-(3 / 2 : ℝ)))) := by
    refine hΔ.trans ?_
    rw [ENNReal.ofReal_mul hCρ]
    gcongr
  have hΔfin : eLpNorm (rhoOf (fun z => h t (z.1 + ξ, z.2) - h t z)) 256
      (volume.restrict I.geom.cell) < ⊤ :=
    lt_of_le_of_lt (le_add_self.trans hΔsum) ENNReal.ofReal_lt_top
  have hΔ1fin : eLpNorm (rhoOf (fun z => h t (z.1 + ξ, z.2) - h t z)) 1
      (volume.restrict I.geom.cell) < ⊤ :=
    lt_of_le_of_lt (le_self_add.trans hΔsum) ENNReal.ofReal_lt_top
  have hΔ256R : (eLpNorm (rhoOf (fun z => h t (z.1 + ξ, z.2) - h t z)) 256
      (volume.restrict I.geom.cell)).toReal ≤ Cρ * (max C1 0 * ‖ξ‖ * t ^ (-(3 / 2 : ℝ))) :=
    ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg hCρ (mul_nonneg (mul_nonneg hC1'0 (norm_nonneg _)) (Real.rpow_nonneg ht0.le _)))
      (le_add_self.trans hΔsum)
  have hΔae : ∀ᵐ y ∂(volume.restrict I.geom.cell),
      rhoOf (fun z => h t (z.1 + ξ, z.2) - h t z) y = rhoOf (h t) (y + ξ) - rhoOf (h t) y := by
    filter_upwards [rhoOf_sub_ae I.geom hmt (hm t) hnBtr hnBfin] with y hy
    exact hy
  -- the step lemma
  have hr : 0 < t ^ (3 / 2 : ℝ) / 8 := div_pos (Real.rpow_pos_of_pos ht0 _) (by norm_num)
  have hr8 : t ^ (3 / 2 : ℝ) / 8 ≤ 1 / 8 := by
    have : t ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one ht0.le htT (by norm_num)
    linarith
  have hS' := hS (t ^ (3 / 2 : ℝ) / 8) hr hr8 (rhoOf (h t))
    (rhoOf (fun z => h t (z.1 + ξ, z.2) - h t z)) ξ x hξ (measurable_rhoOf (hm t))
    (rhoOf_periodic_pos I.geom (hper t)) hρ1fin hρ256fin
    (measurable_rhoOf hDm) hΔ1fin hΔfin hΔae
  have hnC : 0 ≤ Cn * (2 * (t ^ (3 / 2 : ℝ) / 8)) ^ (1 - 3 / (256 : ℝ)) := by
    refine mul_nonneg hCn (Real.rpow_nonneg (by linarith) _)
  have hnF : 0 ≤ ‖ξ‖ * Cf * (t ^ (3 / 2 : ℝ) / 8) ^ (-(3 / 256 : ℝ)) :=
    mul_nonneg (mul_nonneg (norm_nonneg _) hCf) (Real.rpow_nonneg hr.le _)
  have eA := rpow_near_id ht0
  have eB := rpow_far_id ht0
  show ‖kconv I (rhoOf (h t)) (x + ξ) - kconv I (rhoOf (h t)) x‖ ≤ _
  calc ‖kconv I (rhoOf (h t)) (x + ξ) - kconv I (rhoOf (h t)) x‖
      ≤ Cn * (2 * (t ^ (3 / 2 : ℝ) / 8)) ^ (1 - 3 / (256 : ℝ)) *
          (eLpNorm (rhoOf (fun z => h t (z.1 + ξ, z.2) - h t z)) 256
            (volume.restrict I.geom.cell)).toReal +
        ‖ξ‖ * Cf * (t ^ (3 / 2 : ℝ) / 8) ^ (-(3 / 256 : ℝ)) *
          (eLpNorm (rhoOf (h t)) 256 (volume.restrict I.geom.cell)).toReal := hS'
    _ ≤ Cn * (2 * (t ^ (3 / 2 : ℝ) / 8)) ^ (1 - 3 / (256 : ℝ)) *
          (Cρ * (max C1 0 * ‖ξ‖ * t ^ (-(3 / 2 : ℝ)))) +
        ‖ξ‖ * Cf * (t ^ (3 / 2 : ℝ) / 8) ^ (-(3 / 256 : ℝ)) * (Cρ * max Bd 0) :=
        add_le_add (mul_le_mul_of_nonneg_left hΔ256R hnC)
          (mul_le_mul_of_nonneg_left hρ256R hnF)
    _ = (Cn * (1 / 4 : ℝ) ^ (1 - 3 / (256 : ℝ)) * Cρ * max C1 0 +
          Cf * (1 / 8 : ℝ) ^ (-(3 / 256 : ℝ)) * Cρ * max Bd 0) *
          t ^ (-(9 / (2 * 256) : ℝ)) * ‖ξ‖ := by
        have key : Cn * (2 * (t ^ (3 / 2 : ℝ) / 8)) ^ (1 - 3 / (256 : ℝ)) *
            (Cρ * (max C1 0 * ‖ξ‖ * t ^ (-(3 / 2 : ℝ)))) =
            Cn * Cρ * max C1 0 * ‖ξ‖ * ((2 * (t ^ (3 / 2 : ℝ) / 8)) ^ (1 - 3 / (256 : ℝ)) *
              t ^ (-(3 / 2 : ℝ))) := by ring
        have key2 : ‖ξ‖ * Cf * (t ^ (3 / 2 : ℝ) / 8) ^ (-(3 / 256 : ℝ)) * (Cρ * max Bd 0) =
            Cf * Cρ * max Bd 0 * ‖ξ‖ * (t ^ (3 / 2 : ℝ) / 8) ^ (-(3 / 256 : ℝ)) := by ring
        rw [key, key2, eA, eB]
        ring

/-- Uniform Lipschitz bound: for all `C1, Bd` there is `C`, valid for every solution with these data. -/
theorem lip_bound_u (I : Interaction) : ∀ (C1 Bd : ℝ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1) {h : ℝ → Phase → ℝ} (hh : BSolution I.geom T h Bd)
    (htr : ∀ t ∈ Ioc (0 : ℝ) T, ∀ ξ : Pos,
      normB I.geom (fun z => h t (z.1 + ξ, z.2) - h t z) ≤
        ENNReal.ofReal (C1 * ‖ξ‖ * t ^ (-(3 / 2 : ℝ)))),
    ∀ t ∈ Ioc (0 : ℝ) T, ∀ x y : Pos,
      ‖fieldOf I h t x - fieldOf I h t y‖ ≤ C * t ^ (-(9 / (2 * 256) : ℝ)) * ‖x - y‖ := by
  intro C1 Bd
  obtain ⟨K0, hK0, hstep0⟩ := step_time_u I C1 Bd
  refine ⟨K0, hK0, ?_⟩
  intro T hT h hh htr
  have hstep := hstep0 hT hh htr
  intro t ht x y
  have ht0 : 0 < t := ht.1
  have hK : 0 ≤ K0 * t ^ (-(9 / (2 * 256) : ℝ)) :=
    mul_nonneg hK0 (Real.rpow_nonneg ht0.le _)
  have hr : 0 < t ^ (3 / 2 : ℝ) / 8 := div_pos (Real.rpow_pos_of_pos ht0 _) (by norm_num)
  have hL := lipschitz_of_steps (E := fieldOf I h t) hr hK
    (fun x' ξ hξ => hstep t ht x' ξ hξ) y x
  exact hL

/-- Uniform one-field bound: for all `B0 ≥ 0, Bd` there is the Lipschitz constant `C` of `fieldOf I h`
(`OneField`), valid for every solution `h` with these data (`normB fIn ≤ B0`, `BSolution … Bd`). -/
theorem field_oneField_u (I : Interaction) : ∀ (B0 : ℝ), 0 ≤ B0 → ∀ (Bd : ℝ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1) {fIn : Phase → ℝ} {h : ℝ → Phase → ℝ}
    (hh : BSolution I.geom T h Bd) (hfm : Measurable fIn)
    (hper : ∀ y ∈ I.geom.periods, ∀ z : Phase, fIn (z.1 + y, z.2) = fIn z)
    (hfin : normB I.geom fIn ≤ ENNReal.ofReal B0)
    (hdu : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict I.geom.domain),
      h t z = duhamel I.σ fIn (fieldOf I h) h t z),
    OneField T (fieldOf I h) (fun t => C * t ^ (-(9 / (2 * 256) : ℝ))) := by
  intro B0 hB0 Bd
  obtain ⟨C1, hC1, htrU⟩ := translation_bound_u I B0 hB0 Bd
  obtain ⟨C, hC, hlipU⟩ := lip_bound_u I C1 Bd
  refine ⟨C, hC, fun {T} hT {fIn} {h} hh hfm hper hfin hdu => ?_⟩
  have hfin' : normB I.geom fIn < ⊤ := lt_of_le_of_lt hfin ENNReal.ofReal_lt_top
  obtain ⟨hcont, -⟩ := field_cont_bdd I hT hh hfm hper hfin' hdu
  have htr := htrU hT hh hdu hfm hper hfin
  refine ⟨hcont, ?_, ?_, ?_⟩
  · exact (intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -(9 / (2 * 256) : ℝ))).const_mul C
  · intro t ht
    exact mul_nonneg hC (Real.rpow_nonneg ht.1 _)
  · intro t ht x y
    exact hlipU hT hh htr t ht x y

/-- The marginal of the one-particle flow with field `fieldOf I h` is the density `h t` (the
identification used in `exists_prob_solution`, extracted as a statement; `W` is any Wiener measure). -/
theorem margAt_fieldOf_eq (I : Interaction) {α Mα Λ : ℝ} (hα : 0 < α) {T : ℝ≥0}
    (hT : (T : ℝ) ∈ Ioc (0 : ℝ) 1) {fIn : Phase → ℝ} (hfI : IsInitialDensity I.geom α Mα Λ fIn)
    {Bd : ℝ} {h : ℝ → Phase → ℝ} (hh : BSolution I.geom (T : ℝ) h Bd)
    (hdu : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict I.geom.domain),
      h t z = duhamel I.σ (perExt I.geom fIn) (fieldOf I h) h t z)
    (hfin : normB I.geom (perExt I.geom fIn) < ⊤)
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) :
    ∀ t ∈ Icc (0 : ℝ) T, margAt I T fIn (fieldOf I h) W t =
        (volume.restrict I.geom.domain).withDensity (fun z => ENNReal.ofReal (h t z)) ∧
      ∀ᵐ z ∂(volume.restrict I.geom.domain), 0 ≤ h t z := by
  have hfm' : Measurable (perExt I.geom fIn) := perExt_measurable I.geom hfI.1
  have hper' := perExt_periodic I.geom fIn
  obtain ⟨M, hM⟩ := fieldOf_bdd I hh
  obtain ⟨C, hC, hF⟩ := field_oneField I hT hh hfm' hper' hfin hdu
  have hEper : ∀ t, ∀ y ∈ I.geom.periods, ∀ x : Pos, fieldOf I h t (x + y) = fieldOf I h t x :=
    fun t y hy x => fieldOf_periodic I h t y hy x
  obtain ⟨hprob, hinit, hnarrow, hweak⟩ :=
    onePath_marginals_weak I ⟨α, Mα, Λ, hα, hfI⟩ hF ⟨M, hM⟩ hEper hW
  have hlin : IsLinSol I T fIn (margAt I T fIn (fieldOf I h) W) (fieldOf I h) :=
    { prob := hprob
      carried := fun t _ => margAt_carried I T fIn (fieldOf I h) W t
      initial := hinit
      narrow := hnarrow
      bdd := ⟨M, hM⟩
      periodic := fun t => fieldOf_periodic I h t
      borel := measurable_fieldOf_joint I hh.meas
      weak := hweak }
  have hlin' : IsLinSol I ((T : ℝ).toNNReal) fIn (margAt I T fIn (fieldOf I h) W) (fieldOf I h) := by
    rw [Real.toNNReal_coe]
    exact hlin
  obtain ⟨Bd1, g, hg, hdug, hfg⟩ := prob_solution_is_B I hT hlin' hfI.1 (fun z => hfI.2.1 z) hfin
  obtain ⟨Bd0, h0, -, -, huniq⟩ := linear_exists_unique I.geom I.σ I.σ_pos (T : ℝ) hT
    (fieldOf I h) (measurable_fieldOf_joint I hh.meas) (fun t y hy x => fieldOf_periodic I h t y hy x)
    M hM (perExt I.geom fIn) hfm' hper' hfin
  have hg_eq := huniq Bd1 g hg hdug
  have hh_eq := huniq Bd h hh hdu
  have hfw : ∀ t ∈ Icc (0 : ℝ) T,
      margAt I T fIn (fieldOf I h) W t = (volume.restrict I.geom.domain).withDensity
        (fun z => ENNReal.ofReal (h t z)) ∧
      ∀ᵐ z ∂(volume.restrict I.geom.domain), 0 ≤ h t z := by
    intro t ht
    obtain ⟨hft, hgnn⟩ := hfg t ht
    have hgh : g t =ᵐ[volume.restrict I.geom.domain] h t := (hg_eq t ht).trans (hh_eq t ht).symm
    refine ⟨?_, ?_⟩
    · rw [hft]
      refine withDensity_congr_ae ?_
      filter_upwards [hgh] with z hz
      simp [hz]
    · filter_upwards [hgh, hgnn] with z hz hz0
      rw [← hz]
      exact hz0
  exact hfw

/-- A one-particle solution for the field `E` is one for `E'` when the fields agree on `[0,T] × Pos`. -/
theorem isOneParticleSol_congr {I : Interaction} {T : ℝ≥0} {E E' : ℝ → Pos → Pos}
    (hEE : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, E t x = E' t x) {z0 : Phase} {w : C(ℝ≥0, Pos)} {γ : ℝ → Phase}
    (hγ : IsOneParticleSol I E T z0 w γ) : IsOneParticleSol I E' T z0 w γ := by
  refine
    { continuousOn := hγ.continuousOn
      start := hγ.start
      intervalIntegrable_field := ?_
      position := hγ.position
      velocity := ?_ }
  · obtain ⟨h1, h2⟩ := hγ.intervalIntegrable_field
    exact ⟨h1.congr_fun (fun s hs => hEE s ⟨hs.1.le, hs.2⟩ _) measurableSet_Ioc,
      h2.congr_fun (fun s hs => absurd (lt_of_lt_of_le hs.1 hs.2)
        (not_lt.mpr (NNReal.coe_nonneg T))) measurableSet_Ioc⟩
  · intro t ht
    rw [hγ.velocity t ht]
    congr 2
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [Set.uIcc_of_le ht.1] at hs
    exact hEE s ⟨hs.1, hs.2.trans ht.2⟩ _

/-- Two one-particle solutions for the same field agree on `[0,T]`. -/
theorem sol_unique_on {I : Interaction} {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) {z0 : Phase} {w : C(ℝ≥0, Pos)} (hw0 : w 0 = 0) {a b : ℝ → Phase}
    (ha : IsOneParticleSol I E T z0 w a) (hb : IsOneParticleSol I E T z0 w b) :
    ∀ t ∈ Icc (0 : ℝ) T, a t = b t := by
  obtain ⟨γ, -, hu⟩ := onePath_exists_unique (I := I) hF hw0 z0
  intro t ht
  rw [hu a ha t ht, hu b hb t ht]

/-- The one-particle path does not depend on the field outside `[0,T] × Pos` (for `w 0 = 0`). -/
theorem onePath_congr_of {I : Interaction} {T : ℝ≥0} {E E' : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) (hEE : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, E t x = E' t x)
    {z0 : Phase} {w : C(ℝ≥0, Pos)} (hw0 : w 0 = 0) :
    onePath I T E z0 w = onePath I T E' z0 w := by
  by_cases hex : ∃ γ : ℝ → Phase, IsOneParticleSol I E T z0 w γ
  · obtain ⟨γ, hγ⟩ := hex
    have hex' : ∃ γ : ℝ → Phase, IsOneParticleSol I E' T z0 w γ := ⟨γ, isOneParticleSol_congr hEE hγ⟩
    unfold onePath
    rw [dif_pos ⟨γ, hγ⟩, dif_pos hex']
    refine ContinuousMap.ext fun t => ?_
    exact sol_unique_on hF hw0 (Classical.choose_spec ⟨γ, hγ⟩)
      (isOneParticleSol_congr (fun t ht x => (hEE t ht x).symm) (Classical.choose_spec hex')) t.1 t.2
  · have hex' : ¬ ∃ γ : ℝ → Phase, IsOneParticleSol I E' T z0 w γ := by
      rintro ⟨γ, hγ⟩
      exact hex ⟨γ, isOneParticleSol_congr (fun t ht x => (hEE t ht x).symm) hγ⟩
    unfold onePath
    rw [dif_neg hex, dif_neg hex']

/-- The paths of the field `E` and `E'` coincide almost surely under `initialMeasure ⊗ W`. -/
theorem onePath_congr_ae {I : Interaction} (T : ℝ≥0) (fIn : Phase → ℝ) {E E' : ℝ → Pos → Pos}
    {ℓ : ℝ → ℝ} (hF : OneField (T : ℝ) E ℓ) (hEE : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, E t x = E' t x)
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) :
    (fun p : Phase × C(ℝ≥0, Pos) => onePath I T E p.1 p.2) =ᵐ[(initialMeasure fIn).prod W]
      (fun p : Phase × C(ℝ≥0, Pos) => onePath I T E' p.1 p.2) := by
  have hae0 : ∀ᵐ p ∂((initialMeasure fIn).prod W), p.2 0 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae (wiener_ae_zero hW)
  filter_upwards [hae0] with p hp
  exact onePath_congr_of hF hEE hp

/-- The marginal `margAt` depends only on the field on `[0,T] × Pos`. -/
theorem margAt_congr_field {I : Interaction} (T : ℝ≥0) (fIn : Phase → ℝ) {E E' : ℝ → Pos → Pos}
    {ℓ : ℝ → ℝ} (hF : OneField (T : ℝ) E ℓ) (hEE : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, E t x = E' t x)
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) (t : ℝ) :
    margAt I T fIn E W t = margAt I T fIn E' W t := by
  unfold margAt onePathLaw
  rw [Measure.map_congr (onePath_congr_ae T fIn hF hEE hW)]

/-- The position marginal of the measure with density `h` on the domain is the density `rhoOf h` on the
cell: for measurable `A ⊆ Pos`, `ρ(A) = ∫_{A} ∫_v h`. -/
theorem marginal_withDensity_apply (G : Geometry) {h : Phase → ℝ} (hm : Measurable h)
    (hnn : ∀ᵐ z ∂(volume.restrict G.domain), 0 ≤ h z)
    (hint : Integrable h (volume.restrict G.domain))
    {A : Set Pos} (hA : MeasurableSet A) :
    marginalX ((volume.restrict G.domain).withDensity (fun z => ENNReal.ofReal (h z))) A =
      ∫⁻ y in A, ENNReal.ofReal (rhoOf h y) ∂(volume.restrict G.cell) := by
  have hdom : (volume : Measure Phase).restrict G.domain =
      (volume.restrict G.cell).prod (volume : Measure Pos) := by
    rw [show G.domain = G.cell ×ˢ (Set.univ : Set Pos) from rfl,
      show (volume : Measure Phase) = (volume : Measure Pos).prod volume from rfl,
      ← Measure.prod_restrict, Measure.restrict_univ]
  have hS : MeasurableSet (((Prod.fst : Phase → Pos) ⁻¹' A : Set Phase)) := measurable_fst hA
  have hnnP : ∀ᵐ z ∂((volume.restrict G.cell).prod (volume : Measure Pos)), 0 ≤ h z := by
    rw [← hdom]; exact hnn
  have hintP : Integrable h ((volume.restrict G.cell).prod (volume : Measure Pos)) := by
    rw [← hdom]; exact hint
  have hI1 : ∀ᵐ y ∂(volume.restrict G.cell), Integrable (fun v => h (y, v)) (volume : Measure Pos) :=
    hintP.prod_right_ae
  have hN1 : ∀ᵐ y ∂(volume.restrict G.cell), ∀ᵐ v ∂(volume : Measure Pos), 0 ≤ h (y, v) :=
    Measure.ae_ae_of_ae_prod hnnP
  have hmeasF : Measurable (fun z : Phase => ENNReal.ofReal (h z)) :=
    ENNReal.measurable_ofReal.comp hm
  unfold marginalX
  rw [Measure.map_apply measurable_fst hA, withDensity_apply _ hS, hdom,
    ← lintegral_indicator hS, lintegral_prod _ (hmeasF.indicator hS).aemeasurable,
    ← lintegral_indicator hA]
  refine lintegral_congr_ae ?_
  filter_upwards [hI1, hN1] with y hy1 hy2
  by_cases hyA : y ∈ A
  · have hpt : ∀ v : Pos, (((Prod.fst : Phase → Pos) ⁻¹' A : Set Phase)).indicator (fun z : Phase => ENNReal.ofReal (h z)) (y, v)
        = ENNReal.ofReal (h (y, v)) := fun v => Set.indicator_of_mem (show (y, v) ∈ ((Prod.fst : Phase → Pos) ⁻¹' A : Set Phase) from hyA) _
    simp only [hpt, Set.indicator_of_mem hyA]
    rw [← ofReal_integral_eq_lintegral_ofReal hy1 hy2]
    rfl
  · have hpt : ∀ v : Pos, (((Prod.fst : Phase → Pos) ⁻¹' A : Set Phase)).indicator (fun z : Phase => ENNReal.ofReal (h z)) (y, v)
        = 0 := fun v => Set.indicator_of_notMem (show (y, v) ∉ ((Prod.fst : Phase → Pos) ⁻¹' A : Set Phase) from hyA) _
    simp [hpt, Set.indicator_of_notMem hyA]

/-- The position law of a solution at a fixed time is `PosLaw` with the `L^256` bound of `rhoOf h`. -/
theorem posLaw_marginal (G : Geometry) {h : Phase → ℝ} (hm : Measurable h)
    (hnn : ∀ᵐ z ∂(volume.restrict G.domain), 0 ≤ h z)
    (hint : Integrable h (volume.restrict G.domain)) {Cρ : ℝ}
    (hC : eLpNorm (rhoOf h) 256 (volume.restrict G.cell) ≤ ENNReal.ofReal Cρ) :
    PosLaw G (marginalX ((volume.restrict G.domain).withDensity (fun z => ENNReal.ofReal (h z)))) Cρ := by
  have hcell : MeasurableSet G.cell := measurableSet_cell_geom G
  have hrm : Measurable (rhoOf h) := measurable_rhoOf_of hm
  set r : Pos → ℝ := G.cell.indicator (fun y => max (rhoOf h y) 0) with hr
  have hrnn : ∀ x, 0 ≤ r x := fun x => Set.indicator_nonneg (fun y _ => le_max_right _ _) x
  have hrmeas : Measurable r := (hrm.max measurable_const).indicator hcell
  have hofr : ∀ x, ENNReal.ofReal (r x) = G.cell.indicator (fun y => ENNReal.ofReal (rhoOf h y)) x := by
    intro x
    by_cases hx : x ∈ G.cell
    · simp only [hr, Set.indicator_of_mem hx]
      rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
    · simp [hr, Set.indicator_of_notMem hx]
  have hmarg : ∀ A : Set Pos, MeasurableSet A →
      marginalX ((volume.restrict G.domain).withDensity (fun z => ENNReal.ofReal (h z))) A =
        ∫⁻ y in A, ENNReal.ofReal (rhoOf h y) ∂(volume.restrict G.cell) :=
    fun A hA => marginal_withDensity_apply G hm hnn hint hA
  refine ⟨?_, r, hrmeas, hrnn, ?_, ?_⟩
  · rw [hmarg _ hcell.compl, Measure.restrict_restrict hcell.compl, Set.compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  · refine Measure.ext fun A hA => ?_
    rw [hmarg A hA, withDensity_apply _ hA]
    simp only [hofr]
    rw [setLIntegral_indicator hcell, Measure.restrict_restrict hA, Set.inter_comm G.cell A]
  · have hnorm : ∀ x, ‖r x‖ ≤ ‖rhoOf h x‖ := by
      intro x
      rw [Real.norm_of_nonneg (hrnn x)]
      by_cases hx : x ∈ G.cell
      · simp only [hr, Set.indicator_of_mem hx, Real.norm_eq_abs]
        exact max_le (le_abs_self _) (abs_nonneg _)
      · simp only [hr, Set.indicator_of_notMem hx, norm_zero]
        exact norm_nonneg _
    calc eLpNorm r 256 (volume.restrict G.cell)
        ≤ eLpNorm (fun x => ‖rhoOf h x‖) 256 (volume.restrict G.cell) :=
          eLpNorm_mono_real hrmeas.aestronglyMeasurable hnorm
      _ = eLpNorm (rhoOf h) 256 (volume.restrict G.cell) := eLpNorm_norm _ hrm.aestronglyMeasurable
      _ ≤ ENNReal.ofReal Cρ := hC

end VPFPChaos
