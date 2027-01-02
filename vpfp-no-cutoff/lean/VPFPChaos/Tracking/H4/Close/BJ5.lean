module

public import VPFPChaos.Tracking.H4.Close.BJ4
public import VPFPChaos.Tracking.H4.Close.DBounds

/-!
# Finiteness of the one-label density integral

The density `h_{k+1}` vanishes a.e. on configurations with two particles closer than `N^{-4}`,
because the weight vanishes there (alive bounds). On the rest, `|A| ≤ N^8`, so
`∫ A_k dz ≤ N^8 · h_{k+1}(univ) < ∞`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- Configurations with two distinct particles closer than `N^{-4}`. -/
def trkH4b_bad (N l : ℕ) : Set (Fin l → Phase) :=
  ⋃ a : Fin l, ⋃ b : Fin l, {x | a ≠ b} ∩ {x | ‖(x a).1 - (x b).1‖ < (N : ℝ) ^ (-4 : ℝ)}

theorem trkH4b_bad_measurable (N l : ℕ) : MeasurableSet (trkH4b_bad N l) := by
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => ?_
  refine (MeasurableSet.const _).inter ?_
  exact measurableSet_lt
    ((((measurable_fst.comp (measurable_pi_apply a)).sub
      (measurable_fst.comp (measurable_pi_apply b)))).norm) measurable_const

/-- Stopped configurations (alive at time `s`) avoid the bad set. -/
theorem trkH4b_not_bad_of_alive {N n l : ℕ} (hl : l ≤ n) (x : Fin n → Phase)
    (hsep : ∀ i j : Fin n, i ≠ j → (N : ℝ) ^ (-4 : ℝ) ≤ ‖(x i).1 - (x j).1‖) :
    (fun a : Fin l => x (Fin.castLE hl a)) ∉ trkH4b_bad N l := by
  intro hmem
  simp only [trkH4b_bad, mem_iUnion, mem_inter_iff, mem_setOf_eq] at hmem
  obtain ⟨a, b, hab, hlt⟩ := hmem
  exact absurd (hsep _ _ (fun h => hab (Fin.castLE_injective hl h)))
    (not_le.2 hlt)

/-- The one-label density integral is finite, given the level-`(k+1)` density bound. -/
theorem trkH4b_Ak_lint_lt_top (φ : Pos → ℝ) (hφ : trkH2_Mollifier φ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n k : ℕ} (hk1 : k + 1 ≤ n) (hN : 2 ≤ N)
    (α : ℝ) (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    {ν : ℝ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} [IsProbabilityMeasure (initialMeasure fIn)]
    (hν : 0 < ν) (hT : 0 ≤ T) (hW : IsWienerMeasure W)
    {Z : Config n × Noise n → ℝ → Config n}
    {t s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (htT : t ≤ T)
    [IsFiniteMeasure (trkH4_hk φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s)]
    {D₁ : ℝ≥0∞}
    (hle1 : trkH4_hk φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s
      ≤ D₁ • (volume : Measure (Fin (k + 1) → Phase)))
    (hZmAll : ∀ j : Fin n, AEMeasurable (fun ω => Z ω s j) (sampleLaw n fIn W))
    (hWm1 : AEMeasurable (fun ω => ENNReal.ofReal
      (trkH4_weight φ m N b M0 T E (k + 1) hk1 α u Gfun mfun Z t s ω)) (sampleLaw n fIn W))
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH4_IsSolN N ν T ω.1 ω.2 (Z ω))
    (i : Fin k) :
    ∫⁻ z, trkH4b_Ak φ N i (trkH4_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s) z
      < ⊤ := by
  have hs0 : 0 ≤ s := hs.1
  have hsT : s ≤ T := hs.2.trans htT
  have hh_meas : Measurable (trkH4_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s) :=
    ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv _ _)
  have hbad := trkH4b_bad_measurable N (k + 1)
  set G : (Fin (k + 1) → Phase) → ℝ≥0∞ := (trkH4b_bad N (k + 1)).indicator (fun _ => 1) with hG
  have hGm : Measurable G := measurable_const.indicator hbad
  have hzero : ∫⁻ x, G x * ENNReal.ofReal
      (trkH4_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s x) = 0 := by
    rw [← trkH4b_density_id φ m N b M0 T E hk1 α u Gfun mfun (fIn := fIn) (W := W) (Z := Z)
      (t := t) (s := s) (D := D₁) hle1 (fun j => hZmAll _) hWm1 G hGm]
    have hz : ∀ ω, ENNReal.ofReal (trkH4_weight φ m N b M0 T E (k + 1) hk1 α u Gfun mfun Z t s ω)
        * G (fun a : Fin (k + 1) => Z ω s (Fin.castLE hk1 a)) = 0 := by
      intro ω
      by_cases hw : trkH4_weight φ m N b M0 T E (k + 1) hk1 α u Gfun mfun Z t s ω = 0
      · simp [hw]
      · have hw2 : trkH2_weight φ m N b M0 T E (k + 1) hk1 α u Gfun mfun Z t s ω ≠ 0 := by
          rw [trkH4b_weight_eq φ m N b M0 T E hk1 α u Gfun mfun]
          exact hw
        obtain ⟨-, hsep⟩ := trkH4b_alive_pt hk1 ω hs0 hsT hw2
        rw [hG, Set.indicator_of_notMem (trkH4b_not_bad_of_alive hk1 (Z ω s) hsep), mul_zero]
    simp only [hz, lintegral_zero]
  have hae0 : ∀ᵐ x ∂(volume : Measure (Fin (k + 1) → Phase)),
      G x * ENNReal.ofReal (trkH4_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s x) = 0 :=
    ((lintegral_eq_zero_iff' (hGm.mul (ENNReal.measurable_ofReal.comp hh_meas)).aemeasurable).1
      hzero).mono fun x hx => hx
  have hmp := trkH4b_measurePreserving_append k 1
  have hae := hmp.quasiMeasurePreserving.ae hae0
  have hprod : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) =>
      ENNReal.ofReal ‖trkH2_A φ (trkH2_a N) ((p.1 i).1 - (p.2 0).1)‖
        * ENNReal.ofReal (trkH4_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s
          (Fin.append p.1 p.2))) := by
    have hA' : Measurable (fun x : Pos => ENNReal.ofReal ‖trkH2_A φ (trkH2_a N) x‖) :=
      ENNReal.measurable_ofReal.comp
        (VPFPChaos.Tracking.H2.Close.trkH2f_A_meas hφ (by omega : 1 ≤ N)).norm
    have m1 : Measurable (fun q : (Fin k → Phase) × (Fin 1 → Phase) => (q.1 i).1) :=
      measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
    have m2 : Measurable (fun q : (Fin k → Phase) × (Fin 1 → Phase) => (q.2 0).1) :=
      measurable_fst.comp ((measurable_pi_apply 0).comp measurable_snd)
    exact (hA'.comp (m1.sub m2)).mul
      (ENNReal.measurable_ofReal.comp (hh_meas.comp (trkH4b_append_measurable k 1)))
  have hpt : ∀ᵐ p ∂((volume : Measure (Fin k → Phase)).prod (volume : Measure (Fin 1 → Phase))),
      ENNReal.ofReal ‖trkH2_A φ (trkH2_a N) ((p.1 i).1 - (p.2 0).1)‖
        * ENNReal.ofReal (trkH4_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s
          (Fin.append p.1 p.2))
      ≤ ENNReal.ofReal ((N : ℝ) ^ 8) * ENNReal.ofReal (trkH4_hdens φ m N b M0 T E (k + 1) hk1 α u
          Gfun mfun fIn W Z t s (Fin.append p.1 p.2)) := by
    refine hae.mono fun p hp => ?_
    rcases mul_eq_zero.1 hp with hG0 | hh0
    · have hnot : Fin.append p.1 p.2 ∉ trkH4b_bad N (k + 1) := fun hmem => by
        simp [hG, Set.indicator_of_mem hmem] at hG0
      have hab : (Fin.castAdd 1 i : Fin (k + 1)) ≠ Fin.natAdd k 0 := by
        intro h
        have h' := congrArg Fin.val h
        simp at h'
        have := i.isLt
        omega
      have hc : (N : ℝ) ^ (-4 : ℝ) ≤ ‖(Fin.append p.1 p.2 (Fin.castAdd 1 i)).1
          - (Fin.append p.1 p.2 (Fin.natAdd k 0)).1‖ := by
        by_contra hlt
        push_neg at hlt
        exact hnot (mem_iUnion.2 ⟨Fin.castAdd 1 i, mem_iUnion.2 ⟨Fin.natAdd k 0, ⟨hab, hlt⟩⟩⟩)
      rw [Fin.append_left, Fin.append_right] at hc
      have hA := trkH4d_A_norm_le hφ hN _ hc
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hA) zero_le
    · rw [hh0, mul_zero]
      exact zero_le
  have hfin : ∫⁻ x, ENNReal.ofReal (trkH4_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s x)
      ∂(volume : Measure (Fin (k + 1) → Phase)) < ⊤ := by
    have hrep := trkH4b_rep (trkH4_hk φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s) hle1
    have hu : trkH4_hk φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s Set.univ
        = ∫⁻ x, ENNReal.ofReal (trkH4_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s x)
          ∂(volume : Measure (Fin (k + 1) → Phase)) := by
      conv_lhs => rw [hrep]
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      rfl
    rw [← hu]
    exact measure_lt_top _ _
  have hAk_eq : ∫⁻ z, trkH4b_Ak φ N i
      (trkH4_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s) z
      = ∫⁻ p, ENNReal.ofReal ‖trkH2_A φ (trkH2_a N) ((p.1 i).1 - (p.2 0).1)‖
        * ENNReal.ofReal (trkH4_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s
          (Fin.append p.1 p.2))
        ∂((volume : Measure (Fin k → Phase)).prod (volume : Measure (Fin 1 → Phase))) := by
    unfold trkH4b_Ak
    exact (lintegral_prod _ hprod.aemeasurable).symm
  rw [hAk_eq]
  calc _ ≤ ∫⁻ p, ENNReal.ofReal ((N : ℝ) ^ 8) * ENNReal.ofReal (trkH4_hdens φ m N b M0 T E (k + 1)
            hk1 α u Gfun mfun fIn W Z t s (Fin.append p.1 p.2))
          ∂((volume : Measure (Fin k → Phase)).prod (volume : Measure (Fin 1 → Phase))) :=
        lintegral_mono_ae hpt
    _ = ENNReal.ofReal ((N : ℝ) ^ 8) * ∫⁻ x, ENNReal.ofReal (trkH4_hdens φ m N b M0 T E (k + 1) hk1
          α u Gfun mfun fIn W Z t s x) ∂(volume : Measure (Fin (k + 1) → Phase)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        exact hmp.lintegral_comp (ENNReal.measurable_ofReal.comp hh_meas)
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

end VPFPChaos.Tracking.H4.Close
