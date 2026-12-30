module

public import RieszChaos.ProofsB.VarSup.ProcessRemove
public import RieszChaos.Soft.Setup

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal
open RieszChaos

/-! # Joint convergence of two time-indexed processes from fdd convergence and modulus -/

lemma pth_mul_mem {T : ℝ} (hT : 0 ≤ T) (s : Icc (0:ℝ) 1) : T * (s:ℝ) ∈ Icc (0:ℝ) T :=
  ⟨mul_nonneg hT s.2.1, mul_le_of_le_one_right hT s.2.2⟩

lemma pth_div_mem {T : ℝ} (hT : 0 < T) (t : Icc (0:ℝ) T) : (t:ℝ) / T ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg t.2.1 hT.le, (div_le_one hT).mpr t.2.2⟩

/-- Forward time map `s ↦ T s` from `[0,1]` to `[0,T]`. -/
noncomputable def pthFwd (T : ℝ) (hT : 0 < T) : C(Icc (0:ℝ) 1, Icc (0:ℝ) T) :=
  ⟨fun s => ⟨T * (s:ℝ), pth_mul_mem hT.le s⟩,
    Continuous.subtype_mk (f := fun s : Icc (0:ℝ) 1 => T * (s:ℝ))
      (continuous_const.mul continuous_subtypeVal) (fun s => pth_mul_mem hT.le s)⟩

/-- Backward time map `t ↦ t / T` from `[0,T]` to `[0,1]`. -/
noncomputable def pthBack (T : ℝ) (hT : 0 < T) : C(Icc (0:ℝ) T, Icc (0:ℝ) 1) :=
  ⟨fun t => ⟨(t:ℝ) / T, pth_div_mem hT t⟩,
    Continuous.subtype_mk (f := fun t : Icc (0:ℝ) T => (t:ℝ) / T)
      (continuous_subtypeVal.div_const T) (fun t => pth_div_mem hT t)⟩

lemma pth_fb {T : ℝ} (hT : 0 < T) (t : Icc (0:ℝ) T) : pthFwd T hT (pthBack T hT t) = t :=
  Subtype.ext (by
    have := hT.ne'
    show T * ((t:ℝ) / T) = t
    field_simp)

lemma pth_bf {T : ℝ} (hT : 0 < T) (s : Icc (0:ℝ) 1) : pthBack T hT (pthFwd T hT s) = s :=
  Subtype.ext (by
    have := hT.ne'
    show (T * (s:ℝ)) / T = s
    field_simp)

/-- Pair two time-reparametrised paths into a path in `ℝ × ℝ` on `[0,1]`. -/
noncomputable def pthPair (T M : ℝ) (hT : 0 < T) (hM : 0 < M)
    (a : C(Icc (0:ℝ) T, ℝ) × C(Icc (0:ℝ) M, ℝ)) : C(Icc (0:ℝ) 1, ℝ × ℝ) :=
  (a.1.comp (pthFwd T hT)).prodMk (a.2.comp (pthFwd M hM))

/-- Inverse of `pthPair`, restricting a path in `ℝ × ℝ` back to the two time intervals. -/
noncomputable def pthUnpair (T M : ℝ) (hT : 0 < T) (hM : 0 < M)
    (w : C(Icc (0:ℝ) 1, ℝ × ℝ)) : C(Icc (0:ℝ) T, ℝ) × C(Icc (0:ℝ) M, ℝ) :=
  (((ContinuousMap.fst : C(ℝ × ℝ, ℝ)).comp w).comp (pthBack T hT),
    ((ContinuousMap.snd : C(ℝ × ℝ, ℝ)).comp w).comp (pthBack M hM))

lemma pth_pair_continuous (T M : ℝ) (hT : 0 < T) (hM : 0 < M) :
    Continuous (pthPair T M hT hM) := by
  unfold pthPair
  exact ContinuousMap.continuous_prodMk.comp
    (((ContinuousMap.continuous_precomp (pthFwd T hT)).comp continuous_fst).prodMk
      ((ContinuousMap.continuous_precomp (pthFwd M hM)).comp continuous_snd))

lemma pth_unpair_continuous (T M : ℝ) (hT : 0 < T) (hM : 0 < M) :
    Continuous (pthUnpair T M hT hM) := by
  unfold pthUnpair
  exact ((ContinuousMap.continuous_precomp (pthBack T hT)).comp
      (ContinuousMap.continuous_postcomp (ContinuousMap.fst : C(ℝ × ℝ, ℝ)))).prodMk
    ((ContinuousMap.continuous_precomp (pthBack M hM)).comp
      (ContinuousMap.continuous_postcomp (ContinuousMap.snd : C(ℝ × ℝ, ℝ))))

lemma pth_unpair_pair (T M : ℝ) (hT : 0 < T) (hM : 0 < M)
    (a : C(Icc (0:ℝ) T, ℝ) × C(Icc (0:ℝ) M, ℝ)) :
    pthUnpair T M hT hM (pthPair T M hT hM a) = a := by
  refine Prod.ext (ContinuousMap.ext fun t => ?_) (ContinuousMap.ext fun t => ?_)
  · show a.1 (pthFwd T hT (pthBack T hT t)) = a.1 t
    rw [pth_fb]
  · show a.2 (pthFwd M hM (pthBack M hM t)) = a.2 t
    rw [pth_fb]

lemma pth_pair_unpair (T M : ℝ) (hT : 0 < T) (hM : 0 < M)
    (w : C(Icc (0:ℝ) 1, ℝ × ℝ)) :
    pthPair T M hT hM (pthUnpair T M hT hM w) = w := by
  refine ContinuousMap.ext fun s => Prod.ext ?_ ?_
  · show (w (pthBack T hT (pthFwd T hT s))).1 = (w s).1
    rw [pth_bf]
  · show (w (pthBack M hM (pthFwd M hM s))).2 = (w s).2
    rw [pth_bf]

lemma pth_modulus {T M : ℝ} (hT : 0 < T) (hM : 0 < M)
    {μ : (n : ℕ) → Measure (Config n)} [∀ n, IsProbabilityMeasure (μ n)]
    (X₁ : (n : ℕ) → Config n → C(softTimeInterval T, ℝ))
    (X₂ : (n : ℕ) → Config n → C(softTimeInterval M, ℝ))
    (hmod₁ : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop,
      μ n {z | ∃ s t, s ≤ t ∧ dist s t < r ∧ ε < |X₁ n z t - X₁ n z s|} ≤ δ)
    (hmod₂ : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop,
      μ n {z | ∃ s t, s ≤ t ∧ dist s t < r ∧ ε < |X₂ n z t - X₂ n z s|} ≤ δ) :
    RieszChaos.ProofsB.VarSupStoppedModulus (fun _ : ℝ × ℝ => (0:ℝ)) μ
      (fun n z => pthPair T M hT hM (X₁ n z, X₂ n z)) := by
  intro M' hM' ε hε δ hδ
  obtain ⟨r₁, hr₁, h₁⟩ := hmod₁ ε hε (δ/2) (ENNReal.half_pos hδ.ne')
  obtain ⟨r₂, hr₂, h₂⟩ := hmod₂ ε hε (δ/2) (ENNReal.half_pos hδ.ne')
  refine ⟨min (r₁ / T) (r₂ / M), lt_min (div_pos hr₁ hT) (div_pos hr₂ hM), ?_⟩
  filter_upwards [h₁, h₂] with n hn₁ hn₂
  refine le_trans (measure_mono (t := {z | ∃ s t, s ≤ t ∧ dist s t < r₁ ∧ ε < |X₁ n z t - X₁ n z s|} ∪
      {z | ∃ s t, s ≤ t ∧ dist s t < r₂ ∧ ε < |X₂ n z t - X₂ n z s|}) ?_)
    (le_trans (measure_union_le _ _) (le_trans (add_le_add hn₁ hn₂) (le_of_eq (ENNReal.add_halves δ))))
  · rintro z ⟨s, t, hst, -, hdist, hlt⟩
    have hlt' : ε < dist (pthPair T M hT hM (X₁ n z, X₂ n z) s)
        (pthPair T M hT hM (X₁ n z, X₂ n z) t) := hlt
    rw [Prod.dist_eq] at hlt'
    rcases lt_max_iff.mp hlt' with h | h
    · have hd1 : dist s t < r₁ / T := lt_of_lt_of_le hdist (min_le_left _ _)
      have hdF : dist (pthFwd T hT s) (pthFwd T hT t) = T * dist s t := by
        simp only [Subtype.dist_eq, Real.dist_eq]
        show |T * (s:ℝ) - T * (t:ℝ)| = T * |(s:ℝ) - t|
        rw [← mul_sub, abs_mul, abs_of_pos hT]
      have h' : ε < |X₁ n z (pthFwd T hT t) - X₁ n z (pthFwd T hT s)| := by
        rw [abs_sub_comm, ← Real.dist_eq]
        exact h
      refine Or.inl ⟨pthFwd T hT s, pthFwd T hT t, ?_, ?_, h'⟩
      · show T * (s:ℝ) ≤ T * (t:ℝ)
        exact mul_le_mul_of_nonneg_left (show (s:ℝ) ≤ t from hst) hT.le
      · rw [hdF, mul_comm]
        exact (lt_div_iff₀ hT).mp hd1
    · have hd2 : dist s t < r₂ / M := lt_of_lt_of_le hdist (min_le_right _ _)
      have hdF : dist (pthFwd M hM s) (pthFwd M hM t) = M * dist s t := by
        simp only [Subtype.dist_eq, Real.dist_eq]
        show |M * (s:ℝ) - M * (t:ℝ)| = M * |(s:ℝ) - t|
        rw [← mul_sub, abs_mul, abs_of_pos hM]
      have h' : ε < |X₂ n z (pthFwd M hM t) - X₂ n z (pthFwd M hM s)| := by
        rw [abs_sub_comm, ← Real.dist_eq]
        exact h
      refine Or.inr ⟨pthFwd M hM s, pthFwd M hM t, ?_, ?_, h'⟩
      · show M * (s:ℝ) ≤ M * (t:ℝ)
        exact mul_le_mul_of_nonneg_left (show (s:ℝ) ≤ t from hst) hM.le
      · rw [hdF, mul_comm]
        exact (lt_div_iff₀ hM).mp hd2

lemma pth_grid {T M : ℝ} (hT : 0 < T) (hM : 0 < M)
    {Ω : Type} [MeasurableSpace Ω]
    {μ : (n : ℕ) → Measure (Config n)} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : Measure Ω} [IsProbabilityMeasure ν]
    (X₁ : (n : ℕ) → Config n → C(softTimeInterval T, ℝ))
    (X₂ : (n : ℕ) → Config n → C(softTimeInterval M, ℝ))
    (Y : Ω → C(softTimeInterval T, ℝ) × C(softTimeInterval M, ℝ))
    (hfdd : ∀ (d k : ℕ) (g : Fin d → softTimeInterval T) (g' : Fin k → softTimeInterval M),
      TendstoInDistribution
        (fun n z => ((fun i => X₁ n z (g i)), (fun j => X₂ n z (g' j))))
        atTop
        (fun ω => ((fun i => (Y ω).1 (g i)), (fun j => (Y ω).2 (g' j))))
        μ ν) :
    RieszChaos.ProofsB.VarSupStoppedGrid (fun _ : ℝ × ℝ => (0:ℝ)) μ ν
      (fun n z => pthPair T M hT hM (X₁ n z, X₂ n z))
      (fun ω => pthPair T M hT hM (Y ω)) := by
  intro M' hM' d g ε hε δ hδ
  refine ⟨fun n z i => pthPair T M hT hM (X₁ n z, X₂ n z) (g i),
    fun ω i => pthPair T M hT hM (Y ω) (g i), ?_, ?_, ?_⟩
  · have hΨd : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => fun i => (p.1 i, p.2 i)) :=
      continuous_pi fun i => ((continuous_apply i).comp continuous_fst).prodMk
        ((continuous_apply i).comp continuous_snd)
    exact (hfdd d d (fun i => pthFwd T hT (g i)) (fun i => pthFwd M hM (g i))).continuous_comp hΨd
  · refine le_trans (le_of_eq (measure_mono_null (t := ∅) ?_ measure_empty)) zero_le
    rintro z ⟨i, hi⟩
    exfalso
    simp only [dist_self] at hi
    linarith
  · refine Eventually.of_forall fun n => ?_
    refine le_trans (le_of_eq (measure_mono_null (t := ∅) ?_ measure_empty)) zero_le
    rintro z ⟨i, -, hi⟩
    exfalso
    simp only [dist_self] at hi
    linarith

theorem pth_joint_process {T M : ℝ} (hT : 0 < T) (hM : 0 < M) {Ω : Type} [MeasurableSpace Ω]
    {μ : (n : ℕ) → Measure (Config n)} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : Measure Ω} [IsProbabilityMeasure ν]
    (X₁ : (n : ℕ) → Config n → C(softTimeInterval T, ℝ))
    (X₂ : (n : ℕ) → Config n → C(softTimeInterval M, ℝ))
    (Y : Ω → C(softTimeInterval T, ℝ) × C(softTimeInterval M, ℝ))
    (h₁ : ∀ n, AEMeasurable (X₁ n) (μ n)) (h₂ : ∀ n, AEMeasurable (X₂ n) (μ n))
    (hY : AEMeasurable Y ν)
    (hmod₁ : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop,
      μ n {z | ∃ s t, s ≤ t ∧ dist s t < r ∧ ε < |X₁ n z t - X₁ n z s|} ≤ δ)
    (hmod₂ : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop,
      μ n {z | ∃ s t, s ≤ t ∧ dist s t < r ∧ ε < |X₂ n z t - X₂ n z s|} ≤ δ)
    (hfdd : ∀ (d k : ℕ) (g : Fin d → softTimeInterval T) (g' : Fin k → softTimeInterval M),
      TendstoInDistribution
        (fun n z => ((fun i => X₁ n z (g i)), (fun j => X₂ n z (g' j))))
        atTop
        (fun ω => ((fun i => (Y ω).1 (g i)), (fun j => (Y ω).2 (g' j))))
        μ ν) :
    TendstoInDistribution (fun n z => (X₁ n z, X₂ n z)) atTop Y μ ν := by
  have hl : LipschitzWith 1 (fun _ : ℝ × ℝ => (0:ℝ)) := LipschitzWith.const' (0:ℝ)
  have hΨc := pth_pair_continuous T M hT hM
  have hΦc := pth_unpair_continuous T M hT hM
  have hx : ∀ n, AEMeasurable (fun z => pthPair T M hT hM (X₁ n z, X₂ n z)) (μ n) :=
    fun n => hΨc.measurable.comp_aemeasurable ((h₁ n).prodMk (h₂ n))
  have hy : AEMeasurable (fun ω => pthPair T M hT hM (Y ω)) ν :=
    hΨc.measurable.comp_aemeasurable hY
  have hW := (RieszChaos.ProofsB.varSup_process_remove (T := 1) one_pos hl
    (pth_modulus hT hM X₁ X₂ hmod₁ hmod₂) (pth_grid hT hM X₁ X₂ Y hfdd) hx hy).1
  have hfin := hW.continuous_comp hΦc
  have key1 : ∀ n z, pthUnpair T M hT hM (pthPair T M hT hM (X₁ n z, X₂ n z))
      = (X₁ n z, X₂ n z) := fun n z => pth_unpair_pair T M hT hM _
  have key2 : ∀ ω, pthUnpair T M hT hM (pthPair T M hT hM (Y ω)) = Y ω :=
    fun ω => pth_unpair_pair T M hT hM _
  simp only [Function.comp_def, key1, key2] at hfin
  exact hfin
