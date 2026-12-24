module
public import ChaosF.Section6.Proofs.CoarseKernels
public import ChaosF.Section6.Proofs.GuardKernel

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set ChaosF.S6 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def coarseDispForce (F : Pred) (N : ℕ) (s : ℝ) (z z' : Phase) (u : ℝ) : Pos :=
  let x := (F.E.φ u s z).1-(F.E.φ u s z').1
  let v := (F.E.φ F.α s z).2-(F.E.φ F.α s z').2
  (1-F.Psi N x v) • F.KR x

noncomputable def coarseDispPrimitive (F : Pred) (N : ℕ) (s t : ℝ) (z z' : Phase) : Pos :=
  (charge N*scTau N) • ∫ u in Icc F.α t, coarseDispForce F N s z z' u

theorem coarseDispForce_bound {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : P.Ok) (z z' : Phase) (u : ℝ) :
    ‖coarseDispForce F N s z z' u‖ ≤ max 0 (Bs 0)/(scRf N+‖(F.E.φ u s z).1-(F.E.φ u s z').1‖)^2 := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0<N from lt_of_lt_of_le (by decide : 0<2) h.two)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hp _
  have hprof : F.P.Ok := h.prof ▸ hP
  unfold coarseDispForce
  dsimp only
  have hh := guard_psi_bounds F N hprof ((F.E.φ u s z).1-(F.E.φ u s z').1) ((F.E.φ F.α s z).2-(F.E.φ F.α s z').2)
  rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hh.2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hh.1])).trans (guard_KR_norm h.ok.trunc hR _)

theorem coarseDispForce_zero_small {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : P.Ok) (z z' : Phase) (u : ℝ)
    (hx : ‖(F.E.φ u s z).1-(F.E.φ u s z').1‖ ≤ scYf N) :
    coarseDispForce F N s z z' u = 0 := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0<N from lt_of_lt_of_le (by decide : 0<2) h.two)
  have hy : 0 < scYf N := Real.rpow_pos_of_pos hp _
  have hprof : F.P.Ok := h.prof ▸ hP
  unfold coarseDispForce Pred.Psi
  dsimp only
  rw [hprof.φ.inner _ ((div_le_iff₀ hy).mpr (by simpa using hx))]
  simp

theorem coarseDispForce_zero_slow {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : P.Ok) (z z' : Phase) (u : ℝ)
    (hx : ‖(F.E.φ u s z).1-(F.E.φ u s z').1‖ ≤ scYv N)
    (hv : ‖(F.E.φ F.α s z).2-(F.E.φ F.α s z').2‖ ≤ scUv N) :
    coarseDispForce F N s z z' u = 0 := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0<N from lt_of_lt_of_le (by decide : 0<2) h.two)
  have hy : 0 < scYv N := Real.rpow_pos_of_pos hp _
  have hU : 0 < scUv N := Real.rpow_pos_of_pos hp _
  have hprof : F.P.Ok := h.prof ▸ hP
  unfold coarseDispForce Pred.Psi
  dsimp only
  rw [hprof.φ.inner _ ((div_le_iff₀ hy).mpr (by simpa using hx)),hprof.φ.inner _ ((div_le_iff₀ hU).mpr (by simpa using hv))]
  simp

theorem coarseDispForce_clamp {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : P.Ok) (hpad : scTau N ≤ pad/2) :
    ∃ k : ℝ → ℝ, (∀ u ∈ F.hor N, k u=u) ∧
      Continuous (fun p : (Phase × Phase) × ℝ => coarseDispForce F N s p.1.1 p.1.2 (k p.2)) := by
  obtain ⟨k,hkc,hki,hke,hc⟩ := coarse_kernel_path_meas s P Bs T pad Cf cf h hpad
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0<N from lt_of_lt_of_le (by decide : 0<2) h.two)
  have hα : F.α ∈ F.hor N := ⟨le_rfl,by linarith [show 0 ≤ scTau N from (Real.rpow_pos_of_pos hp _).le]⟩
  have hprof : F.P.Ok := h.prof ▸ hP
  let x := fun p : (Phase × Phase) × ℝ => (F.E.φ (k p.2) s p.1.1).1-(F.E.φ (k p.2) s p.1.2).1
  let v := fun p : (Phase × Phase) × ℝ => (F.E.φ F.α s p.1.1).2-(F.E.φ F.α s p.1.2).2
  have hx : Continuous x := (hc.comp (continuous_fst.fst.prodMk continuous_snd)).fst.sub (hc.comp (continuous_fst.snd.prodMk continuous_snd)).fst
  have hl : Continuous (fun p : (Phase × Phase) × ℝ => (p.1.1,F.α)) := continuous_fst.fst.prodMk continuous_const
  have hr : Continuous (fun p : (Phase × Phase) × ℝ => (p.1.2,F.α)) := continuous_fst.snd.prodMk continuous_const
  have hv0 := (hc.comp hl).snd.sub (hc.comp hr).snd
  change Continuous (fun p : (Phase × Phase) × ℝ => (F.E.φ (k F.α) s p.1.1).2-(F.E.φ (k F.α) s p.1.2).2) at hv0
  rw [hke _ hα] at hv0
  have hv : Continuous v := hv0
  have hφ := hprof.φ.smooth.continuous
  have hKR := h.ok.trunc.smooth.continuous
  refine ⟨k,hke,?_⟩
  change Continuous (fun p => (1-F.Psi N (x p) (v p)) • F.KR (x p))
  unfold Pred.Psi
  fun_prop

theorem coarseDispPrimitive_meas {F : Pred} {N : ℕ} (s t : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : P.Ok) (hpad : scTau N ≤ pad/2)
    (ht : t ∈ F.hor N) :
    Measurable (Function.uncurry (coarseDispPrimitive F N s t)) := by
  obtain ⟨k,hke,hc⟩ := coarseDispForce_clamp s P Bs T pad Cf cf h hP hpad
  let I := Icc F.α t
  have hsub : I ⊆ F.hor N := fun u hu => ⟨hu.1,hu.2.trans ht.2⟩
  have he (p : Phase × Phase) :
      (∫ u in I, coarseDispForce F N s p.1 p.2 u) =
      ∫ u in I, coarseDispForce F N s p.1 p.2 (k u) := setIntegral_congr_fun measurableSet_Icc fun u hu => by rw [hke u (hsub hu)]
  let m : Measure ℝ := volume.restrict I
  haveI : IsFiniteMeasure m := ⟨by unfold m I; rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hm := hc.measurable.stronglyMeasurable.integral_prod_right' (ν:=m)
  change Measurable (fun p : Phase × Phase => (charge N*scTau N) • ∫ u in I, coarseDispForce F N s p.1 p.2 u)
  simp_rw [he]
  exact (show Measurable (fun _ : Phase × Phase => charge N*scTau N) from measurable_const).smul hm.measurable
end ChaosF.Proofs
