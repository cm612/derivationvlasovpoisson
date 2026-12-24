module

public import ThermalChaos.Infra.Torus.Periodize
public import ThermalChaos.Infra.Torus.FourierModes
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! The coefficients of the periodized smooth source are samples of a
Euclidean Schwartz transform. This gives decay of arbitrary order without
a separate regularity theory for torus Fourier coefficients.

Provenance (Part E copy): from Part C `VPFPChaos/Infra/Torus/FourierCoefficients.lean` (read-only source); namespace `VPFPChaos.Torus` changed to `ThermalChaos.Torus`, Part C imports replaced by the Part E prelude and geometry. Declarations: localSource_compact, sourceSchwartz, sourceSchwartz_apply, torusPoint_quotient, torusPoint_lattice, sourceTorus, sourceTorus_lift, centerIoc, centerIoc_measurable, periodized_source_centerIoc, sourceTorus_fourier.
-/

@[expose] public section

namespace ThermalChaos.Torus

open CoulombCutoff InnerProductSpace MeasureTheory Set
open scoped Topology ENNReal FourierTransform ContDiff

theorem localSource_compact : HasCompactSupport localSource := by
  apply IsCompact.of_isClosed_subset (isCompact_closedBall (0:Pos) 1) isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have hn : localSource x ≠ 0 := hx
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! he
  exact hn (localSource_large (by linarith))

/-- The smooth annular source as a complex Schwartz function. -/
noncomputable def sourceSchwartz : SchwartzMap Pos ℂ := by
  let f := fun x => (localSource x : ℂ)
  have hf : HasCompactSupport f := by
    apply localSource_compact.of_isClosed_subset isClosed_closure
    apply closure_mono
    intro x hx
    have hn : f x ≠ 0 := hx
    apply Function.mem_support.mpr
    intro h
    exact hn (by simp [f,h])
  exact hf.toSchwartzMap
    (((RCLike.ofRealCLM : ℝ →L[ℝ] ℂ).contDiff).comp (localSource_contDiff (n := ⊤)))

theorem sourceSchwartz_apply (x : Pos) : sourceSchwartz x = (localSource x:ℂ) := rfl

theorem torusPoint_quotient : IsOpenQuotientMap torusPoint := by
  have h : IsOpenQuotientMap (fun x : ℝ => (x : AddCircle (1:ℝ))) := by
    exact ⟨QuotientAddGroup.mk_surjective, QuotientAddGroup.continuous_mk,
      QuotientAddGroup.isOpenMap_coe⟩
  have hc := IsOpenQuotientMap.piMap (ι := Fin 3) (fun _ => h)
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph
  exact hc.comp e.isOpenQuotientMap

theorem torusPoint_lattice {x y : Pos} (h : torusPoint x = torusPoint y) :
    y-x ∈ lattice := by
  intro i
  have he : (y i : AddCircle (1:ℝ)) = (x i : AddCircle (1:ℝ)) := (congrFun h i).symm
  obtain ⟨m,hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp he)
  refine ⟨m,?_⟩
  change y i-x i = (m:ℝ)
  simpa only [zsmul_eq_mul,mul_one,eq_comm] using hm

/-- The descended smooth source on the torus. -/
noncomputable def sourceTorus : C(UnitAddTorus (Fin 3),ℂ) := by
  let s : Function.Surjective torusPoint := IsOpenQuotientMap.surjective torusPoint_quotient
  let f := fun t => (periodize localSource (Classical.choose (s t)) : ℂ)
  have h (x : Pos) : f (torusPoint x) = (periodize localSource x : ℂ) := by
    dsimp only [f]
    congr 1
    have h0 := Classical.choose_spec (s (torusPoint x))
    have hl := torusPoint_lattice h0.symm
    have he : x+(Classical.choose (s (torusPoint x))-x) =
        Classical.choose (s (torusPoint x)) := by abel
    rw [← he,periodize_periodic _ _ _ hl]
  refine ⟨f,(IsOpenQuotientMap.isQuotientMap torusPoint_quotient).continuous_iff.2 ?_⟩
  have hc : Continuous (periodize localSource) := by
    have ht : ContDiff ℝ 0 (periodize localSource) := by
      rw [contDiff_iff_contDiffAt]
      intro x
      exact periodize_contDiffAt _ (fun _ hy => localSource_large hy) x
        (fun _ => (localSource_contDiff (n := 0)).contDiffAt)
    exact ht.continuous
  have hEq : f ∘ torusPoint = fun x => (periodize localSource x : ℂ) := funext h
  rw [hEq]
  exact Complex.continuous_ofReal.comp hc

theorem sourceTorus_lift (x : Pos) : sourceTorus (torusPoint x) = (periodize localSource x : ℂ) := by
  unfold sourceTorus
  dsimp only [ContinuousMap.coe_mk]
  congr 1
  let s : Function.Surjective torusPoint := IsOpenQuotientMap.surjective torusPoint_quotient
  let y := Classical.choose (s (torusPoint x))
  have hy : torusPoint y = torusPoint x := Classical.choose_spec (s (torusPoint x))
  have hl := torusPoint_lattice hy.symm
  change periodize localSource y = _
  rw [show y = x+(y-x) by abel,periodize_periodic _ _ _ hl]

/-- Work in the centered cell (including either convention for its faces). -/
private def centerIoc : Set Pos := {x | ∀ i, x i ∈ Ioc (-(1/2:ℝ)) (1/2)}

private theorem centerIoc_measurable : MeasurableSet centerIoc :=
  measurableSet_box _ (fun _ => measurableSet_Ioc)

private theorem periodized_source_centerIoc {x : Pos} (hx : x ∈ centerIoc) :
    periodize localSource x = localSource x := by
  unfold periodize
  rw [tsum_eq_single (0:latticeSub)]
  · simp
  · intro n hn
    apply localSource_large
    obtain ⟨i,hi⟩ : ∃ i, (n:Pos) i ≠ 0 := by
      by_contra! h
      apply hn
      apply Subtype.ext
      ext i
      exact h i
    obtain ⟨m,hm⟩ := n.2 i
    have hm0 : m ≠ 0 := fun e => hi (by simp [hm,e])
    have ha : |(m:ℝ)| ≥ 1 := by exact_mod_cast Int.one_le_abs hm0
    have hxi : |x i| ≤ 1/2 := abs_le.mpr ⟨(hx i).1.le,(hx i).2⟩
    have hc : |(x-(n:Pos)) i| ≤ ‖x-(n:Pos)‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x-(n:Pos)) i
    rw [PiLp.sub_apply,hm] at hc
    have hb := abs_sub_abs_le_abs_sub (m:ℝ) (x i)
    rw [abs_sub_comm] at hb
    linarith only [ha,hb,hxi,hc]

/-- The coefficient is the sampled Fourier transform of the local source. -/
theorem sourceTorus_fourier (n : Frequency) :
    UnitAddTorus.mFourierCoeff sourceTorus n = (𝓕 sourceSchwartz) (frequencyVec n) := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ n (fun _ => -(1/2:ℝ))]
  have hcell : {x : Fin 3 → ℝ | ∀ i, x i ∈ Ioc (-(1/2:ℝ)) (-(1/2:ℝ)+1)} =
      (WithLp.toLp 2 : (Fin 3 → ℝ) → Pos) ⁻¹' centerIoc := by
    ext x
    change (∀ i, x i ∈ Ioc (-(1/2:ℝ)) (-(1/2:ℝ)+1)) ↔
      ∀ i, x i ∈ Ioc (-(1/2:ℝ)) (1/2)
    rw [show -(1/2:ℝ)+1 = 1/2 by norm_num]
  rw [hcell]
  let f := fun x : Pos => mode (-n) x * (periodize localSource x : ℂ)
  have hF : (fun x : Fin 3 → ℝ => UnitAddTorus.mFourier (-n) (fun i => x i) •
      sourceTorus (fun i => x i)) = f ∘ (WithLp.toLp 2) := by
    funext x
    change UnitAddTorus.mFourier (-n) (torusPoint (WithLp.toLp 2 x)) •
      sourceTorus (torusPoint (WithLp.toLp 2 x)) = _
    rw [← mode_eq_mFourier,sourceTorus_lift,smul_eq_mul]
    rfl
  rw [hF]
  change (∫ x : Fin 3 → ℝ in (WithLp.toLp 2 : (Fin 3 → ℝ) → Pos) ⁻¹' centerIoc,
      f (WithLp.toLp 2 x)) = _
  rw [(PiLp.volume_preserving_toLp (Fin 3)).setIntegral_preimage_emb
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toHomeomorph.measurableEmbedding]
  rw [SchwartzMap.fourier_coe,Real.fourier_eq']
  have hf (x : Pos) : mode (-n) x =
      Complex.exp ((↑(-2 * Real.pi * inner ℝ x (frequencyVec n)) * Complex.I)) := by
    rw [mode,phaseCLM_apply]
    congr 1
    have hh : frequencyVec (-n) = -frequencyVec n := by
      ext i
      simp [frequencyVec]
    rw [hh,inner_neg_left,real_inner_comm (frequencyVec n) x]
    push_cast
    ring
  simp_rw [sourceSchwartz_apply,← hf,smul_eq_mul]
  calc
    _ = ∫ x in centerIoc, mode (-n) x * (localSource x:ℂ) := by
      apply setIntegral_congr_fun centerIoc_measurable
      intro x hx
      simp only [f,periodized_source_centerIoc hx]
    _ = _ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have h : 1/4 < ‖x‖ := by
        by_contra! hc
        apply hx
        intro i
        have hi : |x i| ≤ ‖x‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
        exact ⟨by linarith only [(abs_le.mp hi).1,hc],by linarith only [(abs_le.mp hi).2,hc]⟩
      simp [localSource_large h]

end ThermalChaos.Torus
