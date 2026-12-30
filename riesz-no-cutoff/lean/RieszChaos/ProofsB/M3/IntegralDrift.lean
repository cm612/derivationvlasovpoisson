module

public import RieszChaos.ProofsB.M3.DriftHyp
public import RieszChaos.ProofsB.M3.VelocityIntegrals
public import RieszChaos.ProofsB.M3.MarkNested
public import RieszChaos.ProofsB.MshC1

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ContDiff

/-- Conditional pointwise drift estimates from the transported shell jets. -/
theorem mthree_drift_pointwise_of_velocity {α T C : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ} (hf : BaseProfile α T f)
    (hα : IsRieszExponent α) (hΦ : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ)
    (hC : 0 ≤ C) (hvel : mthree_velocity_bound α T f Φ χ C) :
    mthree_drift_pointwise α T f Φ χ := by
  refine ⟨1, zero_lt_one, C, hC, ?_⟩
  intro r h s hr hrh hh1 hs p g D
  have hh := hr.trans_le hrh
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  let J (x y : Pos) := fun q : Pos × Pos => p (x,q.1) (y,q.2)
  have hjet (x y : Pos) := (mthree_velocity_integrals hf hα hΦ hχ hC hvel hr hrh hh1 hs x y).2
  have hreg (x y : Pos) : ContDiff ℝ 3 (J x y) := (hjet x y).1
  have hpd (x : Pos) (j : Phase) :
      Differentiable ℝ (fun v : Pos => p (x,v) j) :=
    ((hreg x j.1).comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)
  have hpc := msh_micTriDrift_continuousOn (h := h) hf.hT hΦ (msh_shell_continuousOn hα hf hχ hr)
  have hpm : Measurable (Function.uncurry p) :=
    (hpc.comp_continuous (f := fun q : Phase × Phase => (s,q))
      (continuous_const.prodMk continuous_id) (fun _ => ⟨hs', mem_univ _⟩)).measurable
  have hmark (x : Pos) (j : Phase) :
      ContDiff ℝ 2 (fun v => g (x,v) j) ∧ ∀ v,
        ‖g (x,v) j‖ ≤ ‖iteratedFDeriv ℝ 1 (J x j.1) (v,j.2)‖ ∧
        ‖D (x,v) j‖ ≤ ‖iteratedFDeriv ℝ 2 (J x j.1) (v,j.2)‖ := by
    have hm := mthree_marked_velocity_mapped_jets
      (ContinuousLinearMap.id ℝ (Pos →L[ℝ] ℝ)) ContinuousLinearMap.norm_id_le
      (hreg x j.1) false j.2
    refine ⟨hm.1, fun v => ⟨(hm.2 v).1, (hm.2 v).2.1⟩⟩
  have hgm : Measurable (Function.uncurry g) := mthree_measurable_first_velocity hpm hpd
  have hDm : Measurable (Function.uncurry D) :=
    mthree_measurable_first_velocity hgm (fun x j => (hmark x j).1.differentiable (by norm_num))
  have hbound (i j : Phase) (k : ℕ) (hk : k ≤ 3) :
      ‖iteratedFDeriv ℝ k (J i.1 j.1) (i.2,j.2)‖ ≤
        h⁻¹ * (∫ u in 0..h, mthree_major α C r Φ s i j k u) +
          mthree_major α C r Φ s i j k 0 :=
    (hjet i.1 j.1).2 (i.2,j.2) k hk
  have hzero : (0 : ℝ) ∈ Icc 0 h := ⟨le_rfl, hh.le⟩
  let A (k : ℕ) := h⁻¹ * (h * mthree_cap α C r h k) + mthree_cap α C r h k
  have hA (k : ℕ) : 0 ≤ A k := by
    have hc : 0 ≤ mthree_cap α C r h k := by unfold mthree_cap; positivity
    dsimp [A]
    positivity
  have hcap (i j : Phase) (k : ℕ) (hk : k ≤ 3) :
      ‖iteratedFDeriv ℝ k (J i.1 j.1) (i.2,j.2)‖ ≤ A k :=
    (hbound i j k hk).trans (add_le_add
      (mul_le_mul_of_nonneg_left (mthree_major_cap_integral hf hΦ hC hr hh.le hh1 hs i j k)
        (inv_nonneg.mpr hh.le))
      (mthree_major_le hC hr hzero α Φ s i j k))
  refine ⟨hpd, hpm, hgm, fun x j => (hmark x j).1.of_le (by norm_num), hDm,
    ⟨A 0, A 1, A 2, hA 0, hA 1, hA 2, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j
    simpa only [norm_iteratedFDeriv_zero] using hcap i j 0 (by decide)
  · exact fun i j => ((hmark i.1 j).2 i.2).1.trans (hcap i j 1 (by decide))
  · exact fun i j => ((hmark i.1 j).2 i.2).2.trans (hcap i j 2 (by decide))
  · intro i j
    have hj := ((hmark i.1 j).2 i.2).1.trans (hbound i j 1 (by decide))
    simpa only [mthree_drift_envelope, mthree_major_one hr i j] using hj
  · intro i j
    refine (((hmark i.1 j).2 i.2).2.trans (hbound i j 2 (by decide))).trans ?_
    have htime := mthree_major_scale hf hΦ hC hr hrh hh1 hs i j 1
    have hterm := mul_le_mul_of_nonneg_left htime (inv_nonneg.mpr hh.le)
    have hmajor₀ : mthree_major α C r Φ s i j 2 0 = varSupGradBound α C r Φ s i j 0 := by
      simpa only [add_zero, div_self hr.ne', one_pow, one_mul] using
        (mthree_major_succ (α := α) (C := C) hr Φ s i j 1 0)
    rw [hmajor₀]
    apply add_le_add_left
    simpa only [pow_one, mthree_moment_envelope, mul_left_comm h⁻¹ (2 * (h / r))] using hterm

end RieszChaos.ProofsB
