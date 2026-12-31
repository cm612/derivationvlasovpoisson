module
public import RieszChaos.ProofsB.Cut.SymRegDefs
public import RieszChaos.ProofsB.Cut.MovingOrdinary
public import RieszChaos.ProofsB.Cut.MovingRaw

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped Topology

theorem cut_sym_truncated_param (D : CutTrial) (R : ℕ → ℝ) (h : cut_sym_data D R) (N : ℕ) :
    CutParam (fun t => mthree_truncated_symbol D.χ (R N) (D.a 0) (micClamp D.T t)) := by
  have ha := cut_moving_polynomial D.hT h.symb
  have hA : CutParam (fun t => D.a 0 (micClamp D.T t)) := by
    simpa only [flowClamp,micClamp,min_comm] using ha
  let C := mthree_symbol_cutoff D.χ (R N)
  have hC : ContDiff ℝ 1 C := (mthree_symbol_cutoff_smooth D.hχ (R N)).of_le (by simp)
  have hK : CutParam (fun (_ : ℝ) z => C z) := cut_param_smooth (hC.comp contDiff_snd)
  exact cut_param_map₂ hK hA (fun q : ℝ × Pos => q.1 • q.2) (contDiff_fst.smul contDiff_snd)

set_option maxHeartbeats 530000 in
theorem cut_sym_truncated_bound (D : CutTrial) (R : ℕ → ℝ)
    (h : cut_sym_data D R) (N : ℕ) :
    let A := fun t => mthree_truncated_symbol D.χ (R N) (D.a 0) (micClamp D.T t)
    ∃ C ≥ 0, ∀ t z, ‖A t z‖ ≤ C ∧ ‖fderiv ℝ (A t) z‖ ≤ C := by
  intro A
  have hA := cut_sym_truncated_param D R h N
  have hR : 0 < R N := zero_lt_one.trans_le (h.slow.1 N)
  let K := Set.Icc 0 (D.T+1) ×ˢ Metric.closedBall (0:Phase) (2*R N)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨U,HU⟩ := hK.exists_bound_of_continuousOn hA.cont.continuousOn
  obtain ⟨V,HV⟩ := hK.exists_bound_of_continuousOn hA.der.continuousOn
  let C := max 0 (max U V)
  have hC : 0 ≤ C := le_max_left _ _
  refine ⟨C,hC,?_⟩
  intro t z
  by_cases hz : ‖z‖ ≤ 2*R N
  · let s := micClamp D.T t
    have hs : (s,z) ∈ K :=
      ⟨micClamp_mem D.hT _,by simpa only [Metric.mem_closedBall,dist_zero_right] using hz⟩
    have he : A s = A t := by
      unfold A s
      rw [micClamp_of_mem (micClamp_mem D.hT _)]
    constructor
    · have H := (HU (s,z) hs).trans ((le_max_left U V).trans (le_max_right 0 (max U V)))
      change ‖A s z‖ ≤ C at H
      rwa [he] at H
    · have H := (HV (s,z) hs).trans ((le_max_right U V).trans (le_max_right 0 (max U V)))
      change ‖fderiv ℝ (A s) z‖ ≤ C at H
      rwa [he] at H
  · have hphase : 2*R N < phaseNorm z := by
      have hle : ‖z‖ ≤ phaseNorm z := by
        rw [Prod.norm_def, max_le_iff]
        constructor <;> unfold phaseNorm phaseNormSq
        · exact (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (le_add_of_nonneg_right (sq_nonneg _))
        · exact (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (le_add_of_nonneg_left (sq_nonneg _))
      exact (lt_of_not_ge hz).trans_le hle
    have hzero : A t =ᶠ[𝓝 z] (0 : Phase → Pos) := by
      filter_upwards [mthree_symbol_cutoff_exterior D.hχ hR hphase] with y hy
      change mthree_symbol_cutoff D.χ (R N) y = 0 at hy
      simp [A,mthree_truncated_symbol,hy]
    rw [hzero.eq_of_nhds, hzero.fderiv_eq]
    constructor <;> simpa using hC

end RieszChaos.ProofsB
