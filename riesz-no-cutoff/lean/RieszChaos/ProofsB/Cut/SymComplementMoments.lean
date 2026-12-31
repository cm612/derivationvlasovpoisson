module

public import RieszChaos.ProofsB.Cut.SymComplementRows
public import RieszChaos.ProofsB.M3.MomentRows
public import RieszChaos.ProofsB.M3.MarkUniform

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem cut_sym_complement_envelope_mul (α C B r h : ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (i j : Phase) :
    mthree_moment_envelope α (C*B) r h Φ s i j = B*mthree_moment_envelope α C r h Φ s i j := by
  unfold mthree_moment_envelope
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  unfold varSupGradBound
  ring

set_option maxHeartbeats 650000 in
theorem cut_sym_complement_moment_scale {μ : Measure Phase} {α Q B : ℝ}
    {E : Phase → Phase → ℝ} {a : MidScales} {N : ℕ} (hB : 0 ≤ B)
    (H : mthree_moment_bounds μ α E a N Q) :
    mthree_moment_bounds μ α (fun i j => B*E i j) a N (B*Q) := by
  have hlin {F : Phase → ℝ} {K : ℝ} (hF : (∫⁻ i, ENNReal.ofReal (F i) ∂μ) ≤ ENNReal.ofReal K) :
      (∫⁻ i, ENNReal.ofReal (B*F i) ∂μ) ≤ ENNReal.ofReal (B*K) := by
    simp_rw [ENNReal.ofReal_mul hB]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl hF
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    simpa only [mul_assoc] using hlin (H.mass_row i)
  · intro j
    simpa only [mul_assoc] using hlin (H.mass_column j)
  · intro i
    change (∫⁻ j, ENNReal.ofReal ((B*E i j)^2) ∂μ) ≤ _
    have he (j : Phase) : (B*E i j)^2 = B^2*(E i j)^2 := mul_pow _ _ _
    have hC : (B*Q*midG a N)^2 = B^2*(Q*midG a N)^2 := by ring
    rw [hC]
    simp_rw [he,ENNReal.ofReal_mul (sq_nonneg B),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl (H.square_row i)
  · intro i ζ
    simpa only [mul_assoc] using hlin (H.weighted_row i ζ)

set_option maxHeartbeats 715000 in
theorem cut_sym_complement_mark_uniform (U : CutTrial) (R : ℕ → ℝ)
    (hf : cut_sym_data U R) {K : Set ℝ} {sc : ℝ → MidScales}
    (scData : ShellMidScaleData K sc) (hd : ∀ z ∈ K, (sc z).d ≤ 0)
    (hp : ∀ ε > (0:ℝ), ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ r h s, 0 < r → r ≤ h → h ≤ 1 →
      s ∈ Icc 0 U.T →
        mthree_primitive_jets (cut_sym_p U R N r h s)
          (mthree_moment_envelope 2 (C*(N:ℝ)^ε) r h U.flow.Φ s) (2*(h/r)))
    {η : ℝ} (hη : 0 < η) :
    ∃ Q ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ z ∈ K, ∀ s ∈ Icc (0 : ℝ) U.T,
      let a := sc z
      let r := a.r N
      let h := a.h N
      let p := cut_sym_p U R N r h s
      0 < r ∧ r ≤ h ∧
      ∃ E : Phase → Phase → ℝ,
        mthree_primitive_jets p E (2 * (h/r)) ∧
        mthree_moment_bounds (vlasovMeasure U.g s) 2 E a N (Q * (N : ℝ)^η) := by
  obtain ⟨C,hC,hprim⟩ := hp (η/2) (half_pos hη)
  have hα : IsRieszExponent (2:ℝ) := by constructor <;> norm_num
  have hda (z : ℝ) (hz : z ∈ K) : (sc z).d ≤ 2-(2:ℝ) := by simpa using hd z hz
  obtain ⟨Q,hQ,hrows⟩ := mthree_moment_rows scData hf.base hα le_rfl hda U.hχ hf.frame hC (half_pos hη)
  obtain ⟨Ch,_,hh⟩ := scData.h_little
  have hlim : Tendsto (fun N : ℕ => Ch*(N:ℝ)^(-scData.delta)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop scData.delta_pos).comp tendsto_natCast_atTop_atTop))
  have he : ∀ᶠ N : ℕ in atTop, Ch*(N:ℝ)^(-scData.delta) < 1 :=
    hlim.eventually (gt_mem_nhds zero_lt_one)
  refine ⟨Q,hQ,?_⟩
  filter_upwards [hprim,hrows,hh,he,scData.positive_lengths,scData.r_le_h,eventually_ge_atTop (1:ℕ)] with
    N hPN hRN hNh hNe hNp hNrh hN z hz s hs
  have hr := (hNp z hz).1
  have hrh := hNrh z hz
  have hh1 := ((by simpa only [mul_one] using hNh z hz : (sc z).h N ≤ Ch*(N:ℝ)^(-scData.delta))).trans hNe.le
  refine ⟨hr,hrh,_,hPN _ _ _ hr hrh hh1 hs,?_⟩
  let B := (N:ℝ)^(η/2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have H := cut_sym_complement_moment_scale hB (hRN z hz s hs)
  have hpow : B*(Q*B) = Q*(N:ℝ)^η := by
    calc
      _ = Q*(B*B) := by ring
      _ = _ := by
        unfold B
        rw [← Real.rpow_add (by exact_mod_cast (show 0 < N by omega))]
        congr 2
        ring
  rw [hpow] at H
  have he : mthree_moment_envelope 2 (C*B) ((sc z).r N) ((sc z).h N) U.flow.Φ s =
      fun i j => B*mthree_moment_envelope 2 C ((sc z).r N) ((sc z).h N) U.flow.Φ s i j :=
    funext fun i => funext fun j => cut_sym_complement_envelope_mul 2 C B _ _ _ s i j
  change mthree_moment_bounds _ _ (mthree_moment_envelope 2 (C*B) _ _ _ _) _ _ _
  rw [he]
  exact H

end RieszChaos.ProofsB
