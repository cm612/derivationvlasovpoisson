module

public import RieszChaos.ProofsB.InfoGram.EncounterSupport
public import RieszChaos.ProofsB.InfoGram.OscillatoryStableOn

public import RieszChaos.ProofsB.InfoGram.OscillatoryStable
public import RieszChaos.Proofs.TbVol2

/-! # Frequency-independent compact support of the crossing regions -/

@[expose] public section
namespace RieszChaos
open MeasureTheory Set Metric

/-- The initial crossing regions stay in the same fixed compact for all
large frequencies as long as the field bound is uniform. -/
theorem infoGram_oscillatory_initial_support_on {T σ t L CE ε δ r : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) {M : ℝ} (hf : OscillatoryFrameOn D M)
    (hCE₀ : 0 ≤ CE)
    (hCE : ∀ s ∈ profileTimeInterval T, ∀ x : Pos, ‖rieszField 2 f s x‖ ≤ CE)
    (ht : 0 < t) (htT : t∈profileTimeInterval T) (ht₁ : t ≤ 1) (hσ : σ ∈ Icc 0 t)
    (hε : 0 < ε) (hε' : ε ≤ 1/32) (hδ : δ/2 ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    {p : Phase × Phase} (hp : p ∈ infoGram_oscillatoryInitial D L ε δ σ r) :
    ‖p.1‖ ≤ 5+CE ∧ ‖p.2‖ ≤ 5+CE := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := infoGram_oscillatory_box_support hε hε' hδ hr hr' hp
  have h0 : (0:ℝ)∈Icc 0 t := ⟨le_rfl,ht.le⟩
  have h0' : (0:ℝ)∈profileTimeInterval T := ⟨le_rfl,ht.le.trans htT.2⟩
  have hv (z : Phase) (u : ℝ) (hu : u∈Icc 0 t) :
      ‖(D.Φ u 0 z).2-(D.Φ σ 0 z).2‖≤CE*‖u-σ‖ :=
    tb_mv (fun y hy=>tb_snd_hasDerivWithinAt (hf.flow_deriv t htT z y hy))
      (fun y hy=>hCE y ⟨hy.1,hy.2.trans htT.2⟩ _) hσ hu
  have hdiff (u : ℝ) (hu : u∈Icc 0 t) : ‖u-σ‖≤1 := by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hu.1,hu.2,hσ.1,hσ.2]
  have bnd (z : Phase) (hz : ‖(D.Φ σ 0 z).2‖ ≤ 2) : ‖z‖≤‖D.Φ σ 0 z‖+(2+CE) := by
    have hV (u : ℝ) (hu : u∈Icc 0 t) : ‖(D.Φ u 0 z).2‖≤2+CE := by
      have hh := (hv z u hu).trans (mul_le_of_le_one_right hCE₀ (hdiff u hu))
      linarith [norm_sub_norm_le (D.Φ u 0 z).2 (D.Φ σ 0 z).2]
    have hP : ‖(D.Φ 0 0 z).1-(D.Φ σ 0 z).1‖≤(2+CE)*‖(0:ℝ)-σ‖ :=
      tb_mv (fun y hy=>tb_fst_hasDerivWithinAt (hf.flow_deriv t htT z y hy))
        hV hσ h0
    have hdiff' : ‖D.Φ 0 0 z-D.Φ σ 0 z‖≤2+CE := by
      rw [Prod.norm_def]
      simp only [Prod.fst_sub,Prod.snd_sub]
      exact max_le (hP.trans (mul_le_of_le_one_right (by positivity) (hdiff 0 h0)))
        ((hv z 0 h0).trans ((mul_le_of_le_one_right hCE₀ (hdiff 0 h0)).trans (by linarith)))
    rw [D.frame.characteristics.identity 0 h0'] at hdiff'
    linarith [norm_sub_norm_le z (D.Φ σ 0 z)]
  have A := bnd p.1 h₃
  have B := bnd p.2 h₄
  change ‖D.Φ σ 0 p.1‖ ≤ 3 at h₁
  change ‖D.Φ σ 0 p.2‖ ≤ 3 at h₂
  exact ⟨by linarith,by linarith⟩

end RieszChaos
