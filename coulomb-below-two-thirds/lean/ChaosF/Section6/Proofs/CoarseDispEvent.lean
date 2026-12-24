module
public import ChaosF.Section6.Proofs.CoarseDispFinal
public import ChaosF.Section6.Proofs.CoarseLaw
public import ChaosF.Section6.Proofs.CoarseRowsKernel

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset ChaosF.S6 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem coarse_disp_event (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      ∀ μ : Measure Phase, μ = F.hatLaw N s ∨ μ = RepulsiveChaos.markLaw F.E.f s →
      ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => μ) G ∧
      ∀ Z ∈ G, ∀ i j : Fin N, ∀ u₁ ∈ Icc F.α F.θ, ∀ u₂ ∈ Icc F.α F.θ, u₁ ≤ u₂ →
        scTau N * ‖∫ u in u₁..u₂, (charge N • ∑ k ∈ (univ.erase i).erase j,
          (1-F.Psi N (F.rel s Z i k u).1 (F.rel s Z i k F.α).2) • F.KR (F.rel s Z i k u).1 -
          ChaosF.E F.E.f u (F.path s Z i u).1)‖ ≤ scRf N * gz (-3) N := by
  by_cases hCf : 0 < Cf
  swap
  · exact ⟨2,fun F N s _ h => (hCf h.env.data.C_pos).elim⟩
  by_cases hpad0 : 0 < pad
  swap
  · exact ⟨2,fun F N s _ h => (hpad0 h.env.data.pad_pos).elim⟩
  obtain ⟨D,hD,Nlaw,hLaw⟩ := coarse_laws P hP Bs T pad Cf cf
  obtain ⟨Nsc,hsc⟩ := coarse_large_scales pad Cf hpad0
  obtain ⟨Ns,hs⟩ := coarse_disp_scale Bs D Cf cf a hD.le hCf.le ha
  obtain ⟨Nsmall,hsmallD⟩ := cap_small_power (501919*eta) (1/D) (by norm_num [eta]) (by positivity)
  refine ⟨max Nlaw (max Nsc (max Ns Nsmall)),?_⟩
  intro F N s hN h μ hμ
  obtain ⟨hprob,hlo,hhi,hμK⟩ := hLaw F N s (by omega) h μ hμ
  letI := hprob
  obtain ⟨hpad,hsmall,hscale⟩ := hsc N (by omega) h.two
  obtain ⟨hb,hv,hbias,hself,hgrid,hp,hlog⟩ := hs N (by omega) h.two
  have hDsmall : D*scRf N ≤ 1 := by
    have hh := hsmallD N (by omega)
    unfold scRf powScale
    have hh' := mul_le_mul_of_nonneg_left hh hD.le
    convert hh' using 1
    · congr 2
      norm_num
    · field_simp
  obtain ⟨G,hG,hG'⟩ := coarse_centered_event s P Bs T pad Cf cf D a h hP hpad hsmall hD.le ha μ hμK hb hv hgrid hp hlog
  refine ⟨G,hG,?_⟩
  intro Z hZ i j u₁ h₁ u₂ h₂ h12
  have h₁' : u₁∈F.hor N := ⟨h₁.1,by linarith [h.ok.length,h₁.2]⟩
  have h₂' : u₂∈F.hor N := ⟨h₂.1,by linarith [h.ok.length,h₂.2]⟩
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N from lt_of_lt_of_le (by decide : 0<2) h.two)
  have hr : 0 ≤ coarseDispTarget N := by unfold coarseDispTarget scRf gz powScale; positivity
  have hτ : 0 ≤ scTau N := (Real.rpow_pos_of_pos hn _).le
  have hconf : 1 ≤ (a+10)*likelihoodScale N := by nlinarith
  have hb0 : 0 ≤ coarseDispB Bs N := by unfold coarseDispB charge scTau scYv scYf scUv powScale; positivity
  have hb' : coarseDispB Bs N ≤ coarseDispTarget N/100 := by
    calc
      _ ≤ coarseDispB Bs N*((a+10)*likelihoodScale N) := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hconf hb0
      _ ≤ _ := hb
  have hrow₁ := coarseDispRow_bound s u₁ P Bs T pad Cf cf a h hP hpad hsmall hscale h₁' μ D hD.le hDsmall hlo hhi Z i j (hG' Z hZ i u₁ h₁) hb' hbias hself
  have hrow₂ := coarseDispRow_bound s u₂ P Bs T pad Cf cf a h hP hpad hsmall hscale h₂' μ D hD.le hDsmall hlo hhi Z i j (hG' Z hZ i u₂ h₂) hb' hbias hself
  have hdelta := coarseDispRow_delta s u₂ u₁ P Bs T pad Cf cf h hP hpad h₂' h₁' Z i j
  have hh := (norm_sub_le (coarseDispRow F N s u₂ Z i j) (coarseDispRow F N s u₁ Z i j)).trans (add_le_add hrow₂ hrow₁)
  rw [hdelta,norm_smul,Real.norm_of_nonneg hτ] at hh
  exact hh.trans (by unfold coarseDispTarget at hr ⊢; linarith)
end ChaosF.Proofs
