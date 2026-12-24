module

public import RepulsiveChaos.Restart.Variation.Assembly.Defs
public import RepulsiveChaos.Restart.Variation.Assembly.ShellFacts
public import RepulsiveChaos.Restart.Shell.Taylor.GramBounds
public import RepulsiveChaos.Restart.Shell.Taylor.MeanZero
public import RepulsiveChaos.Restart.Shell.Taylor.GradMeas
public import RepulsiveChaos.Restart.Shell.Symm

@[expose] public section
namespace RepulsiveChaos.VariationAssembly
open MeasureTheory Set Finset Classical

/-- (VD7) `classCoef` and `classWeight` depend on `Z|_{I_κ}` only. -/
theorem class_dep {N : ℕ} (δ σ : ℝ) (back : Bool) (ell bound : ℝ) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (a b K₀ : ℝ) (κ : Fin N → Bool) (Z Z' : Config N) (i : Fin N)
    (h : ∀ k ∈ colourT κ, Z k = Z' k) :
    classCoef δ σ back ell bound f φ a b κ Z i = classCoef δ σ back ell bound f φ a b κ Z' i ∧
    classWeight δ σ back ell bound f φ a b K₀ κ Z i = classWeight δ σ back ell bound f φ a b K₀ κ Z' i := by
  have hdep : κ i = true → coefficient δ σ back ell bound f φ a b Z (colourT κ) i =
      coefficient δ σ back ell bound f φ a b Z' (colourT κ) i := by
    intro hi
    have hZi : Z i = Z' i := h i (by simp [colourT, hi])
    unfold coefficient
    rw [hZi]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [h j (Finset.mem_filter.1 hj).1]
  refine ⟨?_, ?_⟩
  · unfold classCoef
    by_cases hi : κ i = true
    · rw [if_pos hi, if_pos hi, hdep hi]
    · rw [if_neg hi, if_neg hi]
  · unfold classWeight
    by_cases hi : κ i = true
    · rw [if_pos hi, if_pos hi, hdep hi]
    · rw [if_neg hi, if_neg hi]

/-- (VF0) The constants and `N₀` of `VTShellFacts` for `ball ≥ 8`. -/
theorem vt_shell_facts (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh)
    (ball : ℝ) (hball : 8 ≤ ball) :
    ∃ Bg Bm Cgg BI : ℝ, 0 < Bg ∧ 0 < Bm ∧ 0 < Cgg ∧ 0 < BI ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ)
      (φ : ℝ → ℝ → Phase → Phase) (b : ℝ) (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ b sh →
      VTShellFacts δ N late sh f φ b ball Bg Bm Cgg BI := by
  obtain ⟨Bg, hBg, Nv, hv⟩ := gradient_visit_bound δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh ball hball
  obtain ⟨Cgg, hCgg, Ng, hg⟩ := shell_gradient_gram_bounds δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh
  obtain ⟨Nm, hm⟩ := shellGradient_measurable δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh
  obtain ⟨Nz, hz⟩ := shellGradient_mean_zero δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh
  obtain ⟨Bi, hBi, Ni, hi⟩ := shell_visit_and_primitive_bound δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ'
    hCsh ball (by linarith)
  obtain ⟨Bm, hBm, Nb, hb⟩ := costClamp_facts δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh ball (by linarith)
  obtain ⟨Nc, hc⟩ := costClamp_measurable δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh ball
  refine ⟨Bg, Bm, Cgg, Bi, hBg, hBm, hCgg, hBi,
    max (max (max Nv Ng) (max Nm Nz)) (max (max Ni Nb) Nc), ?_⟩
  intro N f φ b late sh hN hS
  have hNv : Nv ≤ N := by simp only [max_le_iff] at hN; omega
  have hNg : Ng ≤ N := by simp only [max_le_iff] at hN; omega
  have hNm : Nm ≤ N := by simp only [max_le_iff] at hN; omega
  have hNz : Nz ≤ N := by simp only [max_le_iff] at hN; omega
  have hNi : Ni ≤ N := by simp only [max_le_iff] at hN; omega
  have hNb : Nb ≤ N := by simp only [max_le_iff] at hN; omega
  have hNc : Nc ≤ N := by simp only [max_le_iff] at hN; omega
  obtain ⟨hA, hB, hC, hD⟩ := hb N f φ b late sh hNb hS
  have hgG := (hg N f φ b late sh hNg hS).1
  refine ⟨hm N f φ b late sh hNm hS, fun z => (hz N f φ b late sh hNz hS z).2,
    fun z z' => ?_, fun z z' => hv N f φ b late sh hNv hS z z', fun z z' => (hi N f φ b late sh hNi hS z z').1,
    fun z z' => (hi N f φ b late sh hNi hS z z').2.1, fun z z' => shellVisit_symm δ N late sh.r ball φ b z z',
    hc N f φ b late sh hNc hS, fun z z' => (hA z z').1, fun z z' s => (hA z z').2 s, hB, hC, hD⟩
  have h := hgG z z'
  rw [mul_div_assoc] at h
  exact h

end RepulsiveChaos.VariationAssembly
