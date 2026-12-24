module

public import RepulsiveChaos.Restart.Shell.Taylor.ShellAe
public import RepulsiveChaos.Restart.Shell.Taylor.ShellFDeriv
public import RepulsiveChaos.Restart.Shell.Taylor.GradBound
public import RepulsiveChaos.Restart.Shell.Taylor.Cost
public import RepulsiveChaos.Restart.Shell.Taylor.Primitive
public import RepulsiveChaos.Restart.Shell.Taylor.Visit
public import RepulsiveChaos.Restart.Shell.Taylor.Annulus

/-! ST12: assembly of `shell_taylor` from the visit, primitive, gradient, cost, annulus bounds
(ball `8`), the a.e. Taylor remainder ST11, and the a.e. `HasFDerivAt` clause.  The constant is the
sum of the individual constants, the lag size bound `N₀` is the maximum. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology

lemma shell_lagEnd_nonneg (δ : ℝ) (N : ℕ) (late : Bool) : 0 ≤ lagEnd δ N late := by
  unfold lagEnd avgTau radiusR
  split_ifs <;> exact Real.rpow_nonneg (Nat.cast_nonneg N) _

lemma shell_mass_nonneg (δ : ℝ) (N : ℕ) (late : Bool) (r : ℝ) : 0 ≤ shellMass δ N late r := by
  unfold shellMass
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (shell_lagEnd_nonneg δ N late)) (sq_nonneg _)

lemma shell_U_nonneg (δ : ℝ) (N : ℕ) {r : ℝ} (hr : 0 < r) : 0 ≤ shellU δ N r := by
  unfold shellU charge
  exact div_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) hr.le) (sq_nonneg _)

lemma shell_ell_nonneg (δ : ℝ) (N : ℕ) (late : Bool) {r : ℝ} (hr : 0 < r) :
    0 ≤ shellEll δ N late r := by
  unfold shellEll
  exact div_nonneg hr.le (shell_lagEnd_nonneg δ N late)

/-- ST12: assembly of `shell_taylor` (the statement of `RestartProofs.shell_taylor_assembly`). -/
theorem shell_taylor_proof (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCsh : 0 < Csh) :
    ∃ B ball small : ℝ, 0 < B ∧ 1 ≤ ball ∧ 0 < small ∧ small ≤ 1 ∧ ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ t ∈ Icc 0 T, ∀ late : Bool, ∀ sh : RestartShell, sh.Valid δ σ N Csh →
      let U := shellU δ N sh.r
      let ell := shellEll δ N late sh.r
      let m := shellMass δ N late sh.r
      let P := shellPrimitive δ N late sh f φ t
      let I := shellVisit δ N late sh.r ball φ t
      let M := shellTaylorCost δ N late sh ball φ t
      let g := shellGradient δ N late sh f φ t
      (∀ z z', 0 ≤ I z z' ∧ I z z' ≤ B ∧ |P z z'| ≤ B*U*I z z') ∧
      (∀ z z' e : Phase, |g z z' e| ≤ B*U*(‖e‖/ell)*I z z') ∧
      (∀ z, Integrable (I z) (markLaw f t) ∧
        (∫ z', I z z' ∂markLaw f t) ≤ B*m/N) ∧
      (∀ w ∈ Icc 0 1, ∀ z,
        Integrable (fun z' => shellAnnulus δ N late sh ball φ t z z' w) (markLaw f t) ∧
        (∫ z', shellAnnulus δ N late sh ball φ t z z' w ∂markLaw f t) ≤ B*w*m/N) ∧
      (∀ z z' w, 0 ≤ w → 0 ≤ M z z' w ∧ M z z' w ≤ B*U*w*I z z') ∧
      (∀ z w, 0 ≤ w → Integrable (fun z' => M z z' w) (markLaw f t) ∧
        (∫ z', M z z' w ∂markLaw f t) ≤ B*U*w^2*m/N) ∧
      (∀ᵐ zz : Phase × Phase ∂((markLaw f t).prod (markLaw f t)),
        HasFDerivAt (fun e : Phase => P (zz.1+stepUnscale N e) zz.2)
          (g zz.1 zz.2) 0 ∧
        ‖g zz.1 zz.2‖ ≤ B*(U/ell)*I zz.1 zz.2 ∧
        ∀ e e' : Phase, (‖e‖+‖e'‖)/ell ≤ small →
          |P (zz.1+stepUnscale N e) (zz.2+stepUnscale N e') - P zz.1 zz.2 -
              g zz.1 zz.2 e - g zz.2 zz.1 e'| ≤
            B*M zz.1 zz.2 ((‖e‖+‖e'‖)/ell)) := by
  obtain ⟨B11, small, hB11, hsm, hsm1, N11, h11⟩ :=
    shell_taylor_remainder_ae δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh 8 (by norm_num)
  obtain ⟨Bvp, hBvp, Nvp, hvp⟩ :=
    shell_visit_and_primitive_bound δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh 8 (by norm_num)
  obtain ⟨Bg, hBg, Ng, hg⟩ :=
    shell_gradient_bound δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh 8 (by norm_num)
  obtain ⟨Bvm, hBvm, Nvm, hvm⟩ :=
    shell_visit_mean δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh 8 (by norm_num)
  obtain ⟨Ban, hBan, Nan, han⟩ :=
    shell_annulus_mean δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh 8 (by norm_num)
  obtain ⟨Bc, hBc, Nc, hcost⟩ :=
    shell_cost_bounds δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh 8 (by norm_num)
  obtain ⟨Nf, hfd⟩ := shell_fderiv_ae_prod δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = Bvp + Bg + Bvm + Ban + Bc + B11 := ⟨_, rfl⟩
  have hBpos : 0 < B := by linarith
  refine ⟨B, 8, small, hBpos, by norm_num, hsm, hsm1,
    max (max (max Nvp Ng) (max Nvm Nan)) (max (max Nc Nf) N11), ?_⟩
  intro N hN h2 f hf φ hφ t ht late sh hv
  have hNvp : Nvp ≤ N := by omega
  have hNg : Ng ≤ N := by omega
  have hNvm : Nvm ≤ N := by omega
  have hNan : Nan ≤ N := by omega
  have hNc : Nc ≤ N := by omega
  have hNf : Nf ≤ N := by omega
  have hN11 : N11 ≤ N := by omega
  have hS : ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh := ⟨h2, hf, hφ, ht, hv⟩
  have hr0 : 0 < sh.r := hv.1
  intro U ell m P I M g
  have hU : 0 ≤ U := shell_U_nonneg δ N hr0
  have hell : 0 ≤ ell := shell_ell_nonneg δ N late hr0
  have hm : 0 ≤ m := shell_mass_nonneg δ N late sh.r
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hBvp' : Bvp ≤ B := by linarith
  have hBg' : Bg ≤ B := by linarith
  have hBvm' : Bvm ≤ B := by linarith
  have hBan' : Ban ≤ B := by linarith
  have hBc' : Bc ≤ B := by linarith
  have hB11' : B11 ≤ B := by linarith
  have hIn : ∀ z z', 0 ≤ I z z' := fun z z' => (hvp N f φ t late sh hNvp hS z z').1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z z'
    obtain ⟨h1, h2', h3⟩ := hvp N f φ t late sh hNvp hS z z'
    exact ⟨h1, h2'.trans hBvp', h3.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hBvp' hU) h1)⟩
  · intro z z' e
    have h := hg N f φ t late sh hNg hS z z' e
    have hmono : Bg*U*(‖e‖/ell)*I z z' ≤ B*U*(‖e‖/ell)*I z z' :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hBg' hU) (div_nonneg (norm_nonneg e) hell)) (hIn z z')
    exact h.trans hmono
  · intro z
    obtain ⟨hi, hint⟩ := hvm N f φ t late sh hNvm hS z
    refine ⟨hi, hint.trans ?_⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBvm' hm) hNn
  · intro w hw z
    obtain ⟨hi, hint⟩ := han N f φ t late sh hNan hS w hw z
    refine ⟨hi, hint.trans ?_⟩
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBan' hw.1) hm) hNn
  · intro z z' w hw
    obtain ⟨hM1, _⟩ := hcost N f φ t late sh hNc hS
    obtain ⟨m0, mle⟩ := hM1 z z' w hw
    exact ⟨m0, mle.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBc' hU) hw) (hIn z z'))⟩
  · intro z w hw
    obtain ⟨_, hM2⟩ := hcost N f φ t late sh hNc hS
    obtain ⟨hi, hint⟩ := hM2 z w hw
    refine ⟨hi, hint.trans ?_⟩
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hBc' hU) (sq_nonneg w)) hm) hNn
  · filter_upwards [hfd N f φ t late sh hNf hS, h11 N f φ t late sh hN11 hS] with zz hzz h11zz
    refine ⟨hzz, ?_, ?_⟩
    · have hbd : ∀ e : Phase, |g zz.1 zz.2 e| ≤
          (B*(U/ell)*I zz.1 zz.2) * ‖e‖ := fun e => by
        have h := hg N f φ t late sh hNg hS zz.1 zz.2 e
        have hmono : Bg*U*(‖e‖/ell)*I zz.1 zz.2 ≤
            B*U*(‖e‖/ell)*I zz.1 zz.2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hBg' hU) (div_nonneg (norm_nonneg e) hell)) (hIn _ _)
        have heq : B*U*(‖e‖/ell)*I zz.1 zz.2 =
            (B*(U/ell)*I zz.1 zz.2) * ‖e‖ := by ring
        exact h.trans (hmono.trans (le_of_eq heq))
      have hMnn : 0 ≤ B*(U/ell)*I zz.1 zz.2 :=
        mul_nonneg (mul_nonneg (by linarith) (div_nonneg hU hell)) (hIn _ _)
      refine ContinuousLinearMap.opNorm_le_bound _ hMnn (fun e => ?_)
      rw [Real.norm_eq_abs]
      exact hbd e
    · intro e e' hs
      have h := h11zz e e' hs
      have hw : 0 ≤ (‖e‖+‖e'‖)/ell := div_nonneg (add_nonneg (norm_nonneg e) (norm_nonneg e')) hell
      have hM0 : 0 ≤ M zz.1 zz.2 ((‖e‖+‖e'‖)/ell) := (((hcost N f φ t late sh hNc hS).1) zz.1 zz.2 _ hw).1
      exact h.trans (mul_le_mul_of_nonneg_right hB11' hM0)

end RepulsiveChaos
