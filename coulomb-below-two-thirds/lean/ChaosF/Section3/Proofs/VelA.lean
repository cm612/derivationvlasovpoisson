module

public import ChaosF.Section3.WorkDefs
public import ChaosF.Gen.DensBasicC

/-! # Part F, Section 3: velocity centres, one label (FILE VelA, prefix `vlc_`)

`vlc_BumpsStmt` is the exact statement of `Work.signed_score_bumps` (WorkBounds.lean), with all variables quantified.
The smooth bump `vlc_psi` is `1` on the ball of radius `5` and `0` outside the ball of radius `10`.
`vlc_ftc` is the balance of one bump `ψ((v_i(u) - z)/R)` along the Newton flow of a single label. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- The estimate `II:eq:signed` (`Work.signed_score_bumps`), with all variables quantified. -/
def vlc_BumpsStmt : Prop :=
  ∀ (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf Δ C₀ δ' : ℝ) (hΔ : sigmaStar < Δ) (hC₀ : 0 < C₀) (hδ : sigmaStar / 2 < δ') (D : ℕ)
    (ψ : Pos → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ1 : ∀ x, ‖x‖ ≤ 5 → ψ x = 1) (hψ0 : ∀ x, 10 ≤ ‖x‖ → ψ x = 0)
    (hψr : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1),
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (P : Work.Pars) (A : Finset (Fin N)) (entry : Fin N → ℝ)
      (γ : ℝ → Config N) (tf : ℝ),
      Work.Data ζ P Δ C₀ D A entry γ tf → P.U ≤ 1 → P.Th * (P.ε / P.U) ≤ 1 →
        (∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ t₀ ∈ Icc 0 T, t₀ + tf < T + pad →
          |Work.ZB ζ P A entry γ tf (fun u z => score f (t₀ + u) z)| ≤ C * (N : ℝ) ^ δ' * Work.gain P N) ∧
        ∀ (n : ℕ) (c : Fin n → Phase) (t : Fin n → ℝ), (n : ℝ) ≤ P.k → (∀ α, t α ∈ Icc 0 tf) →
          ((∀ α α', α ≠ α' → 100 ≤ max (‖(c α).1 - (c α').1‖ / (P.Th * P.ε)) (‖(c α).2 - (c α').2‖ / P.U)) →
            |Work.ZB ζ P A entry γ tf (fun u z => gradient (fun v => Work.bumps ψ (P.Th * P.ε / 2) P.U c t True u (z.1, v)) z.2)|
              ≤ C * (N : ℝ) ^ δ' * Work.gain P N / P.U ^ 2) ∧
          ∀ U', P.U ≤ U' → U' ≤ 1 → (∀ α α', α ≠ α' → 100 * U' ≤ ‖(c α).2 - (c α').2‖) →
            |Work.ZB ζ P A entry γ tf (fun u z => gradient (fun v => Work.bumps ψ 1 U' c t False u (z.1, v)) z.2)|
              ≤ C * (N : ℝ) ^ δ' * Work.gain P N / U' ^ 2

/-- The smooth bump on `Pos`: `1` on the closed ball of radius `5`, `0` outside the open ball of radius `10`. -/
noncomputable def vlc_bump : ContDiffBump (0 : Pos) :=
  { rIn := 5, rOut := 10, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }

/-- The bump `ψ` of the velocity centres. -/
noncomputable def vlc_psi (x : Pos) : ℝ := vlc_bump x

lemma vlc_psi_contDiff : ContDiff ℝ (⊤ : ℕ∞) vlc_psi := vlc_bump.contDiff

lemma vlc_psi_compact : HasCompactSupport vlc_psi := vlc_bump.hasCompactSupport

lemma vlc_psi_one {x : Pos} (h : ‖x‖ ≤ 5) : vlc_psi x = 1 :=
  vlc_bump.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact h)

lemma vlc_psi_zero {x : Pos} (h : 10 ≤ ‖x‖) : vlc_psi x = 0 :=
  vlc_bump.zero_of_le_dist (by rw [dist_zero_right]; exact h)

lemma vlc_psi_range (x : Pos) : 0 ≤ vlc_psi x ∧ vlc_psi x ≤ 1 := ⟨vlc_bump.nonneg, vlc_bump.le_one⟩

/-- The derivative of the bump vanishes outside the ball of radius `10`. -/
lemma vlc_fderiv_zero {x : Pos} (h : 10 < ‖x‖) : fderiv ℝ vlc_psi x = 0 := by
  have ho : IsOpen {y : Pos | (10 : ℝ) < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hev : vlc_psi =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [ho.mem_nhds h] with y hy
    exact vlc_psi_zero (le_of_lt hy)
  rw [hev.fderiv_eq]
  simp

/-- The balance of one bump along the flow: `ψ((v(q) - z)/R) - ψ((v(p) - z)/R)` is the integral of the derivative,
where `v` has derivative `a` on `[0, tf]`. -/
lemma vlc_ftc (v a : ℝ → Pos) (z : Pos) (R : ℝ) (tf p q : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ tf)
    (hv : ∀ u ∈ Icc 0 tf, HasDerivWithinAt v (a u) (Icc 0 tf) u) (hac : ContinuousOn a (Icc 0 tf)) :
    vlc_psi (R⁻¹ • (v q - z)) - vlc_psi (R⁻¹ • (v p - z)) =
      ∫ u in p..q, fderiv ℝ vlc_psi (R⁻¹ • (v u - z)) (R⁻¹ • a u) := by
  have hvc : ContinuousOn v (Icc 0 tf) := fun u hu => (hv u hu).continuousWithinAt
  have hgc : ContinuousOn (fun u => R⁻¹ • (v u - z)) (Icc 0 tf) := (hvc.sub continuousOn_const).const_smul R⁻¹
  have hsub : ∀ x ∈ Icc p q, x ∈ Icc 0 tf := fun x hx => ⟨hp.trans hx.1, hx.2.trans hq⟩
  have hfc : ContinuousOn (fun u => fderiv ℝ vlc_psi (R⁻¹ • (v u - z)) (R⁻¹ • a u)) (Icc 0 tf) := by
    have h1 : ContinuousOn (fun u => fderiv ℝ vlc_psi (R⁻¹ • (v u - z))) (Icc 0 tf) :=
      (vlc_psi_contDiff.continuous_fderiv (by simp)).comp_continuousOn hgc
    exact h1.clm_apply (hac.const_smul R⁻¹)
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun u => vlc_psi (R⁻¹ • (v u - z)))
    (f' := fun u => fderiv ℝ vlc_psi (R⁻¹ • (v u - z)) (R⁻¹ • a u)) hpq ?_ ?_ ?_).symm
  · exact (vlc_psi_contDiff.continuous.comp_continuousOn (hgc.mono fun x hx => hsub x hx))
  · intro x hx
    have hxI : Icc 0 tf ∈ 𝓝 x := Icc_mem_nhds (lt_of_le_of_lt hp hx.1) (lt_of_lt_of_le hx.2 hq)
    have hva : HasDerivAt v (a x) x := (hv x (hsub x (Ioo_subset_Icc_self hx))).hasDerivAt hxI
    have hg : HasDerivAt (fun u => R⁻¹ • (v u - z)) (R⁻¹ • a x) x := (hva.sub_const z).const_smul R⁻¹
    have hψ' : HasFDerivAt vlc_psi (fderiv ℝ vlc_psi (R⁻¹ • (v x - z))) (R⁻¹ • (v x - z)) :=
      ((vlc_psi_contDiff.differentiable (by simp)) _).hasFDerivAt
    exact hψ'.comp_hasDerivAt x hg
  · exact ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hpq]; exact hfc.mono fun x hx => hsub x hx)

/-- An indicator of a measurable set times a function continuous on `[0, tf]` is interval integrable. -/
lemma vlc_ind_int {g : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S) {tf : ℝ} (htf : 0 ≤ tf)
    (hg : ContinuousOn g (Icc 0 tf)) : IntervalIntegrable (S.indicator g) volume 0 tf := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htf]
  exact ((hg.integrableOn_Icc).mono_set Ioc_subset_Icc_self).indicator hS

end ChaosF.Proofs
