module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.FrameDefs
public import ChaosF.Section3.Proofs.MeetProb
public import RepulsiveChaos.Likelihood.VisitProof

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical
open scoped ENNReal
open ChaosF.S3

lemma visit_tau_small (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → scTau N ≤ ε := by
  obtain ⟨N₁,hN₁⟩ := sp_absorb (1/ε) (100194*eta) (by norm_num [eta])
  refine ⟨max N₁ 1,fun N hN => ?_⟩
  have hNp : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have h := hN₁ N (show N₁≤N by omega)
  have he : scTau N = ((N:ℝ)^(100194*eta))⁻¹ := by
    unfold scTau powScale
    norm_num
    rw [← Real.rpow_neg hNp.le]
  rw [he]
  have hh := inv_anti₀ (show 0 < 1/ε by positivity) h
  rwa [one_div,inv_inv] at hh

/-- The checked Part D curve estimate applies to the longer averaging
interval. Its curve form allows all positive r, including r up to 2τ. -/
theorem visit_time_proof (T pad Cf cf A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T, ∀ r : ℝ, 0 < r → r ≤ 2 * scTau N → ∀ z z' : Phase,
      ∫ u in (0 : ℝ)..scTau N, (if ‖(E.φ (t + u) t z).1 - (E.φ (t + u) t z').1‖ ≤ A * r then min 1 (r + ‖(E.φ (t + u) t z).2 - (E.φ (t + u) t z').2‖) else 0) ≤ C * r := by
  refine ⟨1+9*A,by linarith,?_⟩
  by_cases hpad : 0 < pad
  · let ε := min (pad/2) (min 1 (1/(8*(|Cf|+1))))
    have hε : 0 < ε := lt_min (by positivity) (lt_min one_pos (by positivity))
    obtain ⟨N₀,hN₀⟩ := visit_tau_small ε hε
    refine ⟨N₀,?_⟩
    intro E hE hT N hN h2 t ht r hr _ z z'
    let τ := scTau N
    have hτp : 0 < τ := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
    have hτε : τ ≤ ε := hN₀ N hN
    have hτ1 : τ ≤ 1 := hτε.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hp2 : τ ≤ pad/2 := hτε.trans (min_le_left _ _)
    have hτC : τ*(8*(|Cf|+1)) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp (hτε.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hCf : 0 ≤ Cf := hE.data.C_pos.le
    have hLτ : Cf*τ ≤ 1/8 := by
      have h1 := mul_le_mul_of_nonneg_right (le_abs_self Cf) hτp.le
      nlinarith
    have hLτ2 : Cf*τ^2 ≤ 1/8 := by
      calc
        _ = (Cf*τ)*τ := by ring
        _ ≤ (1/8)*1 := mul_le_mul hLτ hτ1 hτp.le (by norm_num)
        _ = _ := by norm_num
    have htW : t ∈ paddedWindow E.T pad := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hwin (u : ℝ) (hu : u ∈ Icc 0 τ) : t+u ∈ paddedWindow E.T pad :=
      ⟨by linarith [ht.1,hu.1],by linarith [ht.2,hu.2]⟩
    have hd (w : Phase) (u : ℝ) (hu : u ∈ Icc 0 τ) :
        HasDerivAt (fun v => E.φ (t+v) t w)
          ((E.φ (t+u) t w).2, RepulsiveChaos.E E.f (t+u) (E.φ (t+u) t w).1) u := by
      have h := (hE.flow.deriv t htW (t+u) (hwin u hu) w).scomp u ((hasDerivAt_id' u).const_add t)
      simp only [one_smul] at h
      exact h
    have hx (w : Phase) (u : ℝ) (hu : u ∈ Icc 0 τ) :
        HasDerivAt (fun v => (E.φ (t+v) t w).1) ((E.φ (t+u) t w).2) u :=
      (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u (hd w u hu)
    have hv (w : Phase) (u : ℝ) (hu : u ∈ Icc 0 τ) :
        HasDerivAt (fun v => (E.φ (t+v) t w).2) (RepulsiveChaos.E E.f (t+u) (E.φ (t+u) t w).1) u :=
      (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u (hd w u hu)
    have hk := RepulsiveChaos.visit_curve_bound
      (X:=fun u => (E.φ (t+u) t z).1-(E.φ (t+u) t z').1)
      (V:=fun u => (E.φ (t+u) t z).2-(E.φ (t+u) t z').2)
      (A:=fun u => RepulsiveChaos.E E.f (t+u) (E.φ (t+u) t z).1 - RepulsiveChaos.E E.f (t+u) (E.φ (t+u) t z').1)
      (τ:=τ) (L:=Cf) (ρ:=A*r) (r:=r) hτp hτ1 hCf hLτ hLτ2
      (mul_nonneg (by linarith) hr.le) hr.le
      (fun u hu => (hx z u hu).sub (hx z' u hu))
      (fun u hu => (hv z u hu).sub (hv z' u hu))
      (fun u hu => dns_repulsive_field_lipschitz hE.data (hwin u hu) _ _)
    rw [intervalIntegral.integral_of_le hτp.le,← integral_Icc_eq_integral_Ioc]
    exact hk.trans_eq (by ring)
  · refine ⟨0,?_⟩
    intro E hE
    exact False.elim (hpad hE.data.pad_pos)

end ChaosF.Proofs
