module

public import VPFPChaos.Tracking.X2.X2CutoffAlgebra
public import VPFPChaos.Tracking.Interface.X2

/-!
# X2: pointwise cutoff identities for a mesh increment of the martingale

We define the window martingale increment
`trkX2_martWin ν f Z s t = f(Z_t) - f(Z_s) - ∫_s^t L f(Z_u, F(Z_u)) du`
and prove that on a separated open box with the rate identification, its
exponential equals the ratio of the cutoff martingale weights times the
carré-du-champ exponential.  We also bound the carré-du-champ integral by the
uniform bracket rates (`1` for `sqrt(H_J)` and `1/2` for `sqrt(1+E)`).
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Tracking.Interface CoulombCutoff MeasureTheory Set Classical Filter Topology
open scoped NNReal ENNReal

/-- A window increment of the pathwise martingale of `f` along `Z`. -/
noncomputable def trkX2_martWin (ν : ℝ) {N : ℕ} (f : Config N → ℝ)
    (Z : ℝ≥0 → (Config N × Noise N) → Fin N → Phase) (s t : ℝ)
    (p : Config N × Noise N) : ℝ :=
  f (Z (Real.toNNReal t) p) - f (Z (Real.toNNReal s) p) -
    ∫ u in s..t, VPFPChaos.Dynkin.genK ν f (Z (Real.toNNReal u) p)
      (forceC N (Z (Real.toNNReal u) p))

/-- The cutoff martingale weight `exp(-A u) * exp(lam * g(Z_u))`. -/
noncomputable def trkX2_cutWeight (ν lam : ℝ) {N : ℕ} {J : Finset (Fin N)}
    (ρ M R : ℝ) (Z : ℝ≥0 → (Config N × Noise N) → Fin N → Phase)
    (A : ℝ≥0 → (Config N × Noise N) → ℝ) (u : ℝ≥0) (p : Config N × Noise N) : ℝ :=
  Real.exp (-A u p) * trkX2_expCut (trkX2_Hcut N J ρ M R) lam (Z u p)

/-- The cutoff martingale weight for the energy cut. -/
noncomputable def trkX2_cutWeightE (ν lam : ℝ) {N : ℕ}
    (ρ M R : ℝ) (Z : ℝ≥0 → (Config N × Noise N) → Fin N → Phase)
    (A : ℝ≥0 → (Config N × Noise N) → ℝ) (u : ℝ≥0) (p : Config N × Noise N) : ℝ :=
  Real.exp (-A u p) * trkX2_expCut (trkX2_Ecut N ρ M R) lam (Z u p)

/-- The carré-du-champ integrand of the component martingale at a configuration. -/
noncomputable def trkX2_carreH (N : ℕ) (J : Finset (Fin N)) (z : Config N) : ℝ :=
  ∑ i : Fin N, ‖gradient (fun v : Pos => Real.sqrt (trkX2_H N J
    (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2

/-- The carré-du-champ integrand of the energy martingale at a configuration. -/
noncomputable def trkX2_carreE (N : ℕ) (z : Config N) : ℝ :=
  ∑ i : Fin N, ‖gradient (fun v : Pos => Real.sqrt (1 + trkX2_energyR N
    (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2

lemma trkX2_carreH_nonneg (N : ℕ) (J : Finset (Fin N)) (z : Config N) :
    0 ≤ trkX2_carreH N J z :=
  Finset.sum_nonneg fun i _ => sq_nonneg _

lemma trkX2_carreE_nonneg (N : ℕ) (z : Config N) : 0 ≤ trkX2_carreE N z :=
  Finset.sum_nonneg fun i _ => sq_nonneg _

lemma trkX2_carreH_le_one (N : ℕ) (J : Finset (Fin N)) (z : Config N) :
    trkX2_carreH N J z ≤ 1 := trkX2_carreDuChamp_H_le N J z

lemma trkX2_carreE_le_inv (N : ℕ) (hN : 0 < N) (z : Config N) :
    trkX2_carreE N z ≤ 1 / (N : ℝ) := trkX2_carreDuChamp_energy_le hN z

/-- Integral bound for the component carré-du-champ term. -/
lemma trkX2_integral_carreH_le (N : ℕ) (J : Finset (Fin N))
    (Z : ℝ≥0 → (Config N × Noise N) → Fin N → Phase) {s t : ℝ} (hst : s ≤ t)
    (p : Config N × Noise N) :
    0 ≤ ∫ u in s..t, trkX2_carreH N J (Z (Real.toNNReal u) p) ∧
      ∫ u in s..t, trkX2_carreH N J (Z (Real.toNNReal u) p) ≤ t - s := by
  have hnn : 0 ≤ ∫ u in s..t, trkX2_carreH N J (Z (Real.toNNReal u) p) :=
    intervalIntegral.integral_nonneg hst fun u _ => trkX2_carreH_nonneg N J _
  refine ⟨hnn, ?_⟩
  have hb : ∀ u ∈ Set.uIoc s t,
      ‖trkX2_carreH N J (Z (Real.toNNReal u) p)‖ ≤ 1 := by
    intro u _
    rw [Real.norm_eq_abs, abs_of_nonneg (trkX2_carreH_nonneg N J _)]
    exact trkX2_carreH_le_one N J _
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
    (C := 1) (f := fun u : ℝ => trkX2_carreH N J (Z (Real.toNNReal u) p)) hb
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hst)] at hnorm
  simpa using hnorm

/-- Integral bound for the energy carré-du-champ term. -/
lemma trkX2_integral_carreE_le (N : ℕ) (hN : 0 < N)
    (Z : ℝ≥0 → (Config N × Noise N) → Fin N → Phase) {s t : ℝ} (hst : s ≤ t)
    (p : Config N × Noise N) :
    0 ≤ ∫ u in s..t, trkX2_carreE N (Z (Real.toNNReal u) p) ∧
      ∫ u in s..t, trkX2_carreE N (Z (Real.toNNReal u) p) ≤ (1 / (N : ℝ)) * (t - s) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hC : 0 ≤ 1 / (N : ℝ) := by positivity
  have hnn : 0 ≤ ∫ u in s..t, trkX2_carreE N (Z (Real.toNNReal u) p) :=
    intervalIntegral.integral_nonneg hst fun u _ => trkX2_carreE_nonneg N _
  refine ⟨hnn, ?_⟩
  have hb : ∀ u ∈ Set.uIoc s t,
      ‖trkX2_carreE N (Z (Real.toNNReal u) p)‖ ≤ 1 / (N : ℝ) := by
    intro u _
    rw [Real.norm_eq_abs, abs_of_nonneg (trkX2_carreE_nonneg N _)]
    exact trkX2_carreE_le_inv N hN _
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
    (C := 1 / (N : ℝ)) (f := fun u : ℝ => trkX2_carreE N (Z (Real.toNNReal u) p)) hb
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hst)] at hnorm
  simpa [mul_comm] using hnorm

/-- Algebraic identity for the component martingale window. -/
lemma trkX2_exp_martWin_identity_H (N : ℕ) (J : Finset (Fin N)) {ρ M R : ℝ}
    {Z : ℝ≥0 → (Config N × Noise N) → Fin N → Phase}
    {A : ℝ≥0 → (Config N × Noise N) → ℝ} {ν lam : ℝ} {s t : ℝ≥0}
    (hst : s ≤ t) {p : Config N × Noise N}
    (hgs : trkX2_Hcut N J ρ M R (Z s p) =
      Real.sqrt (trkX2_H N J (Z s p)))
    (hgt : trkX2_Hcut N J ρ M R (Z t p) =
      Real.sqrt (trkX2_H N J (Z t p)))
    (hAdiff : A t p - A s p =
      lam * (∫ u in (s : ℝ)..(t : ℝ),
        VPFPChaos.Dynkin.genK ν (fun z => Real.sqrt (trkX2_H N J z))
          (Z (Real.toNNReal u) p) (forceC N (Z (Real.toNNReal u) p)))
      + ν * lam ^ 2 * (∫ u in (s : ℝ)..(t : ℝ),
          trkX2_carreH N J (Z (Real.toNNReal u) p))) :
    Real.exp (lam * trkX2_martWin ν (fun z => Real.sqrt (trkX2_H N J z))
        Z (s : ℝ) (t : ℝ) p)
      = (trkX2_cutWeight (J := J) ν lam ρ M R Z A t p / trkX2_cutWeight (J := J) ν lam ρ M R Z A s p) *
          Real.exp (ν * lam ^ 2 * (∫ u in (s : ℝ)..(t : ℝ),
            trkX2_carreH N J (Z (Real.toNNReal u) p))) := by
  let f : Config N → ℝ := fun z => Real.sqrt (trkX2_H N J z)
  let g : Config N → ℝ := trkX2_Hcut N J ρ M R
  let IS : ℝ := ∫ u in (s : ℝ)..(t : ℝ), trkX2_carreH N J (Z (Real.toNNReal u) p)
  let If : ℝ := ∫ u in (s : ℝ)..(t : ℝ),
    VPFPChaos.Dynkin.genK ν f (Z (Real.toNNReal u) p) (forceC N (Z (Real.toNNReal u) p))
  have hratio : trkX2_cutWeight (J := J) ν lam ρ M R Z A t p /
        trkX2_cutWeight (J := J) ν lam ρ M R Z A s p
      = Real.exp (-(A t p - A s p)) * Real.exp (lam * (f (Z t p) - f (Z s p))) := by
    unfold trkX2_cutWeight trkX2_expCut
    change (Real.exp (-A t p) * Real.exp (lam * g (Z t p))) /
        (Real.exp (-A s p) * Real.exp (lam * g (Z s p))) = _
    rw [show g (Z t p) = f (Z t p) from hgt, show g (Z s p) = f (Z s p) from hgs]
    have h1 : Real.exp (-A t p) / Real.exp (-A s p) =
        Real.exp (-(A t p - A s p)) := by
      rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]
      congr 1; ring
    have h2 : Real.exp (lam * f (Z t p)) / Real.exp (lam * f (Z s p)) =
        Real.exp (lam * (f (Z t p) - f (Z s p))) := by
      rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]
      congr 1; ring
    calc (Real.exp (-A t p) * Real.exp (lam * f (Z t p))) /
          (Real.exp (-A s p) * Real.exp (lam * f (Z s p)))
        = (Real.exp (-A t p) / Real.exp (-A s p)) *
            (Real.exp (lam * f (Z t p)) / Real.exp (lam * f (Z s p))) := by
          field_simp [Real.exp_ne_zero]
      _ = _ := by rw [h1, h2]
  rw [hratio]
  have hAdiff' : A t p - A s p = lam * If + ν * lam ^ 2 * IS := hAdiff
  rw [hAdiff']
  rw [show Real.exp (-(lam * If + ν * lam ^ 2 * IS)) *
        Real.exp (lam * (f (Z t p) - f (Z s p))) *
        Real.exp (ν * lam ^ 2 * IS)
      = Real.exp (lam * (f (Z t p) - f (Z s p) - If)) from ?_]
  · unfold trkX2_martWin
    rw [Real.toNNReal_coe, Real.toNNReal_coe]
  · rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring

/-- Algebraic identity for the energy martingale window. -/
lemma trkX2_exp_martWin_identity_E (N : ℕ) {ρ M R : ℝ}
    {Z : ℝ≥0 → (Config N × Noise N) → Fin N → Phase}
    {A : ℝ≥0 → (Config N × Noise N) → ℝ} {ν lam : ℝ} {s t : ℝ≥0}
    (hst : s ≤ t) {p : Config N × Noise N}
    (hgs : trkX2_Ecut N ρ M R (Z s p) =
      Real.sqrt (1 + trkX2_energyR N (Z s p)))
    (hgt : trkX2_Ecut N ρ M R (Z t p) =
      Real.sqrt (1 + trkX2_energyR N (Z t p)))
    (hAdiff : A t p - A s p =
      lam * (∫ u in (s : ℝ)..(t : ℝ),
        VPFPChaos.Dynkin.genK ν (fun z => Real.sqrt (1 + trkX2_energyR N z))
          (Z (Real.toNNReal u) p) (forceC N (Z (Real.toNNReal u) p)))
      + ν * lam ^ 2 * (∫ u in (s : ℝ)..(t : ℝ),
          trkX2_carreE N (Z (Real.toNNReal u) p))) :
    Real.exp (lam * trkX2_martWin ν (fun z => Real.sqrt (1 + trkX2_energyR N z))
        Z (s : ℝ) (t : ℝ) p)
      = (trkX2_cutWeightE ν lam ρ M R Z A t p /
            trkX2_cutWeightE ν lam ρ M R Z A s p) *
          Real.exp (ν * lam ^ 2 * (∫ u in (s : ℝ)..(t : ℝ),
            trkX2_carreE N (Z (Real.toNNReal u) p))) := by
  let f : Config N → ℝ := fun z => Real.sqrt (1 + trkX2_energyR N z)
  let g : Config N → ℝ := trkX2_Ecut N ρ M R
  let IS : ℝ := ∫ u in (s : ℝ)..(t : ℝ), trkX2_carreE N (Z (Real.toNNReal u) p)
  let If : ℝ := ∫ u in (s : ℝ)..(t : ℝ),
    VPFPChaos.Dynkin.genK ν f (Z (Real.toNNReal u) p) (forceC N (Z (Real.toNNReal u) p))
  have hratio : trkX2_cutWeightE ν lam ρ M R Z A t p /
        trkX2_cutWeightE ν lam ρ M R Z A s p
      = Real.exp (-(A t p - A s p)) * Real.exp (lam * (f (Z t p) - f (Z s p))) := by
    unfold trkX2_cutWeightE trkX2_expCut
    change (Real.exp (-A t p) * Real.exp (lam * g (Z t p))) /
        (Real.exp (-A s p) * Real.exp (lam * g (Z s p))) = _
    rw [show g (Z t p) = f (Z t p) from hgt, show g (Z s p) = f (Z s p) from hgs]
    have h1 : Real.exp (-A t p) / Real.exp (-A s p) =
        Real.exp (-(A t p - A s p)) := by
      rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]
      congr 1; ring
    have h2 : Real.exp (lam * f (Z t p)) / Real.exp (lam * f (Z s p)) =
        Real.exp (lam * (f (Z t p) - f (Z s p))) := by
      rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]
      congr 1; ring
    calc (Real.exp (-A t p) * Real.exp (lam * f (Z t p))) /
          (Real.exp (-A s p) * Real.exp (lam * f (Z s p)))
        = (Real.exp (-A t p) / Real.exp (-A s p)) *
            (Real.exp (lam * f (Z t p)) / Real.exp (lam * f (Z s p))) := by
          field_simp [Real.exp_ne_zero]
      _ = _ := by rw [h1, h2]
  rw [hratio]
  have hAdiff' : A t p - A s p = lam * If + ν * lam ^ 2 * IS := hAdiff
  rw [hAdiff']
  rw [show Real.exp (-(lam * If + ν * lam ^ 2 * IS)) *
        Real.exp (lam * (f (Z t p) - f (Z s p))) *
        Real.exp (ν * lam ^ 2 * IS)
      = Real.exp (lam * (f (Z t p) - f (Z s p) - If)) from ?_]
  · unfold trkX2_martWin
    rw [Real.toNNReal_coe, Real.toNNReal_coe]
  · rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring

end VPFPChaos.Tracking.X2
