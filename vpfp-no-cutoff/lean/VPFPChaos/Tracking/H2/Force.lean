module

public import VPFPChaos.Tracking.Interface.H2
public import VPFPChaos.Tracking.Interface.F1
public import VPFPChaos.Tracking.A1.FieldTools
public import VPFPChaos.Tracking.A1.PotentialGradient

/-!
# H2 support: comparison with F1/A1 and the force decomposition

The H2 subsystem force keeps the factor `1/N` and is the same object as the F1 force.
The regularised kernel `K_a` is the A1 radial convolution and vanishes at the origin;
consequently the actual force splits as `E + c + N⁻¹ ∑ A`, which is the algebraic
input of the weighted forward identity.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.Interface

/-- An H2 mollifier is an A1 mollifier. -/
lemma trkH2_mollifier_toA1 {φ : Pos → ℝ} (hφ : trkH2_Mollifier φ) :
    trkA1_Mollifier φ :=
  ⟨hφ.contDiff, hφ.nonneg, hφ.radial, hφ.support, hφ.integral⟩

/-- The H2 and F1 subsystem forces agree. -/
lemma trkH2_forceN_eq_trkF1 {N : ℕ} {n : ℕ} :
    trkH2_forceN (N := N) (n := n) = trkF1_forceN (N := N) (n := n) :=
  rfl

/-- The H2 and A1 rescaled mollifiers agree. -/
lemma trkH2_phiA_eq_trkA1 {φ : Pos → ℝ} {a : ℝ} :
    trkH2_phiA φ a = trkA1_phiA φ a :=
  rfl

/-- The H2 and A1 two-mollifier convolutions agree. -/
lemma trkH2_phi2_eq_trkA1 {φ : Pos → ℝ} {a : ℝ} :
    trkH2_phi2 φ a = trkA1_phi2 φ a :=
  rfl

/-- The H2 and A1 regularised kernels agree. -/
lemma trkH2_Ka_eq_trkA1 {φ : Pos → ℝ} {a : ℝ} :
    trkH2_Ka φ a = trkA1_Ka φ a :=
  rfl

/-- The H2 and A1 regular parts agree. -/
lemma trkH2_A_eq_trkA1 {φ : Pos → ℝ} {a : ℝ} :
    trkH2_A φ a = trkA1_A φ a :=
  rfl

/-- The H2 and F1 solution predicates agree. -/
lemma trkH2_isSolN_iff_trkF1 {N : ℕ} {ν T : ℝ} {n : ℕ} {z0 : Config n}
    {w : Noise n} {Z : ℝ → Config n} :
    trkH2_IsSolN N ν T z0 w Z ↔ trkF1_IsSolN N ν T z0 w Z := by
  constructor
  · intro h
    exact ⟨h.continuousOn, h.noCollision, h.position, by
      simpa only [trkH2_forceN_eq_trkF1] using h.velocity⟩
  · intro h
    exact ⟨h.continuousOn, h.noCollision, h.position, by
      simpa only [trkH2_forceN_eq_trkF1] using h.velocity⟩

/-- `K_a(0) = 0` for a radial mollifier. -/
lemma trkH2_Ka_zero {φ : Pos → ℝ} (hφ : trkH2_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    trkH2_Ka φ a 0 = 0 := by
  have hρ := VPFPChaos.Tracking.A1.trkA1_phi2_radialDensity
    (trkH2_mollifier_toA1 hφ) ha
  rw [trkH2_Ka_eq_trkA1]
  unfold trkA1_Ka
  exact VPFPChaos.Tracking.A1.trkA1_convK_zero hρ.radial

/-- The algebraic force decomposition on an `n`-particle configuration:
`F_i = E + c_i + N⁻¹ ∑_{j ≠ i} A_ij`. -/
lemma trkH2_forceN_decomp {φ : Pos → ℝ} (hφ : trkH2_Mollifier φ) {a : ℝ} (ha : 0 < a)
    (E : ℝ → Pos → Pos) (N : ℕ) {n : ℕ} (t : ℝ) (z : Config n) (i : Fin n) :
    trkH2_forceN N z i =
      E t (z i).1
        + trkH2_D φ a N E (fun _ => z) t (z i).1
        + (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i,
            trkH2_A φ a ((z i).1 - (z j).1) := by
  have hzero : trkH2_Ka φ a ((z i).1 - (z i).1) = 0 := by
    rw [sub_self, trkH2_Ka_zero hφ ha]
  have hsplit : (∑ j : Fin n, trkH2_Ka φ a ((z i).1 - (z j).1))
      = ∑ j ∈ Finset.univ.erase i, trkH2_Ka φ a ((z i).1 - (z j).1) := by
    have h := Finset.sum_erase (s := Finset.univ)
      (f := fun j : Fin n => trkH2_Ka φ a ((z i).1 - (z j).1)) (a := i) hzero
    exact h.symm
  unfold trkH2_forceN trkH2_D trkH2_A
  rw [hsplit, Finset.sum_sub_distrib, smul_sub]
  abel

end VPFPChaos.Tracking.H2
