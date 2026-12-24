module
public import ThermalChaos.Infra.OneSidedDefs
public import ThermalChaos.Infra.Torus.BoundsAssembly
public import ThermalChaos.Setting.Equilibrium.Gaussian

@[expose] public section
namespace ThermalChaos.OneSidedProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

/-- Lattice points in the open cube `(-1,1)^3` are zero. -/
theorem oj_lattice_zero (x y : Pos) (hx : ∀ i, 0 ≤ x i ∧ x i < 1)
    (hy : ∀ i, 0 ≤ y i ∧ y i < 1) (h : x - y ∈ lattice) : x - y = 0 := by
  ext i
  obtain ⟨n, hn⟩ := h i
  simp only [PiLp.sub_apply] at hn
  have h1 := hx i
  have h2 := hy i
  have h3 : (n : ℝ) < 1 := by linarith [h1.2, h2.1]
  have h4 : (-1 : ℝ) < n := by linarith [h1.1, h2.2]
  have h5 : n < 1 := by exact_mod_cast h3
  have h6 : -1 < n := by exact_mod_cast h4
  have h7 : n = 0 := by omega
  simp [hn, h7]

theorem oj_sub_zero (g : Geometry) (x y : Position g)
    (hs : x.val - y.val ∈ singularSet g) : x.val - y.val = 0 := by
  cases g with
  | torus =>
    have hx : ∀ i, 0 ≤ x.val i ∧ x.val i < 1 := x.2
    have hy : ∀ i, 0 ≤ y.val i ∧ y.val i < 1 := y.2
    exact oj_lattice_zero x.val y.val hx hy hs
  | trap ω =>
    simpa [singularSet] using hs

/-- OJ1. `KernelData` for the shifted Coulomb kernel on `Position g` under `ν = mu g ρ`. -/
theorem oj_kernelData_green (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hC : 0 < Cρ) :
    ∃ C₁ b v : ℝ, 0 ≤ C₁ ∧ 0 < b ∧ 0 < v ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      KernelData (mu g ρ) (fun x y => green g (x.val - y.val) + C₁) b v := by
  obtain ⟨C, hC0, hmeas, -, hev, hlow, hint⟩ := GreenProofs.green_bounds_proof g hg
  obtain ⟨B, hB, hBρ⟩ := hint Cρ hC
  have hab : 0 ≤ |green g 0| := abs_nonneg _
  refine ⟨C + |green g 0|, B + (C + |green g 0|), 2 * (B + (C + |green g 0|)^2),
    by linarith, by linarith, by positivity, ?_⟩
  intro ρ hρ
  have := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  have hb := hBρ ρ hρ
  have hI : ∀ x : Position g, Integrable (fun y : Position g => green g (x.val - y.val)) (mu g ρ) :=
    fun x => (hb x).1
  have hSq : ∀ x : Position g, Integrable (fun y : Position g => (green g (x.val - y.val))^2) (mu g ρ) :=
    fun x => (hb x).2.1
  have hsqC : ∀ x : Position g,
      Integrable (fun y : Position g => (green g (x.val - y.val) + (C + |green g 0|))^2) (mu g ρ) := by
    intro x
    have hA : Integrable (fun y : Position g =>
        (green g (x.val - y.val))^2 + (2 * (C + |green g 0|)) * green g (x.val - y.val)
          + (C + |green g 0|)^2) (mu g ρ) :=
      ((hSq x).add ((hI x).const_mul _)).add (integrable_const _)
    refine hA.congr (ae_of_all _ fun y => by ring)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · positivity
  · show Measurable (fun p : Position g × Position g =>
      green g (p.1.val - p.2.val) + (C + |green g 0|))
    exact ((hmeas.comp ((measurable_subtypeVal.comp measurable_fst).sub
      (measurable_subtypeVal.comp measurable_snd)))).add_const _
  · intro x y
    show green g (x.val - y.val) + (C + |green g 0|) = green g (y.val - x.val) + (C + |green g 0|)
    rw [← neg_sub x.val y.val, hev]
  · intro x y
    show 0 ≤ green g (x.val - y.val) + (C + |green g 0|)
    by_cases hs : x.val - y.val ∈ singularSet g
    · rw [oj_sub_zero g x y hs]
      linarith [neg_abs_le (green g 0)]
    · have := (hlow _ hs).1
      linarith
  · intro x
    exact (hI x).add (integrable_const _)
  · exact hsqC
  · intro x
    show ∫ y, (green g (x.val - y.val) + (C + |green g 0|)) ∂mu g ρ ≤ B + (C + |green g 0|)
    rw [integral_add (hI x) (integrable_const _)]
    have h2 : ∫ y, green g (x.val - y.val) ∂mu g ρ ≤ ∫ y, |green g (x.val - y.val)| ∂mu g ρ :=
      integral_mono (hI x) (hI x).abs (fun y => le_abs_self _)
    have h3 := (hb x).2.2.1
    norm_num [integral_const]
    linarith
  · intro x
    show ∫ y, (green g (x.val - y.val) + (C + |green g 0|))^2 ∂mu g ρ ≤
      2 * (B + (C + |green g 0|)^2)
    have hpt : ∀ y : Position g, (green g (x.val - y.val) + (C + |green g 0|))^2 ≤
        2 * (green g (x.val - y.val))^2 + 2 * (C + |green g 0|)^2 := fun y => by
      nlinarith [sq_nonneg (green g (x.val - y.val) - (C + |green g 0|))]
    have hR : Integrable (fun y : Position g =>
        2 * (green g (x.val - y.val))^2 + 2 * (C + |green g 0|)^2) (mu g ρ) :=
      ((hSq x).const_mul 2).add (integrable_const _)
    calc ∫ y, (green g (x.val - y.val) + (C + |green g 0|))^2 ∂mu g ρ
        ≤ ∫ y, (2 * (green g (x.val - y.val))^2 + 2 * (C + |green g 0|)^2) ∂mu g ρ :=
          integral_mono (hsqC x) hR hpt
      _ = 2 * ∫ y, (green g (x.val - y.val))^2 ∂mu g ρ + 2 * (C + |green g 0|)^2 := by
          rw [integral_add ((hSq x).const_mul 2) (integrable_const _), integral_const_mul]
          norm_num [integral_const]
      _ ≤ 2 * B + 2 * (C + |green g 0|)^2 := by
          linarith [(hb x).2.2.2]
      _ = 2 * (B + (C + |green g 0|)^2) := by ring

end ThermalChaos.OneSidedProofs
