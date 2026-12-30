module

public import RieszChaos.ProofsB.VarSup.ActiveGap
public import RieszChaos.ProofsB.VarSup.TiltFamily
public import RieszChaos.ProofsB.VarSup.SmoothSplit
public import RieszChaos.ProofsB.VarSup.Average

/-! # Posterior information for the common infinite tilt -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter Function

/-- Uniform analytic properties of all sufficiently fine slices of a
single solution map on the product of the dyadic parameter spaces. -/
structure VarSupSlices (α κ L H E S c F D A : ℝ) (d : VarSupDirections)
    (j₀ : ℕ) (f : VarSupParams → ℝ → Phase → ℝ) : Prop where
  initial : ∀ p, f p 0 = varSupDatum d.L (varSupSeries p)
  regular : ∀ j : ℕ, j₀ ≤ j → ∀ p, VarSupBox varSupEll A p →
    let a := varSupAmplitude A j
    let g := fun η => f (update p j η)
    (∀ η ∈ doubledParameterBox (2*a) _, VarSupPhysical α κ L H E S c F d (g η)) ∧
    (∀ t ∈ profileTimeInterval κ, ∀ z, ContinuousOn
      (fun η => velocityScore (g η) t z) (doubledParameterBox (2*a) _)) ∧
    (∀ t ∈ profileTimeInterval κ,
      VarSupLogJets (fun η => g η t) (2*a) (D*((2^j:ℕ):ℝ)^9))

/-- The density with this weight includes the pure case at zero. -/
noncomputable def varSupReference {ι : Type} (W : Phase → ℝ) (δ : ℕ → ι → ℝ)
    (f : VarSupParams → ℝ → Phase → ℝ) (N : ℕ) (i : ι) (t : ℝ)
    (p : VarSupParams) (z : Phase) := (1-δ N i)*f p t z + δ N i*W z

theorem varSup_active_information {ι : Type} {α κ : ℝ} (hα : 2 < α ∧ α < 3) (hκ : 0 < κ+1)
    (L H E S c F D : ℝ) (d : VarSupDirections)
    (hL : 0 ≤ L) (hH : 0 ≤ H) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (hc : 0 < c) (hF : 0 < F) (hD : 1 ≤ D)
    {A : ℝ} {j₀ : ℕ} {f : VarSupParams → ℝ → Phase → ℝ}
    (hf : VarSupSlices α κ L H E S c F D A d j₀ f)
    (W : Phase → ℝ) (hW : IsPositiveProbabilityDensity W) (hmW : Measurable W)
    (δ : ℕ → ι → ℝ) (hδ : ∀ N : ℕ, 2 ≤ N → ∀ i, δ N i ∈ Icc 0 1 ∧ δ N i ≤ (N:ℝ)⁻¹) :
    ∃ T ∈ Ioc 0 (κ+1), ∃ l C b : ℝ, 0 < l ∧ 0 < C ∧ 0 < b ∧ ∃ m₀ : ℕ,
    VarSupInformation α T l C A b ((6*D)^3) m₀
      (fun p => varSupDatum d.L (varSupSeries p)) (varSupReference W δ f) := by
  obtain ⟨T,hT,l,C,b,hl,hC,hb,m₀,hg⟩ :=
    varSup_active_gap hα hκ L H E S c F D d hL hH hE hS hc hF hD
  refine ⟨T,hT,l,C,b,hl,hC,hb,max m₀ (2^j₀),?_⟩
  unfold VarSupInformation
  filter_upwards [hg,eventually_ge_atTop 2] with N hN hn
  intro j _ hm hmN _
  have hj : j₀ ≤ j := by
    by_contra! hx
    have ht := Nat.pow_lt_pow_right (a := 2) (by decide) hx
    exact (not_le.mpr ht) ((le_max_right _ _).trans hm)
  obtain ⟨hd,hq⟩ := hN (2^j) ((le_max_left _ _).trans hm) (by exact Nat.one_le_pow _ _ (by decide)) hmN
  refine ⟨hd,?_⟩
  intro i t ht p hp
  obtain ⟨phys,vel,jets⟩ := hf.regular j hj p hp
  have he (η : ParameterSpace (varSupEll j)) :
      f (update p j η) 0 = varSupDatum d.L
        (fun z => varSupBackground p j z + ∑ i, η i * varSupMesh j i z) := by
    rw [hf.initial,varSup_series_split hp]
  have ha := varSup_amplitude_pos A j
  have h := varSup_tilt_family (m := 2^j) (g := fun η => f (update p j η))
    phys vel jets ha (by linarith) hH hS hκ (varSupBackground p j) (fun η _ => he η)
  exact hq ha h (varSupActive (fun p => varSupDatum d.L (varSupSeries p))
    (varSupReference W δ f) i j p) (funext fun η => (hf.initial _).symm) t ht
    W hW hmW (δ N i) (hδ N hn i).1 (hδ N hn i).2 rfl

end RieszChaos.ProofsB
