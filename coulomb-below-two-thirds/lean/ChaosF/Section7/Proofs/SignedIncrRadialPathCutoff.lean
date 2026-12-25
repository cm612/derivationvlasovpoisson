module

public import ChaosF.Section7.Proofs.SignedIncrPositiveChain
public import ChaosF.Section7.Proofs.SignedIncrRadialJets

@[expose] public section
namespace ChaosF.S7
open Set Filter
open scoped ContDiff Topology

/-- Cutoff derivatives along a normalized path cost the inverse cutoff
radius, and vanish where the cutoff argument lies outside its plateau. -/
theorem signed_incr_radial_path_cutoff (φ : ℝ → ℝ) (hφ : RadialCutoff φ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
      (Z : X → Pos) (hZ : ContDiff ℝ 2 Z) (x : X)
      (r L : ℝ) (hr : 1≤r) (hL : 1≤L),
      (∀ j : ℕ, 1≤j → j≤2 → ‖iteratedFDeriv ℝ j Z x‖≤L^j) →
      let f := fun y => φ (‖Z y‖/r)
      ContDiff ℝ 2 f ∧ f x∈Icc (0:ℝ) 1 ∧
        (∀ j : ℕ, 1≤j → j≤2 → ‖iteratedFDeriv ℝ j f x‖≤C*L^2/r) ∧
        (2*r < ‖Z x‖ → ∀ j : ℕ, iteratedFDeriv ℝ j f x=0) := by
  obtain ⟨C,hC,hf⟩ := signed_incr_radial_profile_jets φ 1 2 one_pos (by norm_num)
    (hφ.smooth.of_le (by norm_num))
    (fun t ht => (hφ.inner t ht).trans (hφ.inner 0 zero_le_one).symm)
    (fun t ht => (hφ.outer t ht).trans (hφ.outer 2 le_rfl).symm)
  refine ⟨2*C,by positivity,?_⟩
  intro X _ _ Z hZ x r L hr hL hZ'
  have hr' : 0<r := zero_lt_one.trans_le hr
  let F := fun z : Pos => φ (‖z‖/r)
  obtain ⟨hF,hF'⟩ := hf r hr'
  have hF'' (j : ℕ) (hj : 1≤j) (hj' : j≤2) :
      ‖iteratedFDeriv ℝ j F (Z x)‖≤C/r := by
    have hi : r⁻¹≤1 := inv_le_one_of_one_le₀ hr
    have hpow : r⁻¹^j ≤ r⁻¹ := by
      have hj0 : j≠0 := by omega
      exact pow_le_pow_of_le_one (inv_nonneg.mpr hr'.le) hi (by omega : 1 ≤ j) |>.trans_eq (pow_one _)
    exact ((hF' (Z x) j hj hj').trans (mul_le_mul_of_nonneg_left hpow hC)).trans_eq (by rw [div_eq_mul_inv])
  have hC' : 0≤C/r := div_nonneg hC hr'.le
  refine ⟨hF.comp hZ,hφ.range _,?_,?_⟩
  · intro j hj hj'
    exact (signed_incr_positive_chain F Z x (C/r) L hF hZ hC' hL hF'' hZ' j hj hj').trans_eq (by ring)
  · intro hfar j
    have he : F ∘ Z =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [hZ.continuous.norm.continuousAt.eventually (lt_mem_nhds hfar)] with z hz
      exact hφ.outer _ ((le_div_iff₀ hr').2 hz.le)
    have hEq := (he.iteratedFDeriv ℝ j).eq_of_nhds
    rw [show (fun y => φ (‖Z y‖/r)) = F ∘ Z from rfl,hEq]
    by_cases hj : j=0
    · subst j; simp [iteratedFDeriv_zero_eq_comp]
    · rw [iteratedFDeriv_const_of_ne hj]
      rfl

end ChaosF.S7
