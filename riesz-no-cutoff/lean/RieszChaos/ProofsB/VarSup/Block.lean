module

public import RieszChaos.ProofsB.VarSup.Dyadic
public import RieszChaos.ProofsB.VarSup.PosteriorMeasure

/-! # Parameters of the smallest scale in the supercritical problem -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable def varSupAmplitude (D : ℝ) (j : ℕ) : ℝ :=
  ((2^j : ℕ) : ℝ)^(-D-Real.log (2+(j:ℝ)))

theorem varSup_amplitude_pos (D : ℝ) (j : ℕ) : 0 < varSupAmplitude D j := by
  unfold varSupAmplitude
  positivity

/-- A block valid for the posterior lemma which is also large enough
for any fixed lower cutoff m₀ on the encounter estimate. -/
theorem varSup_block {α : ℝ} (hα : 2 < α) (D : ℝ) (m₀ : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ N : ℕ in atTop, ∃ j : ℕ, 1 ≤ j ∧
      let m : ℕ := 2^j
      2 ≤ m ∧ m₀ ≤ m ∧ (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000) ∧
      (N:ℝ)^(-(1:ℝ)/100) ≤ varSupAmplitude D j ∧
      varSupThreshold d N ≤ (m:ℝ)^(2*(α-2)) := by
  obtain ⟨ε,hε,hd⟩ := varSup_dyadic D
  have hγ : 0 < 2*(α-2) := by linarith
  refine ⟨ε*(2*(α-2)),mul_pos hε hγ,?_⟩
  have ht : Tendsto (varSupThreshold ε) atTop atTop :=
    Real.tendsto_exp_atTop.comp (varSup_L_tendsto.const_mul_atTop hε)
  filter_upwards [hd,ht.eventually (eventually_ge_atTop ((max 2 m₀ : ℕ) : ℝ))] with N hN hL
  obtain ⟨j,hj,hlo,_,hhi,ha⟩ := hN
  have hm : max 2 m₀ ≤ 2^j := by exact_mod_cast hL.trans hlo
  refine ⟨j,hj,(max_le_iff.mp hm).1,(max_le_iff.mp hm).2,hhi,ha,?_⟩
  refine le_trans ?_ (Real.rpow_le_rpow (Real.exp_pos _).le hlo hγ.le)
  unfold varSupThreshold
  rw [← Real.exp_mul]
  exact le_of_eq (congrArg Real.exp (by ring))

theorem varSup_posterior_lower {α b d : ℝ} {N m ell : ℕ} {t a : ℝ}
    {L : ParameterizedLaw ell} (ha : 0 ≤ a) (hb : 0 < b)
    (hm : varSupThreshold d N ≤ (m:ℝ)^(2*(α-2)))
    (h : ∀ η ∈ doubledParameterBox a ell, b * (m:ℝ)^(2*(α-2)) ≤ posteriorFullHSSq L a N t η) :
    b * varSupThreshold d N ≤ posteriorFullInfExponent L a N t := by
  refine le_csInf (Set.image_nonempty.mpr ⟨0,zero_mem_doubledParameterBox ha⟩) ?_
  rintro _ ⟨η,hη,rfl⟩
  exact (mul_le_mul_of_nonneg_left hm hb.le).trans (h η hη)

end RieszChaos.ProofsB
