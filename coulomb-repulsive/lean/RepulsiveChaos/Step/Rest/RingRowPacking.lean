module
public import RepulsiveChaos.Step.Rest.RingSecant
public import RepulsiveChaos.Step.Rest.ColumnPacking

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- The ring's absolute kernel is bounded by a radius factor times the
already checked inverse-cube packing kernel. This is the same annular
packing argument with the geometric sum bounded before summation. -/
theorem ringKernel_by_inverseCube (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (ε σ R d : ℝ)
    (hε : 0<ε) (hσ : σ<1) (hR : 0<R) (hd : 0<d) (hdR : d≤4*R) (x : Pos) :
    ‖ringKernel χ ε σ R d x‖≤128*R/(max d ‖x‖)^3 := by
  by_cases hinner : ‖x‖≤d/4
  · unfold ringKernel radialForce
    rw [hχ.inner _ ((div_le_one hR).mpr (by linarith)),
      hχ.inner _ ((div_le_one (by positivity : 0<d/4)).mpr hinner),sub_self,norm_zero]
    positivity
  by_cases hfar : 2*R≤‖x‖
  · unfold ringKernel radialForce
    rw [hχ.outer _ ((le_div_iff₀ hR).mpr (by linarith)),
      hχ.outer _ ((le_div_iff₀ (by positivity : 0<d/4)).mpr (by linarith)),sub_self,norm_zero]
    positivity
  have hx : 0<‖x‖ := by linarith
  have hxd : max d ‖x‖≤4*‖x‖ := max_le (by linarith) (by linarith)
  have hnorm : ‖ringKernel χ ε σ R d x‖≤‖coreForce ε σ x‖ := by
    unfold ringKernel radialForce
    rw [← sub_smul,norm_smul,Real.norm_eq_abs]
    have h1 := hχ.range (‖x‖/R)
    have h2 := hχ.range (‖x‖/(d/4))
    exact (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (norm_nonneg _)).trans_eq (one_mul _)
  refine (hnorm.trans (core_norm_inv_sq ε σ hε hσ x hx)).trans ?_
  rw [Real.rpow_neg hx.le,Real.rpow_ofNat,← one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hpow := pow_le_pow_left₀ (show 0≤max d ‖x‖ by positivity) hxd 3
  have hxx : ‖x‖≤2*R := le_of_not_ge hfar
  nlinarith [mul_le_mul_of_nonneg_right hxx (show 0≤64*‖x‖^2 by positivity)]

/-- SC3, exact ring row bound on the retained reference array. -/
theorem ring_row_packing (δ σ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hgeom : 0 < Cgeom) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ = δ → s.σ = σ → s.tuning = tuning →
    ∀ S : Finset (Fin N), GeometricStepOutput s S Cgeom Kgeom →
      ∀ back : Bool, ∀ t ∈ Icc s.a s.b, ∀ i ∈ S,
        (∑ j ∈ S.filter (fun j => j ≠ i),
          charge N*‖radialForce χ (coreForce (coreRadius δ N) σ) (radiusR δ N)
            ((refStep s back t i).1-(refStep s back t j).1) -
            radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4)
              ((refStep s back t i).1-(refStep s back t j).1)‖) ≤
        C*logScale N^K*radiusR δ N := by
  obtain ⟨Cp,hCp,K,N₀,hpack⟩ := column_packing_both δ T pad Cdata cdata Cgeom Kgeom hδ hδ' hgeom tuning ht
  refine ⟨128*Cp,by positivity,K,N₀,?_⟩
  intro N hN s hs hδs hσs htune S hS back t htime i hi
  have hN2 := hs.1
  have hN1 : 1≤N := by omega
  have hD : 0<spacingD N := spacingD_pos (by omega)
  have hR : 0<radiusR δ N := by unfold radiusR;positivity
  have hd : 0<stepSide s.tuning N := mul_pos hs.2.2.2.2.2.1.1 hD
  have hdD : stepSide s.tuning N≤spacingD N := mul_le_of_le_one_left hD.le hs.2.2.2.2.2.1.2.1
  have hDR : spacingD N≤radiusR δ N := by
    unfold spacingD radiusR
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith)
  have hdR : stepSide s.tuning N≤4*radiusR δ N := by linarith
  have hσ1 : σ<1 := by linarith
  have hp := hpack N hN s hs hδs htune S hS.2.2.1 back (refStep s back) (by simp) i t htime
  calc
    _ ≤ ∑ j∈S.filter (fun j=>j≠i),charge N*(128*radiusR δ N/(max (stepSide s.tuning N) (pairDist (refStep s back t) i j))^3) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (ringKernel_by_inverseCube χ hχ (coreRadius δ N) σ (radiusR δ N) (stepSide s.tuning N)
        (coreRadius_pos hN1 δ) hσ1 hR hd hdR _) (by unfold charge;positivity)
    _ = (128*radiusR δ N)*∑ j∈S.filter (fun j=>j≠i),charge N/(max (stepSide s.tuning N) (pairDist (refStep s back t) j i))^3 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      unfold pairDist
      rw [norm_sub_rev ((refStep s back t i).1)]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by ring)

end RepulsiveChaos.StepRest
