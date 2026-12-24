module
public import RepulsiveChaos.Step.Rest.Rows
public import RepulsiveChaos.Step.Rest.LabelDuhamel

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Elementary finite-interval Cauchy-Schwarz, with both integrability
premises stated explicitly. -/
theorem integral_square_le_length (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : IntegrableOn f (Icc a b)) (h2 : IntegrableOn (fun t => (f t)^2) (Icc a b)) :
    (∫ t in Icc a b,f t)^2 ≤ (b-a)*(∫ t in Icc a b,(f t)^2) := by
  rcases hab.eq_or_lt with rfl|h
  · simp [Icc_self]
  let I := Icc a b
  let m := b-a
  let A := ∫ t in I,f t
  have hm : 0 < m := sub_pos.mpr h
  have hmI : volume.real I = m := by
    unfold I m
    rw [Measure.real_def,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr h.le)]
  have hconst : IntegrableOn (fun _ : ℝ => A^2) I := integrableOn_const (by simp [I])
  have hlin := hf.const_mul (-2*m*A)
  have hquad := h2.const_mul (m^2)
  have hpos : 0 ≤ ∫ t in I,(m*f t-A)^2 := integral_nonneg fun _ => sq_nonneg _
  have heq : (∫ t in I,(m*f t-A)^2) = m^2*(∫ t in I,(f t)^2)-m*A^2 := by
    have hp (t : ℝ) : (m*f t-A)^2 = m^2*(f t)^2+(-2*m*A)*f t+A^2 := by ring
    simp_rw [hp]
    have hsum1 := integral_add (hquad.add hlin) hconst
    have hsum2 := integral_add hquad hlin
    simp only [Pi.add_apply] at hsum1 hsum2
    rw [hsum1,hsum2,integral_const_mul,integral_const_mul,setIntegral_const,hmI,smul_eq_mul]
    change _ = _
    ring
  rw [heq] at hpos
  change A^2 ≤ m*(∫ t in I,(f t)^2)
  by_contra! hbad
  have hh := mul_pos hm (sub_pos.mpr hbad)
  nlinarith

/-- CP6, corrected to require integrability of the squares. Actual
continuous rows on compact steps supply this premise. -/
theorem exterior_rows_L2 {N : ℕ} (δ σ : ℝ) (χ : ℝ → ℝ) (s : PhysicalStep N) (Y : ℝ → Config N)
    (Cgeom : ℝ) (Kgeom : ℕ) (hC : 0 ≤ Cgeom)
    (hab : s.b-s.a ≤ spacingD N)
    (hint : ∀ i, IntegrableOn (fun t => ‖exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (Y t) Finset.univ i‖) (Icc s.a s.b) volume)
    (hsq : ∀ i, IntegrableOn (fun t => ‖exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (Y t) Finset.univ i‖^2) (Icc s.a s.b) volume)
    (h1 : (∫ t in Icc s.a s.b, ∑ i, ‖exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (Y t) Finset.univ i‖^2) ≤
      Cgeom*logScale N^Kgeom*N*(spacingD N)^3) :
    (∑ i, (∫ t in Icc s.a s.b, ‖exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (Y t) Finset.univ i‖)^2) ≤
      Cgeom*logScale N^Kgeom*N*(spacingD N)^4 := by
  have hL : 0 ≤ logScale N := by
    unfold logScale
    by_cases hz : N=0
    · simp [hz]
    · apply Real.log_nonneg
      have hn : (1:ℝ) ≤ N := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hz)
      linarith
  have hD : 0 ≤ spacingD N := by unfold spacingD; positivity
  by_cases h : s.a ≤ s.b
  · let f (i : Fin N) (t : ℝ) := ‖exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (Y t) Finset.univ i‖
    change (∑ i,(∫ t in Icc s.a s.b,f i t)^2) ≤ _
    change (∫ t in Icc s.a s.b,∑ i,(f i t)^2) ≤ _ at h1
    calc
      _ ≤ ∑ i,(s.b-s.a)*(∫ t in Icc s.a s.b,(f i t)^2) :=
        Finset.sum_le_sum fun i _ => integral_square_le_length s.a s.b h (f i) (hint i) (hsq i)
      _ = (s.b-s.a)*(∫ t in Icc s.a s.b,∑ i,(f i t)^2) := by
        rw [← Finset.mul_sum,integral_finsetSum _ (fun i _ => hsq i)]
      _ ≤ spacingD N*(∫ t in Icc s.a s.b,∑ i,(f i t)^2) :=
        mul_le_mul_of_nonneg_right hab (integral_nonneg fun _ => Finset.sum_nonneg fun i _ => sq_nonneg _)
      _ ≤ spacingD N*(Cgeom*logScale N^Kgeom*N*(spacingD N)^3) := mul_le_mul_of_nonneg_left h1 hD
      _ = _ := by ring
  · have hI : Icc s.a s.b = ∅ := Icc_eq_empty h
    simp only [hI,setIntegral_empty,zero_pow (by norm_num : (2:ℕ)≠0),Finset.sum_const_zero]
    positivity

/-- Actual exterior rows and their squares are integrable for either
continuous array; this discharges CP6's repaired hypothesis. -/
theorem step_exterior_row_continuousOn {N : ℕ} (T pad C c : ℝ) (s : PhysicalStep N) (hs : s.Valid T pad C c)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Y : ℝ → Config N)
    (hY : ContinuousOn Y (Icc s.a s.b)) (i : Fin N) :
    ContinuousOn (fun t => exteriorStepRow χ s.δ s.σ (stepSide s.tuning N) s.f t (Y t) Finset.univ i) (Icc s.a s.b) := by
  have hp : (0:ℝ)<N := by have := hs.1; exact_mod_cast (show 0<N by omega)
  have hε : 0 < coreRadius s.δ N := by unfold coreRadius; positivity
  have hcore := (coreForce_bound_proof hε hs.2.2.2.1 (by linarith [hs.2.2.2.2.1,hs.2.2.1])).1
  have hrad : Continuous (radialForce χ (coreForce (coreRadius s.δ N) s.σ) (stepSide s.tuning N/4)) :=
    (hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hcore
  unfold exteriorStepRow
  apply continuousOn_finsetSum
  intro j hj
  have hpos (k : Fin N) : ContinuousOn (fun t => (Y t k).1) (Icc s.a s.b) :=
    continuous_fst.comp_continuousOn ((continuousOn_pi.mp hY) k)
  have hpair := hrad.comp_continuousOn ((hpos i).sub (hpos j))
  have hp' : ContinuousOn (fun t => charge N • radialForce χ (coreForce (coreRadius s.δ N) s.σ) (stepSide s.tuning N/4) ((Y t i).1-(Y t j).1)) (Icc s.a s.b) := by
    exact hpair.const_smul (charge N)
  exact (step_forceRow_continuousOn T pad C c s hs Y hY i j).sub hp' 

end RepulsiveChaos.StepRest
