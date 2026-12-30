module

public import RieszChaos.ProofsB.InfoGram.ShortFisherComparison
public import RieszChaos.ProofsB.InfoGram.ShortS4Assembly

/-! # A common bounded pure error on all supported phase lattices -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Matrix
open scoped ENNReal RealInnerProductSpace

set_option maxHeartbeats 800000 in
/-- The analytic comparison bound depends only on the stated common
profile and lattice caps. In particular, the original-N population
error can be supplied by the checked sparse-mesh bound. -/
theorem dense_uniform_pure_fisher_comparison (T F B E D W P₀ : ℝ)
    (hT : 0 < T) (hF : 0 ≤ F) (hB : 0 ≤ B) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hW : 0 ≤ W) (hP₀ : 0 ≤ P₀) :
    ∃ err : ℝ,0 ≤ err ∧ ∀ {f : ℝ→Phase→ℝ} (hf : SoftProfileCoulomb T f)
      (U : LinearisedPropagatorData 2 (T-1) f) (H : SoftVlasovFrameFields T f U.Φ)
      (hρ : ∀ s∈softTimeInterval T,∀ x,|spatialDensity f s x| ≤ F)
      (hψ : ∀ s∈softTimeInterval T,∀ z,‖velocityScore f s z‖ ≤ B)
      (hfield : ∀ s∈softTimeInterval T,∀ x,‖rieszField 2 f s x‖ ≤ E)
      (t : ℝ) (ht : t∈softTimeInterval T) (R : ℝ) (m N k : ℕ) (hm : 0 < m) (hk : k ≤ N),
      letI : IsFiniteMeasure (vlasovMeasure f 0) := U.finiteMeasure
      (∀ a∈tbCentres R m, 0 < tbDen (vlasovMeasure f 0) m a ∧ tbDen (vlasovMeasure f 0) m a ≤ D) →
      (∀ a∈tbCentres R m, ‖infoGram_bumpLp (vlasovMeasure f 0) m a‖ ≤ W) →
      ((Fintype.card {z // z∈tbCentres R m}:ℝ)*(1-posteriorP N k) ≤ P₀) →
      ∀ (P : ParameterizedLaw (Fintype.card {z // z∈tbCentres R m})) (a : ℝ)
        (η : ParameterSpace (Fintype.card {z // z∈tbCentres R m})),
        fisherInitial P a η=infoGram_bumpMatrix (vlasovMeasure f 0) R m 1 →
        fisherTime P a N t η=(fun i j=>inner ℝ
          (U.Ufam t 0 (infoGram_bumpLp (vlasovMeasure f 0) m (tbCen R m i)))
          (U.Ufam t 0 (infoGram_bumpLp (vlasovMeasure f 0) m (tbCen R m j)))) →
        matrixHSSq (posteriorMatrixDifference P a N k t η -
          Matrix.of (fun i j=>-tbEntry U m t (tbCen R m i) (tbCen R m j))) ≤ err := by
  obtain ⟨C,hC,hR⟩ := infoGram_short_actual_schatten_remainder T F B E hT hF hB hE
  let K := B*(F*(4*Real.pi)+1+E)
  let M := Real.exp (K*T)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hM : 0 ≤ M := Real.exp_nonneg _
  refine ⟨2*(D^2*(C*T^2)^2+(P₀*(M*W)^2)^2),by positivity,?_⟩
  intro f hf U H hρ hψ hfield t ht R m N k hm hk
  letI : IsFiniteMeasure (vlasovMeasure f 0) := U.finiteMeasure
  intro hDen hW' hp P a η h₀ h₁
  have he : profileTimeInterval (T-1)=softTimeInterval T := by
    simp only [profileTimeInterval,softTimeInterval,sub_add_cancel]
  have hGen (s : ℝ) (hs : s∈softTimeInterval T) :=
    infoGram_short_uniform_generator_with_rows hf H hT hs hF hB hE
      (hρ s hs) (hψ s hs) (hfield s hs) _ (U.propagator.represents s (he.symm ▸ hs))
  have hNorm : ‖U.Ufam t 0‖ ≤ M := by
    have H' := infoGram_short_propagator_norm hK (show 0 ≤ T-1+1 by linarith) U
      (fun s hs=>(hGen s (he ▸ hs)).1) t (he.symm ▸ ht)
    rwa [sub_add_cancel] at H'
  have hJ := infoGram_short_J_grid_entry hf hT U H ht hK
    (fun s hs=>(hGen s hs).2.1) (fun s hs=>(hGen s hs).2.2) m
  obtain ⟨hS,hSb⟩ := hR hf U H hρ hψ hfield t ht
  have h := infoGram_short_fisher_comparison U ht R hm hD hM hW
    (fun a ha=>(hDen a ha).1) (fun a ha=>(hDen a ha).2)
    hW' hNorm hJ hS N k hk P a η h₀ h₁
  have hHS : hsNormSq (schattenAdjointRemainder U t) hS ≤ (C*T^2)^2 := by
    have H' := hSb.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ht.1 ht.2 2) hC)
    simpa only [hsNorm,Real.sq_sqrt (hsNormSq_nonneg _ _)] using
      pow_le_pow_left₀ (show 0 ≤ hsNorm (schattenAdjointRemainder U t) hS from Real.sqrt_nonneg _) H' 2
  have hp₁ : posteriorP N k ≤ 1 := by
    unfold posteriorP
    by_cases hN : N=0
    · simp [hN]
    · exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hN)).mpr (by exact_mod_cast hk)
  refine h.trans ?_
  gcongr

end RieszChaos.ProofsB
