module

/- Kernel-independent adaptation of W1’s weighted Picard estimates. -/
public import RieszChaos.ProofsB.VariantSub.JointPicardDefinitions
public import RieszChaos.ProofsB.VariantSub.TimedSelfField
public import RieszChaos.ProofsB.InfoData.PerturbJointFlowWindow
public import RieszChaos.ProofsB.InfoData.PerturbTimedCompositionJet

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory CoulombCutoff
open scoped ContDiff

namespace VariantJointPicard
variable {J ell : ℕ} {T R K A : ℝ} {s : Set (ParameterSpace ell)} (P : VariantJointPicard J ell T R K A s)

include P in
theorem clamp_abs_mem (t : ℝ) : |clampLE T t| ∈ Icc 0 T :=
  ⟨abs_nonneg _,abs_le.mpr ⟨le_max_left _ _,max_le (by linarith [P.T_nonneg]) (min_le_left _ _)⟩⟩

include P in
theorem clamp_mem (t : ℝ) : clampLE T t ∈ Icc (-T) T :=
  abs_le.mp (P.clamp_abs_mem t).2

theorem path_maps (n : ℕ) (t r : ℝ) : MapsTo (P.path n t r) (s×ˢ univ) (s×ˢ univ) :=
  fun q hq=>⟨hq.1,mem_univ _⟩

theorem initial_reg (k : ℕ) (hk : k ≤ J) : P.DensityReg 0 k := by
  let U := s×ˢ (univ : Set Phase)
  have hU : IsOpen U := P.s_open.prod isOpen_univ
  have he (t : ℝ) : EqOn (P.density 0 t) P.datum U := fun q hq=>P.initial q.1 hq.1 t q.2
  have hreg : ContDiffOn ℝ k P.datum U := P.datum_reg.of_le (by exact_mod_cast hk)
  refine ⟨fun t=>hreg.congr (he t),?_⟩
  intro j hj
  have H : ContinuousOn (iteratedFDeriv ℝ j P.datum) U :=
    (hreg.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hU.uniqueDiffOn).congr
      (iteratedFDerivWithin_of_isOpen j hU).symm
  have H' : ContinuousOn (fun q : ℝ×(ParameterSpace ell×Phase)=>iteratedFDeriv ℝ j P.datum q.2) (univ×ˢ U) :=
    H.comp continuous_snd.continuousOn (fun _ hq=>hq.2)
  refine H'.congr ?_
  intro q hq
  dsimp only
  rw [←iteratedFDerivWithin_of_isOpen j hU hq.2,iteratedFDerivWithin_congr (he q.1) hq.2,
    iteratedFDerivWithin_of_isOpen j hU hq.2]

theorem initial_bound (j : ℕ) (hj : j ≤ J) : P.DensityBound 0 j (fun _=>A) := by
  intro t q hq
  let U := s×ˢ (univ : Set Phase)
  have hU : IsOpen U := P.s_open.prod isOpen_univ
  have he : EqOn (P.density 0 t) P.datum U := fun q hq=>P.initial q.1 hq.1 t q.2
  have hq' : q ∈ U := ⟨hq,mem_univ _⟩
  rw [←iteratedFDerivWithin_of_isOpen j hU hq',iteratedFDerivWithin_congr he hq',
    iteratedFDerivWithin_of_isOpen j hU hq']
  exact P.datum_bound j hj q hq'

/-- One rank of C^k regularity, using only bounds on the exact same
weighted density jets. The quantitative path estimate is supplied
separately by the checked variational inequalities. -/
theorem rank_reg (n k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ J)
    (hreg : P.DensityReg n k)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ j ≤ k,P.DensityBound n j (fun _=>B)) :
    P.PathReg n k ∧ P.DensityReg (n+1) k := by
  obtain ⟨C,hC,H⟩ := variant_timed_selfField_jets k
  obtain ⟨hE,hEc,hEb⟩ := H P.cutoff_tail P.alpha_lower P.alpha_upper P.rho_nonneg s P.s_open (P.f n) (fun _=>B) hreg.1 hreg.2
    (fun _ _=>hB) (fun j hj t q hq=>hb j hj t q hq)
  have hflow (p : ParameterSpace ell) (hp : p ∈ s) :
      IsTimeDepFlow (CoulombCutoff.vlasovField (fun t x=>P.force n t (p,x))) (P.φ n p) :=
    P.flow n p hp
  have hpreg : P.PathReg n k :=
    w1_joint_flow_window ell k hk1 P.T_nonneg s P.s_open P.s_convex (P.force n) (P.φ n)
      hE hEc ⟨C*B,fun j hj t y hy=>hEb j hj t y hy.1⟩ hflow
  let U := s×ˢ (univ : Set Phase)
  have hU : IsOpen U := P.s_open.prod isOpen_univ
  have hdatum : ContDiffOn ℝ k P.datum U := P.datum_reg.of_le (by exact_mod_cast hk)
  have hdatc (j : ℕ) (hj : j ≤ k) : ContinuousOn (fun q : ℝ×(ParameterSpace ell×Phase)=>
      iteratedFDeriv ℝ j P.datum q.2) (univ×ˢ U) :=
    ((hdatum.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hU.uniqueDiffOn).congr
      (iteratedFDerivWithin_of_isOpen j hU).symm).comp continuous_snd.continuousOn (fun _ hq=>hq.2)
  have H' := w1_timed_comp_jet k U U hU hU (fun t=>P.path n 0 (clampLE T t))
    (fun (_ : ℝ)=>P.datum) (fun t=>P.path_maps n 0 _) hpreg.2.2.1
    (fun _=>hdatum) hpreg.2.2.2 hdatc
  have he (t : ℝ) : EqOn (P.density (n+1) t) (P.datum ∘ P.path n 0 (clampLE T t)) U :=
    fun q hq=>P.next n q.1 hq.1 t q.2
  refine ⟨hpreg,fun t=>(H'.1 t).congr (he t),?_⟩
  intro j hj
  refine (H'.2 j hj).congr ?_
  intro q hq
  dsimp only
  rw [←iteratedFDerivWithin_of_isOpen j hU hq.2,iteratedFDerivWithin_congr (he q.1) hq.2,
    iteratedFDerivWithin_of_isOpen j hU hq.2]

/-- Zero-order weighted bound, independent of Picard rank. -/
theorem zero_bound : ∃ B : ℝ,0 ≤ B ∧ ∀ n,P.DensityBound n 0 (fun _=>B) := by
  obtain ⟨B,hB,hbr⟩ := w1_uniform_inverse_bracket P.T_nonneg P.R_nonneg
  refine ⟨B^10*A,mul_nonneg (pow_nonneg (by linarith) _) P.A_nonneg,?_⟩
  intro n
  cases n with
  | zero =>
    intro t q hq
    exact (P.initial_bound 0 (by norm_num) t q hq).trans (le_mul_of_one_le_left P.A_nonneg (one_le_pow₀ hB))
  | succ n =>
    intro t q hq
    rw [norm_iteratedFDeriv_zero,density,P.next n q.1 hq t q.2]
    let y := P.path n 0 (clampLE T t) q
    have hbr' : japaneseBracket q.2 ≤ B*japaneseBracket y.2 :=
      hbr (variantRieszField P.alpha P.rho P.cutoff (P.f n q.1)) (P.φ n q.1)
        (fun r _ x=>P.amplitude n q.1 hq r x) (P.flow n q.1 hq)
        (clampLE T t) (P.clamp_mem t) q.2
    have hweight : japaneseBracket q.2^10 ≤ B^10*japaneseBracket y.2^10 := by
      rw [←mul_pow]; exact pow_le_pow_left₀ (japaneseBracket_pos _).le hbr' _
    have hinit := P.datum_bound 0 (by norm_num) y ⟨hq,mem_univ _⟩
    rw [norm_iteratedFDeriv_zero] at hinit
    change japaneseBracket q.2^10*‖P.datum y‖ ≤ _
    calc
      _ ≤ (B^10*japaneseBracket y.2^10)*‖P.datum y‖ := mul_le_mul_of_nonneg_right hweight (norm_nonneg _)
      _=B^10*(japaneseBracket y.2^10*‖P.datum y‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinit (by positivity)

end VariantJointPicard
end RieszChaos.ProofsB
