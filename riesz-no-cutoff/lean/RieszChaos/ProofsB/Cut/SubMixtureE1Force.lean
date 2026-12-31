module

public import RieszChaos.ProofsB.Mid.MidIndependentFiveIdentity
public import RieszChaos.ProofsB.Cut.NineSplit
public import RieszChaos.ProofsB.Cut.NineOuter
public import RieszChaos.ProofsB.Cut.OuterMixForceSum

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory RieszChaos.N2
open scoped ENNReal

theorem cut_sub_mix_force_triple_add {N : ℕ}
    (G : Phase → Phase → Pos →L[ℝ] ℝ) (U V : Phase → Phase → Pos) (X : Config N) :
    midForceTriple G (fun z w => U z w+V z w) X = midForceTriple G U X+midForceTriple G V X := by
  unfold midForceTriple midTripleSum
  rw [← mul_add,← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

set_option maxHeartbeats 745000 in
theorem cut_sub_mix_force_bound (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (hα₂ : D.α ≤ 2)
    {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1/2) (hda : d ≤ 2-D.α) :
    ∃ C ≥ 0, ∀ N ≥ 1, ∀ s ∈ Icc 0 D.T, ∀ c B ν : ℝ,
      0 < c → c ≤ B → B ≤ 1 → 0 < ν →
      ∀ {K : ℝ}, cut_nine_slice (D.F N) s K →
      ∀ p : Phase → Phase → ℝ, ∀ P G A W : ℝ, 0 ≤ P → 0 ≤ G → 0 ≤ A → 0 ≤ W →
      cut_nine_primitive (vlasovMeasure (D.F N) s) p P G →
      (∀ i, ∫⁻ j,ENNReal.ofReal ‖midPrimitiveG p i j‖ ∂vlasovMeasure (D.F N) s ≤ ENNReal.ofReal A) →
      (∀ i x, ∫⁻ j,ENNReal.ofReal (‖midPrimitiveG p i j‖*‖rieszKernel D.α (position j-x)‖)
        ∂vlasovMeasure (D.F N) s ≤ ENNReal.ofReal W) →
      let R := centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ s s
      let Y (X : Config N) := cut_outer_force_sum D.α (midPrimitiveG p) (rieszField D.α D.g s) X -
        midForceTriple (midPrimitiveG p) R X
      Integrable Y (productLaw (D.F N) s N) ∧ configL1Norm (D.F N) s Y ≤ C *
        (W+A+(K+1)*P+G*B^(-(1:ℝ)/2+d)/Real.sqrt (N:ℝ)+
          (N:ℝ)*A*(c^(1+d)+(shellJ B (c/2):ℝ)*ν^3*B^(1+d))) := by
  obtain ⟨CF,EF,hCF,hEF,HF⟩ := cut_swc_mix_field_shift D hm
  obtain ⟨M,C₂,hM,hC₂,HO⟩ := cut_nine_outer D hd hd' hda
  obtain ⟨C₄,C₅,hC₄,hC₅,HS⟩ := cut_nine_small_real D hα₂ hd hda
  obtain ⟨A₀,hA₀,HA₀⟩ := cut_mix_density_bracket D hm 8
  let C := 1+2*CF+EF+Real.sqrt 240*(3*M+C₂)+2*C₄+2*C₅
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro N hN s hs c B ν hc hcB hB₁ hν K hK p P G A W hP hG hA hW hp hrow hweighted R Y
  let μ := vlasovMeasure (D.F N) s
  let _ : IsProbabilityMeasure μ := hK.prob
  let g := midPrimitiveG p
  let E := rieszField D.α (D.F N) s
  let E' := rieszField D.α D.g s
  let U₀ (i k : Phase) := regularisedKernel D.α D.χ B (position i-position k)
  let U₁ (i k : Phase) := D.χ (‖i.1-k.1‖/c) • rieszKernel D.α (i.1-k.1)
  let U₂ (i k : Phase) := D.χ (‖i.2-k.2‖/ν) • midAnnulusSpace D.α D.χ c B (i.1-k.1)
  let ctr (U : Phase → Phase → Pos) (i k : Phase) := U i k - ∫ y,U i y ∂μ
  have hs' := profileTimeInterval_subset hs
  have hN₀ : 0 < N := by omega
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hB := hc.trans_le hcB
  have hfm := D.meas N hN s hs'
  have hpos (z) := (HA₀ N s hs' z).1
  have hi (x : Pos) := cut_slice_riesz_row D.hα hfm hpos hA₀ (fun z => (HA₀ N s hs' z).2) x
  have hEeq (x : Pos) : E x = ∫ y,rieszKernel D.α (x-position y) ∂μ :=
    (cut_slice_kernel_fubini hfm hpos (fun y => rieszKernel D.α (x-y)) (hi x)).symm
  have hEm : Measurable E := by
    rw [funext hEeq]
    exact inddb_conv_meas (indd_kernel_meas D.α)
  have hE'm : Measurable E' := cut_swc_mix_field_meas D hs'
  have hF (x : Pos) : ‖E x‖ ≤ CF ∧ ‖E x-E' x‖ ≤ EF*(N:ℝ)^(-2:ℝ) := by
    rw [hEeq]
    exact HF N hN s hs x
  have hp₂ := cut_nine_pair (f := D.F N) (s := s) hN D.α g (fun i => E (position i)) hCF hp.grad
    (hEm.comp measurable_fst) (fun i => (hF (position i)).1) hrow hweighted hW hA
  have hδ := cut_defect_pair_field (f := D.F N) (s := s) hN g
    (fun i _ => E (position i)-E' (position i)) hA hEF hp.grad
    ((hEm.sub hE'm).comp (measurable_fst.comp measurable_fst : Measurable (fun q : Phase × Phase => position q.1)))
    hrow (fun i _ => (hF (position i)).2)
  have h₀ := HO N hN s hs B hB hB₁ K hK p P G hP hG hp
  obtain ⟨h₁,h₂,H₁,H₂⟩ := HS s hs c B ν hc hcB hB₁ hν N hN₀ g hp.grad A hA hrow
  have hJ₁ : Integrable (midForceTriple (N := N) g (ctr U₁)) (productLaw (D.F N) s N) ∧
      configL1Norm (D.F N) s (midForceTriple (N := N) g (ctr U₁)) ≤ 2*(N:ℝ)*A*(C₄*c^(1+d)) := ⟨h₁,H₁⟩
  have hJ₂ : Integrable (midForceTriple (N := N) g (ctr U₂)) (productLaw (D.F N) s N) ∧
      configL1Norm (D.F N) s (midForceTriple (N := N) g (ctr U₂)) ≤
        2*(N:ℝ)*A*(C₅*(shellJ B (c/2):ℝ)*ν^3*B^(1+d)) := ⟨h₂,H₂⟩
  have hr R₀ := cut_nine_split D hN hα₂ hc hcB hB₁ hν hs hpos R₀
  have hQ :
      (fun i k => rieszKernel D.α (position i-position k)-E (position i)-R i k) =
        (fun i k => ctr U₀ i k+ctr U₁ i k+ctr U₂ i k) := funext fun i => funext fun k => hr i k
  have hY (X : Config N) : Y X =
      midOrderedPair g (fun i j => rieszKernel D.α (position i-position j)-2•E (position i)) X +
        ((midForceTriple g (ctr U₀) X+midForceTriple g (ctr U₁) X)+midForceTriple g (ctr U₂) X) +
        cut_outer_defect_sum g E E' X := by
    unfold Y
    have H := cut_outer_mix_balance D.α g E E' R X
    dsimp only at H
    rw [hQ,cut_sub_mix_force_triple_add,cut_sub_mix_force_triple_add] at H
    exact H
  have H := cut_outer_add_bound (cut_outer_add_bound hp₂
    (cut_outer_add_bound (cut_outer_add_bound h₀ hJ₁) hJ₂)) hδ
  rw [show Y = _ from funext hY]
  refine ⟨H.1,H.2.trans ?_⟩
  have hK₀ := hK.nonneg
  have hU : 0 ≤ G*B^(-(1:ℝ)/2+d)/Real.sqrt (N:ℝ) := by positivity
  have hV : 0 ≤ (N:ℝ)*A*c^(1+d) := by positivity
  have hS : 0 ≤ (N:ℝ)*A*((shellJ B (c/2):ℝ)*ν^3*B^(1+d)) := by positivity
  have hE₀ : EF*A/(N:ℝ) ≤ EF*A := div_le_self (by positivity) hNr
  have cW : 1 ≤ C := by dsimp [C]; linarith [mul_nonneg (Real.sqrt_nonneg 240) (by positivity : 0 ≤ 3*M+C₂)]
  have cA : 2*CF+EF ≤ C := by dsimp [C]; linarith only [mul_nonneg (Real.sqrt_nonneg 240) (add_nonneg (by positivity : 0 ≤ 3*M) hC₂),hC₄,hC₅]
  have cP : Real.sqrt 240*(3*M) ≤ C := by dsimp [C]; nlinarith [mul_nonneg (Real.sqrt_nonneg 240) hC₂]
  have cG : Real.sqrt 240*C₂ ≤ C := by dsimp [C]; nlinarith [mul_nonneg (Real.sqrt_nonneg 240) (by positivity : 0 ≤ 3*M)]
  have c₄ : 2*C₄ ≤ C := by dsimp [C]; nlinarith [mul_nonneg (Real.sqrt_nonneg 240) (add_nonneg (by positivity : 0 ≤ 3*M) hC₂)]
  have c₅ : 2*C₅ ≤ C := by dsimp [C]; nlinarith [mul_nonneg (Real.sqrt_nonneg 240) (add_nonneg (by positivity : 0 ≤ 3*M) hC₂)]
  have H₁' := mul_le_mul_of_nonneg_right cW hW
  have H₂' := mul_le_mul_of_nonneg_right cA hA
  have H₃' := mul_le_mul_of_nonneg_right cP (show 0 ≤ (K+1)*P by positivity)
  have H₄' := mul_le_mul_of_nonneg_right cG hU
  have H₅' := mul_le_mul_of_nonneg_right c₄ hV
  have H₆' := mul_le_mul_of_nonneg_right c₅ hS
  let L := (K+1)*P
  let R₀ := G*B^(-(1:ℝ)/2+d)/Real.sqrt (N:ℝ)
  let R₁ := (N:ℝ)*A*c^(1+d)
  let R₂ := (N:ℝ)*A*((shellJ B (c/2):ℝ)*ν^3*B^(1+d))
  let L₀ := 1*W+2*CF*A+(Real.sqrt 240*(3*M))*L+(Real.sqrt 240*C₂)*R₀+(2*C₄)*R₁+(2*C₅)*R₂
  calc
    _ = L₀+EF*A/(N:ℝ) := by dsimp [L₀,L,R₀,R₁,R₂]; ring
    _ ≤ L₀+EF*A := add_le_add le_rfl hE₀
    _ = 1*W+(2*CF+EF)*A+(Real.sqrt 240*(3*M))*L+(Real.sqrt 240*C₂)*R₀+
        (2*C₄)*R₁+(2*C₅)*R₂ := by dsimp [L₀]; ring
    _ ≤ C*W+C*A+C*L+C*R₀+C*R₁+C*R₂ :=
      add_le_add (add_le_add (add_le_add (add_le_add (add_le_add H₁' H₂') H₃') H₄') H₅') H₆'
    _ = _ := by dsimp [L,R₀,R₁,R₂]; ring

end RieszChaos.ProofsB
