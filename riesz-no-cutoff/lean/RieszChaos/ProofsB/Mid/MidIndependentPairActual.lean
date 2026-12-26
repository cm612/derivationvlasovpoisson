module
public import RieszChaos.ProofsB.IndDbT01
public import RieszChaos.ProofsB.Mid.MidPrimitiveRegBound
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set Finset
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
/-- Measurability of the normalized ordered pair sum. -/
theorem mid_ordered_pair_measurable {N : ℕ} (g : Phase→Phase→(Pos→L[ℝ]ℝ)) (U : Phase→Phase→Pos)
    (hgm : Measurable (Function.uncurry g)) (hUm : Measurable (Function.uncurry U)) :
    Measurable (fun X : Config N=>((N:ℝ)^2)⁻¹*(∑ i : Fin N,∑ j : Fin N,if i≠j then g (X i) (X j) (U (X i) (X j)) else 0)) := by
  refine measurable_const.mul (Finset.measurable_sum _ (fun i _=>Finset.measurable_sum _ (fun j _=>?_)))
  split_ifs
  · have h1 : Measurable (fun X : Config N=>g (X i) (X j)) := by
      change Measurable (Function.uncurry g ∘ (fun X : Config N=>(X i,X j)))
      exact hgm.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    have h2 : Measurable (fun X : Config N=>U (X i) (X j)) := by
      change Measurable (Function.uncurry U ∘ (fun X : Config N=>(X i,X j)))
      exact hUm.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    exact (continuous_fst.clm_apply continuous_snd).measurable.comp (h1.prodMk h2)
  · exact measurable_const

/-- Exact pair cancellation before taking absolute values. -/
theorem mid_pair_split_pointwise {N : ℕ} (g : Phase→Phase→(Pos→L[ℝ]ℝ)) (K : Phase→Phase→Pos) (E : Phase→Pos)
    (X : Config N) :
    ((N:ℝ)^2)⁻¹*(∑ i : Fin N,∑ j : Fin N,if i≠j then g (X i) (X j) (K (X i) (X j)-2•E (X i)) else 0)=
    ((N:ℝ)^2)⁻¹*(∑ i : Fin N,∑ j : Fin N,if i≠j then g (X i) (X j) (K (X i) (X j)-E (X i)) else 0)-
    ((N:ℝ)^2)⁻¹*(∑ i : Fin N,∑ j : Fin N,if i≠j then g (X i) (X j) (E (X i)) else 0) := by
  rw [←mul_sub,←sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _=>?_
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun j _=>?_
  split_ifs
  · rw [two_nsmul,map_sub,map_add,map_sub]
    ring
  · simp

/-- Absolute first norm of a difference, without integrability assumptions. -/
theorem mid_lintegral_sub_bound {X : Type} [MeasurableSpace X] {μ : Measure X}
    (A B : X→ℝ) (hAm : Measurable A) (D W : ℝ≥0∞)
    (HA : (∫⁻ X,ENNReal.ofReal |A X| ∂μ)≤W+D)
    (HB : (∫⁻ X,ENNReal.ofReal |B X| ∂μ)≤D) :
    (∫⁻ X,ENNReal.ofReal |A X-B X| ∂μ)≤W+2*D := by
  calc
    _ ≤  ∫⁻ X,ENNReal.ofReal |A X|+ENNReal.ofReal |B X| ∂μ := lintegral_mono fun X=>by
      rw [←ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal ((abs_sub_le _ 0 _).trans_eq (by simp))
    _ = (∫⁻ X,ENNReal.ofReal |A X| ∂μ)+(∫⁻ X,ENNReal.ofReal |B X| ∂μ) := by
      have ha : Measurable (fun x : X=>ENNReal.ofReal |A x|) := (continuous_abs.measurable.comp hAm).ennreal_ofReal
      rw [lintegral_add_left ha]
    _  ≤  _ := (add_le_add HA HB).trans_eq (by rw [two_mul]; ac_rfl)

/-- The normalized ordered pair sum, keeping a compact interface for
the algebra and first-norm bounds. -/
noncomputable def midOrderedPair {N : ℕ} (g : Phase→Phase→(Pos→L[ℝ]ℝ)) (U : Phase→Phase→Pos) (X : Config N) : ℝ :=
  ((N:ℝ)^2)⁻¹*(∑ i : Fin N,∑ j : Fin N,if i≠j then g (X i) (X j) (U (X i) (X j)) else 0)

/-- The exact independent pair sum is a difference of two measurable
pair sums. -/
theorem mid_independent_pair_assemble {N : ℕ} {μ : Measure (Config N)}
    (g : Phase→Phase→(Pos→L[ℝ]ℝ)) (K : Phase→Phase→Pos) (E : Phase→Pos)
    (hgm : Measurable (Function.uncurry g)) (hKm : Measurable (Function.uncurry K)) (hEm : Measurable E)
    (D W : ℝ≥0∞)
    (HA : (∫⁻ X,ENNReal.ofReal |midOrderedPair (N:=N) g (fun i j=>K i j-E i) X| ∂μ)≤W+D)
    (HB : (∫⁻ X,ENNReal.ofReal |midOrderedPair (N:=N) g (fun i _=>E i) X| ∂μ)≤D) :
    (∫⁻ X,ENNReal.ofReal |midOrderedPair (N:=N) g (fun i j=>K i j-2•E i) X| ∂μ)≤W+2*D := by
  let U (i j : Phase) := K i j-E i
  have hUm : Measurable (Function.uncurry U) := hKm.sub (hEm.comp measurable_fst)
  have hAm : Measurable (midOrderedPair (N:=N) g U) := mid_ordered_pair_measurable (N:=N) g U hgm hUm
  have he (X : Config N) : midOrderedPair g (fun i j=>K i j-2•E i) X=midOrderedPair g (fun i j=>K i j-E i) X-midOrderedPair g (fun i _=>E i) X :=
    mid_pair_split_pointwise g K E X
  simp_rw [he]
  exact mid_lintegral_sub_bound _ _ hAm D W HA HB

/-- The exact marked pair contribution K_ij−2E_i of the independent
residual, bounded through the checked T0/T1 rows. The ordinary and
force-weighted M3 rows are the only quantitative inputs. -/
theorem mid_independent_pair_actual {α T h r d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    {χ : ℝ→ℝ} {s : ℝ} {N : ℕ}
    (hα : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hχ : SmoothCutoff χ) (hr : 0<r) (hh : 0<h) (hh1 : h ≤ 1) (hs : s∈Icc 0 T) (hN : 1  ≤  N)
    {C₁ C₂ CE : ℝ} (hCE : 0  ≤  CE)
    (hE : ∀ x : Pos,‖rieszField α f s x‖  ≤  CE)
    (hL1 : ∀ z : Phase,∫⁻ w,ENNReal.ofReal (shlGrad T h α χ r f Φ s z w) ∂(vlasovMeasure f s) ≤ ENNReal.ofReal (C₁*h^2*r^d))
    (hW : ∀ z : Phase,∀ ζ : Pos,∫⁻ w,ENNReal.ofReal (shlGrad T h α χ r f Φ s z w*‖rieszKernel α (position w-ζ)‖) ∂(vlasovMeasure f s) ≤ ENNReal.ofReal (C₂*r^d)) :
    let p := shlP T h α χ r f Φ s
    let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
    let E (i : Phase) := rieszField α f s (position i)
    let K (i j : Phase) := rieszKernel α (position i-position j)
    (∫⁻ X : Config N,ENNReal.ofReal |((N:ℝ)^2)⁻¹*(∑ i : Fin N,∑ j : Fin N,if i≠j then g (X i) (X j) (K (X i) (X j)-2•E (X i)) else 0)| ∂(productLaw f s N))
       ≤  ENNReal.ofReal (C₂*r^d)+2*ENNReal.ofReal CE*ENNReal.ofReal (C₁*h^2*r^d) := by
  intro p g E K
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  haveI : IsProbabilityMeasure (vlasovMeasure f s) := hb.isProbabilityMeasure_vlasovMeasure hframe hs'
  have hG := indd_shlP_differentiable hα hb hframe hχ hr hh hs
  have hge (i j : Phase) (v : Pos) : ind_g T h α χ r f Φ s i j v=g i j v := (indd_partial_apply hG i j v).symm
  let A (X : Config N) := ((N:ℝ)^2)⁻¹*(∑ i : Fin N,∑ j : Fin N,if i≠j then g (X i) (X j) (K (X i) (X j)-E (X i)) else 0)
  let B (X : Config N) := ((N:ℝ)^2)⁻¹*(∑ i : Fin N,∑ j : Fin N,if i≠j then g (X i) (X j) (E (X i)) else 0)
  have H0 := inddb_T0_bound hG hN CE C₁ hCE hE hL1
  have H1 := inddb_T1_bound hα hG hN CE C₁ C₂ hCE hE hL1 hW
  simp only [hge,inv_pow] at H0 H1
  have HA : ∫⁻ X,ENNReal.ofReal |A X| ∂(productLaw f s N) ≤ ENNReal.ofReal (C₂*r^d)+ENNReal.ofReal CE*ENNReal.ofReal (C₁*h^2*r^d) := H1
  have HB : ∫⁻ X,ENNReal.ofReal |B X| ∂(productLaw f s N) ≤ ENNReal.ofReal CE*ENNReal.ofReal (C₁*h^2*r^d) := H0
  have hgm : Measurable (Function.uncurry g) := by
    obtain ⟨C,hC,HC⟩ := mid_primitive_reg_bound hα hb hframe hχ hr
    exact (HC s hs h hh hh1).2.2.1
  have hEm : Measurable E := (ind_field_continuous hb hs').measurable.comp measurable_fst
  have hKm : Measurable (Function.uncurry K) := (indd_kernel_meas α).comp (measurable_fst.fst.sub measurable_snd.fst)
  have H := mid_independent_pair_assemble (μ:=productLaw f s N) g K E hgm hKm hEm _ _ HA HB
  exact H.trans_eq (by simp only [mul_assoc])

end RieszChaos.ProofsB
