module

public import RieszChaos.Proofs.BackwardErrorFub
public import RieszChaos.Proofs.BeIdentityE
public import RieszChaos.Proofs.BeApply
public import RieszChaos.Setting.ParticleFlow
public import RieszChaos.Setting.Measures

/-!
# Backward error: collision-freeness, the uniform L1 bound and `lemma_backward_error_proof`
(prefix `bf_`)

`bf_fub` identifies the static error of the time-integrated kernel with the time integral of
the static error. The remaining lemmas bound the `L¹` norm of the backward remainder by the
static bound of `be_static`, using `bi_identity` on collision-free configurations and Tonelli.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace ENNReal
open RieszChaos

namespace RieszChaos.Proofs

/-- **Time integral of the static error (`bf_fub`).** -/
theorem bf_fub {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {s t C : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T)
    (hst : s ≤ t) [IsProbabilityMeasure (vlasovMeasure f s)] {q : ℝ → Phase → Phase → ℝ}
    (hdiff : ∀ r, ContDiff ℝ 1 (fun p : Phase × Phase => q r p.1 p.2))
    (hjc : Continuous fun p : ℝ × (Phase × Phase) => q p.1 p.2.1 p.2.2)
    (hbc : Continuous fun p : ℝ × (Phase × Phase) => beG (q p.1) p.2.1 p.2.2)
    (hqb : ∀ r ∈ Icc (0 : ℝ) T, ∀ z z' : Phase, |q r z z'| ≤ C)
    (hgb : ∀ r ∈ Icc (0 : ℝ) T, ∀ z z' : Phase, ‖beG (q r) z z'‖ ≤ C)
    (N : ℕ) (Z : Config N) :
    beErr α f s (fun z z' => ∫ r in s..t, q r z z' ∂volume) N Z =
      ∫ r in s..t, beErr α f s (q r) N Z := by
  simp only [intervalIntegral.integral_of_le hst]
  have hIcc : Ioc s t ⊆ Icc (0 : ℝ) T := Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1 ht.2)
  have hIcc' : Icc s t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc hs.1 ht.2
  have hqc : ∀ z z' : Phase, Continuous fun r => q r z z' := fun z z' =>
    hjc.comp (f := fun r : ℝ => (r, (z, z'))) (continuous_id.prodMk continuous_const)
  have hbc' : ∀ z z' : Phase, Continuous fun r => beG (q r) z z' := fun z z' =>
    hbc.comp (f := fun r : ℝ => (r, (z, z'))) (continuous_id.prodMk continuous_const)
  have hBG : ∀ z z' : Phase, beG (fun a b => ∫ r in Ioc s t, q r a b) z z' =
      ∫ r in Ioc s t, beG (q r) z z' := fun z z' =>
    bf_beG_integral hst hdiff hqc hbc' (fun r hr a b => hgb r (hIcc hr) a b) z z'
  have hL2 : Integrable (fun p : Phase × Phase => linearisedKernel α f s p.1 p.2)
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) :=
    bi_lin_prod_integrable hbase hα (bf_mem_I hs)
  have hLm : Measurable (fun p : Phase × Phase => linearisedKernel α f s p.1 p.2) :=
    pr_linK_measurable hbase (bf_mem_I hs)
  have hZ1 := bf_pair_swap hα hbase (bf_mem_I hs) hjc (fun r hr a b => hqb r (hIcc hr) a b)
  have hZ1c := bf_cont_pair (T := T) (S := Icc (0 : ℝ) T) hL2 hLm hjc hqb
  have hZ1i : IntegrableOn (fun r : ℝ => ∫ p : Phase × Phase, q r p.1 p.2 *
      linearisedKernel α f s p.1 p.2 ∂((vlasovMeasure f s).prod (vlasovMeasure f s))) (Ioc s t) :=
    ((hZ1c.mono hIcc').integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hSW : ∀ j k : Fin N, ∫ w, (∫ r in Ioc s t, q r (Z j) w) *
      linearisedKernel α f s w (Z k) ∂(vlasovMeasure f s) =
      ∫ r in Ioc s t, ∫ w, q r (Z j) w * linearisedKernel α f s w (Z k) ∂(vlasovMeasure f s) :=
    fun j k => bf_slice_swap hα hbase (bf_mem_I hs) hjc (fun r hr a b => hqb r (hIcc hr) a b)
      (Z j) (Z k)
  have hWi : ∀ j k : Fin N, IntegrableOn (fun r : ℝ => ∫ w : Phase,
      q r (Z j) w * linearisedKernel α f s w (Z k) ∂(vlasovMeasure f s)) (Ioc s t) :=
    fun j k => (((bf_cont_slice hα hbase (bf_mem_I hs) hjc hqb (Z j) (Z k)).mono
      hIcc').integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hA := bf_A_integral s t (G := fun r a b => beG (q r) a b) hbc' Z
    (fun i j => rieszKernel α ((Z i).1 - (Z j).1) - (2 : ℝ) • rieszField α f s (Z i).1)
    (fun i j k => rieszKernel α ((Z i).1 - (Z k).1) - rieszField α f s (Z i).1)
  have hW := bf_W_integral s t (fun j k r => ∫ w : Phase,
      q r (Z j) w * linearisedKernel α f s w (Z k) ∂(vlasovMeasure f s)) hWi
  beta_reduce at hW
  have hXY := (bf_cont_ite_sum2 (G := fun r a b => beG (q r) a b) hbc' Z
    (fun i j => rieszKernel α ((Z i).1 - (Z j).1) - (2 : ℝ) • rieszField α f s (Z i).1)).add
    (bf_cont_ite_sum3 (G := fun r a b => beG (q r) a b) hbc' Z
    (fun i j k => rieszKernel α ((Z i).1 - (Z k).1) - rieszField α f s (Z i).1))
  unfold beErr
  simp only [hBG, hSW]
  have hWint : IntegrableOn (fun r : ℝ => ∑ j, ∑ k, (if j ≠ k then
      ∫ w : Phase, q r (Z j) w * linearisedKernel α f s w (Z k) ∂(vlasovMeasure f s) else 0))
      (Ioc s t) :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      bf_ite_integrableOn (hWi j k)
  have hXint : IntegrableOn (fun r : ℝ => (∑ i, ∑ j, (if i ≠ j then
      ⟪beG (q r) (Z i) (Z j), rieszKernel α ((Z i).1 - (Z j).1) - (2 : ℝ) • rieszField α f s (Z i).1⟫_ℝ
      else 0)) + (∑ i, ∑ j, ∑ k, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then
      ⟪beG (q r) (Z i) (Z j), rieszKernel α ((Z i).1 - (Z k).1) - rieszField α f s (Z i).1⟫_ℝ
      else 0))) (Ioc s t) := hXY.integrableOn_Ioc
  rw [hA, hZ1, hW]
  have e1 := integral_add (((hXint.const_mul ((N : ℝ) ^ 2)⁻¹)).add hZ1i) (hWint.const_mul (N : ℝ)⁻¹)
  have e2 := integral_add (hXint.const_mul ((N : ℝ) ^ 2)⁻¹) hZ1i
  simp only [Pi.add_apply] at e1 e2
  rw [e1, e2]
  rw [integral_const_mul, integral_const_mul]

/-- The static error of a continuous family of kernels is continuous in the time variable. -/
theorem bf_beErr_contOn {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    [IsProbabilityMeasure (vlasovMeasure f s)] {q : ℝ → Phase → Phase → ℝ} {C : ℝ}
    (hjc : Continuous fun p : ℝ × (Phase × Phase) => q p.1 p.2.1 p.2.2)
    (hbc : Continuous fun p : ℝ × (Phase × Phase) => beG (q p.1) p.2.1 p.2.2)
    (hqb : ∀ r ∈ Icc (0:ℝ) T, ∀ z z' : Phase, |q r z z'| ≤ C) (N : ℕ) (Z : Config N) :
    ContinuousOn (fun r => beErr α f s (q r) N Z) (Icc (0:ℝ) T) := by
  have hL2 := bi_lin_prod_integrable hbase hα hs
  have hLm := pr_linK_measurable hbase.toC2 hs
  have hbc' : ∀ z z' : Phase, Continuous fun r => beG (q r) z z' := fun z z' =>
    hbc.comp (f := fun r : ℝ => (r, (z, z'))) (continuous_id.prodMk continuous_const)
  have hcp := bf_cont_pair (T := T) (S := Icc (0:ℝ) T) hL2 hLm hjc hqb
  unfold beErr
  refine ContinuousOn.add (ContinuousOn.add ?_ hcp) ?_
  · refine ContinuousOn.mul continuousOn_const ?_
    exact (((bf_cont_ite_sum2 (G := fun r a b => beG (q r) a b) hbc' Z
      (fun i j => rieszKernel α ((Z i).1 - (Z j).1) - (2:ℝ) • rieszField α f s (Z i).1)).add
      (bf_cont_ite_sum3 (G := fun r a b => beG (q r) a b) hbc' Z
        (fun i j k => rieszKernel α ((Z i).1 - (Z k).1) - rieszField α f s (Z i).1)))).continuousOn
  · refine ContinuousOn.mul continuousOn_const ?_
    refine continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun k _ => ?_
    by_cases hjk : j ≠ k
    · simp only [if_pos hjk]
      exact bf_cont_slice hα hbase hs hjc hqb (Z j) (Z k)
    · simp only [if_neg hjk]
      exact continuousOn_const

/-- Measurability of an `ite` on a fixed proposition. -/
theorem bf_meas_ite {N : ℕ} {P : Prop} [Decidable P] {g : Config N → ℝ} (hg : Measurable g) :
    Measurable (fun Z : Config N => if P then g Z else 0) := by
  by_cases hP : P
  · simp only [if_pos hP]; exact hg
  · simp only [if_neg hP]; exact measurable_const

/-- For a fixed kernel, the static error is measurable in the configuration. -/
theorem bf_Z_meas {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    [IsProbabilityMeasure (vlasovMeasure f s)] {Q : Phase → Phase → ℝ}
    (hQc : Continuous fun p : Phase × Phase => Q p.1 p.2)
    (hbQ : Continuous fun p : Phase × Phase => beG Q p.1 p.2) (N : ℕ) :
    Measurable (fun Z : Config N => beErr α f s Q N Z) := by
  have hLm := pr_linK_measurable hbase.toC2 hs
  have hPi : ∀ i : Fin N, Measurable (fun Z : Config N => (Z i).1) := fun i =>
    measurable_fst.comp (measurable_pi_apply i)
  have hG : ∀ i j : Fin N, Measurable (fun Z : Config N => beG Q (Z i) (Z j)) := fun i j =>
    Measurable.comp (g := fun p : Phase × Phase => beG Q p.1 p.2)
      (f := fun Z : Config N => (Z i, Z j)) hbQ.measurable
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hK2 : ∀ i j : Fin N, Measurable (fun Z : Config N =>
      rieszKernel α ((Z i).1 - (Z j).1) - (2:ℝ) • rieszField α f s (Z i).1) := fun i j =>
    ((pr_rieszKernel_measurable α).comp ((hPi i).sub (hPi j))).sub
      (((pr_field_measurable hbase hs).comp (hPi i)).const_smul (2:ℝ))
  have hK3 : ∀ i k : Fin N, Measurable (fun Z : Config N =>
      rieszKernel α ((Z i).1 - (Z k).1) - rieszField α f s (Z i).1) := fun i k =>
    ((pr_rieszKernel_measurable α).comp ((hPi i).sub (hPi k))).sub
      ((pr_field_measurable hbase hs).comp (hPi i))
  have hI2 : ∀ i j : Fin N, Measurable (fun Z : Config N =>
      inner ℝ (beG Q (Z i) (Z j))
        (rieszKernel α ((Z i).1 - (Z j).1) - (2:ℝ) • rieszField α f s (Z i).1)) := fun i j =>
    (continuous_fst.inner continuous_snd : Continuous fun p : Pos × Pos => inner ℝ p.1 p.2).measurable.comp
      ((hG i j).prodMk (hK2 i j))
  have hI3 : ∀ i j k : Fin N, Measurable (fun Z : Config N =>
      inner ℝ (beG Q (Z i) (Z j))
        (rieszKernel α ((Z i).1 - (Z k).1) - rieszField α f s (Z i).1)) := fun i j k =>
    (continuous_fst.inner continuous_snd : Continuous fun p : Pos × Pos => inner ℝ p.1 p.2).measurable.comp
      ((hG i j).prodMk (hK3 i k))
  have hQ' : Measurable (fun x : (Phase × Phase) × Phase => Q x.1.1 x.2) :=
    Measurable.comp (g := fun p : Phase × Phase => Q p.1 p.2)
      (f := fun x : (Phase × Phase) × Phase => (x.1.1, x.2)) hQc.measurable
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hL' : Measurable (fun x : (Phase × Phase) × Phase =>
      linearisedKernel α f s x.2 x.1.2) :=
    Measurable.comp (g := fun p : Phase × Phase => linearisedKernel α f s p.1 p.2)
      (f := fun x : (Phase × Phase) × Phase => (x.2, x.1.2)) hLm
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hFm : Measurable (fun x : (Phase × Phase) × Phase =>
      Q x.1.1 x.2 * linearisedKernel α f s x.2 x.1.2) := Measurable.mul hQ' hL'
  have hG2 : Measurable (fun x : Phase × Phase =>
      ∫ w : Phase, Q x.1 w * linearisedKernel α f s w x.2 ∂(vlasovMeasure f s)) :=
    (hFm.stronglyMeasurable.integral_prod_right' (ν := vlasovMeasure f s)).measurable
  have hWZ : ∀ j k : Fin N, Measurable (fun Z : Config N =>
      ∫ w : Phase, Q (Z j) w * linearisedKernel α f s w (Z k) ∂(vlasovMeasure f s)) := fun j k =>
    Measurable.comp (g := fun x : Phase × Phase =>
      ∫ w : Phase, Q x.1 w * linearisedKernel α f s w x.2 ∂(vlasovMeasure f s))
      (f := fun Z : Config N => (Z j, Z k)) hG2 ((measurable_pi_apply j).prodMk (measurable_pi_apply k))
  unfold beErr
  refine Measurable.add (Measurable.add (measurable_const.mul (Measurable.add ?_ ?_))
    measurable_const) (measurable_const.mul ?_)
  · exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      bf_meas_ite (hI2 i j)
  · exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      Finset.measurable_sum _ fun k _ => bf_meas_ite (hI3 i j k)
  · exact Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun k _ =>
      bf_meas_ite (hWZ j k)


/-- Joint measurability in `(r, Z)` of the static error of the time-clamped kernel. -/
theorem bf_joint {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    [IsProbabilityMeasure (vlasovMeasure f s)] {q : ℝ → Phase → Phase → ℝ} {C : ℝ}
    (hjc : Continuous fun p : ℝ × (Phase × Phase) => q p.1 p.2.1 p.2.2)
    (hbc : Continuous fun p : ℝ × (Phase × Phase) => beG (q p.1) p.2.1 p.2.2)
    (hqb : ∀ r ∈ Icc (0:ℝ) T, ∀ z z' : Phase, |q r z z'| ≤ C) (N : ℕ) (hT : 0 ≤ T) :
    Measurable (fun p : ℝ × Config N =>
      beErr α f s (q (Set.projIcc (0:ℝ) T hT p.1)) N p.2) := by
  have hρc : Continuous (fun r : ℝ => (Set.projIcc (0:ℝ) T hT r : ℝ)) :=
    continuous_subtype_val.comp continuous_projIcc
  have hρm : ∀ r : ℝ, (Set.projIcc (0:ℝ) T hT r : ℝ) ∈ Icc (0:ℝ) T :=
    fun r => (Set.projIcc (0:ℝ) T hT r).2
  have hcont : ∀ Z : Config N, Continuous fun r : ℝ =>
      beErr α f s (q (Set.projIcc (0:ℝ) T hT r)) N Z := fun Z =>
    (bf_beErr_contOn hα hbase hs hjc hbc hqb N Z).comp_continuous hρc hρm
  have hsl : ∀ r : ℝ, Continuous fun p : Phase × Phase =>
      q (Set.projIcc (0:ℝ) T hT r) p.1 p.2 := fun r =>
    hjc.comp (f := fun p : Phase × Phase => ((Set.projIcc (0:ℝ) T hT r : ℝ), (p.1, p.2)))
      (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
  have hbsl : ∀ r : ℝ, Continuous fun p : Phase × Phase =>
      beG (q (Set.projIcc (0:ℝ) T hT r)) p.1 p.2 := fun r =>
    hbc.comp (f := fun p : Phase × Phase => ((Set.projIcc (0:ℝ) T hT r : ℝ), (p.1, p.2)))
      (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
  have hmeas : ∀ r : ℝ, Measurable (fun Z : Config N =>
      beErr α f s (q (Set.projIcc (0:ℝ) T hT r)) N Z) := fun r =>
    bf_Z_meas hα hbase hs (hsl r) (hbsl r) N
  exact measurable_uncurry_of_continuous_of_measurable
    (u := fun (r : ℝ) (Z : Config N) => beErr α f s (q (Set.projIcc (0:ℝ) T hT r)) N Z)
    (fun Z => hcont Z) hmeas

/-- **Uniform `L¹` bound for the backward remainder at fixed time `s`.** -/
theorem bf_L1 {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (D : RegularisedBackwardData α T f χ R) {N : ℕ} (S : ℝ → Config N → Config N)
    (hS : IsRieszParticleFlow α S) {s : ℝ} (hs : s ∈ Icc (0:ℝ) T) {C C' : ℝ}
    (hC'0 : 0 ≤ C') (q : ℝ → Phase → Phase → ℝ)
    (hK : ∀ t ∈ Icc (0:ℝ) T, ∀ z z' : Phase,
      backwardPhysicalKernel D s t z z' = ∫ r in s..t, q r z z' ∂volume)
    (hjc : Continuous fun p : ℝ × (Phase × Phase) => q p.1 p.2.1 p.2.2)
    (hbc : Continuous fun p : ℝ × (Phase × Phase) => beG (q p.1) p.2.1 p.2.2)
    (hqb : ∀ r ∈ Icc (0:ℝ) T, ∀ z z' : Phase, |q r z z'| ≤ C)
    (hgb : ∀ r ∈ Icc (0:ℝ) T, ∀ z z' : Phase, ‖beG (q r) z z'‖ ≤ C)
    (hdiff : ∀ r ∈ Icc (0:ℝ) T, ContDiff ℝ 1 (fun p : Phase × Phase => q r p.1 p.2))
    (hBE : ∀ r ∈ Icc (0:ℝ) T, Integrable (beErr α f s (q r) N) (productLaw f s N) ∧
      ∫ Z, |beErr α f s (q r) N Z| ∂(productLaw f s N) ≤ C' * (N:ℝ) ^ (-(1/8 : ℝ))) :
    ∫⁻ Z : Config N, sSup (Set.range fun t : Icc s T =>
        ENNReal.ofReal |biBackwardError D S s t.1 Z|) ∂(productLaw f s N) ≤
      ENNReal.ofReal (T * C' * (N:ℝ) ^ (-(1/8 : ℝ))) := by
  haveI : IsProbabilityMeasure (vlasovMeasure f s) :=
    D.base.frame.isProbabilityMeasure_vlasovMeasure
      (isProbabilityMeasure_vlasovMeasure_zero hbase) (bf_mem_I hs)
  have hT0 : 0 ≤ T := le_trans hs.1 hs.2
  have hρc : Continuous (fun r : ℝ => (Set.projIcc (0:ℝ) T hT0 r : ℝ)) :=
    continuous_subtype_val.comp continuous_projIcc
  have hρm : ∀ r : ℝ, (Set.projIcc (0:ℝ) T hT0 r : ℝ) ∈ Icc (0:ℝ) T :=
    fun r => (Set.projIcc (0:ℝ) T hT0 r).2
  have hρeq : ∀ r ∈ Icc (0:ℝ) T, (Set.projIcc (0:ℝ) T hT0 r : ℝ) = r := fun r hr => by
    rw [Set.projIcc_of_mem hT0 hr]
  set qρ : ℝ → Phase → Phase → ℝ := fun r => q (Set.projIcc (0:ℝ) T hT0 r : ℝ) with hqρ
  have hdiffρ : ∀ r, ContDiff ℝ 1 (fun p : Phase × Phase => qρ r p.1 p.2) :=
    fun r => hdiff _ (hρm r)
  have hqbρ : ∀ r ∈ Icc (0:ℝ) T, ∀ z z' : Phase, |qρ r z z'| ≤ C :=
    fun r _ z z' => hqb _ (hρm r) z z'
  have hgbρ : ∀ r ∈ Icc (0:ℝ) T, ∀ z z' : Phase, ‖beG (qρ r) z z'‖ ≤ C :=
    fun r _ z z' => hgb _ (hρm r) z z'
  have hjcρ : Continuous fun p : ℝ × (Phase × Phase) => qρ p.1 p.2.1 p.2.2 :=
    hjc.comp (f := fun p : ℝ × (Phase × Phase) => ((Set.projIcc (0:ℝ) T hT0 p.1 : ℝ), p.2))
      ((hρc.comp continuous_fst).prodMk continuous_snd)
  have hbcρ : Continuous fun p : ℝ × (Phase × Phase) => beG (qρ p.1) p.2.1 p.2.2 :=
    hbc.comp (f := fun p : ℝ × (Phase × Phase) => ((Set.projIcc (0:ℝ) T hT0 p.1 : ℝ), p.2))
      ((hρc.comp continuous_fst).prodMk continuous_snd)
  have hcontZ : ∀ Z : Config N, Continuous fun r : ℝ => beErr α f s (qρ r) N Z := fun Z =>
    (bf_beErr_contOn hα hbase (bf_mem_I hs) hjc hbc hqb N Z).comp_continuous hρc hρm
  -- pointwise bound on collision-free configurations
  have hpt : ∀ Z : Config N, IsCollisionFree Z → ∀ t ∈ Icc s T,
      ENNReal.ofReal |biBackwardError D S s t Z| ≤
        ENNReal.ofReal (∫ r in Ioc s T, |beErr α f s (qρ r) N Z|) := by
    intro Z hZ t ht
    have hts : t ∈ Icc (0:ℝ) T := ⟨le_trans hs.1 ht.1, ht.2⟩
    have hst : s ≤ t := ht.1
    rw [bi_identity hα hbase hχ hR D hS (bf_mem_I hs) (bf_mem_I hts) hZ]
    have hfun : backwardPhysicalKernel D s t = fun z z' => ∫ r in s..t, qρ r z z' ∂volume := by
      funext z z'
      rw [hK t hts z z']
      apply intervalIntegral.integral_congr
      intro r hr
      rw [Set.uIcc_of_le hst] at hr
      show q r z z' = q (Set.projIcc (0:ℝ) T hT0 r : ℝ) z z'
      rw [hρeq r ⟨le_trans hs.1 hr.1, le_trans hr.2 ht.2⟩]
    have hKeq : beErr α f s (backwardPhysicalKernel D s t) N Z =
        ∫ r in s..t, beErr α f s (qρ r) N Z := by
      rw [hfun]
      exact bf_fub hα hbase hs hts hst hdiffρ hjcρ hbcρ hqbρ hgbρ N Z
    rw [hKeq]
    have hint : IntervalIntegrable (fun r => |beErr α f s (qρ r) N Z|) volume s T :=
      (hcontZ Z).abs.intervalIntegrable _ _
    have hae : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioc s T)] fun r => |beErr α f s (qρ r) N Z| :=
      Eventually.of_forall fun r => abs_nonneg _
    calc ENNReal.ofReal |∫ r in s..t, beErr α f s (qρ r) N Z|
        ≤ ENNReal.ofReal (∫ r in s..T, |beErr α f s (qρ r) N Z|) :=
          ENNReal.ofReal_le_ofReal (le_trans
            (intervalIntegral.abs_integral_le_integral_abs hst)
            (intervalIntegral.integral_mono_interval le_rfl hst ht.2 hae hint))
      _ = ENNReal.ofReal (∫ r in Ioc s T, |beErr α f s (qρ r) N Z|) := by
          rw [intervalIntegral.integral_of_le hs.2]
  -- collision-freeness holds almost everywhere for the product law
  have hmeasD : Measurable (f s) :=
    (hbase.schwartz.contDiff s (bf_mem_I hs)).continuous.measurable
  have hac : productLaw f s N ≪ volume := by
    rw [productLaw_eq_withDensity hmeasD]
    exact withDensity_absolutelyContinuous _ _
  have hcf : ∀ᵐ Z ∂(productLaw f s N), IsCollisionFree Z := by
    rw [ae_iff]
    refine measure_mono_null ?_ (hac (RieszChaos.volume_collisionSet_eq_zero N))
    intro Z hZ
    simp only [Set.mem_setOf_eq, IsCollisionFree, not_forall, not_not] at hZ
    obtain ⟨i, j, hij, hEq⟩ := hZ
    exact ⟨i, j, hij, hEq⟩
  have hsup : ∀ᵐ Z ∂(productLaw f s N), sSup (Set.range fun t : Icc s T =>
      ENNReal.ofReal |biBackwardError D S s t.1 Z|) ≤
        ENNReal.ofReal (∫ r in Ioc s T, |beErr α f s (qρ r) N Z|) := by
    filter_upwards [hcf] with Z hZ
    apply sSup_le
    rintro _ ⟨t, rfl⟩
    exact hpt Z hZ t.1 t.2
  have hB : Measurable (fun p : ℝ × Config N => beErr α f s (qρ p.1) N p.2) :=
    bf_joint hα hbase (bf_mem_I hs) hjc hbc hqb N hT0
  have hJ : Measurable (fun p : ℝ × Config N => ENNReal.ofReal |beErr α f s (qρ p.1) N p.2|) :=
    Measurable.comp (g := fun x : ℝ => ENNReal.ofReal |x|)
      (f := fun p : ℝ × Config N => beErr α f s (qρ p.1) N p.2)
      (ENNReal.measurable_ofReal.comp continuous_abs.measurable) hB
  have hJ2 : Measurable (fun x : Config N × ℝ => ENNReal.ofReal |beErr α f s (qρ x.2) N x.1|) :=
    Measurable.comp (g := fun p : ℝ × Config N => ENNReal.ofReal |beErr α f s (qρ p.1) N p.2|)
      (f := Prod.swap) hJ measurable_swap
  haveI : SigmaFinite (volume : Measure (Config N)) := RieszChaos.sigmaFinite_volume_config N
  haveI : SFinite (productLaw f s N) := by
    rw [productLaw_eq_withDensity hmeasD]
    infer_instance
  have hM0 : 0 ≤ C' * (N:ℝ) ^ (-(1/8 : ℝ)) :=
    mul_nonneg hC'0 (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  calc ∫⁻ Z : Config N, sSup (Set.range fun t : Icc s T =>
        ENNReal.ofReal |biBackwardError D S s t.1 Z|) ∂(productLaw f s N)
      ≤ ∫⁻ Z, ENNReal.ofReal (∫ r in Ioc s T, |beErr α f s (qρ r) N Z|) ∂(productLaw f s N) :=
        lintegral_mono_ae hsup
    _ = ∫⁻ Z, (∫⁻ r in Ioc s T, ENNReal.ofReal |beErr α f s (qρ r) N Z|) ∂(productLaw f s N) := by
        refine lintegral_congr fun Z => ?_
        exact ofReal_integral_eq_lintegral_ofReal ((hcontZ Z).abs.integrableOn_Ioc)
          (Eventually.of_forall fun r => abs_nonneg _)
    _ = ∫⁻ r in Ioc s T, (∫⁻ Z, ENNReal.ofReal |beErr α f s (qρ r) N Z| ∂(productLaw f s N)) :=
        lintegral_lintegral_swap hJ2.aemeasurable
    _ ≤ ∫⁻ r in Ioc s T, ENNReal.ofReal (C' * (N:ℝ) ^ (-(1/8 : ℝ))) := by
        refine setLIntegral_mono' measurableSet_Ioc fun r _ => ?_
        obtain ⟨hI, hB'⟩ := hBE _ (hρm r)
        have hEq := ofReal_integral_eq_lintegral_ofReal (μ := productLaw f s N) hI.abs
          (Eventually.of_forall fun Z => abs_nonneg _)
        exact hEq.symm.le.trans (ENNReal.ofReal_le_ofReal hB')
    _ = ENNReal.ofReal (C' * (N:ℝ) ^ (-(1/8 : ℝ))) * ENNReal.ofReal (T - s) := by
        rw [setLIntegral_const, Real.volume_Ioc]
    _ = ENNReal.ofReal ((C' * (N:ℝ) ^ (-(1/8 : ℝ))) * (T - s)) := by
        rw [ENNReal.ofReal_mul hM0]
    _ ≤ ENNReal.ofReal (T * C' * (N:ℝ) ^ (-(1/8 : ℝ))) :=
        ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hM0 hs.1])

/-- **Lemma (backward error, the uniform terminal supremum tends to zero).** Same hypotheses as
`lemma_backward_error` in `Estimates/Backward.lean`, with the suprema unfolded: the outer
supremum over `s ∈ [0,T]` of the `L¹` norms `∫⁻ sup_{t ∈ [s,T]} |backwardError|`. -/
theorem lemma_backward_error_proof {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hbase : BaseProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    (D : RegularisedBackwardData α T f χ R) :
    Tendsto (fun N : ℕ => sSup (Set.range fun s : Set.Icc (0:ℝ) T => ∫⁻ Z : Config N,
      sSup (Set.range fun t : Set.Icc s.1 T =>
        ENNReal.ofReal |biBackwardError D (S N) s.1 t.1 Z|) ∂(productLaw f s.1 N)))
      atTop (𝓝 0) := by
  have hIR : IsRieszExponent α := ⟨hα1, by linarith⟩
  obtain ⟨C, hC0, q, hsym, hcd, hbd, hcent, hcJ, hcB, hKern⟩ := bf_q hIR hbase hχ hR D
  obtain ⟨C', hC'0, hC'⟩ := be_static hα1 hα2 hbase C hC0
  have hup : ∀ N : ℕ, 2 ≤ N → sSup (Set.range fun s : Set.Icc (0:ℝ) T => ∫⁻ Z : Config N,
      sSup (Set.range fun t : Set.Icc s.1 T =>
        ENNReal.ofReal |biBackwardError D (S N) s.1 t.1 Z|) ∂(productLaw f s.1 N))
      ≤ ENNReal.ofReal (T * C' * (N:ℝ) ^ (-(1/8 : ℝ))) := by
    intro N hN
    apply sSup_le
    rintro _ ⟨s, rfl⟩
    refine bf_L1 hIR hbase hχ hR D (S N) (hS N) s.2 hC'0 (q s.1)
      (fun t ht z z' => hKern s.1 s.2 t ht z z') (hcJ s.1 s.2) (hcB s.1 s.2)
      (fun r hr z z' => (hbd s.1 s.2 r hr z z').1) (fun r hr z z' => (hbd s.1 s.2 r hr z z').2)
      (fun r hr => hcd s.1 s.2 r hr) ?_
    intro r hr
    exact hC' s.1 s.2 (q s.1 r) (hsym s.1 s.2 r hr) (hcd s.1 s.2 r hr) (hbd s.1 s.2 r hr)
      (hcent s.1 s.2 r hr) N hN
  have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal (T * C' * (N:ℝ) ^ (-(1/8 : ℝ))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (N:ℝ) ^ (-(1/8 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/8)).comp tendsto_natCast_atTop_atTop
    have h2 := h1.const_mul (T * C')
    rw [mul_zero] at h2
    have h3 := ENNReal.tendsto_ofReal h2
    rw [ENNReal.ofReal_zero] at h3
    exact h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun N => zero_le
  · exact eventually_atTop.2 ⟨2, fun N hN => hup N hN⟩

end RieszChaos.Proofs
