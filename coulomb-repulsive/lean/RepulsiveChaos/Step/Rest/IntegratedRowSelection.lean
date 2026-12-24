module
public import RepulsiveChaos.Step.Rest.PackedRowBudget

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

theorem exceptional_integral_bound_on (a b : ℝ) (hab : a≤b) (J : ℝ → ℝ) (hJ : ContinuousOn J (Icc a b))
    (A : Set ℝ) (hA : MeasurableSet A) (M P e : ℝ) (hP : 0≤P) (he : 0≤e)
    (hvol : volume (Icc a b ∩ A) ≤ ENNReal.ofReal e)
    (hgood : ∀ t ∈ Icc a b, t ∉ A → J t≤M)
    (hall : ∀ t ∈ Icc a b, J t≤M+P) :
    (∫ t in a..b,J t) ≤ M*(b-a)+P*e := by
  have hI : IntegrableOn J (Icc a b) volume := hJ.integrableOn_compact isCompact_Icc
  have hE : IntegrableOn (A.indicator (fun _ : ℝ => P)) (Icc a b) volume :=
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (by simp)).indicator hA
  have hM : IntegrableOn (fun _ : ℝ => M) (Icc a b) volume :=
    integrableOn_const (by rw [Real.volume_Icc];exact ENNReal.ofReal_ne_top) (by simp)
  have hpoint (t : ℝ) (ht : t∈Icc a b) : J t≤M+A.indicator (fun _ => P) t := by
    by_cases h : t∈A
    · simpa [h] using hall t ht
    · simpa [h] using hgood t ht h
  have hi : (∫ t in Icc a b,J t) ≤ ∫ t in Icc a b,M+A.indicator (fun _ => P) t :=
    setIntegral_mono_on hI (hM.add hE) isClosed_Icc.measurableSet hpoint
  rw [integral_add hM hE, setIntegral_const,Measure.real_def,Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab),smul_eq_mul] at hi
  rw [integral_indicator hA,Measure.restrict_restrict hA,inter_comm A (Icc a b),
      setIntegral_const,Measure.real_def,smul_eq_mul] at hi
  have hm : (volume (Icc a b ∩ A)).toReal≤e := by
    simpa [ENNReal.toReal_ofReal he] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
  calc
    _ ≤ (b-a)*M + (volume (Icc a b ∩ A)).toReal*P := hi
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hm hP]

/-- Monotone, continuous inverse-cube row along a continuous array. -/
theorem inverseCubeRow_continuousOn {N : ℕ} (s : PhysicalStep N)
    (Y : ℝ → Config N) (hY : ContinuousOn Y (Icc s.a s.b)) (hd : 0<stepSide s.tuning N)
    (i : Fin N) : ContinuousOn (fun t => inverseCubeRow s Y t i) (Icc s.a s.b) := by
  unfold inverseCubeRow
  apply continuousOn_finsetSum
  intro j _
  have hp : ContinuousOn (fun t => pairDist (Y t) i j) (Icc s.a s.b) :=
    (((continuous_fst.comp (continuous_apply i)).comp_continuousOn hY).sub
      ((continuous_fst.comp (continuous_apply j)).comp_continuousOn hY)).norm
  have hmax : ContinuousOn (fun t => max (stepSide s.tuning N) (pairDist (Y t) i j)) (Icc s.a s.b) :=
    (continuous_fst.max continuous_snd).comp_continuousOn (continuousOn_const.prodMk hp)
  exact continuousOn_const.div (hmax.pow 3)
    (fun t ht => pow_ne_zero _ (ne_of_gt (hd.trans_le (le_max_left _ _))))

theorem inverseCubeRow_cap {N : ℕ} (s : PhysicalStep N) (Y : ℝ → Config N) (t : ℝ)
    (hd : 0<stepSide s.tuning N) (i : Fin N) :
    0 ≤ inverseCubeRow s Y t i ∧ inverseCubeRow s Y t i≤N*(charge N/(stepSide s.tuning N)^3) := by
  unfold inverseCubeRow
  have hq : 0≤charge N := by unfold charge;positivity
  refine ⟨Finset.sum_nonneg fun j _ => by positivity,?_⟩
  calc
    _ ≤ ∑ j∈Finset.univ.filter (fun j => j≠i),charge N/(stepSide s.tuning N)^3 :=
      Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_left hq (by positivity)
        (pow_le_pow_left₀ hd.le (le_max_left _ _) 3)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)) (by positivity)

/-- For each packed sublist M, integration of the omission bound controls
the total of its full rows in terms of |M|+p. This is the key GT4 selection
inequality, including the exceptional-time contribution. -/
theorem integrated_packed_rows {N : ℕ} (s : PhysicalStep N) (Y : ℝ → Config N)
    (hY : ContinuousOn Y (Icc s.a s.b)) (hab : s.a≤s.b) (hlen : s.b-s.a≤spacingD N)
    (hd : 0<stepSide s.tuning N) (M : Finset (Fin N))
    (C Kc : ℝ) (K : ℕ) (hC : 0≤C) (hKc : 0≤Kc)
    (hcol : ∀ t∈Icc s.a s.b,∀ j : Fin N, (∑ i∈M.filter (fun i => i≠j),charge N/
        (max (stepSide s.tuning N) (pairDist (Y t) i j))^3)≤Kc)
    (hbad : volume {t∈Icc s.a s.b | ¬InverseCubeGood s.δ (stepSide s.tuning N) C K (Y t)}≤
      ENNReal.ofReal (Real.exp (-likelihoodScale s.δ N)))
    (hN : 2≤N) (hp : 1≤likelihoodScale s.δ N)
    (hpoly : (N:ℝ)^2*Real.exp (-likelihoodScale s.δ N)≤spacingD N) :
    (∑ i∈M,∫ t in Icc s.a s.b,inverseCubeRow s Y t i)≤
      spacingD N*((M.card:ℝ)*(charge N/(stepSide s.tuning N)^3)*(C*logScale N^K)+
      (C*likelihoodScale s.δ N*logScale N^K)*Kc+(charge N/(stepSide s.tuning N)^3)) := by
  let d := stepSide s.tuning N
  let p := likelihoodScale s.δ N
  let L := logScale N
  let κ := charge N/d^3
  let J := fun t => ∑ i∈M,inverseCubeRow s Y t i
  let U := (M.card:ℝ)*κ*(C*L^K)+(C*p*L^K)*Kc
  let A := {t∈Icc s.a s.b | ¬InverseCubeGood s.δ d C K (Y t)}
  have hκ : 0≤κ := by unfold κ charge;positivity
  have hL : 1≤L := step_logScale_one_le hN
  have hU : 0≤U := by unfold U;positivity
  have hAm : MeasurableSet A := by
    -- Relative measurability on the compact interval, no assumption on Y outside it.
    let clamp (t : ℝ) := max s.a (min s.b t)
    have hc : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
    have hm : Continuous (fun t => Y (clamp t)) :=
      hY.comp_continuous hc (fun t => ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩)
    have he : A = Icc s.a s.b ∩ (fun t => Y (clamp t)) ⁻¹' {Z | ¬InverseCubeGood s.δ d C K Z} := by
      ext t
      constructor <;> intro ht
      · have hcl : clamp t=t := by unfold clamp;rw [min_eq_right ht.1.2,max_eq_right ht.1.1]
        exact ⟨ht.1,by simpa only [mem_preimage,mem_ofPred_eq,hcl] using ht.2⟩
      · have hcl : clamp t=t := by unfold clamp;rw [min_eq_right ht.1.2,max_eq_right ht.1.1]
        exact ⟨ht.1,by simpa only [mem_preimage,mem_ofPred_eq,hcl] using ht.2⟩
    rw [he]
    exact isClosed_Icc.measurableSet.inter (hm.measurable (inverseCubeGood_measurable s.δ d C K).compl)
  have hJ : ContinuousOn J (Icc s.a s.b) := continuousOn_finsetSum _ fun i _ => inverseCubeRow_continuousOn s Y hY hd i
  have hgood (t : ℝ) (ht : t∈Icc s.a s.b) (htA : t∉A) : J t≤U := by
    have hh : InverseCubeGood s.δ d C K (Y t) := by by_contra h; exact htA ⟨ht,h⟩
    exact packed_inverseCube_rows s Y t M C Kc K hC hKc hd hh (hcol t ht)
  have hall (t : ℝ) (ht : t∈Icc s.a s.b) : J t≤U+(N:ℝ)^2*κ := by
    calc
      J t ≤ ∑ i∈M,(N:ℝ)*κ := Finset.sum_le_sum fun i _ => (inverseCubeRow_cap s Y t hd i).2
      _ = (M.card:ℝ)*((N:ℝ)*κ) := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        have hcard : (M.card:ℝ)≤N := by exact_mod_cast M.card_le_univ.trans_eq (Fintype.card_fin N)
        nlinarith [mul_le_mul_of_nonneg_right hcard (show 0≤(N:ℝ)*κ by positivity)]
  have hv : volume (Icc s.a s.b∩A)≤ENNReal.ofReal (Real.exp (-p)) := (measure_mono inter_subset_right).trans hbad
  have hh := exceptional_integral_bound_on s.a s.b hab J hJ A hAm U ((N:ℝ)^2*κ)
    (Real.exp (-p)) (by positivity) (Real.exp_pos _).le hv hgood hall
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc] at hh
  have hI (i : Fin N) := (inverseCubeRow_continuousOn s Y hY hd i).integrableOn_compact (μ:=volume) isCompact_Icc
  rw [← integral_finsetSum _ (fun i _ => hI i)]
  change (∫ t in Icc s.a s.b,J t)≤spacingD N*(U+κ)
  exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hlen hU,mul_le_mul_of_nonneg_right hpoly hκ])

end RepulsiveChaos.StepRest
