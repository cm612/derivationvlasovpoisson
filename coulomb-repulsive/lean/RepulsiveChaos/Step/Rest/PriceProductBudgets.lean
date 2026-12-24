module
public import RepulsiveChaos.Step.Rest.PriceAggregateMoments
public import RepulsiveChaos.Step.Rest.PriceActiveTuples

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- Pointwise bad indicator is bounded by the scaled total price plus the
small-product witness indicator. -/
theorem price_bad_flag_bound (δ : ℝ) (N J : ℕ) (hN : 2≤N) (A : ℝ)
    (U : PriceBin J → Phase → Phase → ℝ) (W : Phase → Phase → ℝ)
    (hU : ∀ b z z',0≤U b z z' ∧ U b z z'≤1) (hW : ∀ z z',0≤W z z' ∧ W z z'≤1)
    (a : PriceIndex N J) (Z : Config N) :
    priceBadFlag δ N A U W a Z≤(likelihoodScale δ N/spacingD N)*priceValue δ N A U W a Z+
      priceProductFlag δ N A U W a Z := by
  have hD := spacingD_pos (by omega : 0<N)
  have hp : 0<likelihoodScale δ N := by unfold likelihoodScale; exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
  have hv := priceVisit_range δ A U W hU hW a Z
  have hc := priceCoeff_nonneg δ (by omega : 1≤N) a
  unfold priceBadFlag priceValue priceProductFlag
  split_ifs with h₁ h₂ h₂
  · exact le_add_of_nonneg_left (mul_nonneg (div_nonneg hp.le hD.le) (mul_nonneg hc hv.1))
  · have h : spacingD N/likelihoodScale δ N<priceCoeff δ N a := h₁.resolve_right h₂
    have h1 : 1≤likelihoodScale δ N/spacingD N*priceCoeff δ N a := by
      have hh := (div_lt_iff₀ hp).mp h
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hD).mpr (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_right h1 hv.1]
  · exact add_nonneg (mul_nonneg (div_nonneg hp.le hD.le) (mul_nonneg hc hv.1)) hv.1
  · exact add_nonneg (mul_nonneg (div_nonneg hp.le hD.le) (mul_nonneg hc hv.1)) le_rfl

/-- Two simultaneous P1 tests: weighted prices, and bad witness flags.
The total expected price is O(L¹⁴D); the flags cost O(L³³p). -/
theorem price_product_budgets (δ : ℝ) (hδ : 0<δ) (hδ' : δ≤1/100)
    (N J : ℕ) (hN : 2≤N) (hJ : (J:ℝ)≤5*logScale N)
    (A M P B : ℝ) (hA : 0≤A) (hM : 0≤M) (hP : 0≤P) (hB : 0<B)
    (μ : Measure Phase) [IsProbabilityMeasure μ]
    (K : PriceKernelData δ N J A M (P*(spacingD N)^3*logScale N^3) μ) :
    let CV := 800*M*A+20000*M^2*A^7*(1+P)
    let CB := CV+40000*M^2*A^6*(1+P)
    let n := ⌈(B+4)*likelihoodScale δ N⌉₊
    ∃ G : Set (Config N), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N => μ) Gᶜ≤ENNReal.ofReal (Real.exp (-(B+3)*likelihoodScale δ N)) ∧
      ∀ Z∈G,
        TupleBudget priceSupport (fun a => priceValue δ N A K.U K.W a Z) (CV*logScale N^14*spacingD N) n 4 ∧
        TupleBudget priceSupport (fun a => priceBadFlag δ N A K.U K.W a Z) (CB*logScale N^33*likelihoodScale δ N) n 4 := by
  intro CV CB n
  let Pμ := Measure.pi (fun _ : Fin N => μ)
  let V := priceValue δ N A K.U K.W
  let F := priceBadFlag δ N A K.U K.W
  let Pflag := priceProductFlag δ N A K.U K.W
  let p := likelihoodScale δ N
  let D := spacingD N
  let L := logScale N
  have hp : 1≤p := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by linarith)
  have hD : 0<D := spacingD_pos (by omega)
  have hD1 : D≤1 := spacingD_le_one N (by omega)
  have hL : 1≤L := step_logScale_one_le hN
  have hn : 1≤n := by
    have h := Nat.le_ceil ((B+4)*p)
    have hn' : (1:ℝ)≤n := by dsimp [n] at h ⊢;nlinarith
    exact_mod_cast hn'
  have hvM (a : PriceIndex N J) : Measurable (V a) :=
    measurable_const.mul (priceVisit_measurable δ A K.U K.W K.U_meas K.W_meas a)
  have hbM (a : PriceIndex N J) : Measurable (F a) := by
    unfold F priceBadFlag;split_ifs
    · exact priceVisit_measurable δ A K.U K.W K.U_meas K.W_meas a
    · exact measurable_const
  have hpM (a : PriceIndex N J) : Measurable (Pflag a) := by
    unfold Pflag priceProductFlag;split_ifs
    · exact priceVisit_measurable δ A K.U K.W K.U_meas K.W_meas a
    · exact measurable_const
  have hv0 (a : PriceIndex N J) (Z : Config N) : 0≤V a Z :=
    mul_nonneg (priceCoeff_nonneg δ (by omega) a) (priceVisit_range δ A K.U K.W K.U_range K.W_range a Z).1
  have hb0 (a : PriceIndex N J) (Z : Config N) : 0≤F a Z ∧ F a Z≤1 := by
    unfold F priceBadFlag;split_ifs
    · exact priceVisit_range δ A K.U K.W K.U_range K.W_range a Z
    · norm_num
  have hpf0 (a : PriceIndex N J) (Z : Config N) : 0≤Pflag a Z ∧ Pflag a Z≤1 := by
    unfold Pflag priceProductFlag;split_ifs
    · exact priceVisit_range δ A K.U K.W K.U_range K.W_range a Z
    · norm_num
  have hvI (a : PriceIndex N J) : Integrable (V a) Pμ :=
    Integrable.of_bound (hvM a).aestronglyMeasurable (priceCoeff δ N a) (ae_of_all _ fun Z => by
      rw [Real.norm_of_nonneg (hv0 a Z)]
      exact mul_le_of_le_one_right (priceCoeff_nonneg δ (by omega) a) (priceVisit_range δ A K.U K.W K.U_range K.W_range a Z).2)
  have hbI (a : PriceIndex N J) : Integrable (F a) Pμ :=
    Integrable.of_bound (hbM a).aestronglyMeasurable 1 (ae_of_all _ fun Z => by
      rw [Real.norm_of_nonneg (hb0 a Z).1];exact (hb0 a Z).2)
  have hpI (a : PriceIndex N J) : Integrable (Pflag a) Pμ :=
    Integrable.of_bound (hpM a).aestronglyMeasurable 1 (ae_of_all _ fun Z => by
      rw [Real.norm_of_nonneg (hpf0 a Z).1];exact (hpf0 a Z).2)
  have hvdep (a : PriceIndex N J) (Z Z' : Config N) (h : ∀ i∈priceSupport a,Z i=Z' i) : V a Z=V a Z' := by
    unfold V priceValue;rw [priceVisit_dep δ A K.U K.W a Z Z' h]
  have hbdep (a : PriceIndex N J) (Z Z' : Config N) (h : ∀ i∈priceSupport a,Z i=Z' i) : F a Z=F a Z' := by
    unfold F priceBadFlag;rw [priceVisit_dep δ A K.U K.W a Z Z' h]
  have hMV : (∑ a,∫ Z,V a Z ∂Pμ)≤CV*L^14*D :=
    (Finset.sum_le_sum fun a _ => priceValue_mean δ N J hN A M _ hA hM (by positivity) μ K a).trans
      (aggregate_price_cap N J hN hJ A M P hA hM hP)
  have hMP : (∑ a,∫ Z,Pflag a Z ∂Pμ)≤40000*M^2*A^6*(1+P)*L^33*D :=
    (Finset.sum_le_sum fun a _ => priceProductFlag_mean δ N J hN A M _ hA hM (by positivity) μ K a).trans
      (aggregate_product_cap N J hN hJ A M P hA hM hP)
  have hMB : (∑ a,∫ Z,F a Z ∂Pμ)≤CB*L^33*p := by
    have hpoint (a : PriceIndex N J) : (∫ Z,F a Z ∂Pμ)≤(p/D)*(∫ Z,V a Z ∂Pμ)+(∫ Z,Pflag a Z ∂Pμ) := by
      have h := integral_mono (hbI a) ((hvI a).const_mul (p/D) |>.add (hpI a))
        (price_bad_flag_bound δ N J hN A K.U K.W K.U_range K.W_range a)
      change _ ≤ ∫ Z,(p/D)*V a Z+Pflag a Z ∂Pμ at h
      rw [integral_add ((hvI a).const_mul _) (hpI a),integral_const_mul] at h
      exact h
    calc
      _ ≤ ∑ a,((p/D)*(∫ Z,V a Z ∂Pμ)+(∫ Z,Pflag a Z ∂Pμ)) := Finset.sum_le_sum fun a _ => hpoint a
      _ = (p/D)*(∑ a,∫ Z,V a Z ∂Pμ)+(∑ a,∫ Z,Pflag a Z ∂Pμ) := by rw [Finset.sum_add_distrib,← Finset.mul_sum]
      _ ≤ (p/D)*(CV*L^14*D)+40000*M^2*A^6*(1+P)*L^33*D :=
        add_le_add (mul_le_mul_of_nonneg_left hMV (by positivity)) hMP
      _ ≤ _ := by
        have he : p/D*(CV*L^14*D)=CV*L^14*p := by field_simp
        rw [he]
        unfold CB
        nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by decide : 14≤33)) (show 0≤CV*p by unfold CV;positivity),
          mul_le_mul_of_nonneg_left (hD1.trans hp) (show 0≤40000*M^2*A^6*(1+P)*L^33 by positivity)]
  obtain ⟨Gv,hGv,hPv,hV⟩ := disjoint_tuple_test μ (d:=4) (n:=n) (by norm_num) hn priceSupport priceSupport_card
    V hvM hv0 hvI hvdep
  obtain ⟨Gb,hGb,hPb,hB'⟩ := disjoint_tuple_test μ (d:=4) (n:=n) (by norm_num) hn priceSupport priceSupport_card
    F hbM (fun a Z => (hb0 a Z).1) hbI hbdep
  refine ⟨Gv∩Gb,hGv.inter hGb,?_,?_⟩
  · rw [compl_inter]
    refine (measure_union_le _ _).trans ((add_le_add hPv hPb).trans ?_)
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    have hnp : (B+4)*p≤n := Nat.le_ceil _
    have he : Real.exp (- (n:ℝ)) ≤ Real.exp (-(B+4)*p) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (2:ℝ)≤Real.exp p := by linarith [Real.add_one_le_exp p]
    calc
      _ ≤ 2*Real.exp (-(B+4)*p) := by linarith
      _ ≤ Real.exp p*Real.exp (-(B+4)*p) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add];congr 1;ring
  · intro Z hZ
    constructor <;> intro w hw J' hJ' hrows
    · exact (hV Z hZ.1 w hw J' hJ' hrows).trans (by nlinarith [mul_le_mul_of_nonneg_left hMV (show 0≤2*Real.exp 1 by positivity)])
    · exact (hB' Z hZ.2 w hw J' hJ' hrows).trans (by nlinarith [mul_le_mul_of_nonneg_left hMB (show 0≤2*Real.exp 1 by positivity)])

end RepulsiveChaos.StepRest
