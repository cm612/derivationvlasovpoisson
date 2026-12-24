module
public import ThermalChaos.Chaos.Prelude.CommonLevels
public import ThermalChaos.Chaos.Entropy.Bounded
public import ThermalChaos.Chaos.Entropy.Absorb
public import ThermalChaos.Chaos.Entropy.ConditionedMean
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import ThermalChaos.Partition.Repulsion.Laws
public import ThermalChaos.Partition.Kernel.Decomposition

@[expose] public section
namespace ThermalChaos.ChaosProofs
open ThermalChaos ThermalChaos.StopProofs ThermalChaos.FlowProofs ThermalChaos.PartitionProofs
open MeasureTheory InformationTheory Set Filter
open scoped ENNReal

/-- Correction: the blueprint omits the fixed cutoff and nonnegative growth conditions
needed by stop-time measurability. They are supplied by the frozen downstream hypotheses
(RowEstimate and A ≥ 0). No changes to a frozen statement. -/
theorem kl_on_common_set (g : Geometry) (hg : ValidGeometry g) (β Cρ a A T : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (ha : 0 < a) (ha' : a < 1/16) (hA : 0 ≤ A) (ρ : Position g → ℝ) (heq : Equilibrium g .attract β Cρ ρ) (N : ℕ) (hN : 2 ≤ N)
    (Mst : ℕ) (hM : 1 ≤ Mst) (hT : 0 ≤ T) (Λ Cm δ Cr : ℝ) (hΛ : 0 ≤ Λ) (hCm : 0 ≤ Cm) (hδ : 0 ≤ δ)
    (hCr : 1 ≤ Cr)
    (hlik : ∀ m : ℕ, 1 ≤ m → ∀ Z : Config g N, ENNReal.ofReal T < stopTime g .attract a ρ (m : ℝ) A Z →
      ∀ t ∈ Icc 0 T, likelihoodFactor g .attract β ρ Z t ≤
        Real.exp (Λ * m + β * (Dval g a ρ (configPos (liveFlow g .attract t Z)) +
          Jval g (configPos (liveFlow g .attract t Z)))))
    (hmass : ENNReal.ofReal (1/2) ≤
      initialLaw g β ρ N (commonLevel g .attract a ρ A T N (Mst : ℝ)))
    (hmean : ∫⁻ Z in commonLevel g .attract a ρ A T N (Mst : ℝ),
        (leastLevel g .attract a ρ A T Z : ℝ≥0∞) ∂initialLaw g β ρ N ≤
      ENNReal.ofReal Cm * initialLaw g β ρ N (commonLevel g .attract a ρ A T N (Mst : ℝ)))
    (hJ : ∀ t ∈ Icc 0 T, ∫⁻ Z in commonLevel g .attract a ρ A T N (Mst : ℝ),
        ENNReal.ofReal (Jval g (configPos (liveFlow g .attract t Z))) ∂initialLaw g β ρ N ≤
      ENNReal.ofReal δ)
    (hR : ∫⁻ X, (if Rval g a X ≤ 100 then ENNReal.ofReal (Real.exp (2 * β * Dval g a ρ X)) else 0)
        ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal Cr) :
    ∀ t ∈ Icc 0 T, klDiv (conditionalF g .attract β ρ (commonLevel g .attract a ρ A T N (Mst : ℝ)) t)
      (Q g β ρ N) ≤ ENNReal.ofReal (2 * (Λ * Cm + 2 * β * δ + Real.log 2) + Real.log Cr) := by
  intro t ht
  let P := initialLaw g β ρ N
  let G := commonLevel g .attract a ρ A T N (Mst:ℝ)
  let F := liveFlow g .attract t (N:=N)
  let L := (conditioned P G).map F
  let I := F '' G
  let p := (P G).toReal
  let d := I.indicator (fun Y=>likelihoodFactor g .attract β ρ (inverseLive g .attract N t Y) t / p)
  let mn := leastLevel g .attract a ρ A T (N:=N)
  let m := fun Y=> (mn (inverseLive g .attract N t Y):ℝ)
  let D := fun Y : Config g N=>Dval g a ρ (configPos Y)
  let J := fun Y : Config g N=>Jval g (configPos Y)
  let S := {Y : Config g N | Rval g a (configPos Y) ≤ 100}
  letI : IsProbabilityMeasure P := (laws_probability g hg .attract β Cρ hβ hCρ ρ heq N hN).1
  obtain ⟨hG,hSym,hLife,hLeast⟩ := ce_structure g hg .attract Cρ a hCρ ha ha' ρ heq.density A T hA N hN Mst hM
  have hpos : 0 < P G := lt_of_lt_of_le (by norm_num) hmass
  have hp0 : 0 < p := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hpHalf : 1/2 ≤ p := by
    have hh := ENNReal.toReal_mono (measure_ne_top P G) hmass
    rw [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1/2)] at hh
    exact hh
  have hsurv : G ⊆ survivalDomain g .attract N t := fun Z hZ=>(kl_pre_stop g hg .attract a ρ Mst A T N hN Z hZ t ht).1
  have hstop (Z : Config g N) (hZ : Z∈G) := (kl_pre_stop g hg .attract a ρ Mst A T N hN Z hZ t ht).2.1
  have hinit (Z : Config g N) (hZ : Z∈G) := (kl_pre_stop g hg .attract a ρ Mst A T N hN Z hZ t ht).2.2
  have hFm : Measurable F := (flow_measurable g hg .attract N hN).2.1.comp (measurable_const.prodMk measurable_id)
  letI : IsProbabilityMeasure (conditioned P G) := conditioned_probability P G hpos
  letI : IsProbabilityMeasure L := ⟨by change Measure.map F (conditioned P G) univ=1; rw [Measure.map_apply hFm MeasurableSet.univ,preimage_univ,measure_univ]⟩
  obtain ⟨hd,hd0,hL,hkilled,hQ,hdF⟩ := kl_live_density g hg .attract β Cρ hβ hCρ ρ heq N hN t ht.1 G hG hpos hsurv
  have hIm : MeasurableSet I := (sublaw_density g hg .attract β Cρ hβ hCρ ρ heq N hN t ht.1 G hG hsurv).1
  have hI : ∀ᵐ Y ∂L, Y∈I := (ae_map_iff hFm.aemeasurable hIm).mpr
    ((conditioned_ae_mem P G hG).mono fun Z hZ=>mem_image_of_mem _ hZ)
  have hvol := flow_volume_proof g hg .attract N hN t ht.1
  have hmF (Z : Config g N) (hZ : Z∈G) : m (F Z) = mn Z := by
    change (mn (inverseLive g .attract N t (liveFlow g .attract t Z)):ℝ) = mn Z
    rw [hvol.2.2.2.1 Z (hsurv hZ)]
  have hposM : Measurable (configPos (g:=g) (N:=N)) :=
    measurable_pi_iff.mpr fun i=>measurable_fst.comp (measurable_pi_apply i)
  have hmM : Measurable m := (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
    ((leastLevel_meas g hg .attract Cρ a hCρ ha ha' ρ heq.density A T hA N hN).comp hvol.2.2.1)
  have hDM : Measurable D := (Dval_meas_of g Cρ a ρ heq.density N (hKernel_meas_even g hg a ha ha' N).1).comp hposM
  have hJM : Measurable J := (kl_J_meas g N).comp hposM
  have hS : MeasurableSet S := measurableSet_le ((Rval_meas g hg a ha ha' N).comp hposM) measurable_const
  have hSpt (Z : Config g N) (hZ : Z∈G) : F Z ∈ S :=
    (lt_of_not_ge (fun h=>hstop Z hZ (Or.inr (Or.inl h)))).le
  have hLS : ∀ᵐ Y ∂L,Y∈S := hI.mono (by rintro Y ⟨Z,hZ,rfl⟩;exact hSpt Z hZ)
  have hclose (Z : Config g N) (hZ : Z∈G) : ¬CloseReach g (configPos (F Z)) :=
    fun h=>hstop Z hZ (Or.inr (Or.inr (Or.inr (Or.inr h))))
  obtain ⟨b,hb0,hb⟩ := kl_D_bounded g hg Cρ a hCρ ha ha' ρ heq.density N hN
  let bJ := q N*(N:ℝ)^2*((q N)^2)⁻¹
  have hJnn (Y : Config g N) : 0≤J Y := kl_J_nonneg g N _
  have hJb (Z : Config g N) (hZ : Z∈G) : J (F Z) ≤ bJ := kl_J_bound g N hN _ (hclose Z hZ)
  have hJint : Integrable J L := (integrable_const bJ).mono' hJM.aestronglyMeasurable
    (hI.mono (by rintro Y ⟨Z,hZ,rfl⟩;rw [Real.norm_eq_abs,abs_of_nonneg (hJnn _)];exact hJb Z hZ))
  have hDint : Integrable D L := (integrable_const b).mono' hDM.aestronglyMeasurable
    (Filter.Eventually.of_forall fun Y=>by simpa [Real.norm_eq_abs,D] using hb (configPos Y))
  have hmInt : Integrable m L := (integrable_const (Mst:ℝ)).mono' hmM.aestronglyMeasurable
    (hI.mono (by rintro Y ⟨Z,hZ,rfl⟩;rw [Real.norm_eq_abs,hmF Z hZ,abs_of_nonneg (Nat.cast_nonneg _)];exact_mod_cast (hLeast Z hZ).2.1))
  have hmMap : (∫ Y,m Y ∂L) = ∫ Z,(mn Z:ℝ) ∂conditioned P G := by
    rw [integral_map hFm.aemeasurable hmM.aestronglyMeasurable]
    exact integral_congr_ae ((conditioned_ae_mem P G hG).mono hmF)
  have hJMap : (∫ Y,J Y ∂L) = ∫ Z,J (F Z) ∂conditioned P G := integral_map hFm.aemeasurable hJM.aestronglyMeasurable
  have hmOn : IntegrableOn (fun Z=>(mn Z:ℝ)) G P := (integrable_const (Mst:ℝ)).mono'
    (((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (leastLevel_meas g hg .attract Cρ a hCρ ha ha' ρ heq.density A T hA N hN)).aestronglyMeasurable)
    ((ae_restrict_mem hG).mono fun Z hZ=>by rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)];exact_mod_cast (hLeast Z hZ).2.1)
  have hJOn : IntegrableOn (fun Z=>J (F Z)) G P := (integrable_const bJ).mono' (hJM.comp hFm).aestronglyMeasurable
    ((ae_restrict_mem hG).mono fun Z hZ=>by rw [Real.norm_eq_abs,abs_of_nonneg (hJnn _)];exact hJb Z hZ)
  have hmE : ∫ Y,m Y ∂L ≤ Cm := by
    rw [hmMap]
    apply conditioned_mean_le P G hpos _ hmOn (Filter.Eventually.of_forall fun _=>Nat.cast_nonneg _) Cm hCm
    simpa only [ENNReal.ofReal_natCast] using hmean
  have hJE : ∫ Y,J Y ∂L ≤ 2*δ := by
    rw [hJMap,conditioned_mean P G hpos _ hJOn (Filter.Eventually.of_forall fun _=>hJnn _)]
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hJ t ht)
    rw [ENNReal.toReal_ofReal hδ] at hh
    calc
      _ ≤ p⁻¹*δ := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ 2*δ := mul_le_mul_of_nonneg_right (by apply (inv_le_iff_one_le_mul₀ hp0).mpr; linarith) hδ
  have hlikLog (Z : Config g N) (hZ : Z∈G) : Real.log (d (F Z)) ≤ Λ*m (F Z) + β*(D (F Z)+J (F Z)) + Real.log 2 := by
    have hm := hLeast Z hZ
    have h := hlik (mn Z) hm.1 Z hm.2.2 t ht
    change Real.log (d (F Z)) ≤ _
    have hdEq : d (F Z) = likelihoodFactor g .attract β ρ Z t / p := hdF Z hZ
    rw [hdEq,Real.log_div (by unfold likelihoodFactor; positivity : likelihoodFactor g .attract β ρ Z t ≠ 0) hp0.ne',hmF Z hZ]
    have hh : Real.log (likelihoodFactor g .attract β ρ Z t) ≤ Real.log (Real.exp (Λ*(mn Z:ℝ)+β*(D (F Z)+J (F Z)))) :=
      Real.log_le_log (by unfold likelihoodFactor; positivity) h
    rw [Real.log_exp] at hh
    have hpLog := Real.log_le_log (by norm_num : 0<(1/2:ℝ)) hpHalf
    rw [Real.log_div (by norm_num : (1:ℝ)≠0) (by norm_num : (2:ℝ)≠0),Real.log_one,zero_sub] at hpLog
    linarith
  have hlogInt : Integrable (fun Y=>Real.log (d Y)) L := by
    obtain ⟨C,hC,hCdecomp⟩ := PartitionProofs.split_decomposition_proof g hg Cρ hCρ
    have hBD (Z : Config g N) (hZ : Z∈G) : |B g ρ (configPos (F Z))| ≤ C+Kfun Mst A t+b+bJ := by
      have hdist : PosDistinct g (configPos (F Z)) := fun i j hij=>
        (show 0<(q N)^2 by unfold q; positivity).trans
          (lt_of_not_ge (fun h=>hclose Z hZ ⟨i,j,hij,h⟩))
      have h := (hCdecomp a ha ha' ρ heq.density N hN _ hdist).1
      have hL' : |Lval g a ρ (configPos (F Z))| < Kfun Mst A t := lt_of_not_ge (fun h=>hstop Z hZ (Or.inl h))
      have hD' := hb (configPos (F Z))
      have hJ' := hJb Z hZ
      have hJ0 := hJnn (F Z)
      change Jval g (configPos (F Z)) ≤ bJ at hJ'
      change 0 ≤ Jval g (configPos (F Z)) at hJ0
      rw [abs_le] at h hD' ⊢
      rw [abs_lt] at hL'
      constructor <;> linarith
    apply (integrable_const (β*(C+Kfun Mst A t+b+bJ+Mst)+|Real.log p|)).mono' (hd.log).aestronglyMeasurable
    filter_upwards [hI] with Y hY
    obtain ⟨Z,hZ,rfl⟩ := hY
    have hB0 := (hinit Z hZ).1
    have hB1 := hBD Z hZ
    have hdEq : d (F Z) = likelihoodFactor g .attract β ρ Z t / p := hdF Z hZ
    change ‖Real.log (d (F Z))‖ ≤ _
    rw [Real.norm_eq_abs,hdEq,likelihoodFactor,Real.log_div (Real.exp_pos _).ne' hp0.ne',Real.log_exp]
    simp only [Sign.val]
    have htriangle (x y:ℝ) : |x-y|≤|x|+|y| := by simpa [sub_eq_add_neg] using abs_add_le x (-y)
    refine (htriangle _ _).trans ?_
    rw [one_mul,abs_mul,abs_of_pos hβ]
    exact add_le_add (mul_le_mul_of_nonneg_left ((htriangle _ _).trans (add_le_add hB1 hB0)) hβ.le) le_rfl
  have hR' : ∫⁻ Y, S.indicator (fun Y=>ENNReal.ofReal (Real.exp (2*β*D Y))) Y ∂P ≤ ENNReal.ofReal Cr := by
    have hmeas : Measurable (fun X : Fin N→Position g=>if Rval g a X≤100 then ENNReal.ofReal (Real.exp (2*β*Dval g a ρ X)) else 0) :=
      Measurable.ite (measurableSet_le (Rval_meas g hg a ha ha' N) measurable_const)
        (ENNReal.measurable_ofReal.comp (((Dval_meas_of g Cρ a ρ heq.density N (hKernel_meas_even g hg a ha ha' N).1).const_mul _).exp)) measurable_const
    have hm := pm_positions g hg Cρ hCρ β hβ ρ heq.density N
    change Measure.map (configPos (g:=g) (N:=N)) P = _ at hm
    rw [←hm,lintegral_map hmeas hposM] at hR
    have hEq (Y : Config g N) : S.indicator (fun Y=>ENNReal.ofReal (Real.exp (2*β*D Y))) Y =
        (if Rval g a (configPos Y)≤100 then ENNReal.ofReal (Real.exp (2*β*Dval g a ρ (configPos Y))) else 0) := by
      by_cases hh : Rval g a (configPos Y)≤100 <;> simp [S,D,hh]
    simp_rw [hEq]
    exact hR
  have hKL := kl_absorb L P (fun hk=>PartitionProofs.gibbs_variational_proof L P hk) d m J D hd hd0 hL hlogInt hmInt hJint hDint hDM b (fun Y=>hb _) S hS hLS β Λ Cm δ Cr hβ hΛ hCm hδ hCr
    (hI.mono (by rintro Y ⟨Z,hZ,rfl⟩;exact hlikLog Z hZ)) hmE hJE hR'
  rw [hkilled,hQ]
  exact (klDiv_map_le L P (klLiveEmbed_meas g N)).trans hKL

end ThermalChaos.ChaosProofs
