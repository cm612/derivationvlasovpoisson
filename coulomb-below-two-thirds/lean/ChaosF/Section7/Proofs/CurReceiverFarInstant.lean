module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.CurReceiverFarScalar
public import ChaosF.Section7.Proofs.CurReceiverForceMass
public import ChaosF.Section6.Proofs.CoarseSignedTest
public import ChaosF.Section6.Proofs.CoarseLawContrast
public import ChaosF.Section2.Proofs.ExtNorms

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set RepulsiveChaos
open scoped ENNReal

set_option maxHeartbeats 650000 in
/-- Instantaneous centred far rows for independent hatted marks.
Only the one-mark density ratios are used, not an N-fold likelihood
ratio that would consume the prescribed confidence. -/
theorem cur_receiver_far_instant (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (Cf cf D a : ℝ)
    (hCf : 0<Cf) (hD : 0≤D) (ha : 0<a) :
    ∃ C : ℝ,0<C ∧ ∀ {N : ℕ} (hN : 2≤N) {T pad : ℝ} {f : ℝ→Phase→ℝ}
      (hf : BaseData T pad Cf cf f) {t : ℝ} (ht : t∈paddedWindow T pad)
      {ζ : ℝ→ℝ} (hζ : Cutoff ζ) {ε r : ℝ} (hε : 0<ε) (hr : 0<r) (hεr : ε≤r/16)
      (hrcube : r^3=charge N*likelihoodScale N) (hqr : charge N≤r)
      (hDr : D*scRf N≤1) (hRr : scRf N≤r)
      (μ : Measure Phase) [IsProbabilityMeasure μ],
      ENNReal.ofReal (1-D*scRf N) • markLaw f t≤μ →
      μ≤ENNReal.ofReal (1+D*scRf N) • markLaw f t →
      ∃ G : Set (Config N),MeasurableSet G ∧
        (Measure.pi fun _ : Fin N=>μ) Gᶜ≤ENNReal.ofReal (6*(N:ℝ)*Real.exp (-a*likelihoodScale N)) ∧
        ∀ Z∈G,∀ i,
          ‖(∑ j∈Finset.univ.erase i,charge N • outForce χ ζ ε r ((Z i).1-(Z j).1))-ChaosF.E f t (Z i).1‖≤C*r := by
  let M := rhoBound Cf cf*(3*ballVol)+1
  let A := (1+D)*12*rhoBound Cf cf*ballVol
  let Cb := 3*ballVol*rhoBound Cf cf+2*Cf
  have hM : 0≤M := by unfold M; exact add_nonneg (mul_nonneg (rhoBound_nonneg hCf.le) (mul_nonneg (by norm_num) measureReal_nonneg)) zero_le_one
  have hA : 0≤A := by unfold A; exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by norm_num)) (rhoBound_nonneg hCf.le)) measureReal_nonneg
  have hCb : 0≤Cb := by unfold Cb; exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) measureReal_nonneg) (rhoBound_nonneg hCf.le)) (by positivity)
  let C := 1+Real.sqrt 3*(Real.sqrt (2*A*a)+64*a/3)+2*Cb+3*D*M
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro N hN T pad f hf t ht ζ hζ ε r hε hr hεr hrcube hqr hDr hRr μ _ hlo hhi
  let ν := markLaw f t
  letI : IsProbabilityMeasure ν := (dns_markLaw_facts hf.toDensData t ht).1
  let K := outForce χ ζ ε r
  let q := charge N
  let Y := fun z z' : Phase=>q • K (z.1-z'.1)
  have hq : 0<q := by unfold q charge; positivity
  have hKm : Measurable K := xt_out_meas hχ hζ hε r
  have hKcap (x : Pos) : ‖K x‖≤16/r^2 := (xt_out_le hχ hζ hε hr x).2
  have hKpoint (x : Pos) : ‖K x‖≤(‖x‖^2)⁻¹ := (xt_out_le hχ hζ hε hr x).1
  have hKzero (x : Pos) (hx : ‖x‖≤r/4) : K x=0 := xt_out_zero hχ hr hx
  have hYm : Measurable (Function.uncurry Y) := by
    unfold Function.uncurry Y
    exact (show Measurable (fun _ : Phase×Phase=>q) from measurable_const).smul (hKm.comp (measurable_fst.fst.sub measurable_snd.fst))
  have hYcap (z z' : Phase) : ‖Y z z'‖≤16*q/r^2 := by
    unfold Y
    rw [norm_smul,Real.norm_of_nonneg hq.le]
    exact (mul_le_mul_of_nonneg_left (hKcap _) hq.le).trans_eq (by ring)
  have hYint (z : Phase) : Integrable (Y z) ν := Integrable.of_bound
    (hYm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable _ (ae_of_all _ (hYcap z))
  have hFmass (x : Pos) := cur_receiver_force_mass hf ht K hKm r hr hKcap hKpoint hKzero x
  have hμD : μ≤ENNReal.ofReal (1+D) • ν := by
    have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
    have hRf : scRf N≤1 := by unfold scRf powScale; exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])
    refine hhi.trans ?_
    apply Measure.le_iff.mpr
    intro E hE
    rw [Measure.smul_apply,Measure.smul_apply]
    gcongr
    nlinarith [mul_le_mul_of_nonneg_left hRf hD]
  have hvar (z : Phase) : ∫ y,‖Y z y‖^2 ∂μ≤A*q^2/r := by
    have hYsq : Integrable (fun y=>‖Y z y‖^2) ν := Integrable.of_bound
      ((hYm.comp (measurable_const.prodMk measurable_id)).norm.pow_const 2).aestronglyMeasurable _
      (ae_of_all _ fun y=>by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hYcap z y) 2)
    calc
      _ ≤ ∫ y,‖Y z y‖^2 ∂(ENNReal.ofReal (1+D) • ν) := integral_mono_measure hμD (ae_of_all _ fun y=>sq_nonneg _) (hYsq.smul_measure ENNReal.ofReal_ne_top)
      _ = (1+D)*q^2*(∫ y,‖K (z.1-y.1)‖^2 ∂ν) := by
        rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
        simp_rw [Y,norm_smul,Real.norm_of_nonneg hq.le,mul_pow]
        rw [integral_const_mul]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hFmass z.1).2 (by positivity)).trans_eq (by unfold A; ring)
  obtain ⟨G,hGm,hGp,hG⟩ := coarse_signed_rows μ Y hYm (16*q/r^2) (A*q^2/r) (a*likelihoodScale N)
    (by positivity) (by positivity) (by positivity [show 0≤likelihoodScale N from Real.rpow_nonneg (Nat.cast_nonneg _) _]) hYcap hvar
  refine ⟨G,hGm,by simpa only [neg_mul] using hGp,?_⟩
  intro Z hZ i
  let y := Z i
  let mν := ∫ w,Y y w ∂ν
  let mμ := ∫ w,Y y w ∂μ
  have hcent : ‖∑ j∈Finset.univ.erase i,(Y y (Z j)-mμ)‖≤
      (Real.sqrt 3*(Real.sqrt (2*A*a)+64*a/3))*r := by
    have H := hG Z hZ i
    rw [cur_receiver_bernstein_scale hN r A a hr hA ha.le hrcube] at H
    exact H
  have hRf0 : 0≤scRf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hcontrast := coarse_law_contrast μ ν (D*scRf N) (mul_nonneg hD hRf0) hDr hlo hhi (Y y) (hYint y)
  have hmeanabs : ∫ w,‖Y y w‖ ∂ν≤q*M := by
    simp_rw [Y,norm_smul,Real.norm_of_nonneg hq.le]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hFmass y.1).1 hq.le
  have hcontrast' : ‖mμ-mν‖≤3*D*scRf N*(q*M) :=
    hcontrast.trans ((mul_le_mul_of_nonneg_left hmeanabs (show 0≤3*(D*scRf N) by positivity)).trans_eq (by ring))
  have hmeanref : ‖mν-((N:ℝ)-1)⁻¹ • ChaosF.E f t y.1‖≤Cb*q*(r+q) := by
    unfold mν Y
    rw [integral_smul,dns_mark_integral_eq_vec hf.toDensData ht,
      Measure.volume_eq_prod,integral_prod _]
    · have he : (fun y' : Pos=>∫ v : Pos, f t (y',v) • K (y.1-y'))=
          fun y'=>CoulombCutoff.spatialDensity f t y' • K (y.1-y') := by
        funext y'; exact integral_smul_const _ _
      rw [he]
      exact xt_mean_field hχ hζ hf ht hε hεr hr N hN y.1
    · rw [←Measure.volume_eq_prod]
      refine Integrable.mono' ((dns_phase_probability_integrable hf.toDensData ht).norm.mul_const (16/r^2))
        (((dns_dens_contDiff hf.toDensData ht).continuous.aestronglyMeasurable).smul
          ((hKm.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable)) ?_
      exact ae_of_all _ fun z=>by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hKcap _) (norm_nonneg _)
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn2 : (2:ℝ)≤N := by exact_mod_cast hN
  have hcard : ((Finset.univ.erase i).card:ℝ)=(N:ℝ)-1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,Nat.cast_sub (by omega : 1≤N),Nat.cast_one]
  have hqN : (N:ℝ)*q=1 := by unfold q charge; field_simp
  have hNc : ((N:ℝ)-1)*q≤1 := by nlinarith
  have he : (∑ j∈Finset.univ.erase i,Y y (Z j))-ChaosF.E f t y.1 =
      (∑ j∈Finset.univ.erase i,(Y y (Z j)-mμ))+
        ((N:ℝ)-1) • (mμ-mν)+((N:ℝ)-1) • (mν-((N:ℝ)-1)⁻¹ • ChaosF.E f t y.1) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,←Nat.cast_smul_eq_nsmul ℝ,hcard,smul_sub,smul_sub,smul_smul,
      mul_inv_cancel₀ (by linarith : (N:ℝ)-1≠0),one_smul]
    abel
  change ‖(∑ j∈Finset.univ.erase i,Y y (Z j))-ChaosF.E f t y.1‖≤_
  rw [he]
  have hC₁ : ‖((N:ℝ)-1) • (mμ-mν)‖≤3*D*M*r := by
    rw [norm_smul,Real.norm_of_nonneg (by linarith : 0≤(N:ℝ)-1)]
    refine (mul_le_mul_of_nonneg_left hcontrast' (by linarith)).trans ?_
    have hh := mul_le_mul_of_nonneg_right hNc (show 0≤3*D*M*scRf N by positivity)
    have hh' := mul_le_mul_of_nonneg_left hRr (show 0≤3*D*M by positivity)
    nlinarith only [hh,hh']
  have hC₂ : ‖((N:ℝ)-1) • (mν-((N:ℝ)-1)⁻¹ • ChaosF.E f t y.1)‖≤2*Cb*r := by
    rw [norm_smul,Real.norm_of_nonneg (by linarith : 0≤(N:ℝ)-1)]
    refine (mul_le_mul_of_nonneg_left hmeanref (by linarith)).trans ?_
    have hh := mul_le_mul_of_nonneg_right hNc (show 0≤Cb*(r+q) by positivity)
    have hh' := mul_le_mul_of_nonneg_left hqr hCb
    change q≤r at hqr
    nlinarith only [hh,hh']
  have H := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hcent hC₁)) hC₂)
  refine H.trans ?_
  unfold C
  nlinarith [hr.le]

end ChaosF.Proofs
